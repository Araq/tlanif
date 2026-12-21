#
#           profnif — linear arithmetic
#        (c) Copyright 2026 Andreas Rumpf
#
#    See the file "license.txt", included in this distribution.
#

## Feasibility of `sum(a_ij * x_j) + c_i <= 0` over the rationals, by the
## general simplex method (Dutertre and de Moura) with Bland's rule. An
## infeasible system yields Farkas coefficients: nonnegative integers `k_i`
## with `sum(k_i * row_i)` free of variables and its constant positive.
##
## Untrusted: the checker re-checks every combination. Arithmetic is checked
## `int64`; an overflow gives up, which costs completeness only.

import std / [tables, assertions]

type
  Rat = object
    n, d: int64   ## d > 0, gcd(n, d) = 1

  Row* = object
    coefs*: seq[(int, int64)]  ## (variable, coefficient)
    c*: int64

  Simplex = object
    nvars: int          ## atoms 0 ..< m, slacks m ..< m+r
    m: int
    upper: seq[Rat]     ## upper bound of each slack (index i - m)
    basic: seq[bool]
    rowOf: Table[int, seq[Rat]]  ## basic var -> coefficients over all vars
    beta: seq[Rat]
    overflow: bool

proc gcd(a, b: int64): int64 =
  var x = if a < 0: 0 -% a else: a
  var y = if b < 0: 0 -% b else: b
  while y != 0:
    let t = x mod y
    x = y
    y = t
  result = x

proc addC(o: var bool; a, b: int64): int64 =
  result = a +% b
  if (a >= 0 and b >= 0 and result < 0) or (a < 0 and b < 0 and result >= 0): o = true

proc mulC(o: var bool; a, b: int64): int64 =
  result = a *% b
  if a != 0 and (result div a != b or (a == -1 and b == low(int64))): o = true

proc rat(n: int64): Rat = Rat(n: n, d: 1)

proc norm(o: var bool; n, d: int64): Rat =
  if d == 0:
    o = true
    return rat(0)
  var n = n
  var d = d
  if d < 0:
    if n == low(int64) or d == low(int64): o = true
    n = 0 -% n
    d = 0 -% d
  let g = gcd(n, d)
  if g > 1:
    n = n div g
    d = d div g
  result = Rat(n: n, d: d)

proc `+`(o: var bool; a, b: Rat): Rat =
  let g = gcd(a.d, b.d)
  let ad = a.d div g
  let bd = b.d div g
  result = norm(o, addC(o, mulC(o, a.n, bd), mulC(o, b.n, ad)), mulC(o, a.d, bd))

proc neg(o: var bool; a: Rat): Rat =
  if a.n == low(int64): o = true
  result = Rat(n: 0 -% a.n, d: a.d)

proc `-`(o: var bool; a, b: Rat): Rat = `+`(o, a, neg(o, b))

proc `*`(o: var bool; a, b: Rat): Rat =
  let g1 = gcd(a.n, b.d)
  let g2 = gcd(b.n, a.d)
  let an = if g1 > 1: a.n div g1 else: a.n
  let bd = if g1 > 1: b.d div g1 else: b.d
  let bn = if g2 > 1: b.n div g2 else: b.n
  let ad = if g2 > 1: a.d div g2 else: a.d
  result = norm(o, mulC(o, an, bn), mulC(o, ad, bd))

proc `/`(o: var bool; a, b: Rat): Rat =
  result = `*`(o, a, norm(o, b.d, b.n))

proc isZero(a: Rat): bool = a.n == 0
proc sign(a: Rat): int = (if a.n > 0: 1 elif a.n < 0: -1 else: 0)

proc less(o: var bool; a, b: Rat): bool = sign(`-`(o, a, b)) < 0

proc value(sx: var Simplex; row: seq[Rat]): Rat =
  result = rat(0)
  for j in 0 ..< sx.nvars:
    if not row[j].isZero and not sx.basic[j]:
      result = `+`(sx.overflow, result, `*`(sx.overflow, row[j], sx.beta[j]))

proc pivot(sx: var Simplex; b, j: int) =
  ## `b` leaves the basis, `j` enters it.
  var rb = sx.rowOf.getOrDefault(b)
  let a = rb[j]
  # x_j = (b - sum_{k != j} rb[k] x_k) / a
  var rj = newSeq[Rat](sx.nvars)
  for k in 0 ..< sx.nvars:
    if k == j: rj[k] = rat(0)
    elif k == b: rj[k] = `/`(sx.overflow, rat(1), a)
    else: rj[k] = neg(sx.overflow, `/`(sx.overflow, rb[k], a))
  sx.rowOf.del b
  var others: seq[int] = @[]
  for key in sx.rowOf.keys: others.add key
  for i in others:
    var ri = sx.rowOf.getOrDefault(i)
    let f = ri[j]
    if not f.isZero:
      ri[j] = rat(0)
      for k in 0 ..< sx.nvars:
        if not rj[k].isZero:
          ri[k] = `+`(sx.overflow, ri[k], `*`(sx.overflow, f, rj[k]))
      sx.rowOf[i] = ri
  sx.rowOf[j] = rj
  sx.basic[b] = false
  sx.basic[j] = true

proc solve*(atoms: int; rows: seq[Row]; farkas: var seq[int64]): int =
  ## 1: infeasible (`farkas` holds one coefficient per row), 0: feasible,
  ## -1: gave up.
  var sx = Simplex(m: atoms, nvars: atoms + rows.len)
  sx.basic = newSeq[bool](sx.nvars)
  sx.beta = newSeq[Rat](sx.nvars)
  for i in 0 ..< sx.nvars: sx.beta[i] = rat(0)
  for i in 0 ..< rows.len:
    let s = atoms + i
    sx.upper.add neg(sx.overflow, rat(rows[i].c))
    var r = newSeq[Rat](sx.nvars)
    for k in 0 ..< sx.nvars: r[k] = rat(0)
    for (v, a) in rows[i].coefs: r[v] = `+`(sx.overflow, r[v], rat(a))
    sx.rowOf[s] = r
    sx.basic[s] = true
  var iterations = 0
  result = 0
  while true:
    if sx.overflow or iterations > 5000: return -1
    inc iterations
    # basic values follow from the nonbasic ones
    var keys: seq[int] = @[]
    for k in sx.rowOf.keys: keys.add k
    for b in keys:
      sx.beta[b] = sx.value(sx.rowOf.getOrDefault(b))
    var viol = -1
    for b in atoms ..< sx.nvars:
      if sx.basic[b] and less(sx.overflow, sx.upper[b - atoms], sx.beta[b]):
        viol = b
        break
    if viol < 0: return 0
    let rb = sx.rowOf.getOrDefault(viol)
    var entering = -1
    for j in 0 ..< sx.nvars:
      if not sx.basic[j] and not rb[j].isZero:
        if sign(rb[j]) > 0:
          entering = j   # decreasing x_j decreases the violated slack
          break
        elif j < atoms or less(sx.overflow, sx.beta[j], sx.upper[j - atoms]):
          entering = j   # increasing x_j decreases it
          break
    if entering < 0:
      # conflict: viol's row only has slacks at their upper bounds, with
      # negative coefficients
      var coefs = newSeq[Rat](rows.len)
      for i in 0 ..< rows.len: coefs[i] = rat(0)
      coefs[viol - atoms] = rat(1)
      for j in atoms ..< sx.nvars:
        if not sx.basic[j] and not rb[j].isZero:
          coefs[j - atoms] = neg(sx.overflow, rb[j])
      var l = 1'i64
      for k in coefs:
        l = mulC(sx.overflow, l div gcd(l, k.d), k.d)
      farkas = newSeq[int64](rows.len)
      for i in 0 ..< rows.len:
        farkas[i] = mulC(sx.overflow, coefs[i].n, l div coefs[i].d)
      if sx.overflow: return -1
      return 1
    # move x_entering so that viol reaches its bound, then swap them
    let target = sx.upper[viol - atoms]
    let theta = `/`(sx.overflow, `-`(sx.overflow, target, sx.beta[viol]), rb[entering])
    sx.beta[entering] = `+`(sx.overflow, sx.beta[entering], theta)
    sx.pivot(viol, entering)
    sx.beta[viol] = target
