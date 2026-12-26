#
#           profnif — terms of the logic
#        (c) Copyright 2026 Andreas Rumpf
#
#    See the file "license.txt", included in this distribution.
#

## Hash-consed terms. Shared by the engine and the checker, so this module is
## part of the trusted base: keep it small and boring.
##
## Integer arithmetic is kept in a canonical linear form: `a + b - 1` is a
## `TLin` node `1*a + 1*b + (-1)` whose atoms are sorted by id, so equal linear
## expressions are the same term no matter how they were written. A comparison
## is `TLe(lin)`, meaning `lin <= 0`. Multiplication of two non-constants is an
## uninterpreted `mul` application.

import std / [tables, syncio, strutils, assertions]

type
  Sort* = enum
    SBool, SInt, SSeq

  Op* = enum
    TVar      ## a constant: a program value, a fresh value or a skolem
    TBound    ## a variable bound by an enclosing quantifier
    TInt      ## integer literal
    TTrue, TFalse
    TNot, TAnd, TOr, TImplies, TIff
    TEq       ## equality of two non-bool terms; args sorted by id
    TLe       ## `args[0] <= 0`
    TLin      ## `sum(coefs[i] * args[i]) + val`
    TApp      ## application of function `name`
    TForall, TExists

  Term* = int

  Node* = object
    op*: Op
    sort*: Sort
    name*: string
    val*: int64
    args*: seq[Term]
    coefs*: seq[int64]
    binders*: seq[(string, Sort)]
    triggers*: seq[seq[Term]]

  FnSig* = object
    args*: seq[Sort]
    res*: Sort

  Store* = object
    nodes*: seq[Node]
    index: Table[string, Term]
    fns*: Table[string, FnSig]
    overflow*: bool   ## set when canonical arithmetic overflowed int64

const
  NoTerm* = -1

proc keyOf(n: Node): string =
  result = $ord(n.op) & ":" & $ord(n.sort) & ":" & n.name & ":" & $n.val & "("
  for a in n.args: result.add $a & ","
  result.add "|"
  for c in n.coefs: result.add $c & ","
  result.add "|"
  for b in n.binders: result.add b[0] & "/" & $ord(b[1]) & ","
  result.add "|"
  for tr in n.triggers:
    for t in tr: result.add $t & ","
    result.add ";"
  result.add ")"

proc intern*(s: var Store; n: sink Node): Term =
  let k = keyOf(n)
  result = s.index.getOrDefault(k, NoTerm)
  if result == NoTerm:
    result = s.nodes.len
    s.nodes.add n
    s.index[k] = result

proc `[]`*(s: Store; t: Term): lent Node {.inline.} = s.nodes[t]

proc op*(s: Store; t: Term): Op {.inline.} = s.nodes[t].op
proc sort*(s: Store; t: Term): Sort {.inline.} = s.nodes[t].sort

# ------------------------------------------------------------ checked int64

proc addC(s: var Store; a, b: int64): int64 =
  result = a +% b
  if (a >= 0 and b >= 0 and result < 0) or (a < 0 and b < 0 and result >= 0):
    s.overflow = true

proc mulC(s: var Store; a, b: int64): int64 =
  result = a *% b
  if a != 0 and (result div a != b or (a == -1 and b == low(int64))):
    s.overflow = true

# ------------------------------------------------------------ constructors

proc mkTrue*(s: var Store): Term = s.intern Node(op: TTrue, sort: SBool)
proc mkFalse*(s: var Store): Term = s.intern Node(op: TFalse, sort: SBool)
proc mkBool*(s: var Store; b: bool): Term =
  if b: s.mkTrue() else: s.mkFalse()

proc mkInt*(s: var Store; v: int64): Term = s.intern Node(op: TInt, sort: SInt, val: v)

proc mkVar*(s: var Store; name: string; sort: Sort): Term =
  s.intern Node(op: TVar, sort: sort, name: name)

proc mkBound*(s: var Store; name: string; sort: Sort): Term =
  s.intern Node(op: TBound, sort: sort, name: name)

type
  Lin* = object
    c*: int64
    items*: seq[(int64, Term)]

proc linOf*(s: Store; t: Term): Lin =
  let n = s.nodes[t]
  case n.op
  of TLin:
    result = Lin(c: n.val)
    for i in 0 ..< n.args.len: result.items.add (n.coefs[i], n.args[i])
  of TInt:
    result = Lin(c: n.val)
  else:
    result = Lin(c: 0, items: @[(1'i64, t)])

proc mkLinRaw*(s: var Store; l: Lin): Term =
  ## The canonical term of `l`: equal atoms combined, zero coefficients
  ## dropped, atoms sorted by id.
  var acc = initTable[Term, int64]()
  var order: seq[Term] = @[]
  for (k, a) in l.items:
    if acc.hasKey(a):
      acc[a] = s.addC(acc.getOrDefault(a), k)
    else:
      acc[a] = k
      order.add a
  var atoms: seq[Term] = @[]
  for a in order:
    if acc.getOrDefault(a) != 0: atoms.add a
  # insertion sort: atom lists are short
  for i in 1 ..< atoms.len:
    var j = i
    while j > 0 and atoms[j-1] > atoms[j]:
      swap atoms[j-1], atoms[j]
      dec j
  if atoms.len == 0:
    result = s.mkInt(l.c)
  elif atoms.len == 1 and l.c == 0 and acc.getOrDefault(atoms[0]) == 1:
    result = atoms[0]
  else:
    var n = Node(op: TLin, sort: SInt, val: l.c)
    for a in atoms:
      n.args.add a
      n.coefs.add acc.getOrDefault(a)
    result = s.intern n

proc linAdd*(s: var Store; a: Lin; k: int64; b: Lin): Lin =
  ## `a + k*b`
  result = a
  result.c = s.addC(result.c, s.mulC(k, b.c))
  for (kb, t) in b.items: result.items.add (s.mulC(k, kb), t)

proc mkAdd*(s: var Store; a, b: Term): Term =
  s.mkLinRaw(s.linAdd(s.linOf(a), 1, s.linOf(b)))

proc mkSub*(s: var Store; a, b: Term): Term =
  s.mkLinRaw(s.linAdd(s.linOf(a), -1, s.linOf(b)))

proc mkNeg*(s: var Store; a: Term): Term =
  s.mkLinRaw(s.linAdd(Lin(), -1, s.linOf(a)))

proc mkApp*(s: var Store; f: string; args: seq[Term]; sort: Sort): Term =
  s.intern Node(op: TApp, sort: sort, name: f, args: args)

proc mkMul*(s: var Store; a, b: Term): Term =
  if s.op(a) == TInt:
    result = s.mkLinRaw(s.linAdd(Lin(), s.nodes[a].val, s.linOf(b)))
  elif s.op(b) == TInt:
    result = s.mkLinRaw(s.linAdd(Lin(), s.nodes[b].val, s.linOf(a)))
  else:
    result = s.mkApp("mul", @[min(a, b), max(a, b)], SInt)

proc mkLeZero*(s: var Store; lin: Term): Term =
  ## `lin <= 0`
  if s.op(lin) == TInt:
    result = s.mkBool(s.nodes[lin].val <= 0)
  else:
    result = s.intern Node(op: TLe, sort: SBool, args: @[lin])

proc mkLe*(s: var Store; a, b: Term): Term = s.mkLeZero(s.mkSub(a, b))
proc mkLt*(s: var Store; a, b: Term): Term =
  s.mkLeZero(s.mkAdd(s.mkSub(a, b), s.mkInt(1)))

proc mkNot*(s: var Store; a: Term): Term =
  case s.op(a)
  of TTrue: result = s.mkFalse()
  of TFalse: result = s.mkTrue()
  of TNot: result = s.nodes[a].args[0]
  else: result = s.intern Node(op: TNot, sort: SBool, args: @[a])

proc mkIff*(s: var Store; a, b: Term): Term =
  if a == b: result = s.mkTrue()
  else: result = s.intern Node(op: TIff, sort: SBool, args: @[min(a, b), max(a, b)])

proc mkEq*(s: var Store; a, b: Term): Term =
  if a == b:
    result = s.mkTrue()
  elif s.sort(a) == SBool:
    result = s.mkIff(a, b)
  elif s.op(a) == TInt and s.op(b) == TInt:
    result = s.mkBool(s.nodes[a].val == s.nodes[b].val)
  else:
    result = s.intern Node(op: TEq, sort: SBool, args: @[min(a, b), max(a, b)])

proc mkAnd*(s: var Store; args: seq[Term]): Term =
  var xs: seq[Term] = @[]
  var isFalse = false
  for a in args:
    case s.op(a)
    of TTrue: discard
    of TFalse: isFalse = true
    of TAnd:
      for b in s.nodes[a].args: xs.add b
    else: xs.add a
  if isFalse: result = s.mkFalse()
  elif xs.len == 0: result = s.mkTrue()
  elif xs.len == 1: result = xs[0]
  else: result = s.intern Node(op: TAnd, sort: SBool, args: xs)

proc mkAnd*(s: var Store; a, b: Term): Term = s.mkAnd(@[a, b])

proc mkOr*(s: var Store; args: seq[Term]): Term =
  var xs: seq[Term] = @[]
  var isTrue = false
  for a in args:
    case s.op(a)
    of TFalse: discard
    of TTrue: isTrue = true
    of TOr:
      for b in s.nodes[a].args: xs.add b
    else: xs.add a
  if isTrue: result = s.mkTrue()
  elif xs.len == 0: result = s.mkFalse()
  elif xs.len == 1: result = xs[0]
  else: result = s.intern Node(op: TOr, sort: SBool, args: xs)

proc mkOr*(s: var Store; a, b: Term): Term = s.mkOr(@[a, b])

proc mkImplies*(s: var Store; a, b: Term): Term =
  case s.op(a)
  of TTrue: result = b
  of TFalse: result = s.mkTrue()
  else:
    if s.op(b) == TTrue: result = s.mkTrue()
    else: result = s.intern Node(op: TImplies, sort: SBool, args: @[a, b])

proc mkQuant*(s: var Store; op: Op; binders: seq[(string, Sort)];
              triggers: seq[seq[Term]]; body: Term): Term =
  assert op in {TForall, TExists}
  if binders.len == 0: result = body
  else:
    result = s.intern Node(op: op, sort: SBool, args: @[body], binders: binders,
                           triggers: triggers)

# ------------------------------------------------------------ substitution

proc rebuild*(s: var Store; t: Term; args: seq[Term]): Term =
  ## `t` with its arguments replaced, re-canonicalized.
  let n = s.nodes[t]
  case n.op
  of TVar, TBound, TInt, TTrue, TFalse: result = t
  of TNot: result = s.mkNot(args[0])
  of TAnd: result = s.mkAnd(args)
  of TOr: result = s.mkOr(args)
  of TImplies: result = s.mkImplies(args[0], args[1])
  of TIff: result = s.mkIff(args[0], args[1])
  of TEq: result = s.mkEq(args[0], args[1])
  of TLe: result = s.mkLeZero(args[0])
  of TLin:
    var l = Lin(c: n.val)
    for i in 0 ..< args.len:
      l = s.linAdd(l, n.coefs[i], s.linOf(args[i]))
    result = s.mkLinRaw(l)
  of TApp:
    if n.name == "mul": result = s.mkMul(args[0], args[1])
    else: result = s.mkApp(n.name, args, n.sort)
  of TForall, TExists:
    result = s.mkQuant(n.op, n.binders, n.triggers, args[0])

proc subst*(s: var Store; t: Term; m: Table[string, Term]): Term =
  ## Replaces bound variables by the terms `m` maps their names to. Triggers
  ## of nested quantifiers are substituted too.
  let n = s.nodes[t]
  case n.op
  of TBound:
    result = m.getOrDefault(n.name, t)
  of TVar, TInt, TTrue, TFalse:
    result = t
  of TForall, TExists:
    var inner = m
    for b in n.binders: inner.del b[0]
    let body = s.subst(n.args[0], inner)
    var trs: seq[seq[Term]] = @[]
    for tr in n.triggers:
      var x: seq[Term] = @[]
      for p in tr: x.add s.subst(p, inner)
      trs.add x
    result = s.mkQuant(n.op, n.binders, trs, body)
  else:
    var args: seq[Term] = @[]
    var changed = false
    for a in n.args:
      let b = s.subst(a, m)
      if b != a: changed = true
      args.add b
    result = if changed: s.rebuild(t, args) else: t

proc substVars*(s: var Store; t: Term; m: Table[string, Term]): Term =
  ## Replaces free variables by the terms `m` maps their names to.
  let n = s.nodes[t]
  case n.op
  of TVar:
    result = m.getOrDefault(n.name, t)
  of TBound, TInt, TTrue, TFalse:
    result = t
  of TForall, TExists:
    let body = s.substVars(n.args[0], m)
    var trs: seq[seq[Term]] = @[]
    for tr in n.triggers:
      var x: seq[Term] = @[]
      for p in tr: x.add s.substVars(p, m)
      trs.add x
    result = s.mkQuant(n.op, n.binders, trs, body)
  else:
    var args: seq[Term] = @[]
    var changed = false
    for a in n.args:
      let b = s.substVars(a, m)
      if b != a: changed = true
      args.add b
    result = if changed: s.rebuild(t, args) else: t

# ------------------------------------------------------------ printing

proc sortToNif*(so: Sort): string =
  case so
  of SBool: "(bool)"
  of SInt: "(zint)"
  of SSeq: "(seqof (zint))"

proc builtinTag*(f: string): string =
  ## Functions with a tag of their own in the logic dialect.
  case f
  of "slen", "sat", "supd", "perm": result = f
  else: result = ""

proc toNif*(s: Store; t: Term): string =
  let n = s.nodes[t]
  case n.op
  of TVar, TBound: result = n.name
  of TInt:
    result = $n.val
  of TTrue: result = "(true)"
  of TFalse: result = "(false)"
  of TNot: result = "(not " & s.toNif(n.args[0]) & ")"
  of TAnd, TOr:
    result = if n.op == TAnd: "(and" else: "(or"
    for a in n.args: result.add " " & s.toNif(a)
    result.add ")"
  of TImplies: result = "(implies " & s.toNif(n.args[0]) & " " & s.toNif(n.args[1]) & ")"
  of TIff: result = "(iff " & s.toNif(n.args[0]) & " " & s.toNif(n.args[1]) & ")"
  of TEq:
    result = "(eq " & sortToNif(s.sort(n.args[0])) & " " & s.toNif(n.args[0]) & " " &
             s.toNif(n.args[1]) & ")"
  of TLe:
    # `lin <= 0` printed as `pos <= neg`, with every coefficient positive
    let l = s.linOf(n.args[0])
    var pos, neg: seq[string] = @[]
    for (k, a) in l.items:
      let x = s.toNif(a)
      let m = if k < 0: 0 -% k else: k
      let t = if m == 1: x else: "(mul (zint) " & $m & " " & x & ")"
      if k > 0: pos.add t else: neg.add t
    if l.c > 0 or l.c == low(int64): pos.add $l.c
    elif l.c < 0: neg.add $(0 -% l.c)
    proc sum(xs: seq[string]): string =
      if xs.len == 0: return "0"
      result = xs[0]
      for i in 1 ..< xs.len: result = "(add (zint) " & result & " " & xs[i] & ")"
    result = "(le (zint) " & sum(pos) & " " & sum(neg) & ")"
  of TLin:
    # sum of `(mul (zint) k x)` terms and the constant, as nested `add`s
    var parts: seq[string] = @[]
    for i in 0 ..< n.args.len:
      let k = n.coefs[i]
      let x = s.toNif(n.args[i])
      if k == 1: parts.add x
      else: parts.add "(mul (zint) " & $k & " " & x & ")"
    if n.val != 0 or parts.len == 0:
      parts.add $n.val
    result = parts[0]
    for i in 1 ..< parts.len:
      result = "(add (zint) " & result & " " & parts[i] & ")"
  of TApp:
    if n.name == "mul":
      result = "(mul (zint) " & s.toNif(n.args[0]) & " " & s.toNif(n.args[1]) & ")"
    else:
      let tag = builtinTag(n.name)
      result = if tag.len > 0: "(" & tag else: "(app " & n.name
      for a in n.args: result.add " " & s.toNif(a)
      result.add ")"
  of TForall, TExists:
    result = if n.op == TForall: "(forall" else: "(exists"
    for b in n.binders: result.add " (binder :" & b[0] & " " & sortToNif(b[1]) & ")"
    for tr in n.triggers:
      result.add " (trigger"
      for p in tr: result.add " " & s.toNif(p)
      result.add ")"
    result.add " " & s.toNif(n.args[0]) & ")"

proc freeVars*(s: Store; t: Term; acc: var Table[string, Sort]) =
  let n = s.nodes[t]
  case n.op
  of TVar: acc[n.name] = n.sort
  of TBound, TInt, TTrue, TFalse: discard
  of TForall, TExists:
    s.freeVars(n.args[0], acc)
  else:
    for a in n.args: s.freeVars(a, acc)
