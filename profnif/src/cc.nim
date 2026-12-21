#
#           profnif — congruence closure
#        (c) Copyright 2026 Andreas Rumpf
#
#    See the file "license.txt", included in this distribution.
#

## Congruence closure over ground terms. The checker uses it to check `cong`
## and `farkas` steps over the facts they list. The engine uses it with
## explanations (a proof forest), to know which facts a conflict needs.
##
## Facts are asserted as literals: `a = b` merges `a` and `b`, an atom `P`
## merges `P` with `true`, `not P` merges `P` with `false`. Two different
## integer literals, or `true` and `false`, in one class is a conflict. An
## equality term whose sides are in one class is merged with `true`, so
## `not (a = b)` with `a ~ b` is a conflict too.

import std / [tables, sets, assertions]
import terms

type
  ReasonKind = enum
    rkFact, rkCong, rkEqTrue

  Reason = object
    kind: ReasonKind
    fact: int        ## rkFact
    a, b: Term       ## rkCong: congruent terms; rkEqTrue: the equation in `a`

  CC* = object
    parent: Table[Term, Term]
    members*: Table[Term, seq[Term]]  ## representative -> terms of its class
    uses: Table[Term, seq[Term]]      ## representative -> compound terms using it
    sigs: Table[string, Term]
    queue: seq[(Term, Term, Reason)]
    proofEdge: Table[Term, (Term, Reason)]
    tTrue*, tFalse*: Term
    conflict*: bool
    conflictWhy*: seq[int]            ## facts the conflict needs

proc find*(c: CC; t: Term): Term =
  result = t
  var p = c.parent.getOrDefault(result, result)
  while p != result:
    result = p
    p = c.parent.getOrDefault(result, result)

proc isRegistered*(c: CC; t: Term): bool = c.parent.hasKey(t)

proc isAtomic(s: Store; t: Term): bool =
  ## Terms congruence does not look into.
  s.op(t) in {TVar, TBound, TInt, TTrue, TFalse, TForall, TExists}

proc sigOf(c: CC; s: Store; t: Term): string =
  let n = s[t]
  result = $ord(n.op) & ":" & n.name & ":" & $n.val & "("
  for a in n.args: result.add $c.find(a) & ","
  result.add "|"
  for k in n.coefs: result.add $k & ","
  result.add ")"

proc register*(c: var CC; s: Store; t: Term) =
  if c.parent.hasKey(t): return
  let n = s[t]
  if not isAtomic(s, t):
    for a in n.args: c.register(s, a)
  c.parent[t] = t
  c.members[t] = @[t]
  if not isAtomic(s, t):
    for a in n.args:
      let r = c.find(a)
      var u = c.uses.getOrDefault(r)
      u.add t
      c.uses[r] = u
    let k = c.sigOf(s, t)
    let other = c.sigs.getOrDefault(k, NoTerm)
    if other == NoTerm: c.sigs[k] = t
    else: c.queue.add (t, other, Reason(kind: rkCong, a: t, b: other))
    if n.op == TEq and c.find(n.args[0]) == c.find(n.args[1]):
      c.queue.add (t, c.tTrue, Reason(kind: rkEqTrue, a: t))

# ---------------------------------------------------------------- explanations

proc pathToRoot(c: CC; t: Term): seq[Term] =
  result = @[t]
  var x = t
  while c.proofEdge.hasKey(x):
    x = c.proofEdge.getOrDefault(x)[0]
    result.add x

proc explainInto(c: CC; s: Store; a, b: Term; acc: var HashSet[int];
                 done: var HashSet[(Term, Term)])

proc reasonInto(c: CC; s: Store; r: Reason; acc: var HashSet[int];
                done: var HashSet[(Term, Term)]) =
  case r.kind
  of rkFact: acc.incl r.fact
  of rkCong:
    let x = s[r.a]
    let y = s[r.b]
    for i in 0 ..< x.args.len: c.explainInto(s, x.args[i], y.args[i], acc, done)
  of rkEqTrue:
    let x = s[r.a]
    c.explainInto(s, x.args[0], x.args[1], acc, done)

proc explainInto(c: CC; s: Store; a, b: Term; acc: var HashSet[int];
                 done: var HashSet[(Term, Term)]) =
  if a == b or done.containsOrIncl((a, b)): return
  let pa = c.pathToRoot(a)
  let pb = c.pathToRoot(b)
  var lca = NoTerm
  for x in pa:
    if x in pb:
      lca = x
      break
  if lca == NoTerm: return   # not equal: nothing to explain
  for path in [pa, pb]:
    var i = 0
    while path[i] != lca:
      c.reasonInto(s, c.proofEdge.getOrDefault(path[i])[1], acc, done)
      inc i

proc explain*(c: CC; s: Store; a, b: Term): HashSet[int] =
  ## The facts that make `a` and `b` equal.
  result = initHashSet[int]()
  var done = initHashSet[(Term, Term)]()
  c.explainInto(s, a, b, result, done)

proc addProofEdge(c: var CC; a, b: Term; r: Reason) =
  # make `a` the root of its proof tree, then hang it below `b`
  var path = c.pathToRoot(a)
  var i = path.len - 1
  while i > 0:
    let child = path[i-1]
    let edge = c.proofEdge.getOrDefault(child)
    c.proofEdge.del child
    c.proofEdge[path[i]] = (child, edge[1])
    dec i
  c.proofEdge[a] = (b, r)

# ---------------------------------------------------------------- merging

proc isConst(s: Store; t: Term): bool = s.op(t) in {TInt, TTrue, TFalse}

proc classConst(c: CC; s: Store; r: Term): Term =
  result = NoTerm
  for m in c.members.getOrDefault(r):
    if isConst(s, m): return m

proc process(c: var CC; s: Store) =
  while c.queue.len > 0 and not c.conflict:
    let (a, b, why) = c.queue.pop()
    var ra = c.find(a)
    var rb = c.find(b)
    if ra == rb: continue
    let ka = c.classConst(s, ra)
    let kb = c.classConst(s, rb)
    if ka != NoTerm and kb != NoTerm and ka != kb:
      c.conflict = true
      var acc = c.explain(s, a, ka)
      for f in c.explain(s, b, kb): acc.incl f
      var done = initHashSet[(Term, Term)]()
      c.reasonInto(s, why, acc, done)
      for f in acc: c.conflictWhy.add f
      return
    c.addProofEdge(a, b, why)
    # merge the smaller class into the bigger one
    if c.members.getOrDefault(ra).len < c.members.getOrDefault(rb).len: swap ra, rb
    c.parent[rb] = ra
    var ms = c.members.getOrDefault(ra)
    for m in c.members.getOrDefault(rb): ms.add m
    c.members[ra] = ms
    c.members.del rb
    let moved = c.uses.getOrDefault(rb)
    var us = c.uses.getOrDefault(ra)
    for u in moved: us.add u
    c.uses[ra] = us
    c.uses.del rb
    for u in moved:
      let k = c.sigOf(s, u)
      let other = c.sigs.getOrDefault(k, NoTerm)
      if other == NoTerm: c.sigs[k] = u
      elif c.find(other) != c.find(u):
        c.queue.add (u, other, Reason(kind: rkCong, a: u, b: other))
      let n = s[u]
      if n.op == TEq and c.find(n.args[0]) == c.find(n.args[1]):
        c.queue.add (u, c.tTrue, Reason(kind: rkEqTrue, a: u))

proc init*(c: var CC; s: var Store) =
  c.tTrue = s.mkTrue()
  c.tFalse = s.mkFalse()
  c.register(s, c.tTrue)
  c.register(s, c.tFalse)

proc registerDeep*(c: var CC; s: Store; t: Term) =
  ## Registers `t` and, through connectives, the literals inside it, but not
  ## the bodies of quantifiers.
  case s.op(t)
  of TNot, TAnd, TOr, TImplies, TIff:
    for a in s[t].args: c.registerDeep(s, a)
  of TForall, TExists: discard
  else: c.register(s, t)
  c.process(s)

proc merge(c: var CC; s: Store; a, b: Term; fact: int) =
  c.register(s, a)
  c.register(s, b)
  c.queue.add (a, b, Reason(kind: rkFact, fact: fact))
  c.process(s)

proc assertFact*(c: var CC; s: Store; f: Term; id: int) =
  ## Adds what congruence can use of fact `f`, known as `id`.
  let n = s[f]
  case n.op
  of TFalse:
    c.conflict = true
    c.conflictWhy = @[id]
  of TTrue: discard
  of TEq, TIff:
    c.merge(s, n.args[0], n.args[1], id)
    c.merge(s, f, c.tTrue, id)
  of TNot:
    let a = n.args[0]
    case s.op(a)
    of TAnd, TOr, TImplies, TNot, TIff, TForall, TExists: c.registerDeep(s, f)
    else: c.merge(s, a, c.tFalse, id)
  of TAnd, TOr, TImplies, TForall, TExists:
    c.registerDeep(s, f)
  else:
    c.merge(s, f, c.tTrue, id)

proc truth*(c: CC; s: Store; lit: Term): int =
  ## 1 if `lit` holds by congruence, -1 if its negation does, 0 otherwise.
  var a = lit
  var pos = true
  if s.op(a) == TNot:
    a = s[a].args[0]
    pos = false
  if not c.isRegistered(a): return 0
  let r = c.find(a)
  var v = 0
  if r == c.find(c.tTrue): v = 1
  elif r == c.find(c.tFalse): v = -1
  elif s.op(a) == TEq and c.find(s[a].args[0]) == c.find(s[a].args[1]): v = 1
  result = if pos: v else: -v

proc explainTruth*(c: CC; s: Store; lit: Term): HashSet[int] =
  ## The facts behind `truth(lit) != 0`.
  var a = lit
  if s.op(a) == TNot: a = s[a].args[0]
  let r = c.find(a)
  if r == c.find(c.tTrue): result = c.explain(s, a, c.tTrue)
  elif r == c.find(c.tFalse): result = c.explain(s, a, c.tFalse)
  else: result = c.explain(s, s[a].args[0], s[a].args[1])
