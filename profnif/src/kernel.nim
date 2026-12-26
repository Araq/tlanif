#
#           profnif — the proof kernel
#        (c) Copyright 2026 Andreas Rumpf
#
#    See the file "license.txt", included in this distribution.
#

## Checks a proof of one obligation. Trusted: this, `terms`, `logicio`, `cc`,
## `ir` and `vcgen` are everything `profcheck` relies on.
##
## A proof refutes the obligation: its context starts with the hypotheses
## `h.0`, `h.1`, … and the negated goal `ng.0`, and every branch must derive
## `(false)`.
##
## ```
## (proof :vc.N STEP*)
## STEP  = (have :s.N F JUST) | (split :b.N F (branch STEP*) (branch STEP*))
## JUST  = (prop FACT*)              F follows propositionally
##       | (inst Q TERM*)            F is the instance of `forall` fact/axiom Q
##       | (skolem FACT :x.N*)       F is the body of `exists` FACT, fresh names
##       | (cong FACT*)              F holds by congruence over the listed facts
##       | (farkas (coef INT FACT)* (using FACT*) (scale INT)?)
##                                   linear combination, atoms equal by
##                                   congruence over `using` identified:
##                                   F is `false` (the sum is a positive
##                                   constant) or `l <= 0` (the sum minus
##                                   `scale * l` is a constant `> -scale`:
##                                   integer rounding)
##       | (antisym FACT FACT)       F is `a = b` from `a - b <= 0`, `b - a <= 0`
## ```
## `split` is excluded middle: the first branch assumes `F`, the second `not F`.

import std / [tables, sets, strutils, assertions]
import terms, ir, logicio, cc, vcgen

type
  Kctx = object
    facts: seq[Term]
    names: Table[string, Term]
    scope: Scope

  Kernel* = object
    axioms: Table[string, Term]
    err*: string
    steps*: int

proc failK(k: var Kernel; msg: string; c: Cursor): bool =
  if k.err.len == 0:
    let w = infoStr(c)
    k.err = msg & (if w.len > 0: " at " & w else: "")
  result = false

proc addFact(x: var Kctx; name: string; f: Term) =
  x.facts.add f
  x.names[name] = f

proc lookup(k: Kernel; x: Kctx; c: Cursor; f: var Term): bool =
  if not c.isSym: return false
  let name = symText(c)
  if x.names.hasKey(name):
    f = x.names.getOrDefault(name)
    result = true
  elif k.axioms.hasKey(name):
    f = k.axioms.getOrDefault(name)
    result = true
  else:
    result = false

# ---------------------------------------------------------------- prop

proc isConnective(s: Store; t: Term): bool =
  s.op(t) in {TNot, TAnd, TOr, TImplies, TIff, TTrue, TFalse}

proc collectAtoms(s: Store; t: Term; atoms: var seq[Term]) =
  if isConnective(s, t):
    for a in s[t].args: collectAtoms(s, a, atoms)
  elif t notin atoms:
    atoms.add t

proc evalProp(s: Store; t: Term; atoms: seq[Term]; mask: int): bool =
  let n = s[t]
  case n.op
  of TTrue: result = true
  of TFalse: result = false
  of TNot: result = not evalProp(s, n.args[0], atoms, mask)
  of TAnd:
    result = true
    for a in n.args:
      if not evalProp(s, a, atoms, mask): return false
  of TOr:
    result = false
    for a in n.args:
      if evalProp(s, a, atoms, mask): return true
  of TImplies:
    result = not evalProp(s, n.args[0], atoms, mask) or evalProp(s, n.args[1], atoms, mask)
  of TIff:
    result = evalProp(s, n.args[0], atoms, mask) == evalProp(s, n.args[1], atoms, mask)
  else:
    let i = atoms.find(t)
    result = (mask and (1 shl i)) != 0

proc propValid*(s: Store; premises: seq[Term]; f: Term): bool =
  ## `premises -> f` is a tautology over its atoms.
  var atoms: seq[Term] = @[]
  for p in premises: collectAtoms(s, p, atoms)
  collectAtoms(s, f, atoms)
  if atoms.len > 18: return false
  result = true
  for mask in 0 ..< (1 shl atoms.len):
    var allTrue = true
    for p in premises:
      if not evalProp(s, p, atoms, mask):
        allTrue = false
        break
    if allTrue and not evalProp(s, f, atoms, mask): return false

# ---------------------------------------------------------------- arithmetic

proc buildCC*(s: var Store; facts: seq[Term]): CC =
  result = CC()
  result.init(s)
  for i, f in facts: result.assertFact(s, f, i)

proc linOfLiteral*(s: var Store; f: Term; lin: var Lin; signed: var bool): bool =
  ## The `lin <= 0` a linear literal states. `signed`: an equation, which may
  ## be used with either sign.
  signed = false
  result = true
  let n = s[f]
  case n.op
  of TLe: lin = s.linOf(n.args[0])
  of TNot:
    let a = n.args[0]
    if s.op(a) == TLe:
      # not (l <= 0)  <=>  -l + 1 <= 0  over the integers
      lin = s.linAdd(Lin(c: 1), -1, s.linOf(s[a].args[0]))
    else: result = false
  of TEq:
    if s.sort(n.args[0]) == SInt:
      lin = s.linAdd(s.linOf(n.args[0]), -1, s.linOf(n.args[1]))
      signed = true
    else: result = false
  else: result = false

proc addMapped*(s: var Store; c: CC; acc: var Table[Term, int64]; cst: var int64;
               k: int64; l: Lin; overflow: var bool) =
  proc addO(o: var bool; a, b: int64): int64 =
    result = a +% b
    if (a >= 0 and b >= 0 and result < 0) or (a < 0 and b < 0 and result >= 0): o = true
  proc mulO(o: var bool; a, b: int64): int64 =
    result = a *% b
    if a != 0 and (result div a != b or (a == -1 and b == low(int64))): o = true
  cst = addO(overflow, cst, mulO(overflow, k, l.c))
  for (a, t) in l.items:
    let r = c.find(t)
    acc[r] = addO(overflow, acc.getOrDefault(r), mulO(overflow, k, a))

# ---------------------------------------------------------------- steps

proc checkSteps(k: var Kernel; s: var Store; x: var Kctx; steps: seq[Cursor]): bool

proc checkHave(k: var Kernel; s: var Store; x: var Kctx; c: Cursor; closed: var bool): bool =
  let kd = kids(c)
  if kd.len != 3 or kd[0].kind != SymbolDef: return k.failK("malformed have", c)
  let name = symText(kd[0])
  let just = kd[2]
  var ok = false
  var f = NoTerm
  case tag(just)
  of "skolem":
    let a = kids(just)
    var q = NoTerm
    if a.len == 0 or not k.lookup(x, a[0], q) or s.op(q) != TExists:
      return k.failK("skolem needs an `exists` fact", just)
    let qn = s[q]
    if a.len - 1 != qn.binders.len: return k.failK("skolem: wrong number of names", just)
    var m = initTable[string, Term]()
    for i in 0 ..< qn.binders.len:
      if a[i+1].kind != SymbolDef: return k.failK("skolem: expected a new name", just)
      let v = symText(a[i+1])
      if x.scope.vars.hasKey(v): return k.failK("skolem: name not fresh: " & v, just)
      x.scope.vars[v] = qn.binders[i][1]
      m[qn.binders[i][0]] = s.mkVar(v, qn.binders[i][1])
    f = s.parseTerm(kd[1], x.scope)
    ok = s.subst(qn.args[0], m) == f
    if not ok: return k.failK("skolem: not the body of the `exists`", just)
  else:
    f = s.parseTerm(kd[1], x.scope)
    case tag(just)
    of "prop":
      var premises: seq[Term] = @[]
      for a in kids(just):
        var p = NoTerm
        if not k.lookup(x, a, p): return k.failK("unknown fact", a)
        premises.add p
      ok = propValid(s, premises, f)
      if not ok: return k.failK("prop: not a tautology", just)
    of "inst":
      let a = kids(just)
      var q = NoTerm
      if a.len == 0 or not k.lookup(x, a[0], q) or s.op(q) != TForall:
        return k.failK("inst needs a `forall` fact", just)
      let qn = s[q]
      if a.len - 1 != qn.binders.len: return k.failK("inst: wrong number of terms", just)
      var m = initTable[string, Term]()
      for i in 0 ..< qn.binders.len:
        let t = s.parseTerm(a[i+1], x.scope)
        if s.sort(t) != qn.binders[i][1]: return k.failK("inst: sort mismatch", a[i+1])
        m[qn.binders[i][0]] = t
      ok = s.subst(qn.args[0], m) == f
      if not ok: return k.failK("inst: not the instance", just)
    of "cong":
      var premises: seq[Term] = @[]
      for a in kids(just):
        var p = NoTerm
        if not k.lookup(x, a, p): return k.failK("unknown fact", a)
        premises.add p
      var ccx = buildCC(s, premises)
      ccx.registerDeep(s, f)
      ok = ccx.conflict or (s.op(f) != TFalse and ccx.truth(s, f) == 1)
      if not ok: return k.failK("cong: does not follow by congruence", just)
    of "farkas":
      var premises: seq[Term] = @[]
      for co in kids(just):
        if co.isTag("using"):
          for a in kids(co):
            var p = NoTerm
            if not k.lookup(x, a, p): return k.failK("unknown fact", a)
            premises.add p
      # the literals' own atoms take part in congruence too
      for co in kids(just):
        if co.isTag("coef"):
          let ck = kids(co)
          var p = NoTerm
          if ck.len == 2 and k.lookup(x, ck[1], p): premises.add p
      var scale = 1'i64
      for co in kids(just):
        if co.isTag("scale"):
          let sk = kids(co)
          if sk.len != 1 or sk[0].kind != IntLit or sk[0].intVal <= 0:
            return k.failK("malformed scale", co)
          scale = sk[0].intVal
      var ccx = buildCC(s, premises)
      ccx.registerDeep(s, f)
      var acc = initTable[Term, int64]()
      var cst = 0'i64
      var overflow = false
      for co in kids(just):
        if co.isTag("using") or co.isTag("scale"): continue
        let ck = kids(co)
        if not co.isTag("coef") or ck.len != 2 or ck[0].kind != IntLit:
          return k.failK("malformed coef", co)
        let kv = ck[0].intVal
        var p = NoTerm
        if not k.lookup(x, ck[1], p): return k.failK("unknown fact", ck[1])
        var l = Lin()
        var signed = false
        if not s.linOfLiteral(p, l, signed): return k.failK("farkas: not a linear literal", ck[1])
        if kv < 0 and not signed: return k.failK("farkas: negative coefficient", co)
        addMapped(s, ccx, acc, cst, kv, l, overflow)
      if s.op(f) == TLe:
        # sum - scale*l = cst, sum <= 0: scale*l <= -cst < scale, so l < 1
        addMapped(s, ccx, acc, cst, 0 - scale, s.linOf(s[f].args[0]), overflow)
        ok = cst > 0 - scale
      elif s.op(f) == TFalse:
        ok = cst > 0
      else:
        return k.failK("farkas derives `false` or `lin <= 0`", just)
      for _, v in acc:
        if v != 0: ok = false
      if overflow: ok = false
      if not ok: return k.failK("farkas: not a valid combination", just)
    of "antisym":
      let a = kids(just)
      var p, q = NoTerm
      if a.len != 2 or not k.lookup(x, a[0], p) or not k.lookup(x, a[1], q):
        return k.failK("antisym needs two facts", just)
      if s.op(f) != TEq or s.op(p) != TLe or s.op(q) != TLe or s.sort(s[f].args[0]) != SInt:
        return k.failK("antisym: wrong shape", just)
      let x0 = s[f].args[0]
      let y0 = s[f].args[1]
      ok = (s[p].args[0] == s.mkSub(x0, y0) and s[q].args[0] == s.mkSub(y0, x0)) or
           (s[p].args[0] == s.mkSub(y0, x0) and s[q].args[0] == s.mkSub(x0, y0))
      if not ok: return k.failK("antisym: facts do not bound both ways", just)
    else:
      return k.failK("unknown justification " & tag(just), just)
  inc k.steps
  x.addFact(name, f)
  if s.op(f) == TFalse: closed = true
  result = true

proc checkSteps(k: var Kernel; s: var Store; x: var Kctx; steps: seq[Cursor]): bool =
  var closed = false
  for st in steps:
    if closed: return k.failK("steps after the branch is closed", st)
    case tag(st)
    of "have":
      if not k.checkHave(s, x, st, closed): return false
    of "split":
      let a = kids(st)
      if a.len != 4 or a[0].kind != SymbolDef or not a[2].isTag("branch") or
          not a[3].isTag("branch"):
        return k.failK("malformed split", st)
      let name = symText(a[0])
      let f = s.parseTerm(a[1], x.scope)
      var yes = x
      yes.addFact(name, f)
      if not k.checkSteps(s, yes, kids(a[2])): return false
      var no = x
      no.addFact(name, s.mkNot(f))
      if not k.checkSteps(s, no, kids(a[3])): return false
      inc k.steps
      closed = true
    else:
      return k.failK("unknown step " & tag(st), st)
  if not closed: return k.failK("the branch does not derive `false`", if steps.len > 0: steps[^1] else: default(Cursor))
  result = true

proc initKernel*(th: Theory): Kernel =
  result = Kernel()
  for a in th.axioms: result.axioms[a.name] = a.f

proc checkProof*(k: var Kernel; s: var Store; v: Vc; proof: Cursor): bool =
  ## Checks `proof` (the children of `(proof :vc.N …)` after the name) against
  ## obligation `v`.
  var x = Kctx()
  for (name, so) in v.vars: x.scope.vars[name] = so
  for i, h in v.hyps: x.addFact("h." & $i, h)
  x.addFact("ng.0", s.mkNot(v.goal))
  var steps = kids(proof)
  if steps.len > 0: steps.delete 0
  k.err = ""
  result = k.checkSteps(s, x, steps)
