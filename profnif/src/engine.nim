#
#           profnif — the proof engine
#        (c) Copyright 2026 Andreas Rumpf
#
#    See the file "license.txt", included in this distribution.
#

## Searches a refutation of one obligation and writes it as a proof the
## kernel checks. Untrusted: a bug here makes a proof fail to check, never
## makes a false obligation pass.
##
## The search is DPLL over the facts of a branch, without learning:
##
## 1. New facts are normalized: conjunctions are split, `exists` is
##    skolemized, `forall` facts become quantifiers, disjunctions wait.
## 2. Congruence or linear arithmetic refutes the branch.
## 3. A disjunction with one undecided literal left yields that literal; a
##    linear literal linear arithmetic decides is decided.
## 4. Quantifiers are instantiated by E-matching their triggers.
## 5. Otherwise a literal of the smallest disjunction is split on.
##
## Every step records the facts it uses. A closed branch is pruned to the
## steps its conflict needs, and a split whose branch did not use its
## assumption is replaced by that branch (backjumping).

import std / [tables, sets, strutils, assertions, syncio]
import terms, cc, lia, kernel, logicio, vcgen

type
  StepKind = enum
    skHave, skSplit

  PStep = object
    kind: StepKind
    name: string
    f: Term
    just: string             ## the justification, as NIF
    premises: seq[string]    ## fact names the step uses
    usesVars: seq[string]    ## skolem constants its terms mention
    defVars: seq[string]     ## skolem constants it introduces
    branches: seq[seq[PStep]]
    rest: int                ## split in a flat list: 0, or which branch (1, 2)
                             ## the following steps belong to

  Branch = object
    facts: seq[Term]
    names: seq[string]
    byTerm: Table[Term, int]
    cc: CC
    quants: seq[(string, Term)]
    pending: seq[int]
    satisfied: HashSet[int]
    linear: seq[int]
    instKeys: HashSet[string]
    steps: seq[PStep]
    queue: seq[int]
    closed: bool
    rounds: int
    trace: bool

  Engine* = object
    th: Theory
    axiomNames: HashSet[string]
    nextStep, nextSk, nextB: int
    splits*: int
    instances*: int
    maxSplits*: int
    maxInstances*: int
    maxRounds*: int
    gaveUp*: string
    trace*: bool

# ---------------------------------------------------------------- facts

proc skolemsIn(s: Store; t: Term; acc: var seq[string]) =
  let n = s[t]
  case n.op
  of TVar:
    if n.name.startsWith("sk.") and n.name notin acc: acc.add n.name
  of TBound, TInt, TTrue, TFalse: discard
  else:
    for a in n.args: skolemsIn(s, a, acc)

proc addFact(br: var Branch; s: var Store; f: Term; name: string): int =
  ## Adds `f`; returns its id, or -1 if it was known.
  if br.byTerm.hasKey(f): return -1
  if br.trace: echo "  ", name, " := ", s.toNif(f)
  result = br.facts.len
  br.facts.add f
  br.names.add name
  br.byTerm[f] = result
  br.queue.add result
  br.cc.assertFact(s, f, result)

proc emit(e: var Engine; br: var Branch; s: var Store; f: Term; just: string;
          premises: seq[string]; extraTerms: seq[Term] = @[]): string =
  ## Derives `f` and returns its name (an existing fact's name if known).
  let old = br.byTerm.getOrDefault(f, -1)
  if old >= 0: return br.names[old]
  inc e.nextStep
  result = "s." & $e.nextStep
  var st = PStep(kind: skHave, name: result, f: f, just: just, premises: premises)
  skolemsIn(s, f, st.usesVars)
  for t in extraTerms: skolemsIn(s, t, st.usesVars)
  br.steps.add st
  discard br.addFact(s, f, result)
  if s.op(f) == TFalse: br.closed = true

proc factNames(br: Branch; ids: HashSet[int]): seq[string] =
  result = @[]
  var xs: seq[int] = @[]
  for i in ids: xs.add i
  for i in 1 ..< xs.len:
    var j = i
    while j > 0 and xs[j-1] > xs[j]:
      swap xs[j-1], xs[j]
      dec j
  for i in xs: result.add br.names[i]

proc disjunctsInto(s: var Store; f: Term; acc: var seq[Term]) =
  ## The literals of disjunction `f`, flattened: `(a and b) -> c` is
  ## `not a or not b or c`.
  let n = s[f]
  case n.op
  of TOr:
    for a in n.args: disjunctsInto(s, a, acc)
  of TImplies:
    disjunctsInto(s, s.mkNot(n.args[0]), acc)
    disjunctsInto(s, n.args[1], acc)
  of TNot:
    let a = s[n.args[0]]
    case a.op
    of TAnd:
      for x in a.args: disjunctsInto(s, s.mkNot(x), acc)
    of TImplies:
      acc.add f     # a conjunction: normalization splits it
    else:
      if f notin acc: acc.add f
  else:
    if f notin acc: acc.add f

proc disjuncts(s: var Store; f: Term): seq[Term] =
  result = @[]
  disjunctsInto(s, f, result)

proc isLinearLit(s: var Store; f: Term): bool =
  var l = Lin()
  var signed = false
  result = linOfLiteral(s, f, l, signed)

proc normalize(e: var Engine; br: var Branch; s: var Store; id: int) =
  let f = br.facts[id]
  let name = br.names[id]
  let n = s[f]
  case n.op
  of TFalse: br.closed = true
  of TAnd:
    for a in n.args: discard e.emit(br, s, a, "(prop " & name & ")", @[name])
  of TOr, TImplies:
    br.pending.add id
  of TIff:
    discard e.emit(br, s, s.mkImplies(n.args[0], n.args[1]), "(prop " & name & ")", @[name])
    discard e.emit(br, s, s.mkImplies(n.args[1], n.args[0]), "(prop " & name & ")", @[name])
  of TForall:
    br.quants.add (name, f)
  of TExists:
    var m = initTable[string, Term]()
    var newNames: seq[string] = @[]
    for (b, so) in n.binders:
      inc e.nextSk
      let v = "sk." & $e.nextSk
      newNames.add v
      m[b] = s.mkVar(v, so)
    let body = s.subst(n.args[0], m)
    var just = "(skolem " & name
    for v in newNames: just.add " :" & v
    just.add ")"
    let before = br.steps.len
    discard e.emit(br, s, body, just, @[name])
    if br.steps.len > before:
      br.steps[^1].defVars = newNames
      br.steps[^1].usesVars = @[]
  of TNot:
    let a = s[n.args[0]]
    case a.op
    of TOr:
      for x in a.args: discard e.emit(br, s, s.mkNot(x), "(prop " & name & ")", @[name])
    of TImplies:
      discard e.emit(br, s, a.args[0], "(prop " & name & ")", @[name])
      discard e.emit(br, s, s.mkNot(a.args[1]), "(prop " & name & ")", @[name])
    of TAnd:
      br.pending.add id
    of TIff:
      let x = a.args[0]
      let y = a.args[1]
      discard e.emit(br, s, s.mkOr(s.mkAnd(x, s.mkNot(y)), s.mkAnd(s.mkNot(x), y)),
                     "(prop " & name & ")", @[name])
    of TForall, TExists: discard
    else:
      if isLinearLit(s, f): br.linear.add id
  else:
    if isLinearLit(s, f): br.linear.add id

# ---------------------------------------------------------------- arithmetic

proc liaRows(br: Branch; s: var Store; extra: seq[Term];
             atomIdx: var Table[Term, int]; rowFact: var seq[(int, int)]): seq[Row] =
  ## The linear literals of the branch (and `extra`, with fact id -1-k) as
  ## simplex rows. `rowFact[i]`: (fact id, sign) of row `i`.
  result = @[]
  var lits: seq[(int, Term)] = @[]
  for id in br.linear: lits.add (id, br.facts[id])
  for k, t in extra: lits.add (-1 - k, t)
  for (id, f) in lits:
    var l = Lin()
    var signed = false
    if not linOfLiteral(s, f, l, signed): continue
    for sign in [1'i64, -1'i64]:
      if sign == -1 and not signed: break
      var row = Row(c: sign * l.c)
      var acc = initTable[int, int64]()
      for (k, t) in l.items:
        let r = br.cc.find(t)
        var ix = atomIdx.getOrDefault(r, -1)
        if ix < 0:
          ix = atomIdx.len
          atomIdx[r] = ix
        acc[ix] = acc.getOrDefault(ix) + sign * k
      for v, k in acc:
        if k != 0: row.coefs.add (v, k)
      result.add row
      rowFact.add (id, int(sign))

proc farkasJust(br: Branch; s: var Store; extra: seq[Term]; extraNames: seq[string];
                rows: seq[Row]; rowFact: seq[(int, int)]; coefs: seq[int64];
                target: Term; premises: var seq[string]; derive = false): string =
  ## The `farkas` justification, or "" when the combination does not check.
  ## `derive`: `extra[0]` is `not target`, and the refutation derives
  ## `target`; its coefficient becomes the scale.
  var scale = 1'i64
  var perFact = initTable[int, int64]()
  var order: seq[int] = @[]
  for i in 0 ..< rows.len:
    if coefs[i] != 0:
      let (id, sign) = rowFact[i]
      if not perFact.hasKey(id): order.add id
      perFact[id] = perFact.getOrDefault(id) + coefs[i] * int64(sign)
  var usingIds = initHashSet[int]()
  var coefTerms: seq[(int64, Term, string)] = @[]
  for id in order:
    let k = perFact.getOrDefault(id)
    if k == 0: continue
    let f = if id >= 0: br.facts[id] else: extra[-1 - id]
    # the atoms of every row are identified with their classes, the
    # derived target's too
    var l = Lin()
    var signed = false
    discard linOfLiteral(s, f, l, signed)
    for (_, t) in l.items:
      for x in br.cc.explain(s, t, br.cc.find(t)): usingIds.incl x
    if derive and id == -1:
      scale = k
      continue
    let nm = if id >= 0: br.names[id] else: extraNames[-1 - id]
    coefTerms.add (k, f, nm)
  # check the combination the way the kernel will
  var usingFacts: seq[Term] = @[]
  let usingNames = br.factNames(usingIds)
  for i in usingIds: usingFacts.add br.facts[i]
  for (_, f, _) in coefTerms: usingFacts.add f
  var ccx = buildCC(s, usingFacts)
  if target != NoTerm: ccx.registerDeep(s, target)
  var acc = initTable[Term, int64]()
  var cst = 0'i64
  var overflow = false
  for (k, f, _) in coefTerms:
    var l = Lin()
    var signed = false
    discard linOfLiteral(s, f, l, signed)
    addMapped(s, ccx, acc, cst, k, l, overflow)
  if derive:
    if scale <= 0: return ""
    addMapped(s, ccx, acc, cst, 0 - scale, s.linOf(s[target].args[0]), overflow)
    if cst <= 0 - scale: return ""
  elif cst <= 0: return ""
  for _, v in acc:
    if v != 0: return ""
  if overflow: return ""
  result = "(farkas"
  for (k, _, nm) in coefTerms:
    result.add " (coef " & $k & " " & nm & ")"
    if nm notin premises: premises.add nm
  result.add " (using"
  for nm in usingNames:
    result.add " " & nm
    if nm notin premises: premises.add nm
  result.add ")"
  if scale != 1: result.add " (scale " & $scale & ")"
  result.add ")"

proc mulOk(a, b: int64; r: var int64): bool =
  r = a *% b
  result = a == 0 or (r div a == b and not (a == -1 and b == low(int64)))

proc boundsConflict(rows: seq[Row]; coefs: var seq[int64]): bool =
  ## Two rows over the same single atom that contradict each other:
  ## `a*x + c <= 0` and `-b*x + d <= 0` with `a, b > 0` and `b*c + a*d > 0`.
  ## Exact int64 arithmetic, so huge bounds are no problem.
  result = false
  for i in 0 ..< rows.len:
    if rows[i].coefs.len != 1 or rows[i].coefs[0][1] <= 0: continue
    for j in 0 ..< rows.len:
      if rows[j].coefs.len != 1 or rows[j].coefs[0][1] >= 0: continue
      if rows[i].coefs[0][0] != rows[j].coefs[0][0]: continue
      let a = rows[i].coefs[0][1]
      let b = 0 - rows[j].coefs[0][1]
      var x = 0'i64
      var y = 0'i64
      if not mulOk(b, rows[i].c, x) or not mulOk(a, rows[j].c, y): continue
      let sum = x +% y
      if (x >= 0 and y >= 0 and sum < 0) or (x < 0 and y < 0 and sum >= 0): continue
      if sum > 0:
        coefs = newSeq[int64](rows.len)
        coefs[i] = b
        coefs[j] = a
        return true

proc subsetSolve(atoms: int; rows: seq[Row]; keep: seq[bool]; coefs: var seq[int64]): bool =
  ## `solve` on the rows `keep` selects; `coefs` indexed like `rows`.
  var sub: seq[Row] = @[]
  var idx: seq[int] = @[]
  for i, row in rows:
    if keep[i]:
      sub.add row
      idx.add i
  var sc: seq[int64] = @[]
  result = sub.len < rows.len and solve(atoms, sub, sc) == 1
  if result:
    coefs = newSeq[int64](rows.len)
    for j, i in idx: coefs[i] = sc[j]

proc liaJust(br: Branch; s: var Store; extra: seq[Term]; extraNames: seq[string];
             atoms: int; rows: seq[Row]; rowFact: seq[(int, int)]; target: Term;
             premises: var seq[string]; derive = false): string =
  ## A `farkas` justification that `rows` conflict, or "". The certificate
  ## must check in int64 the way the kernel checks it, so when the simplex's
  ## does not, others are tried: two bounds of one atom (exact, so huge
  ## bounds are no problem), the simplex without one row of the failed
  ## certificate at a time, and without the rows that hold huge constants.
  result = ""
  var tried: seq[seq[int64]] = @[]
  var coefs: seq[int64] = @[]
  let r = solve(atoms, rows, coefs)
  if r == 0: return
  var cands: seq[seq[int64]] = @[]
  if r == 1: cands.add coefs
  var bc: seq[int64] = @[]
  if boundsConflict(rows, bc): cands.add bc
  var round = 0
  while cands.len > 0 and round < 12:
    let c = cands[0]
    cands.delete 0
    inc round
    if c in tried: continue
    tried.add c
    var ps: seq[string] = @[]
    result = br.farkasJust(s, extra, extraNames, rows, rowFact, c, target, ps, derive)
    if result.len > 0:
      premises = ps
      return
    if round == 1:
      # another conflict, without each row this one needed
      for i in 0 ..< rows.len:
        if c[i] != 0:
          var keep = newSeq[bool](rows.len)
          for j in 0 ..< rows.len: keep[j] = j != i
          var sc: seq[int64] = @[]
          if subsetSolve(atoms, rows, keep, sc): cands.add sc
      const Huge = 1'i64 shl 40
      var keep = newSeq[bool](rows.len)
      for i, row in rows:
        keep[i] = row.c > -Huge and row.c < Huge
        for (_, k) in row.coefs:
          if k <= -Huge or k >= Huge: keep[i] = false
      var sc: seq[int64] = @[]
      if subsetSolve(atoms, rows, keep, sc): cands.add sc
  result = ""

proc liaConflict(e: var Engine; br: var Branch; s: var Store): bool =
  var atomIdx = initTable[Term, int]()
  var rowFact: seq[(int, int)] = @[]
  let rows = br.liaRows(s, @[], atomIdx, rowFact)
  var premises: seq[string] = @[]
  let just = br.liaJust(s, @[], @[], atomIdx.len, rows, rowFact, s.mkFalse(), premises)
  if br.trace: echo "  [lia] rows=", rows.len, " atoms=", atomIdx.len, " farkas: ", just
  result = just.len > 0
  if result: discard e.emit(br, s, s.mkFalse(), just, premises)

proc liaRefutes(br: Branch; s: var Store; lit: Term; name: string;
                just: var string; premises: var seq[string]): bool =
  ## Do the branch's linear literals and `lit` (known as `name`) conflict?
  var atomIdx = initTable[Term, int]()
  var rowFact: seq[(int, int)] = @[]
  let rows = br.liaRows(s, @[lit], atomIdx, rowFact)
  just = br.liaJust(s, @[lit], @[name], atomIdx.len, rows, rowFact, s.mkFalse(), premises)
  result = just.len > 0

# ---------------------------------------------------------------- propagation

proc closeByCong(e: var Engine; br: var Branch; s: var Store) =
  var ids = initHashSet[int]()
  for i in br.cc.conflictWhy: ids.incl i
  let ps = br.factNames(ids)
  discard e.emit(br, s, s.mkFalse(), "(cong " & ps.join(" ") & ")", ps)

proc litTruth(br: Branch; s: var Store; l: Term): int =
  ## Like `CC.truth`, through connectives; a connective that is a fact (or
  ## whose negation is) is decided, even when its parts are not.
  let n = s[l]
  if n.op in {TAnd, TOr, TImplies}:
    if br.byTerm.hasKey(l): return 1
    if br.byTerm.hasKey(s.mkNot(l)): return -1
  case n.op
  of TAnd:
    result = 1
    for a in n.args:
      let t = br.litTruth(s, a)
      if t == -1: return -1
      if t == 0: result = 0
  of TOr:
    result = -1
    for a in n.args:
      let t = br.litTruth(s, a)
      if t == 1: return 1
      if t == 0: result = 0
  of TNot:
    let a = n.args[0]
    if s.op(a) in {TAnd, TOr, TNot, TImplies}: result = 0 - br.litTruth(s, a)
    else: result = br.cc.truth(s, l)
  of TImplies:
    result = br.litTruth(s, s.mkOr(s.mkNot(n.args[0]), n.args[1]))
  else:
    result = br.cc.truth(s, l)

proc trueLitName(e: var Engine; br: var Branch; s: var Store; lit: Term): string

proc notLitName(e: var Engine; br: var Branch; s: var Store; lit: Term): string =
  ## Derives `not lit` for a literal that is false in the branch.
  let nl = s.mkNot(lit)
  let old = br.byTerm.getOrDefault(nl, -1)
  if old >= 0: return br.names[old]
  let n = s[lit]
  case n.op
  of TAnd:
    for a in n.args:
      if br.litTruth(s, a) == -1:
        let x = e.notLitName(br, s, a)
        return e.emit(br, s, nl, "(prop " & x & ")", @[x])
    result = ""
  of TOr:
    var ps: seq[string] = @[]
    for a in n.args: ps.add e.notLitName(br, s, a)
    result = e.emit(br, s, nl, "(prop " & ps.join(" ") & ")", ps)
  of TNot:
    if s.op(n.args[0]) in {TAnd, TOr, TNot, TImplies}:
      result = e.trueLitName(br, s, n.args[0])
    else:
      let ps = br.factNames(br.cc.explainTruth(s, lit))
      result = e.emit(br, s, nl, "(cong " & ps.join(" ") & ")", ps)
  else:
    let ps = br.factNames(br.cc.explainTruth(s, lit))
    result = e.emit(br, s, nl, "(cong " & ps.join(" ") & ")", ps)

proc trueLitName(e: var Engine; br: var Branch; s: var Store; lit: Term): string =
  ## Derives `lit` for a literal that is true in the branch.
  let old = br.byTerm.getOrDefault(lit, -1)
  if old >= 0: return br.names[old]
  let n = s[lit]
  case n.op
  of TAnd:
    var ps: seq[string] = @[]
    for a in n.args: ps.add e.trueLitName(br, s, a)
    result = e.emit(br, s, lit, "(prop " & ps.join(" ") & ")", ps)
  of TOr:
    for a in n.args:
      if br.litTruth(s, a) == 1:
        let x = e.trueLitName(br, s, a)
        return e.emit(br, s, lit, "(prop " & x & ")", @[x])
    result = ""
  of TNot:
    if s.op(n.args[0]) in {TAnd, TOr, TNot, TImplies}:
      result = e.notLitName(br, s, n.args[0])
    else:
      let ps = br.factNames(br.cc.explainTruth(s, lit))
      result = e.emit(br, s, lit, "(cong " & ps.join(" ") & ")", ps)
  else:
    let ps = br.factNames(br.cc.explainTruth(s, lit))
    result = e.emit(br, s, lit, "(cong " & ps.join(" ") & ")", ps)

proc unitPropagate(e: var Engine; br: var Branch; s: var Store): bool =
  result = false
  let pend = br.pending
  for id in pend:
    if br.closed: return true
    if id in br.satisfied: continue
    let lits = disjuncts(s, br.facts[id])
    var unknown: seq[Term] = @[]
    var falses: seq[Term] = @[]
    var sat = false
    for l in lits:
      let t = br.litTruth(s, l)
      if t == 1:
        sat = true
        break
      elif t == -1: falses.add l
      else: unknown.add l
    if sat:
      br.satisfied.incl id
      continue
    if unknown.len <= 1:
      var ps = @[br.names[id]]
      for l in falses: ps.add e.notLitName(br, s, l)
      let target = if unknown.len == 0: s.mkFalse() else: unknown[0]
      discard e.emit(br, s, target, "(prop " & ps.join(" ") & ")", ps)
      br.satisfied.incl id
      result = true

proc theoryPropagate(e: var Engine; br: var Branch; s: var Store): bool =
  ## Decides undecided linear literals of disjunctions by linear arithmetic.
  ## A decision is a split whose other branch linear arithmetic closes; the
  ## following steps of this branch continue the open one.
  result = false
  let pend = br.pending
  for id in pend:
    if id in br.satisfied: continue
    for l in disjuncts(s, br.facts[id]):
      if br.litTruth(s, l) != 0 or not isLinearLit(s, l): continue
      for pos in [true, false]:
        let assumed = if pos: l else: s.mkNot(l)
        if not isLinearLit(s, assumed): continue
        inc e.nextB
        let bname = "b." & $e.nextB
        var just = ""
        var premises: seq[string] = @[]
        if br.liaRefutes(s, assumed, bname, just, premises):
          let closing = PStep(kind: skHave, name: "s.f" & $e.nextB, f: s.mkFalse(),
                              just: just, premises: premises)
          # split on `l`: the refuted case closes, the rest continues the other
          var st = PStep(kind: skSplit, name: bname, f: l, rest: (if pos: 2 else: 1))
          skolemsIn(s, l, st.usesVars)
          var none: seq[PStep] = @[]
          st.branches = @[none, none]
          st.branches[if pos: 0 else: 1] = @[closing]
          br.steps.add st
          discard br.addFact(s, s.mkNot(assumed), bname)
          return true

proc deriveLe(e: var Engine; br: var Branch; s: var Store; target: Term): string =
  ## Derives `target` (`l <= 0`) when linear arithmetic refutes its negation;
  ## returns its name or "".
  result = ""
  let old = br.byTerm.getOrDefault(target, -1)
  if old >= 0: return br.names[old]
  var atomIdx = initTable[Term, int]()
  var rowFact: seq[(int, int)] = @[]
  let rows = br.liaRows(s, @[s.mkNot(target)], atomIdx, rowFact)
  var premises: seq[string] = @[]
  let just = br.liaJust(s, @[s.mkNot(target)], @["?"], atomIdx.len, rows, rowFact,
                        target, premises, derive = true)
  if just.len > 0: result = e.emit(br, s, target, just, premises)

proc eqPropagate(e: var Engine; br: var Branch; s: var Store): bool =
  ## Equalities linear arithmetic entails between integer arguments that
  ## congruence needs: `f(.., x, ..)` and `f(.., y, ..)`, other arguments
  ## congruent, `x <= y` and `y <= x` entailed.
  result = false
  var apps: seq[Term] = @[]
  for _, ms in br.cc.members:
    for t in ms:
      if s.op(t) == TApp and s[t].args.len > 0: apps.add t
  var tried = initHashSet[(Term, Term)]()
  for i in 0 ..< apps.len:
    for j in i+1 ..< apps.len:
      let a = s[apps[i]]
      let b = s[apps[j]]
      if a.name != b.name or a.args.len != b.args.len: continue
      if br.cc.find(apps[i]) == br.cc.find(apps[j]): continue
      var diff = -1
      var ok = true
      for k in 0 ..< a.args.len:
        if br.cc.find(a.args[k]) != br.cc.find(b.args[k]):
          if diff >= 0 or s.sort(a.args[k]) != SInt:
            ok = false
            break
          diff = k
      if not ok or diff < 0: continue
      let x = br.cc.find(a.args[diff])
      let y = br.cc.find(b.args[diff])
      if tried.containsOrIncl((min(x, y), max(x, y))): continue
      let le1 = s.mkLe(a.args[diff], b.args[diff])
      let le2 = s.mkLe(b.args[diff], a.args[diff])
      if s.op(le1) != TLe or s.op(le2) != TLe: continue
      let n1 = e.deriveLe(br, s, le1)
      if n1.len == 0: continue
      let n2 = e.deriveLe(br, s, le2)
      if n2.len == 0: continue
      discard e.emit(br, s, s.mkEq(a.args[diff], b.args[diff]),
                     "(antisym " & n1 & " " & n2 & ")", @[n1, n2])
      return true

# ---------------------------------------------------------------- E-matching

proc headKey(s: Store; t: Term): string =
  let n = s[t]
  result = if n.op == TApp: n.name & "/" & $n.args.len else: ""

proc hasBound(s: Store; t: Term): bool =
  let n = s[t]
  case n.op
  of TBound: result = true
  of TVar, TInt, TTrue, TFalse: result = false
  else:
    result = false
    for a in n.args:
      if hasBound(s, a): return true

proc matchClass(br: Branch; s: Store; p: Term; cls: Term; m: Table[string, Term];
                index: Table[string, seq[Term]]; acc: var seq[Table[string, Term]])

proc matchAt(br: Branch; s: Store; p, t: Term; m: Table[string, Term];
             index: Table[string, seq[Term]]; acc: var seq[Table[string, Term]]) =
  ## Matches pattern `p` against term `t` (same head), arguments modulo
  ## congruence.
  let pn = s[p]
  let tn = s[t]
  if pn.op != tn.op or pn.name != tn.name or pn.args.len != tn.args.len: return
  var partial = @[m]
  for i in 0 ..< pn.args.len:
    var next: seq[Table[string, Term]] = @[]
    for pm in partial:
      br.matchClass(s, pn.args[i], br.cc.find(tn.args[i]), pm, index, next)
    partial = next
    if partial.len == 0: return
  for pm in partial: acc.add pm

proc matchClass(br: Branch; s: Store; p: Term; cls: Term; m: Table[string, Term];
                index: Table[string, seq[Term]]; acc: var seq[Table[string, Term]]) =
  let pn = s[p]
  if pn.op == TBound:
    if m.hasKey(pn.name):
      if br.cc.find(m.getOrDefault(pn.name)) == cls: acc.add m
    elif s.sort(cls) == pn.sort:
      var m2 = m
      m2[pn.name] = cls
      acc.add m2
  elif not hasBound(s, p):
    if br.cc.isRegistered(p) and br.cc.find(p) == cls: acc.add m
  else:
    for t in br.cc.members.getOrDefault(cls):
      if s.op(t) == pn.op and s[t].name == pn.name:
        br.matchAt(s, p, t, m, index, acc)

proc matchTrigger(br: Branch; s: var Store; pats: seq[Term]; i: int; m: Table[string, Term];
                  index: Table[string, seq[Term]]; acc: var seq[Table[string, Term]]) =
  if acc.len > 2000: return
  if i == pats.len:
    acc.add m
    return
  var p = pats[i]
  var negated = false
  if s.op(p) == TNot:
    p = s[p].args[0]
    negated = true
  var here: seq[Table[string, Term]] = @[]
  for t in index.getOrDefault(headKey(s, p)):
    if negated and br.cc.truth(s, t) != -1: continue
    br.matchAt(s, p, t, m, index, here)
  for hm in here:
    br.matchTrigger(s, pats, i+1, hm, index, acc)

proc ematch(e: var Engine; br: var Branch; s: var Store): bool =
  result = false
  if br.rounds >= e.maxRounds: return
  inc br.rounds
  var index = initTable[string, seq[Term]]()
  for _, ms in br.cc.members:
    for t in ms:
      let k = headKey(s, t)
      if k.len > 0:
        var xs = index.getOrDefault(k)
        xs.add t
        index[k] = xs
  var quants: seq[(string, Term)] = @[]
  for a in e.th.axioms: quants.add (a.name, a.f)
  for q in br.quants: quants.add q
  var found: seq[(string, Term, Table[string, Term])] = @[]
  for (qname, q) in quants:
    let qn = s[q]
    for tr in qn.triggers:
      var ms: seq[Table[string, Term]] = @[]
      br.matchTrigger(s, tr, 0, initTable[string, Term](), index, ms)
      for m in ms:
        var key = qname
        var complete = true
        for (b, _) in qn.binders:
          if not m.hasKey(b):
            complete = false
            break
          key.add "," & $br.cc.find(m.getOrDefault(b))
        if complete and not br.instKeys.containsOrIncl(key):
          found.add (qname, q, m)
  for (qname, q, m) in found:
    if e.instances >= e.maxInstances:
      e.gaveUp = "too many quantifier instances"
      return
    let qn = s[q]
    let inst = s.subst(qn.args[0], m)
    if br.byTerm.hasKey(inst): continue
    var just = "(inst " & qname
    var terms: seq[Term] = @[]
    for (b, _) in qn.binders:
      let t = m.getOrDefault(b)
      terms.add t
      just.add " " & s.toNif(t)
    just.add ")"
    var premises: seq[string] = @[]
    if qname notin e.axiomNames: premises.add qname
    inc e.instances
    discard e.emit(br, s, inst, just, premises, terms)
    result = true

# ---------------------------------------------------------------- search

proc refute(e: var Engine; br: var Branch; s: var Store): bool

proc closeDiseq(e: var Engine; br: var Branch; s: var Store; a, b: Term;
                dname: string): bool =
  ## Closes a branch that entails `a <= b` and `b <= a` but has `a != b`.
  # the literals that make it so may still be waiting to be normalized
  while br.queue.len > 0 and not br.closed:
    let id = br.queue[0]
    br.queue.delete 0
    e.normalize(br, s, id)
  if br.closed: return true
  let n1 = e.deriveLe(br, s, s.mkLe(a, b))
  let n2 = e.deriveLe(br, s, s.mkLe(b, a))
  if n1.len == 0 or n2.len == 0: return false
  let eqn = e.emit(br, s, s.mkEq(a, b), "(antisym " & n1 & " " & n2 & ")", @[n1, n2])
  discard e.emit(br, s, s.mkFalse(), "(prop " & eqn & " " & dname & ")", @[eqn, dname])
  result = br.closed

proc diseqSplit(e: var Engine; br: var Branch; s: var Store): bool =
  ## Linear arithmetic does not see `a != b`; splits it into `a < b` and
  ## `b < a`, closing the remaining `a == b` case by congruence.
  result = false
  for i in 0 ..< br.facts.len:
    let f = br.facts[i]
    if s.op(f) != TNot: continue
    let q = s[f].args[0]
    if s.op(q) != TEq or s.sort(s[q].args[0]) != SInt: continue
    let a = s[q].args[0]
    let b = s[q].args[1]
    let l1 = s.mkLt(a, b)
    let l2 = s.mkLt(b, a)
    if s.op(l1) != TLe or s.op(l2) != TLe: continue
    let t1 = br.litTruth(s, l1)
    let t2 = br.litTruth(s, l2)
    if t1 == 1 or t2 == 1: continue   # satisfied
    if t1 == -1 and t2 == -1:
      # `a <= b` and `b <= a` are known already
      var c = br
      c.steps = @[]
      if e.closeDiseq(c, s, a, b, br.names[i]):
        for st in c.steps: br.steps.add st
        br.closed = true
        return true
      continue
    if e.splits >= e.maxSplits:
      e.gaveUp = "too many case splits"
      return false
    inc e.splits
    inc e.nextB
    let b1 = "b." & $e.nextB
    inc e.nextB
    let b2 = "b." & $e.nextB
    if br.trace: echo "  [diseq] ", b1, " on ", s.toNif(f)
    var lt = br
    lt.steps = @[]
    discard lt.addFact(s, l1, b1)
    if not e.refute(lt, s): return false
    var ge = br
    ge.steps = @[]
    discard ge.addFact(s, s.mkNot(l1), b1)
    var gt = ge
    gt.steps = @[]
    discard gt.addFact(s, l2, b2)
    if not e.refute(gt, s): return false
    var eq = ge
    eq.steps = @[]
    discard eq.addFact(s, s.mkNot(l2), b2)
    var cl = eq
    if e.closeDiseq(cl, s, a, b, br.names[i]):
      eq = cl
    elif not e.refute(eq, s):
      # `a == b` may be impossible for another reason
      return false
    var inner = PStep(kind: skSplit, name: b2, f: l2)
    skolemsIn(s, l2, inner.usesVars)
    inner.branches = @[gt.steps, eq.steps]
    ge.steps.add inner
    var st = PStep(kind: skSplit, name: b1, f: l1)
    skolemsIn(s, l1, st.usesVars)
    st.branches = @[lt.steps, ge.steps]
    br.steps.add st
    br.closed = true
    return true

proc split(e: var Engine; br: var Branch; s: var Store): bool =
  ## Splits on a literal of the undecided disjunction with the fewest
  ## undecided literals.
  var best = -1
  var bestLit = NoTerm
  var bestCount = high(int)
  for id in br.pending:
    if id in br.satisfied: continue
    var unknown: seq[Term] = @[]
    for l in disjuncts(s, br.facts[id]):
      if br.litTruth(s, l) == 0: unknown.add l
    if unknown.len > 0 and unknown.len < bestCount:
      best = id
      bestCount = unknown.len
      bestLit = unknown[0]
  if best < 0: return e.diseqSplit(br, s)
  if e.splits >= e.maxSplits:
    e.gaveUp = "too many case splits"
    return false
  inc e.splits
  inc e.nextB
  let bname = "b." & $e.nextB
  if br.trace: echo "  [split] ", bname, " on ", s.toNif(bestLit), " (", bestCount, " open, depth ", e.splits, ")"
  var yes = br
  yes.steps = @[]
  discard yes.addFact(s, bestLit, bname)
  if not e.refute(yes, s): return false
  var no = br
  no.steps = @[]
  discard no.addFact(s, s.mkNot(bestLit), bname)
  if not e.refute(no, s): return false
  var st = PStep(kind: skSplit, name: bname, f: bestLit)
  skolemsIn(s, bestLit, st.usesVars)
  st.branches = @[yes.steps, no.steps]
  br.steps.add st
  br.closed = true
  result = true

proc gcd64(a, b: int64): int64 =
  var x = abs(a)
  var y = abs(b)
  while y != 0:
    let t = x mod y
    x = y
    y = t
  result = x

proc cutPropagate(e: var Engine; br: var Branch; s: var Store): bool =
  ## Integer rounding, which rational arithmetic misses: two linear facts
  ## of at most two atoms each, one atom eliminated, the rest's coefficients
  ## sharing a divisor `g > 1`: `8x - 8y - 7 <= 0` becomes `x - y <= 0`.
  ## Derived through `deriveLe`, so the kernel checks it (`farkas` `scale`).
  result = false
  var rows: seq[Lin] = @[]
  for id in br.linear:
    var l = Lin()
    var signed = false
    if linOfLiteral(s, br.facts[id], l, signed) and l.items.len in 1..2:
      rows.add l
      if signed:
        rows.add s.linAdd(Lin(), -1, l)
  var made = 0
  for i in 0 ..< rows.len:
    for j in i + 1 ..< rows.len:
      for (ka, a) in rows[i].items:
        for (kb, b) in rows[j].items:
          if a != b or (ka > 0) == (kb > 0): continue
          # eliminate `a`: |kb| * row_i + |ka| * row_j
          let comb = s.linAdd(s.linAdd(Lin(), abs(kb), rows[i]), abs(ka), rows[j])
          if s.overflow: return false
          var g = 0'i64
          var rest: seq[(int64, Term)] = @[]
          for (k, t) in comb.items:
            if t != a and k != 0:
              rest.add (k, t)
          # equal atoms may still be listed twice: combine
          var acc = initTable[Term, int64]()
          for (k, t) in rest: acc[t] = acc.getOrDefault(t) + k
          var items: seq[(int64, Term)] = @[]
          for t, k in acc:
            if k != 0:
              items.add (k, t)
              g = gcd64(g, k)
          if items.len == 0 or g <= 1 or comb.c mod g == 0: continue
          # sum(k*t) + c <= 0  ==>  sum(k/g * t) - floor(-c/g) <= 0
          let negc = 0 - comb.c
          var fl = negc div g
          if negc mod g != 0 and negc < 0: dec fl
          var t = Lin(c: 0 - fl)
          for (k, x) in items: t.items.add (k div g, x)
          let target = s.mkLeZero(s.mkLinRaw(t))
          if s.op(target) != TLe or br.byTerm.hasKey(target): continue
          if e.deriveLe(br, s, target).len > 0:
            result = true
            inc made
            if made >= 8: return

proc refute(e: var Engine; br: var Branch; s: var Store): bool =
  ## Closes the branch; its steps go to `br.steps`.
  while true:
    while br.queue.len > 0 and not br.closed and not br.cc.conflict:
      let id = br.queue[0]
      br.queue.delete 0
      e.normalize(br, s, id)
    if br.closed: return true
    if br.cc.conflict:
      e.closeByCong(br, s)
      return true
    if e.liaConflict(br, s): return true
    if e.unitPropagate(br, s):
      if br.closed: return true
      continue
    if e.theoryPropagate(br, s): continue
    if e.ematch(br, s): continue
    if e.gaveUp.len > 0: return false
    if e.eqPropagate(br, s): continue
    if e.cutPropagate(br, s): continue
    return e.split(br, s)

# ---------------------------------------------------------------- proofs

proc fold(steps: seq[PStep]): seq[PStep] =
  ## Turns `rest` splits of a flat list into nested ones.
  result = @[]
  var i = 0
  while i < steps.len:
    var st = steps[i]
    if st.kind == skSplit:
      var bs: seq[seq[PStep]] = @[]
      for b in st.branches: bs.add fold(b)
      st.branches = bs
      if st.rest > 0:
        var tail: seq[PStep] = @[]
        for j in i+1 ..< steps.len: tail.add steps[j]
        st.branches[st.rest - 1] = fold(tail)
        st.rest = 0
        result.add st
        return
    result.add st
    inc i

proc prune(steps: seq[PStep]; ext: var HashSet[string]; extVars: var HashSet[string]): seq[PStep] =
  ## Keeps the steps the closing step needs. `ext`: fact names used but not
  ## defined here; `extVars`: skolem constants used but not introduced here.
  var keep = newSeq[bool](steps.len)
  var need = initHashSet[string]()
  var needVars = initHashSet[string]()
  var replaced: seq[PStep] = @[]
  var replacedAt = -1
  var i = steps.len - 1
  while i >= 0:
    let st = steps[i]
    if st.kind == skSplit:
      var e1 = initHashSet[string]()
      var e2 = initHashSet[string]()
      var v1 = initHashSet[string]()
      var v2 = initHashSet[string]()
      let y = prune(st.branches[0], e1, v1)
      let n = prune(st.branches[1], e2, v2)
      if st.name notin e1:
        replaced = y
        for x in e1: need.incl x
        for x in v1: needVars.incl x
      elif st.name notin e2:
        replaced = n
        for x in e2: need.incl x
        for x in v2: needVars.incl x
      else:
        var st2 = st
        st2.branches = @[y, n]
        replaced = @[st2]
        for x in e1:
          if x != st.name: need.incl x
        for x in e2:
          if x != st.name: need.incl x
        for x in v1: needVars.incl x
        for x in v2: needVars.incl x
        for x in st.usesVars: needVars.incl x
      replacedAt = i
    else:
      var wanted = i == steps.len - 1 or st.name in need
      for v in st.defVars:
        if v in needVars: wanted = true
      if wanted:
        keep[i] = true
        need.excl st.name
        for p in st.premises: need.incl p
        for v in st.usesVars: needVars.incl v
        for v in st.defVars: needVars.excl v
    dec i
  result = @[]
  for j in 0 ..< steps.len:
    if j == replacedAt:
      for r in replaced: result.add r
    elif keep[j]:
      result.add steps[j]
  ext = need
  extVars = needVars

proc stepsToNif(s: Store; steps: seq[PStep]; indent: string): string =
  result = ""
  for st in steps:
    case st.kind
    of skHave:
      result.add indent & "(have :" & st.name & " " & s.toNif(st.f) & " " & st.just & ")\n"
    of skSplit:
      result.add indent & "(split :" & st.name & " " & s.toNif(st.f) & "\n"
      for b in st.branches:
        result.add indent & " (branch\n" & stepsToNif(s, b, indent & "  ") & indent & " )\n"
      result.add indent & ")\n"

proc initEngine*(th: Theory): Engine =
  result = Engine(th: th, maxSplits: 3000, maxInstances: 20000, maxRounds: 16)
  for a in th.axioms: result.axiomNames.incl a.name

proc proveVc*(e: var Engine; s: var Store; v: Vc; proof: var string): bool =
  ## Searches a proof of `v`; on success `proof` is its `(proof …)` tree.
  e.nextStep = 0
  e.nextSk = 0
  e.nextB = 0
  e.splits = 0
  e.instances = 0
  e.gaveUp = ""
  var br = Branch(trace: e.trace)
  br.cc.init(s)
  for i, h in v.hyps: discard br.addFact(s, h, "h." & $i)
  discard br.addFact(s, s.mkNot(v.goal), "ng.0")
  # ground axioms are facts from the start (`len_nil`)
  var ground: seq[(string, Term)] = @[]
  for a in e.th.axioms:
    if s.op(a.f) != TForall: ground.add (a.name, a.f)
  for (name, f) in ground: discard e.emit(br, s, f, "(prop " & name & ")", @[name])
  result = e.refute(br, s)
  if result:
    var ext = initHashSet[string]()
    var extVars = initHashSet[string]()
    let steps = prune(fold(br.steps), ext, extVars)
    proof = " (proof :" & v.name & "\n" & stepsToNif(s, steps, "  ") & " )\n"
  elif e.gaveUp.len == 0:
    e.gaveUp = "no proof found"
