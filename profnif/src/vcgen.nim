#
#           profnif — the obligation generator
#        (c) Copyright 2026 Andreas Rumpf
#
#    See the file "license.txt", included in this distribution.
#

## Turns every routine of a module into proof obligations. Shared by the
## engine and the checker: the checker never trusts the engine's obligations,
## it computes them again with this module. That makes this module part of the
## trusted base. It has no search and makes no choices.
##
## The algorithm is `leanback`'s, over profnif terms: forward symbolic
## execution over the multi-join IR. A path carries the symbolic value of every
## local, what is known on it and its continuation (a stack of statement
## lists).
##
## - `ite` forks the path.
## - `jmp L` pops frames until one holds `(lab L)` and resumes after it.
## - A `loop` is a cut point: its invariants are obligations on entry, every
##   local the body writes gets a fresh value, the invariants are assumed and
##   the body runs once. Its `continue` proves the invariants again.
## - A call is replaced by its contract. `len`, `[]`, `[]=` and `==` on
##   `seq[int]` are the sequence theory; a spec function is the prelude
##   function its `lean` pragma names.
##
## Nimony's aliasing rules make this sound without a memory model: what a
## routine does not name it does not change.
##
## Integers are mathematical. Every arithmetic operation of the program owes an
## obligation that its result fits its type. Arithmetic in a contract is plain
## math: it never runs.

import std / [tables, sets, syncio, strutils, assertions]
import terms, ir, logicio

const
  MaxLen* = 4611686018427387903'i64  ## `system.MaxContainerLen`

type
  Ty = object
    sort: Sort
    bits: int

  ValKind = enum
    vkTerm, vkView

  Val = object
    kind: ValKind
    term: Term    ## vkTerm
    base: SymId   ## vkView: the seq local the view points into
    idx: Term     ## vkView: the index, fixed when the view was taken

  FrameKind = enum
    fkList, fkSingle, fkLoop

  Frame = object
    kind: FrameKind
    n: Cursor
    invs: seq[Cursor]
    started: bool

  State = object
    env: Table[SymId, Val]
    hyps: seq[Term]
    frames: seq[Frame]

  Vc* = object
    name*: string               ## `vc.N`
    kind*: string               ## `ensures`, `invariant`, `preserve`, ...
    where*: string              ## `file(line, col)`
    desc*: string
    routine*: string
    vars*: seq[(string, Sort)]  ## every variable the obligation may mention
    hyps*: seq[Term]
    goal*: Term

  Gen* = object
    p*: Program
    s*: Store
    th*: Theory
    srcDirs*: seq[string]
    vcs*: seq[Vc]
    tys: Table[SymId, Ty]
    vars: seq[(string, Sort)]
    names: Table[string, int]
    entry: Table[SymId, Val]
    ensures: seq[Cursor]
    resultSym: SymId
    curResult: Term
    routine: string
    routineInfo: string
    lastWhere: string
    sourceLines: Table[string, seq[string]]

proc fail(g: Gen; msg: string; n: Cursor) {.noreturn.} =
  let w = infoStr(n)
  quit (if w.len > 0: w else: g.lastWhere) & " Error: profnif: " & msg

# ---------------------------------------------------------------- types

proc tyOf(g: var Gen; t: Cursor): Ty =
  case tag(t)
  of "i", "u":
    var bits = 64
    let k = kids(t)
    if k.len > 0 and k[0].kind == IntLit and k[0].intVal > 0: bits = int(k[0].intVal)
    result = Ty(sort: SInt, bits: bits)
  of "bool": result = Ty(sort: SBool)
  of "mut", "out", "sink", "lent":
    result = g.tyOf(kid(t, 0))
  else:
    if t.isSym:
      let d = g.p.decl(t.symId)
      if not d.cursorIsNil and d.isTag("type"):
        let tv = kid(d, 2)
        if tv.isTag("at"):
          let k = kids(tv)
          if k.len == 2 and k[0].isSym and g.p.baseName(k[0].symId) == "seq" and
              tag(k[1]) == "i":
            return Ty(sort: SSeq)
    g.fail "unsupported type: " & toString(t), t

proc isMutType(t: Cursor): bool = tag(t) in ["mut", "out"]

# ---------------------------------------------------------------- variables

proc typeFacts(g: var Gen; x: Term; t: Ty; asGoal = false): Term =
  ## What the type of `x` guarantees (`asGoal`: what a write must prove).
  ##
  ## Terms are canonical over `int64`, which cannot express `-2^63 - 1`. So a
  ## 64-bit integer is never assumed to be in its type's range (a weaker
  ## hypothesis), and an overflow obligation demands `|x| <= 2^62` (a stronger
  ## goal). Both are sound; `MaxContainerLen` is `2^62 - 1`, so index
  ## arithmetic still fits.
  case t.sort
  of SInt:
    if t.bits >= 64:
      if asGoal:
        let b = 1'i64 shl 62
        result = g.s.mkAnd(g.s.mkLe(g.s.mkInt(0 - b), x), g.s.mkLe(x, g.s.mkInt(b)))
      else:
        result = g.s.mkTrue()
    else:
      let half = 1'i64 shl (t.bits - 1)
      result = g.s.mkAnd(g.s.mkLe(g.s.mkInt(0 - half), x), g.s.mkLe(x, g.s.mkInt(half - 1)))
  of SSeq:
    result = g.s.mkLe(g.s.mkApp("slen", @[x], SInt), g.s.mkInt(MaxLen))
  of SBool:
    result = g.s.mkTrue()

proc fresh(g: var Gen; st: var State; base: string; t: Ty): Term =
  ## A new variable, with the facts its type guarantees.
  var b = ""
  for ch in base:
    if ch in {'a'..'z', 'A'..'Z', '0'..'9', '_'}: b.add ch
  if b.len == 0 or b[0] in {'0'..'9'}: b = "v" & b
  let k = g.names.getOrDefault(b) + 1
  g.names[b] = k
  let name = b & "." & $k
  g.vars.add (name, t.sort)
  result = g.s.mkVar(name, t.sort)
  let f = g.typeFacts(result, t)
  if g.s.op(f) != TTrue: st.hyps.add f

proc snippet(g: var Gen; n: Cursor): string =
  ## The source line of `n`, to say what an obligation is about.
  result = ""
  if n.cursorIsNil or not n.hasCurrentToken: return
  let li = rawLineInfo(n)
  if not li.file.isValid: return
  let file = n.pool.filenames[li.file]
  if not g.sourceLines.hasKey(file):
    var lines: seq[string] = @[]
    for d in g.srcDirs:
      let f = if d.len == 0: file else: d & "/" & file
      let content = try: readFile(f) except: ""
      if content.len > 0:
        lines = content.splitLines
        break
    g.sourceLines[file] = lines
  let lines = g.sourceLines.getOrDefault(file)
  let i = int(li.line) - 1
  if i >= 0 and i < lines.len: result = "`" & lines[i].strip & "`"

proc whereOf(g: var Gen; n: Cursor): string =
  result = infoStr(n)
  if result.len == 0: result = g.lastWhere
  if result.len == 0: result = g.routineInfo

# ---------------------------------------------------------------- obligations

proc vc(g: var Gen; st: State; goal: Term; kind, desc: string; n: Cursor) =
  g.vcs.add Vc(name: "vc." & $g.vcs.len, kind: kind, where: g.whereOf(n), desc: desc,
               routine: g.routine, vars: g.vars, hyps: st.hyps, goal: goal)

proc rangeVc(g: var Gen; st: State; term: Term; t: Ty; n: Cursor) =
  if t.sort == SInt:
    g.vc(st, g.typeFacts(term, t, asGoal = true), "overflow", "no overflow in " & g.snippet(n), n)

# ---------------------------------------------------------------- declarations

proc paramList(g: Gen; decl: Cursor): seq[(SymId, Cursor)] =
  result = @[]
  let r = asRoutine(decl)
  if r.params.isTag("params"):
    for p in kids(r.params):
      let l = asLocal(p)
      result.add (l.name, l.typ)

proc genericOrigin(g: Gen; decl: Cursor): string =
  ## The system routine an instance was made from (`len`, `[]`, ...), or "".
  result = ""
  let r = asRoutine(decl)
  if r.typevars.isTag("at"):
    let h = kid(r.typevars, 0)
    if h.isSym and g.p.moduleOf(h.symId) == g.p.systemSuffix:
      result = g.p.baseName(h.symId)

proc specName(g: Gen; decl: Cursor): string =
  ## The prelude function a spec function maps to, or "".
  let ln = g.p.customPragmaArg(asRoutine(decl).pragmas, "lean")
  result = if ln.len > 0: g.th.aliases.getOrDefault(ln, "?" & ln) else: ""

proc routineName(g: Gen; decl: Cursor): string =
  ## A routine with a `requires` is split into a checking wrapper `f` and its
  ## body ``f`body``, which share the contract.
  result = g.p.baseName(asRoutine(decl).name)
  var i = result.find('`')
  if i >= 0: result.setLen i
  i = result.find('.', 1)
  if i >= 0: result.setLen i

# ---------------------------------------------------------------- expressions

proc tr(g: var Gen; st: var State; n: Cursor; spec: bool): Term

proc readSym(g: var Gen; st: State; n: Cursor): Term =
  let s = n.symId
  if st.env.hasKey(s):
    let v = st.env.getOrDefault(s)
    if v.kind == vkView:
      result = g.s.mkApp("sat", @[st.env.getOrDefault(v.base).term, v.idx], SInt)
    else:
      result = v.term
  elif g.p.baseName(s) == "MaxContainerLen":
    result = g.s.mkInt(MaxLen)
  else:
    g.fail "unsupported symbol: " & g.p.symName(s), n

proc callArgs(n: Cursor): seq[Cursor] =
  result = kids(n)
  if result.len > 0: result.delete 0

proc argBase(a: Cursor): SymId =
  ## The local an argument names: `s` or `(hderef s)`.
  var a = a
  if tag(a) in ["hderef", "haddr"]: a = kid(a, 0)
  result = if a.isSym: a.symId else: SymId(0)

proc preconditionVcsEnv(g: var Gen; st: var State; decl: Cursor;
                        env: Table[SymId, Val]; n: Cursor; kind: string) =
  ## The callee's precondition, its parameters bound by `env`. nimsem
  ## publishes a precondition as `requires` or, once every call site is
  ## judged, as `assume`; both are what the callee relies on.
  let pr = asRoutine(decl).pragmas
  for name in ["requires", "assume"]:
    for e in pragmaArgs(pr, name):
      var inner = st
      inner.env = env
      let goal = g.tr(inner, e, true)
      g.vc(st, goal, kind, "precondition of `" & g.routineName(decl) & "` in " &
           g.snippet(n), n)

proc bindParams(g: Gen; decl: Cursor; args: seq[Term]): Table[SymId, Val] =
  result = initTable[SymId, Val]()
  let ps = g.paramList(decl)
  for i in 0 ..< min(ps.len, args.len):
    result[ps[i][0]] = Val(kind: vkTerm, term: args[i])

proc modularCall(g: var Gen; st: var State; n, decl: Cursor): Term

proc trCall(g: var Gen; st: var State; n: Cursor; spec: bool): Term =
  let h = kid(n, 0)
  if not h.isSym: g.fail "unsupported indirect call", n
  let decl = g.p.decl(h.symId)
  if decl.cursorIsNil: g.fail "cannot load the declaration of " & g.p.symName(h.symId), n
  let args = callArgs(n)
  let pr = asRoutine(decl).pragmas
  if semanticsOf(pr) == "old":
    var entry = st
    entry.env = g.entry
    return g.tr(entry, args[0], true)
  let fn = g.specName(decl)
  let origin = g.genericOrigin(decl)
  if fn.len == 0 and origin notin ["len", "[]", "=="]:
    # an ordinary routine: replaced by its contract. A contract only states
    # facts, so it calls spec functions and nothing else.
    if spec: g.fail "a contract may only call spec functions: " & g.p.symName(h.symId), n
    return g.modularCall(st, n, decl)
  var terms: seq[Term] = @[]
  for a in args: terms.add g.tr(st, a, spec)
  if fn.len > 0:
    if fn[0] == '?': g.fail "no profnif definition for spec function " & fn.substr(1), n
    if fn == "perm":
      result = g.s.mkApp("perm", terms, SBool)
    else:
      result = g.s.mkApp(fn, terms, g.s.fns.getOrDefault(fn).res)
    return
  case origin
  of "==": result = g.s.mkEq(terms[0], terms[1])
  of "len": result = g.s.mkApp("slen", @[terms[0]], SInt)
  else:
    g.preconditionVcsEnv(st, decl, g.bindParams(decl, terms), n, "index")
    result = g.s.mkApp("sat", @[terms[0], terms[1]], SInt)

proc arith(g: var Gen; st: var State; n: Cursor; spec: bool): Term =
  let k = kids(n)
  let t = g.tyOf(k[0])
  let x = g.tr(st, k[1], spec)
  let y = g.tr(st, k[2], spec)
  case tag(n)
  of "add": result = g.s.mkAdd(x, y)
  of "sub": result = g.s.mkSub(x, y)
  else: result = g.s.mkMul(x, y)
  if not spec: g.rangeVc(st, result, t, n)

proc compare(g: var Gen; st: var State; n: Cursor; spec: bool): Term =
  let k = kids(n)
  let x = g.tr(st, k[1], spec)
  let y = g.tr(st, k[2], spec)
  case tag(n)
  of "lt": result = g.s.mkLt(x, y)
  of "le": result = g.s.mkLe(x, y)
  of "eq": result = g.s.mkEq(x, y)
  else: result = g.s.mkNot(g.s.mkEq(x, y))

proc tr(g: var Gen; st: var State; n: Cursor; spec: bool): Term =
  case n.kind
  of IntLit: return g.s.mkInt(n.intVal)
  of Symbol: return g.readSym(st, n)
  else: discard
  case tag(n)
  of "true": result = g.s.mkTrue()
  of "false": result = g.s.mkFalse()
  of "par": result = g.tr(st, kid(n, 0), spec)
  of "hderef":
    let s = kid(n, 0)
    if not s.isSym: g.fail "unsupported dereference", n
    result = g.readSym(st, s)
  of "expr":
    # `(expr decls… e)`: an `ensures` binds `result` by declaring it here
    result = g.s.mkTrue()
    for a in kids(n):
      if a.isTag("result"):
        st.env[asLocal(a).name] = Val(kind: vkTerm, term: g.curResult)
      else:
        result = g.tr(st, a, spec)
  of "and", "or":
    let k = kids(n)
    let x = g.tr(st, k[0], spec)
    let y = g.tr(st, k[1], spec)
    result = if tag(n) == "and": g.s.mkAnd(x, y) else: g.s.mkOr(x, y)
  of "not": result = g.s.mkNot(g.tr(st, kid(n, 0), spec))
  of "lt", "le", "eq", "neq": result = g.compare(st, n, spec)
  of "add", "sub", "mul": result = g.arith(st, n, spec)
  of "neg":
    let k = kids(n)
    let t = g.tyOf(k[0])
    result = g.s.mkNeg(g.tr(st, k[1], spec))
    if not spec: g.rangeVc(st, result, t, n)
  of "dot":
    let k = kids(n)
    let obj = g.tr(st, k[0], spec)
    if k[1].isSym and g.p.baseName(k[1].symId) == "len":
      result = g.s.mkApp("slen", @[obj], SInt)
    else:
      g.fail "unsupported field access", n
  of "call", "infix", "prefix", "cmd":
    result = g.trCall(st, n, spec)
  else:
    g.fail "unsupported expression: " & toString(n), n

# ---------------------------------------------------------------- statements

proc writeSeq(g: var Gen; st: var State; s: SymId; term: Term) =
  ## `s` gets a new value: a fresh variable equal to `term` keeps the terms of
  ## later statements small.
  let v = g.fresh(st, g.p.baseName(s), g.tys.getOrDefault(s))
  st.hyps.add g.s.mkEq(v, term)
  st.env[s] = Val(kind: vkTerm, term: v)

proc writeElem(g: var Gen; st: var State; s: SymId; idx, val: Term) =
  g.writeSeq(st, s, g.s.mkApp("supd", @[st.env.getOrDefault(s).term, idx, val], SSeq))

proc assign(g: var Gen; st: var State; s: SymId; term: Term) =
  if g.tys.getOrDefault(s).sort == SSeq: g.writeSeq(st, s, term)
  else: st.env[s] = Val(kind: vkTerm, term: term)

proc modularCall(g: var Gen; st: var State; n, decl: Cursor): Term =
  ## A call to a routine outside the sequence theory: only its contract
  ## counts. Its precondition is an obligation, every `var` argument gets a
  ## fresh value, the result is a fresh variable, and the postcondition is
  ## assumed with `old(p)` meaning `p` before the call. Returns `NoTerm` for no
  ## result.
  let ps = g.paramList(decl)
  let args = callArgs(n)
  if ps.len != args.len: g.fail "unsupported call: varargs or default arguments", n
  let r = asRoutine(decl)
  if hasPragma(r.pragmas, "raises"):
    # exceptions are lowered after the Shoggoth IR: here the call looks like
    # one that always returns, and the path that raises would be missed
    g.fail "unsupported call of a routine that raises: " & g.routineName(decl), n
  var pre = initTable[SymId, Val]()
  var outs: seq[(int, SymId)] = @[]
  for i in 0 ..< ps.len:
    if isMutType(ps[i][1]):
      let b = argBase(args[i])
      if b == SymId(0) or not st.env.hasKey(b): g.fail "unsupported `var` argument", args[i]
      var a = args[i]
      if tag(a) in ["hderef", "haddr"]: a = kid(a, 0)
      pre[ps[i][0]] = Val(kind: vkTerm, term: g.readSym(st, a))
      outs.add (i, b)
    else:
      pre[ps[i][0]] = Val(kind: vkTerm, term: g.tr(st, args[i], false))
  g.preconditionVcsEnv(st, decl, pre, n, "requires")
  var post = pre
  for (i, b) in outs:
    let v = g.fresh(st, g.p.baseName(b), g.tyOf(ps[i][1]))
    post[ps[i][0]] = Val(kind: vkTerm, term: v)
    let cur = st.env.getOrDefault(b)
    if cur.kind == vkView: g.writeElem(st, cur.base, cur.idx, v)
    else: st.env[b] = Val(kind: vkTerm, term: v)
  result = NoTerm
  if not r.retType.isDot and tag(r.retType) != "void":
    result = g.fresh(st, g.routineName(decl), g.tyOf(r.retType))
  let savedEntry = g.entry
  let savedResult = g.curResult
  g.entry = pre
  g.curResult = result
  for e in pragmaArgs(r.pragmas, "ensures"):
    var inner = st
    inner.env = post
    st.hyps.add g.tr(inner, e, true)
  g.entry = savedEntry
  g.curResult = savedResult

proc ensuresVcs(g: var Gen; st: var State; n: Cursor) =
  let ens = g.ensures
  for e in ens:
    var inner = st
    let goal = g.tr(inner, e, true)
    g.vc(st, goal, "ensures", "postcondition " & g.snippet(e), e)

proc collectInvariants(n: Cursor; invs: var seq[Cursor]) =
  ## The invariants of the loop whose body is `n`; a nested loop keeps its own.
  if n.isTag("invariant"):
    invs.add kid(n, 0)
  elif n.kind == TagLit and not n.isTag("loop"):
    for a in kids(n): collectInvariants(a, invs)

proc collectWrites(g: var Gen; n: Cursor; views: var Table[SymId, SymId];
                   w: var HashSet[SymId]) =
  ## The locals a loop body may write. A write through a view is a write to
  ## the local the view points into.
  if n.kind != TagLit: return
  case tag(n)
  of "asgn":
    let lhs = kid(n, 0)
    if lhs.isSym: w.incl lhs.symId
    else:
      let b = argBase(lhs)
      if b != SymId(0): w.incl views.getOrDefault(b, b)
  of "inc", "dec":
    let b = argBase(kid(n, 1))
    if b != SymId(0): w.incl views.getOrDefault(b, b)
  of "var", "let", "cursor":
    let l = asLocal(n)
    if isMutType(l.typ) and l.val.isTag("call"):
      let args = callArgs(l.val)
      if args.len > 0 and argBase(args[0]) != SymId(0):
        views[l.name] = argBase(args[0])
  of "call", "cmd":
    let h = kid(n, 0)
    if h.isSym:
      let decl = g.p.decl(h.symId)
      if not decl.cursorIsNil:
        let ps = g.paramList(decl)
        let args = callArgs(n)
        for i in 0 ..< min(ps.len, args.len):
          if isMutType(ps[i][1]):
            let b = argBase(args[i])
            if b != SymId(0): w.incl views.getOrDefault(b, b)
  else: discard
  for a in kids(n): g.collectWrites(a, views, w)

proc run(g: var Gen; st: var State)

proc execLocal(g: var Gen; st: var State; n: Cursor) =
  let l = asLocal(n)
  let s = l.name
  let t = g.tyOf(l.typ)
  g.tys[s] = t
  if isMutType(l.typ) and l.val.isTag("call"):
    # an element view `var x: mut int = s[i]`
    let h = kid(l.val, 0)
    let decl = if h.isSym: g.p.decl(h.symId) else: default(Cursor)
    if decl.cursorIsNil or g.genericOrigin(decl) != "[]":
      g.fail "unsupported view", n
    let args = callArgs(l.val)
    let b = argBase(args[0])
    if b == SymId(0) or not st.env.hasKey(b): g.fail "unsupported view base", n
    let sterm = st.env.getOrDefault(b).term
    let idx = g.tr(st, args[1], false)
    g.preconditionVcsEnv(st, decl, g.bindParams(decl, @[sterm, idx]), l.val, "index")
    st.env[s] = Val(kind: vkView, base: b, idx: idx)
  elif l.val.isDot:
    st.env[s] = Val(kind: vkTerm, term: g.fresh(st, g.p.baseName(s), t))
  else:
    g.assign(st, s, g.tr(st, l.val, false))

proc execAsgn(g: var Gen; st: var State; n: Cursor) =
  let k = kids(n)
  let lhs = k[0]
  let rhs = g.tr(st, k[1], false)
  if lhs.isSym:
    g.assign(st, lhs.symId, rhs)
  elif lhs.isTag("hderef") and kid(lhs, 0).isSym:
    let s = kid(lhs, 0).symId
    let v = st.env.getOrDefault(s)
    if v.kind == vkView: g.writeElem(st, v.base, v.idx, rhs)
    else: g.assign(st, s, rhs)
  else:
    g.fail "unsupported assignment target", n

proc execIncDec(g: var Gen; st: var State; n: Cursor) =
  let k = kids(n)
  let t = g.tyOf(k[0])
  let target = if k[1].isTag("hderef"): kid(k[1], 0) else: k[1]
  if not target.isSym: g.fail "unsupported inc/dec target", n
  let s = target.symId
  let x = g.readSym(st, target)
  let amount = if k.len > 2: g.tr(st, k[2], false) else: g.s.mkInt(1)
  let term = if tag(n) == "inc": g.s.mkAdd(x, amount) else: g.s.mkSub(x, amount)
  g.rangeVc(st, term, t, n)
  let cur = st.env.getOrDefault(s)
  if cur.kind == vkView: g.writeElem(st, cur.base, cur.idx, term)
  else: st.env[s] = Val(kind: vkTerm, term: term)

proc execCallStmt(g: var Gen; st: var State; n: Cursor) =
  let h = kid(n, 0)
  if not h.isSym: g.fail "unsupported indirect call", n
  let decl = g.p.decl(h.symId)
  if decl.cursorIsNil: g.fail "cannot load the declaration of " & g.p.symName(h.symId), n
  if g.genericOrigin(decl) == "[]=":
    let args = callArgs(n)
    let b = argBase(args[0])
    if b == SymId(0) or not st.env.hasKey(b): g.fail "unsupported `[]=` target", n
    let sterm = st.env.getOrDefault(b).term
    let idx = g.tr(st, args[1], false)
    let v = g.tr(st, args[2], false)
    g.preconditionVcsEnv(st, decl, g.bindParams(decl, @[sterm, idx, v]), n, "index")
    g.writeElem(st, b, idx, v)
  elif g.specName(decl).len > 0 or semanticsOf(asRoutine(decl).pragmas).len > 0:
    g.fail "a spec function called as a statement: " & g.p.symName(h.symId), n
  else:
    discard g.modularCall(st, n, decl)

proc execLoop(g: var Gen; st: var State; n: Cursor) =
  let body = kid(n, 0)
  var invs: seq[Cursor] = @[]
  collectInvariants(body, invs)
  for inv in invs:
    var inner = st
    g.vc(st, g.tr(inner, inv, true), "invariant", "loop invariant on entry " & g.snippet(inv), inv)
  var views = initTable[SymId, SymId]()
  var w = initHashSet[SymId]()
  g.collectWrites(body, views, w)
  # deterministic order: the checker must produce the same variable names
  var ws: seq[SymId] = @[]
  for s in w: ws.add s
  for i in 1 ..< ws.len:
    var j = i
    while j > 0 and g.p.symName(ws[j-1]) > g.p.symName(ws[j]):
      swap ws[j-1], ws[j]
      dec j
  for s in ws:
    if st.env.hasKey(s):
      let v = st.env.getOrDefault(s)
      let target = if v.kind == vkView: v.base else: s
      st.env[target] = Val(kind: vkTerm,
        term: g.fresh(st, g.p.baseName(target), g.tys.getOrDefault(target)))
  for inv in invs:
    st.hyps.add g.tr(st, inv, true)
  st.frames.add Frame(kind: fkLoop, n: body, invs: invs)

proc execJmp(g: var Gen; st: var State; n: Cursor) =
  let target = kid(n, 0)
  var i = st.frames.high
  while i >= 0:
    if st.frames[i].kind == fkList:
      var a = st.frames[i].n
      while a.hasMore:
        if a.isTag("lab") and kid(a, 0).symId == target.symId:
          skip a
          st.frames[i].n = a
          st.frames.setLen i+1
          return
        skip a
    dec i
  g.fail "jump target not found", n

proc exec(g: var Gen; st: var State; n: Cursor): bool =
  ## Runs one statement; false when the path ends here.
  result = true
  let w = infoStr(n)
  if w.len > 0: g.lastWhere = w
  case tag(n)
  of "ite":
    let k = kids(n)
    let cond = g.tr(st, k[0], false)
    var other = st
    other.hyps.add g.s.mkNot(cond)
    if k.len > 2 and not k[2].isDot:
      other.frames.add Frame(kind: fkSingle, n: k[2])
    g.run(other)
    st.hyps.add cond
    if not k[1].isDot:
      st.frames.add Frame(kind: fkSingle, n: k[1])
  of "loop":
    g.execLoop(st, n)
  of "lab", "invariant":
    discard
  of "jmp":
    g.execJmp(st, n)
  of "continue":
    var i = st.frames.high
    while i >= 0 and st.frames[i].kind != fkLoop: dec i
    if i < 0: g.fail "`continue` outside of a loop", n
    for inv in st.frames[i].invs:
      var inner = st
      g.vc(st, g.tr(inner, inv, true), "preserve", "loop invariant preserved " & g.snippet(inv), inv)
    result = false
  of "assert":
    let cond = g.tr(st, kid(n, 0), true)
    g.vc(st, cond, "assert", "assertion " & g.snippet(n), n)
    st.hyps.add cond
  of "assume":
    st.hyps.add g.tr(st, kid(n, 0), true)
  of "stmts", "scope":
    st.frames.add Frame(kind: fkList, n: sub(n))
  of "var", "let", "cursor":
    g.execLocal(st, n)
  of "result":
    let l = asLocal(n)
    g.resultSym = l.name
    let t = g.tyOf(l.typ)
    g.tys[g.resultSym] = t
    st.env[g.resultSym] = Val(kind: vkTerm, term: g.fresh(st, "result", t))
  of "asgn":
    g.execAsgn(st, n)
  of "inc", "dec":
    g.execIncDec(st, n)
  of "call", "cmd":
    g.execCallStmt(st, n)
  of "discard":
    let e = kid(n, 0)
    if not e.isDot: discard g.tr(st, e, false)
  of "ret":
    let e = kid(n, 0)
    if not e.isDot: g.curResult = g.tr(st, e, false)
    g.ensuresVcs(st, n)
    result = false
  else:
    g.fail "unsupported statement: " & toString(n), n

proc run(g: var Gen; st: var State) =
  ## Runs the path until it ends: at a `ret`, a `continue` or the end of the
  ## routine body, where the postcondition is checked.
  while true:
    if st.frames.len == 0:
      if g.resultSym != SymId(0):
        g.curResult = st.env.getOrDefault(g.resultSym).term
      g.ensuresVcs(st, default(Cursor))
      return
    let top = st.frames.high
    var stmt = default(Cursor)
    case st.frames[top].kind
    of fkList:
      if not st.frames[top].n.hasMore:
        st.frames.setLen top
        continue
      stmt = st.frames[top].n
      skip st.frames[top].n
    of fkSingle:
      stmt = st.frames[top].n
      st.frames.setLen top
    of fkLoop:
      # the body runs once; the frame stays for `continue` to find
      if st.frames[top].started: g.fail "loop body without `continue`", st.frames[top].n
      st.frames[top].started = true
      st.frames.add Frame(kind: fkSingle, n: st.frames[top].n)
      continue
    if not g.exec(st, stmt): return

# ---------------------------------------------------------------- routines

proc verifyRoutine(g: var Gen; decl: Cursor) =
  let r = asRoutine(decl)
  g.routine = g.p.symName(r.name)
  g.routineInfo = infoStr(decl)
  g.lastWhere = g.routineInfo
  g.vars = @[]
  g.names = initTable[string, int]()
  g.tys = initTable[SymId, Ty]()
  g.ensures = @[]
  g.resultSym = SymId(0)
  g.curResult = NoTerm
  var st = State()
  for (s, t) in g.paramList(decl):
    let ty = g.tyOf(t)
    g.tys[s] = ty
    st.env[s] = Val(kind: vkTerm, term: g.fresh(st, g.p.baseName(s), ty))
  g.entry = st.env
  if not r.retType.isDot and tag(r.retType) != "void":
    discard g.tyOf(r.retType) # the result's type must be supported
  for name in ["requires", "assume"]:
    for e in pragmaArgs(r.pragmas, name):
      st.hyps.add g.tr(st, e, true)
  for e in pragmaArgs(r.pragmas, "ensures"): g.ensures.add e
  st.frames.add Frame(kind: fkSingle, n: r.body)
  g.run(st)

proc contractTerms*(g: var Gen; s: var Store; decl: Cursor; pre, post: var Term): bool =
  ## The contract of routine `decl`, for `lengvc` to prove on its Leng code,
  ## as terms of `s` over the seq spec's variables: parameter `i` is `p<i>.0`
  ## when it is an integer, `xs<i>.0` when it is a `seq` (on exit `ys<i>.0`
  ## for a `var seq`), the result is `result.0`. `requires` and `assume`
  ## make `pre`, `ensures` makes `post`. False for a routine whose parameters
  ## the spec cannot name (a `var int`, say).
  let r = asRoutine(decl)
  let ps = g.paramList(decl)
  var entry = initTable[SymId, Val]()
  var exit = initTable[SymId, Val]()
  swap(g.s, s)
  result = true
  for i in 0 ..< ps.len:
    let t = g.tyOf(ps[i][1])
    g.tys[ps[i][0]] = t
    if t.sort == SSeq:
      entry[ps[i][0]] = Val(kind: vkTerm, term: g.s.mkBound("xs" & $i & ".0", SSeq))
      let o = if isMutType(ps[i][1]): "ys" else: "xs"
      exit[ps[i][0]] = Val(kind: vkTerm, term: g.s.mkBound(o & $i & ".0", SSeq))
    elif isMutType(ps[i][1]):
      result = false
    else:
      let v = Val(kind: vkTerm, term: g.s.mkBound("p" & $i & ".0", t.sort))
      entry[ps[i][0]] = v
      exit[ps[i][0]] = v
  pre = g.s.mkTrue()
  post = g.s.mkTrue()
  if result:
    g.entry = entry
    var st = State(env: entry)
    var cs: seq[Term] = @[]
    for name in ["requires", "assume"]:
      for e in pragmaArgs(r.pragmas, name): cs.add g.tr(st, e, true)
    pre = g.s.mkAnd(cs)
    cs = @[]
    if not r.retType.isDot and tag(r.retType) != "void":
      g.curResult = g.s.mkBound("result.0", g.tyOf(r.retType).sort)
    st.env = exit
    for e in pragmaArgs(r.pragmas, "ensures"): cs.add g.tr(st, e, true)
    post = g.s.mkAnd(cs)
  swap(g.s, s)

proc sortOf(g: var Gen; t: Cursor; so: var Sort): bool =
  ## `tyOf` for a type the obligations may not support: false then.
  result = true
  case tag(t)
  of "i", "u": so = SInt
  of "bool": so = SBool
  of "mut", "out", "sink", "lent": result = g.sortOf(kid(t, 0), so)
  else:
    result = false
    if t.isSym:
      let d = g.p.decl(t.symId)
      if not d.cursorIsNil and d.isTag("type"):
        let tv = kid(d, 2)
        if tv.isTag("at"):
          let k = kids(tv)
          if k.len == 2 and k[0].isSym and g.p.baseName(k[0].symId) == "seq" and
              tag(k[1]) == "i":
            so = SSeq
            result = true

proc collectLocals(g: var Gen; n: Cursor; env: var Table[SymId, Val]) =
  ## Every local of `n` whose type the obligations support, as the bound
  ## variable `L:<its symbol>`.
  if n.kind != TagLit: return
  if tag(n) in ["var", "let", "cursor", "param"]:
    let l = asLocal(n)
    var so = SInt
    if g.sortOf(l.typ, so):
      g.tys[l.name] = Ty(sort: so, bits: 64)
      env[l.name] = Val(kind: vkTerm, term: g.s.mkBound("L:" & g.p.symName(l.name), so))
  for a in kids(n): g.collectLocals(a, env)

proc collectLoops(n: Cursor; acc: var seq[Cursor]) =
  if n.kind != TagLit: return
  if n.isTag("loop"): acc.add n
  for a in kids(n): collectLoops(a, acc)

proc loopInvariants*(g: var Gen; s: var Store; decl: Cursor): seq[(string, Term)] =
  ## The loops of routine `decl` that have invariants, by the source position
  ## of the loop, for `lengvc` to check on its Leng code: the conjunction of
  ## the invariants as a term of `s`. A local `x` is the bound variable
  ## `L:<x's symbol>`; `old(p)` of parameter `i` is `xs<i>.0` (a `seq`) or
  ## `p<i>.0`, as in `contractTerms`.
  result = @[]
  let r = asRoutine(decl)
  let ps = g.paramList(decl)
  swap(g.s, s)
  var env = initTable[SymId, Val]()
  g.collectLocals(r.params, env)
  g.collectLocals(r.body, env)
  var entry = initTable[SymId, Val]()
  for i in 0 ..< ps.len:
    var so = SInt
    if g.sortOf(ps[i][1], so):
      let nm = if so == SSeq: "xs" & $i & ".0" else: "p" & $i & ".0"
      entry[ps[i][0]] = Val(kind: vkTerm, term: g.s.mkBound(nm, so))
  g.entry = entry
  var loops: seq[Cursor] = @[]
  collectLoops(r.body, loops)
  for lp in loops:
    var invs: seq[Cursor] = @[]
    collectInvariants(kid(lp, 0), invs)
    if invs.len > 0:
      var st = State(env: env)
      var cs: seq[Term] = @[]
      for e in invs: cs.add g.tr(st, e, true)
      result.add (infoStr(lp), g.s.mkAnd(cs))
  swap(g.s, s)

proc isVerified(g: Gen; decl: Cursor): bool =
  ## Every routine of the module with a body, except generic ones (whose
  ## instances live elsewhere), instances, and spec functions.
  let r = asRoutine(decl)
  result = tag(decl) in ["proc", "func", "converter"] and r.typevars.isDot and
    r.body.isTag("stmts") and g.specName(decl).len == 0 and
    semanticsOf(r.pragmas).len == 0

proc generate*(g: var Gen) =
  ## The obligations of every routine of the main module, in order.
  var routines: seq[Cursor] = @[]
  for d in kids(g.p.main):
    if isRoutineTag(tag(d)) and g.isVerified(d): routines.add d
  for r in routines: g.verifyRoutine(r)

proc initGen*(mainFile: string; extraDirs, srcDirs: seq[string]): Gen =
  result = Gen(p: openProgram(mainFile, extraDirs), srcDirs: srcDirs)
  result.s.loadPrelude(result.th, PreludeText)
