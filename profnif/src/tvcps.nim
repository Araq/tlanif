#
#           profnif — translation validation of hexer's cps pass
#        (c) Copyright 2026 Andreas Rumpf
#
#    See the file "license.txt", included in this distribution.
#

## Checks one run of the cps pass: its input (`<m>.destroyer.nif`) and its
## output (`<m>.cps.nif`). No hints.
##
## A `.passive` routine `R` becomes a frame type `R`coro`, an entry proc `R`
## that fills the frame and continues at state `R`s0`, one proc per state
## and an `R`init` wrapper that allocates the frame. A state ends in a
## direct transition `ret R`sK(this)`, in a suspension that calls a passive
## callee with the continuation `(R`sK, this)`, or by handing control back
## to the caller.
##
## **Simulation.** Erasure cannot work here, so the routine's body and the
## state machine are explored in lockstep. A program point is a stack of
## (statement list, index) frames; a transition to another state is a silent
## move. The events must pair up: statement with statement, branch with
## branch on the same condition, a passive call with a suspension that
## continues where the input does, an exit with the hand-back to the caller.
## A local of the routine is a frame field (learned on first use, one field
## per local, of the local's type), or stays a local of a state proc, which is
## only right while control does not leave that state proc.
##
## Outside of coroutines the output must be the input with three rewrites:
## a passive call from normal code drives the callee with `complete`, a
## passive routine used as a value is its `init` wrapper, and a passive proc
## type has the wrapper's signature.
##
## The entry proc, the `init` wrapper and the frame type are checked for
## their shapes: the entry copies every parameter into its field and keeps
## the result slot and the caller; the wrapper allocates the right frame and
## passes everything on. What the other fields start with is not looked at:
## nimony proves a local written before it is read.
##
## Taken on trust: that a constructed value cps moves into a frame field to
## pass its address (`(expr (stmts (asgn F V)) (haddr F))`) goes to a
## parameter passed by address. Generic routines and templates are never
## compiled and are not looked at.
##
## `delay P(args)` is the callee's coroutine set up with nobody to resume:
## `P(args, fresh frame, (nil, nil))`. `delay()` is this coroutine resumed
## after its next suspension point; the state it names is carried along the
## path and must be where that suspension point continues. A `suspend` after
## it parks (`ret (nil, this)`): the program goes on only through that
## continuation, so the simulation goes on at its state. A bare `suspend`
## hands the next state to the trampoline.
##
## A passive iterator is a coroutine like any other; its `yield` hands
## control to the loop (`iterYield(this.caller, (R`sK, this))`), a cut point
## like a passive call. A `for` loop over one is checked against the
## expansion `corofor` means in terms of `system.Join`: `attach(addr cell,
## ITER`init(args…, (nil, nil)))`, then repeatedly let the iterator run
## (`iterSwitch`, a suspension point, in a coroutine; `iterNext` in normal
## code), leave the loop when `iterFinished`, else run the body.
##
## A comparison of passive iterator values may keep the source's operand
## type: both are plain function pointers.

import std / [tables, sets, strutils, assertions, os]
import ir, typer, tvdup

const
  NoSym = SymId(0)
  MaxSteps = 10_000

type
  Frame = object
    list: int        ## node id of what is being executed
    idx: int         ## its next kid
    stop: int        ## kids `idx ..< stop`; -1: to the end
    loop: bool       ## a `(loop …)`: the end goes back to the start
    cf: bool         ## a `(corofor CALL BODY)` of the input, `idx` its phase:
                     ## 0 attach, 1 switch to the iterator, 2 test whether
                     ## it finished, 3 the body ran

  Pc = seq[Frame]

  Pair = object      ## a program point of the input and one of the output
    a, b: Pc
    d: HashSet[SymId]
    park: string     ## the state a pending `delay0` resumes at, or ""


  EvKind = enum
    EvStmt, EvBranch, EvExit, EvSuspend, EvResume, EvYield,
    EvCfInit, EvCfSwitch, EvStuck

  Ev = object
    kind: EvKind
    node: int        ## EvStmt: the statement, EvBranch: the condition,
                     ## EvExit: the `ret` operand or -1, EvSuspend: the call,
                     ## EvResume: the `Continuation` handed to the trampoline
    pc: Pc           ## after the event
    alts: seq[Pc]    ## EvBranch: where each alternative starts
    labels: seq[Cursor]  ## EvBranch: the `of` ranges, nil for `else`
    crossed: bool    ## went through a transition to another state proc
    isRaise: bool    ## EvExit: by a `raise`
    cfTest: bool     ## EvBranch: whether a `corofor`'s iterator finished;
                     ## `node` is the `corofor`
    why: string      ## EvStuck

  TvCps* = object
    p*: Program
    errors*: seq[string]
    ty*: Typer
    coroutines*: int     ## coroutines validated
    events*: int         ## paired events
    passiveCalls*: int   ## passive calls from normal code
    module: string
    isSystem: bool
    routine: string
    fail: (Cursor, Cursor)
    failWhy: string
    routineDecls: Table[SymId, Cursor]
    modules: Table[string, Cursor]
    extern: Table[string, Cursor]
    # one coroutine at a time
    nodes: seq[Cursor]
    kidIds: seq[seq[int]]
    states: Table[string, int]      ## state proc (qualified) -> node id of its body
    self: SymId
    locals: HashSet[SymId]          ## the routine's params and locals
    localType: Table[SymId, Cursor]
    field: Table[SymId, string]     ## local -> frame field (qualified)
    owner: Table[string, SymId]     ## frame field -> local
    kept: HashSet[SymId]            ## locals that stay locals of a state
    fieldType: Table[string, Cursor]
    suffix: string                  ## this module's
    resultSym: SymId
    resultIsTuple: bool             ## the result is `(tuple ErrorCode T)`
    d: HashSet[SymId]               ## output locals declared on this path
    park: string                    ## see `Pair.park`
    helpers: Table[string, Cursor]  ## the coroutines' frame types and procs
    asName: int                     ## > 0: in a type that only names one

proc err(t: var TvCps; n: Cursor; msg: string) =
  var w = infoStr(n)
  if w.len == 0: w = t.module
  t.errors.add w & " Error: cps: " & (if t.routine.len > 0: t.routine & ": " else: "") & msg

proc why(t: var TvCps; msg: string): bool =
  if t.failWhy.len == 0: t.failWhy = msg
  result = false

proc miss(t: var TvCps; a, b: Cursor): bool =
  if t.fail[0].cursorIsNil and t.fail[1].cursorIsNil: t.fail = (a, b)
  result = false

proc sysSym(t: TvCps; n: Cursor; name: string): bool =
  if n.kind != Symbol or t.p.baseName(n.symId) != name: return false
  let m = t.p.moduleOf(n.symId)
  result = (m.len > 0 and m == t.p.systemSuffix) or (m.len == 0 and t.isSystem)

proc isCall(n: Cursor): bool =
  n.kind == TagLit and tag(n) in ["call", "cmd", "callstrlit", "infix", "prefix", "hcall"]

proc suffixOf(file: string): string =
  let name = extractFilename(file)
  result = name.substr(0, name.find('.') - 1)

# ---------------------------------------------------------------- names

proc qual(t: TvCps; s: SymId): string =
  ## The symbol's name with its module: this module's own symbols are
  ## written both with and without it.
  result = t.p.symName(s)
  if result.endsWith('.'): result.add t.suffix

proc helperName(t: TvCps; r: SymId; tag: string): string =
  ## What nimony's `coroHelperName` mints: `main.0.m` -> "main`s1.0.m";
  ## an instance `gen.12.Ik.m` -> "gen.12.Ik`coro.0.m", but its `init`
  ## wrapper keeps the key: "gen`init.12.Ik.m".
  let parts = t.qual(r).split('.')
  if parts.len == 4:
    if tag == "init":
      result = parts[0] & "`init." & parts[1] & "." & parts[2] & "." & parts[3]
    else:
      result = parts[0] & "." & parts[1] & "." & parts[2] & "`" & tag & ".0." & parts[3]
  elif parts.len == 3:
    result = parts[0] & "`" & tag & "." & parts[1] & "." & parts[2]
  else:
    result = ""

proc isHelperOf(t: TvCps; s: SymId; r: SymId): bool =
  ## Is `s` the frame type, the `init` wrapper or a state proc of `r`?
  let n = t.qual(s)
  if n == t.helperName(r, "coro") or n == t.helperName(r, "init"): return true
  let pat = t.helperName(r, "s\x01")
  let at = pat.find('\x01')
  if at < 0: return false
  let pre = pat.substr(0, at - 1)
  let post = pat.substr(at + 1)
  result = n.len > pre.len + post.len and n.startsWith(pre) and n.endsWith(post)
  if result:
    for i in pre.len ..< n.len - post.len:
      if n[i] notin Digits: result = false

# ---------------------------------------------------------------- passive

proc routineDecl(t: var TvCps; s: SymId): Cursor =
  result = t.routineDecls.getOrDefault(s)
  if result.cursorIsNil and t.p.moduleOf(s).len > 0:
    result = t.p.decl(s)
    if result.cursorIsNil or not isRoutineTag(tag(result)):
      result = t.extern.getOrDefault(t.p.symName(s))

proc isPassiveRoutine(t: var TvCps; s: SymId): bool =
  let d = t.routineDecl(s)
  result = not d.cursorIsNil and isRoutineTag(tag(d)) and kids(d).len >= 9 and
           hasPragma(asRoutine(d).pragmas, "passive")

proc isPassiveType(t: var TvCps; typ: Cursor): bool =
  var b = t.p.body(typ)
  if b.cursorIsNil: return false
  if b.isTag("closureTuple"): b = kid(b, 0)
  if (b.isTag("proctype") or b.isTag("itertype")) and kids(b).len >= 4:
    result = hasPragma(kid(b, 3), "passive")
  elif isRoutineTag(tag(b)) and kids(b).len >= 9:
    result = hasPragma(asRoutine(b).pragmas, "passive")
  else:
    result = false

proc isPassiveCall(t: var TvCps; n: Cursor): bool =
  if not isCall(n): return false
  let c = kid(n, 0)
  if c.kind == Symbol and t.isPassiveRoutine(c.symId): return true
  result = t.isPassiveType(t.ty.typeOf(t.p, c))

proc passiveCallOf(t: var TvCps; x: Cursor): Cursor =
  ## The passive call statement `x` makes: `let v = C(…)`, `L = C(…)`, `C(…)`.
  result = default(Cursor)
  if (x.isTag("var") or x.isTag("let") or x.isTag("cursor")) and kids(x).len == 5:
    if t.isPassiveCall(kid(x, 4)): result = kid(x, 4)
  elif x.isTag("asgn"):
    if t.isPassiveCall(kid(x, 1)): result = kid(x, 1)
  elif t.isPassiveCall(x):
    result = x

# ---------------------------------------------------------------- comparison

proc thisField(t: TvCps; b: Cursor): SymId =
  ## `F` when `b` is `(dot (deref this) F)`.
  result = NoSym
  if b.isTag("dot") and kids(b).len == 2:
    let d = kid(b, 0)
    if d.isTag("deref") and kid(d, 0).kind == Symbol and t.p.symName(kid(d, 0).symId) == "`this.0" and
        kid(b, 1).kind == Symbol:
      result = kid(b, 1).symId

proc baseField(t: TvCps; b: Cursor; name: string): bool =
  ## `(dot (deref this) name 1)`: a field of `CoroutineBase`.
  result = b.isTag("dot") and kids(b).len >= 2 and kid(b, 0).isTag("deref") and
           kid(kid(b, 0), 0).kind == Symbol and t.p.symName(kid(kid(b, 0), 0).symId) == "`this.0" and
           kid(b, 1).kind == Symbol and t.p.symName(kid(b, 1).symId) == name

proc isResultSlot(t: TvCps; b: Cursor): bool =
  ## `(deref (dot (deref this) result))`
  result = b.isTag("deref") and t.thisField(kid(b, 0)) != NoSym and
           t.p.symName(t.thisField(kid(b, 0))) == "`result.0"

proc bindField(t: var TvCps; s, fs: SymId): bool =
  ## Local `s` lives in frame field `fs`.
  let f = t.qual(fs)
  if t.field.hasKey(s): return t.field.getOrDefault(s) == f
  if s in t.kept: return t.why("a local is both a frame field and a local of a state")
  if t.owner.hasKey(f): return t.why("two locals share the frame field `" & t.p.baseName(fs) & "`")
  let ft = t.fieldType.getOrDefault(f)
  var lt = t.localType.getOrDefault(s)
  if lt.isTag("sink"): lt = kid(lt, 0)    # a parameter's frame field owns it
  # `ex`: a passive proc type has the wrapper's signature in the frame
  if ft.cursorIsNil or lt.cursorIsNil or not t.ex(lt, ft):
    return t.why("the frame field `" & t.p.baseName(fs) & "` does not have its local's type")
  t.field[s] = f
  t.owner[f] = s
  result = true

proc passiveProctype(t: var TvCps; a, b: Cursor): bool
proc coroTemp(t: var TvCps; a, b: Cursor): bool
proc delay0(t: var TvCps; b: Cursor): bool
proc delay(t: var TvCps; a, b: Cursor): bool

proc ex(t: var TvCps; a, b: Cursor): bool =
  ## Input expression `a` against output `b`.
  case a.kind
  of StrLit, CharLit, IntLit, UIntLit, FloatLit:
    if b.isTag("expr") and kids(b).len == 2: result = t.coroTemp(a, b)
    else: result = eqTree(a, b)
  of Symbol:
    let s = a.symId
    if s == t.resultSym and s != NoSym:
      result = t.isResultSlot(b)
    elif s in t.locals:
      let f = t.thisField(b)
      if f != NoSym: result = t.bindField(s, f)
      else:
        result = b.kind == Symbol and b.symId == s and s in t.d and not t.field.hasKey(s)
        if not result and b.kind == Symbol and b.symId == s:
          discard t.why("a local is used in a state that does not declare it")
    elif t.isPassiveRoutine(s):
      # a passive routine as a value is its `init` wrapper
      result = b.kind == Symbol and t.qual(b.symId) == t.helperName(s, "init")
    else:
      result = b.kind == Symbol and b.symId == s
  of SymbolDef:
    result = b.kind == SymbolDef and b.symId == a.symId
  of TagLit:
    if b.kind != TagLit: return t.miss(a, b)
    if b.isTag("expr") and kids(b).len == 2 and not a.isTag("expr"):
      return t.coroTemp(a, b)
    # (a bare `(delay)` names the magic in system's declarations)
    if isCall(a) and kids(a).len == 1 and t.sysSym(kid(a, 0), "iterCancelled"):
      # asks about this frame
      result = isCall(b) and kids(b).len == 2 and t.sysSym(kid(b, 0), "iterCancelled") and
               kid(b, 1).isTag("cast") and kid(kid(b, 1), 1).kind == Symbol and
               t.p.symName(kid(kid(b, 1), 1).symId) == "`this.0"
      if not result: discard t.miss(a, b)
      return result
    if a.isTag("delay0") and not b.isTag("delay0"):
      return t.delay0(b)
    if a.isTag("delay") and kids(a).len > 0:
      return t.delay(a, b)
    if (a.isTag("proctype") or a.isTag("itertype")) and kids(a).len >= 4 and
        hasPragma(kid(a, 3), "passive") and not (t.asName > 0 and eqTree(a, b)):
      return t.passiveProctype(a, b)
    if a.isTag("itertype") and kids(a).len >= 4 and hasPragma(kid(a, 3), "closure") and
        not (t.asName > 0 and eqTree(a, b)):
      # a closure iterator type: the wrapper's signature plus its environment
      result = b.isTag("closureTuple") and kids(b).len == 2 and t.passiveProctype(a, kid(b, 0)) and
               kid(b, 1).isTag("ref") and t.sysSym(kid(kid(b, 1), 0), "RootObj")
      if not result: discard t.miss(a, b)
      return result
    if (a.isTag("eq") or a.isTag("neq")) and kids(a).len == 3 and kids(b).len == 3 and
        a.cursorTagId == b.cursorTagId and kid(a, 0).isTag("itertype") and eqTree(kid(a, 0), kid(b, 0)):
      # cps leaves the operand type of a comparison of passive iterator
      # values as written; both are plain function pointers
      return t.ex(kid(a, 1), kid(b, 1)) and t.ex(kid(a, 2), kid(b, 2))
    if a.isTag("methods"):
      # a type's method table names the methods: the vtables pass makes
      # the slots
      return eqTree(a, b) or t.miss(a, b)
    if a.isTag("at") or a.isTag("nil"):
      # a generic instance's arguments name it, and the type of a `nil`
      # is not what anything is called through: both keep the source's type
      inc t.asName
      let ka = kids(a)
      let kb = kids(b)
      result = a.cursorTagId == b.cursorTagId and ka.len == kb.len
      for i in 0 ..< ka.len:
        if result: result = t.ex(ka[i], kb[i])
      dec t.asName
      if not result: discard t.miss(a, b)
      return result
    if a.cursorTagId != b.cursorTagId: return t.miss(a, b)
    let ka = kids(a)
    let kb = kids(b)
    if ka.len != kb.len: return t.miss(a, b)
    result = true
    if a.isTag("dot") or a.isTag("ddot"):
      result = t.ex(ka[0], kb[0])
      for i in 1 ..< ka.len:
        if result: result = eqTree(ka[i], kb[i])
    elif a.isTag("kv"):
      result = eqTree(ka[0], kb[0])
      for i in 1 ..< ka.len:
        if result: result = t.ex(ka[i], kb[i])
    else:
      for i in 0 ..< ka.len:
        if result: result = t.ex(ka[i], kb[i])
  else:
    result = eqTree(a, b)
  if not result: discard t.miss(a, b)

proc coroTemp(t: var TvCps; a, b: Cursor): bool =
  ## A constructed value passed by address gets storage of its own, a frame
  ## field no local has: `(expr (stmts (asgn F V)) (haddr F))`. That the
  ## parameter is passed by address is not checked here.
  let st = kid(b, 0)
  let ad = kid(b, 1)
  result = false
  if st.isTag("stmts") and kids(st).len == 1 and ad.isTag("haddr"):
    let w = kid(st, 0)
    if w.isTag("asgn"):
      let f = t.thisField(kid(w, 0))
      if f != NoSym and t.thisField(kid(ad, 0)) == f and t.owner.getOrDefault(t.qual(f), NoSym) == NoSym:
        t.owner[t.qual(f)] = NoSym
        result = t.ex(a, kid(w, 1))
    elif w.isTag("var") and kids(w).len == 5 and kid(w, 0).kind == SymbolDef:
      let s = kid(w, 0).symId
      if kid(ad, 0).kind == Symbol and kid(ad, 0).symId == s and s notin t.locals:
        result = t.ex(a, kid(w, 4))
  if not result: discard t.miss(a, b)

proc delay0(t: var TvCps; b: Cursor): bool =
  ## `delay()`: this coroutine, resumed after its next suspension point,
  ## `Continuation(fn: R`sK, env: this)`. Where `K` is right is seen at
  ## that suspension point, see `simulate`.
  let k = t.contState(b)
  if k.len == 0: return t.miss(default(Cursor), b) or t.why("`delay()` does not resume this coroutine")
  if t.park.len > 0 and t.park != k:
    return t.why("two `delay()` resume at different states")
  t.park = k
  result = true

proc delay(t: var TvCps; a, b: Cursor): bool =
  ## `delay P(args)`: the callee's coroutine, set up but not run, with nobody
  ## to resume when it ends: `P(args, frame, (nil, nil))` with a fresh frame,
  ## or `P`init(args, (nil, nil))` for a method, or the proc value itself.
  let ka = kids(a)
  let kb = kids(b)
  result = false
  if not isCall(b) or kb.len < 2 or not t.nilCont(kb[^1]): return t.miss(a, b)
  let p = ka[0]
  var d = default(Cursor)
  if p.kind == Symbol: d = t.routineDecl(p.symId)
  if not d.cursorIsNil and isRoutineTag(tag(d)) and kids(d).len >= 9:
    let r = asRoutine(d)
    if not (r.retType.isDot or r.retType.isTag("void")) or hasPragma(r.pragmas, "raises"):
      return t.why("`delay` of a routine with a result")
    if d.isTag("method"):
      if not (kb.len == ka.len + 1 and kb[0].kind == Symbol and
              t.qual(kb[0].symId) == t.helperName(p.symId, "init")):
        return t.miss(a, b)
    else:
      if not (kb.len == ka.len + 2 and kb[0].kind == Symbol and kb[0].symId == p.symId):
        return t.miss(a, b)
      let frame = t.helperName(p.symId, "coro")
      let c = kb[^2]
      var ok = c.isTag("cast") and kid(c, 0).isTag("ptr") and kid(kid(c, 0), 0).kind == Symbol and
               t.qual(kid(kid(c, 0), 0).symId) == frame
      if ok:
        let al = kid(c, 1)
        ok = isCall(al) and t.sysSym(kid(al, 0), "allocFrame") and kids(al).len == 2 and
             kid(al, 1).isTag("sizeof") and kid(kid(al, 1), 0).kind == Symbol and
             t.qual(kid(kid(al, 1), 0).symId) == frame
      if not ok: return t.miss(c, c) or t.why("`delay` does not allocate the callee's frame")
  else:
    # a value of a passive proc type: the `init` wrapper allocates
    if kb.len != ka.len + 1 or not t.ex(p, kb[0]): return t.miss(a, b)
  for i in 1 ..< ka.len:
    if not t.ex(ka[i], kb[i]): return false
  result = true

proc passiveProctype(t: var TvCps; a, b: Cursor): bool =
  ## `(proctype X (params P…) R (pragmas …passive…))` has the wrapper's
  ## signature: `(params P… [(param result (ptr R))] (param caller
  ## Continuation)) Continuation`.
  let ka = kids(a)
  let kb = kids(b)
  # a passive iterator type becomes a proc type
  if not (b.isTag("proctype") and kb.len == ka.len): return t.miss(a, b)
  if not t.ex(ka[0], kb[0]) or not t.ex(ka[3], kb[3]): return false
  let pa = kids(ka[1])
  let pb = kids(kb[1])
  let hasResult = not (ka[2].isDot or ka[2].isTag("void")) or hasPragma(ka[3], "raises")
  let extra = (if hasResult: 2 else: 1)
  if pb.len != pa.len + extra or not t.sysSym(kb[2], "Continuation"): return t.miss(a, b)
  for i in 0 ..< pa.len:
    if not t.ex(pa[i], pb[i]): return false
  let c = pb[^1]
  result = c.isTag("param") and t.sysSym(kid(c, 3), "Continuation")
  if result and hasResult:
    let r = pb[pa.len]
    result = r.isTag("param") and kid(r, 3).isTag("ptr")
  if not result: return t.miss(a, b)

proc contState(t: TvCps; c: Cursor): string =
  ## `(oconstr Continuation (kv fn (cast PT S)) (kv env (cast PTR this)))`:
  ## `S` when it is a state of this coroutine.
  result = ""
  if not (c.isTag("oconstr") and t.sysSym(kid(c, 0), "Continuation")): return
  var fn = default(Cursor)
  var envOk = false
  for kv in kids(c):
    if kv.isTag("kv") and kid(kv, 0).kind == Symbol:
      let name = t.p.baseName(kid(kv, 0).symId)
      let v = kid(kv, 1)
      if name == "fn" and v.isTag("cast") and kid(v, 1).kind == Symbol: fn = kid(v, 1)
      elif name == "env" and v.isTag("cast") and kid(v, 1).kind == Symbol and
          t.p.symName(kid(v, 1).symId) == "`this.0":
        envOk = true
  if envOk and not fn.cursorIsNil and t.states.hasKey(t.qual(fn.symId)): result = t.qual(fn.symId)

proc nilCont(t: TvCps; c: Cursor): bool =
  ## `(oconstr Continuation (kv fn (nil)) (kv env (nil)))`
  result = c.isTag("oconstr") and t.sysSym(kid(c, 0), "Continuation") and kids(c).len == 3
  if result:
    for i in 1 .. 2:
      let kv = kid(c, i)
      if not (kv.isTag("kv") and kid(kv, 1).isTag("nil")): result = false

# ---------------------------------------------------------------- program points

proc index(t: var TvCps; n: Cursor): int =
  result = t.nodes.len
  t.nodes.add n
  t.kidIds.add @[]
  if n.kind == TagLit:
    for k in kids(n):
      let id = t.index(k)
      t.kidIds[result].add id

proc key(pc: Pc): string =
  result = ""
  for f in pc:
    result.add $f.list & ":" & $f.idx & ":" & $f.stop & (if f.loop: "L" elif f.cf: "C" else: "") & "/"

proc startOf(t: TvCps; body: int): Pc = @[Frame(list: body, idx: 0, stop: -1)]

proc unwindTo(t: TvCps; pc: var Pc; lab: SymId): bool =
  ## A forward `jmp`: to the frame whose list declares the label.
  result = false
  while pc.len > 0:
    let ks = t.kidIds[pc[^1].list]
    for i in 0 ..< ks.len:
      let n = t.nodes[ks[i]]
      if n.isTag("lab") and kid(n, 0).kind == SymbolDef and kid(n, 0).symId == lab:
        pc[^1].idx = i + 1
        pc[^1].stop = -1
        return true
    discard pc.pop()

proc stepOutStmt(t: var TvCps; pc: var Pc; id: int; ev: var Ev): bool =
  ## The output's own statement shapes. True when `ev` is filled in or `pc`
  ## moved; false for an ordinary statement.
  let n = t.nodes[id]
  let ks = t.kidIds[pc[^1].list]
  let stop = if pc[^1].stop < 0: ks.len else: pc[^1].stop
  let next = pc[^1].idx    # already advanced past `n`
  result = false
  if n.isTag("result") and kids(n).len == 5 and t.sysSym(kid(n, 3), "Continuation"):
    # the state proc's own result
    return true
  if n.isTag("ret"):
    let v = kid(n, 0)
    if isCall(v) and kids(v).len == 2 and kid(v, 0).kind == Symbol and
        t.states.hasKey(t.qual(kid(v, 0).symId)) and kid(v, 1).kind == Symbol and
        t.p.symName(kid(v, 1).symId) == "`this.0":
      # a transition to another state
      pc = t.startOf(t.states.getOrDefault(t.qual(kid(v, 0).symId)))
      ev.crossed = true
      return true
    if isCall(v) and kids(v).len == 3 and t.sysSym(kid(v, 0), "iterYield"):
      # a passive iterator's `yield`: to the loop, which resumes it
      ev = Ev(kind: EvYield, node: t.kidIds[id][0], pc: pc, crossed: ev.crossed)
      return true
    if v.isTag("oconstr") and t.sysSym(kid(v, 0), "Continuation"):
      # a `suspend`: back to the trampoline, to go on or to park
      ev = Ev(kind: EvResume, node: t.kidIds[id][0], pc: pc, crossed: ev.crossed)
      return true
    ev = Ev(kind: EvStuck, why: "a state returns something other than a transition or the caller",
            node: id, crossed: ev.crossed)
    return true
  if n.isTag("var") and kids(n).len == 5 and kid(n, 0).kind == SymbolDef and
      t.sysSym(kid(n, 3), "Continuation") and next < stop:
    let s = kid(n, 0).symId
    let v = kid(n, 4)
    let r = t.nodes[ks[next]]
    let retsIt = r.isTag("ret") and kid(r, 0).kind == Symbol and kid(r, 0).symId == s
    if isCall(v) and retsIt and t.contState(kids(v)[^1]).len > 0:
      # `var cv = C`init(…, (R`sK, this)); ret cv`: a suspension
      pc[^1].idx = next + 1
      ev = Ev(kind: EvSuspend, node: t.kidIds[id][4], pc: pc, crossed: ev.crossed)
      return true
    if t.baseField(v, "caller.0") and next + 1 < stop:
      # `var tc = this.caller; deallocFrame(this); ret tc`: back to the caller
      let dealloc = r
      let rt = t.nodes[ks[next + 1]]
      if (dealloc.isTag("call") or dealloc.isTag("cmd")) and t.sysSym(kid(dealloc, 0), "deallocFrame") and
          rt.isTag("ret") and kid(rt, 0).kind == Symbol and kid(rt, 0).symId == s:
        pc[^1].idx = next + 2
        ev = Ev(kind: EvExit, node: -1, pc: pc, crossed: ev.crossed)
        return true

proc pragmasOf(t: TvCps; pc: Pc): seq[Cursor] =
  ## The pragmas of the `pragmax` blocks around `pc`.
  result = @[]
  for f in pc:
    let n = t.nodes[f.list]
    if n.isTag("pragmax"): result.add kid(n, 0)

proc samePragmas(t: var TvCps; a, b: Pc): bool =
  let pa = t.pragmasOf(a)
  let pb = t.pragmasOf(b)
  result = pa.len == pb.len
  for i in 0 ..< pa.len:
    if result: result = eqTree(pa[i], pb[i])
  if not result: discard t.why("a statement is not under the pragmas it was under")

proc step(t: var TvCps; pc0: Pc; isOut: bool): Ev =
  ## The next event from `pc0` on.
  var pc = pc0
  result = Ev(kind: EvStuck, why: "")
  var steps = 0
  while true:
    inc steps
    if steps > MaxSteps:
      return Ev(kind: EvStuck, why: "no event within " & $MaxSteps & " steps", crossed: result.crossed)
    if pc.len == 0:
      if isOut: return Ev(kind: EvStuck, why: "a state ends without a transition", crossed: result.crossed)
      return Ev(kind: EvExit, node: -1, pc: pc, crossed: result.crossed)
    let top = pc[^1]
    if top.cf:
      # the expansion of `corofor` in terms of `system.Join`
      case top.idx
      of 0:
        pc[^1].idx = 1
        return Ev(kind: EvCfInit, node: top.list, pc: pc, crossed: result.crossed)
      of 1:
        pc[^1].idx = 2
        return Ev(kind: EvCfSwitch, node: top.list, pc: pc, crossed: result.crossed)
      of 2:
        var done = pc
        discard done.pop()
        var body = pc
        body[^1].idx = 3
        body.add Frame(list: top.list, idx: 1, stop: 2)
        return Ev(kind: EvBranch, node: top.list, cfTest: true, alts: @[done, body],
                  labels: @[default(Cursor), default(Cursor)], crossed: result.crossed)
      else:
        pc[^1].idx = 1
        continue
    let ks = t.kidIds[top.list]
    let stop = if top.stop < 0: ks.len else: top.stop
    if top.idx >= stop:
      if top.loop: pc[^1].idx = 0
      else: discard pc.pop()
      continue
    let id = ks[top.idx]
    let n = t.nodes[id]
    inc pc[^1].idx
    if n.kind != TagLit: continue
    let tg = tag(n)
    case tg
    of "stmts", "scope", "always":
      # `always` only marks a copy of a `finally` section
      pc.add Frame(list: id, idx: 0, stop: -1)
    of "pragmax":
      # `(pragmax (pragmas …) (stmts …))`: see `pragmasOf`
      pc.add Frame(list: id, idx: 1, stop: 2)
    of "loop":
      pc.add Frame(list: id, idx: 0, stop: -1, loop: true)
    of "corofor":
      if isOut: return Ev(kind: EvStuck, why: "a `corofor` is left in a coroutine", node: id,
                          crossed: result.crossed)
      pc.add Frame(list: id, idx: 0, stop: -1, cf: true)
    of "lab":
      discard
    of "jmp":
      let l = kid(n, 0)
      if l.kind != Symbol or not t.unwindTo(pc, l.symId):
        return Ev(kind: EvStuck, why: "a jump to a label that is not in scope", node: id,
                  crossed: result.crossed)
    of "continue":
      while pc.len > 0 and not (pc[^1].loop or pc[^1].cf): discard pc.pop()
      if pc.len == 0:
        return Ev(kind: EvStuck, why: "`continue` outside a loop", node: id, crossed: result.crossed)
      pc[^1].idx = (if pc[^1].cf: 1 else: 0)
    of "ite":
      var a = pc
      a.add Frame(list: id, idx: 1, stop: 2)
      var b = pc
      b.add Frame(list: id, idx: 2, stop: 3)
      return Ev(kind: EvBranch, node: t.kidIds[id][0], alts: @[a, b],
                labels: @[default(Cursor), default(Cursor)], crossed: result.crossed)
    of "case":
      # `(case X (of (ranges …) BODY)… [(else BODY)])`; no `else` and no
      # matching range: on after the `case`
      var ev = Ev(kind: EvBranch, node: t.kidIds[id][0], crossed: result.crossed)
      var hasElse = false
      let ks = t.kidIds[id]
      for i in 1 ..< ks.len:
        let b = t.nodes[ks[i]]
        var alt = pc
        if b.isTag("of"):
          alt.add Frame(list: ks[i], idx: 1, stop: 2)
          ev.labels.add kid(b, 0)
        else:
          alt.add Frame(list: ks[i], idx: 0, stop: 1)
          ev.labels.add default(Cursor)
          hasElse = true
        ev.alts.add alt
      if not hasElse:
        ev.alts.add pc
        ev.labels.add default(Cursor)
      return ev
    else:
      if isOut:
        var ev = Ev(kind: EvStuck, crossed: result.crossed)
        if t.stepOutStmt(pc, id, ev):
          if ev.kind != EvStuck or ev.why.len > 0: return ev
          result.crossed = ev.crossed
          continue
      elif tg == "ret" or tg == "raise":
        # after the eraiser a `raise` only leaves with its code
        return Ev(kind: EvExit, node: t.kidIds[id][0], pc: pc, crossed: result.crossed,
                  isRaise: tg == "raise")
      return Ev(kind: EvStmt, node: id, pc: pc, crossed: result.crossed)

# ---------------------------------------------------------------- simulation

proc isDecl(n: Cursor): bool =
  (n.isTag("var") or n.isTag("let") or n.isTag("cursor")) and kids(n).len == 5 and
    kid(n, 0).kind == SymbolDef

proc stmt(t: var TvCps; a, b: Cursor): bool =
  ## Input statement `a` against output statement `b`.
  if a.isDecl:
    let s = kid(a, 0).symId
    if b.isDecl and kid(b, 0).symId == s:
      # stays a local of this state
      if t.field.hasKey(s): return t.why("a local is both a frame field and a local of a state")
      t.kept.incl s
      t.d.incl s
      let ka = kids(a)
      let kb = kids(b)
      for i in 1 .. 3:
        if not t.ex(ka[i], kb[i]): return false
      return t.ex(ka[4], kb[4])
    if b.isTag("asgn") and t.thisField(kid(b, 0)) != NoSym:
      # lives in the frame
      return t.bindField(s, t.thisField(kid(b, 0))) and t.ex(kid(a, 4), kid(b, 1))
    return t.miss(a, b)
  if a.isTag("result") and kids(a).len == 5:
    # `result`'s initial value goes into the result slot
    return b.isTag("asgn") and t.isResultSlot(kid(b, 0)) and t.ex(kid(a, 4), kid(b, 1))
  result = t.ex(a, b)

proc suspension(t: var TvCps; a: Cursor; call: Cursor; nextIn: var Pc; nextOut: var Pc): bool =
  ## Input passive call statement `a` against the output's
  ## `C`init(args, [addr slot], (R`sK, this))`.
  let ic = t.passiveCallOf(a)
  let ka = kids(ic)
  let kb = kids(call)
  let target = if a.isDecl: kid(a, 0) elif a.isTag("asgn"): kid(a, 0) else: default(Cursor)
  let extra = (if target.cursorIsNil: 1 else: 2)
  if kb.len != ka.len + extra: return t.why("a passive call has the wrong arguments")
  let callee = ka[0]
  if callee.kind == Symbol and t.isPassiveRoutine(callee.symId):
    if not (kb[0].kind == Symbol and t.qual(kb[0].symId) == t.helperName(callee.symId, "init")):
      return t.why("a passive call does not go to its callee's `init` wrapper")
  elif not t.ex(callee, kb[0]): return false
  for i in 1 ..< ka.len:
    if not t.ex(ka[i], kb[i]): return false
  if not target.cursorIsNil:
    let slot = kb[ka.len]
    if not slot.isTag("addr"): return t.why("a passive call's result has no slot")
    if a.isDecl:
      let f = t.thisField(kid(slot, 0))
      if f == NoSym: return t.why("a local set by a passive call is not in the frame")
      if not t.bindField(target.symId, f): return false
    elif not t.ex(target, kid(slot, 0)):
      return false
  let k = t.contState(kb[^1])
  if k.len == 0: return t.why("a passive call does not continue in a state of its coroutine")
  if t.park.len > 0 and t.park != k:
    return t.why("a `delay()` does not resume after the next suspension point")
  nextOut = t.startOf(t.states.getOrDefault(k))
  result = true

proc cellOf(cf: Cursor): Cursor =
  ## `(corofor (call ITER args… (haddr v) (haddr cell)) BODY)`: `cell`
  let c = kid(cf, 0)
  result = kids(c)[^1]
  if result.isTag("haddr") or result.isTag("addr"): result = kid(result, 0)

proc iterOp(t: var TvCps; cf, b: Cursor; op: string): bool =
  ## `(call op (addr CELL) …)` on the loop's `Join` cell
  result = isCall(b) and kids(b).len >= 2 and t.sysSym(kid(b, 0), op) and
           (kid(b, 1).isTag("addr") or kid(b, 1).isTag("haddr")) and t.ex(cellOf(cf), kid(kid(b, 1), 0))

proc cfInit(t: var TvCps; cf, b: Cursor): bool =
  ## `attach(addr cell, ITER`init(args…, addr v, (nil, nil)))` for the
  ## input's `(call ITER args… (haddr v) (haddr cell))`
  let ic = kid(cf, 0)
  let ka = kids(ic)
  result = false
  if not (isCall(b) and kids(b).len == 3 and t.sysSym(kid(b, 0), "attach")): return
  let cell = kid(b, 1)
  if not ((cell.isTag("haddr") or cell.isTag("addr")) and t.ex(cellOf(cf), kid(cell, 0))): return
  let c = kid(b, 2)
  let kc = kids(c)
  if not (isCall(c) and kc.len == ka.len and t.nilCont(kc[^1])): return
  let it = ka[0]
  if it.kind == Symbol and t.isPassiveRoutine(it.symId):
    if not (kc[0].kind == Symbol and t.qual(kc[0].symId) == t.helperName(it.symId, "init")): return
  elif not t.ex(it, kc[0]): return
  for i in 1 ..< ka.len - 1:
    if not t.ex(ka[i], kc[i]): return
  result = true

proc simulate(t: var TvCps; startIn, startOut: Pc): bool =
  var work: seq[Pair] = @[Pair(a: startIn, b: startOut, d: initHashSet[SymId](), park: "")]
  var seen = initHashSet[string]()
  while work.len > 0:
    let w = work.pop()
    var k = key(w.a) & "|" & key(w.b) & "|" & w.park & "|"
    for s in w.d: k.add $int(s) & ","
    if seen.containsOrIncl(k): continue
    t.d = w.d
    t.park = w.park
    let ea = t.step(w.a, false)
    let eb = t.step(w.b, true)
    if eb.crossed: t.d = initHashSet[SymId]()
    inc t.events
    if ea.kind == EvStuck:
      t.fail = (t.nodes[max(ea.node, 0)], default(Cursor))
      return t.why("cannot follow the input: " & ea.why)
    if eb.kind == EvStuck:
      t.fail = (default(Cursor), t.nodes[max(eb.node, 0)])
      return t.why(eb.why)
    if ea.kind in {EvStmt, EvBranch, EvCfInit, EvCfSwitch} and
        eb.kind in {EvStmt, EvBranch, EvSuspend, EvResume, EvYield} and
        not t.samePragmas(ea.pc, eb.pc):
      return false
    let an = if ea.node >= 0: t.nodes[ea.node] else: default(Cursor)
    let bn = if eb.node >= 0: t.nodes[eb.node] else: default(Cursor)
    case ea.kind
    of EvStmt:
      let a = an
      if not t.passiveCallOf(a).cursorIsNil:
        if eb.kind != EvSuspend:
          return t.miss(a, bn) or
                 t.why("a passive call does not suspend")
        var nextOut: Pc = @[]
        var nextIn = ea.pc
        if not t.suspension(a, bn, nextIn, nextOut):
          return t.miss(a, bn)
        # a pending `delay()` stays pending: only `suspend` parks
        work.add Pair(a: nextIn, b: nextOut, d: initHashSet[SymId](), park: t.park)
      elif a.isTag("yld"):
        # `this.res[] = v` unless the value is in place already, then to
        # the loop, resuming at the next state
        var eb = eb
        var bn = bn
        let v = kid(a, 0)
        if not (v.isDot or (v.kind == Symbol and v.symId == t.resultSym)):
          if not (eb.kind == EvStmt and bn.isTag("asgn") and t.isResultSlot(kid(bn, 0)) and t.ex(v, kid(bn, 1))):
            return t.miss(a, bn) or t.why("a `yield` does not store its value in the result slot")
          eb = t.step(eb.pc, true)
          bn = if eb.node >= 0: t.nodes[eb.node] else: default(Cursor)
        if eb.kind != EvYield or not t.baseField(kid(bn, 1), "caller.0"):
          return t.miss(a, bn) or t.why("a `yield` does not hand control to the loop")
        let k = t.contState(kid(bn, 2))
        if k.len == 0 or (t.park.len > 0 and t.park != k):
          return t.miss(a, bn) or t.why("a `yield` does not resume after itself")
        work.add Pair(a: ea.pc, b: t.startOf(t.states.getOrDefault(k)), d: initHashSet[SymId](), park: t.park)
      elif a.isTag("suspend"):
        # parks after a `delay()`: whoever holds that continuation resumes
        # at its state; else hands the next state to the trampoline
        if eb.kind != EvResume: return t.miss(a, bn) or t.why("a `suspend` does not suspend")
        var next = ""
        if t.park.len > 0:
          if not (kid(bn, 0).kind == Symbol and kids(bn).len == 3 and kid(kid(bn, 1), 1).isTag("nil") and
                  t.contState(bn).len == 0):
            return t.miss(a, bn) or t.why("a `suspend` after `delay()` does not park")
          let env = kid(kid(bn, 2), 1)
          if not (env.isTag("cast") and kid(env, 1).kind == Symbol and t.p.symName(kid(env, 1).symId) == "`this.0"):
            return t.miss(a, bn) or t.why("a `suspend` after `delay()` does not park")
          next = t.park
        else:
          next = t.contState(bn)
          if next.len == 0: return t.miss(a, bn) or t.why("a `suspend` does not continue in a state of its coroutine")
        work.add Pair(a: ea.pc, b: t.startOf(t.states.getOrDefault(next)), d: initHashSet[SymId](), park: "")
      elif eb.kind == EvStmt and t.stmt(a, bn):
        work.add Pair(a: ea.pc, b: eb.pc, d: t.d, park: t.park)
      elif a.isDecl and kid(a, 4).isDot:
        # a declaration without a value emits nothing for a frame field
        t.fail = (default(Cursor), default(Cursor))
        t.failWhy = ""
        work.add Pair(a: ea.pc, b: w.b, d: w.d, park: w.park)
      elif a.isTag("result") and kid(a, 4).isDot:
        t.fail = (default(Cursor), default(Cursor))
        t.failWhy = ""
        work.add Pair(a: ea.pc, b: w.b, d: w.d, park: w.park)
      else:
        return t.miss(a, bn)
    of EvBranch:
      if eb.kind != EvBranch or ea.alts.len != eb.alts.len:
        return t.miss(an, bn)
      if ea.cfTest:
        if not t.iterOp(an, bn, "iterFinished"):
          return t.miss(an, bn) or t.why("the loop over a passive iterator does not stop when it finished")
      elif not t.ex(an, bn): return false
      for i in 0 ..< ea.alts.len:
        let la = ea.labels[i]
        let lb = eb.labels[i]
        if la.cursorIsNil != lb.cursorIsNil or (not la.cursorIsNil and not eqTree(la, lb)):
          return t.miss(la, lb) or t.why("a `case` has other branches")
        work.add Pair(a: ea.alts[i], b: eb.alts[i], d: t.d, park: t.park)
    of EvExit:
      # `ret result` and `ret .` hand the slot back as it is, `ret v`
      # writes `v` into it first
      var eb = eb
      if ea.node >= 0:
        let v = an
        if not (v.isDot or (v.kind == Symbol and v.symId == t.resultSym)):
          # a bare code raised from a routine with a value sets the code half
          var v = v
          var codeOnly = ea.isRaise and t.resultIsTuple and not v.isTag("tupconstr")
          if t.resultIsTuple and v.isTag("tupconstr") and kids(v).len == 3:
            # `(code, result[1])` keeps the value half: only the code is set
            let keep = kid(v, 2)
            if keep.isTag("tupat") and kid(keep, 0).kind == Symbol and kid(keep, 0).symId == t.resultSym and
                kid(keep, 1).kind == IntLit and kid(keep, 1).intVal == 1:
              v = kid(v, 1)
              codeOnly = true
          let lhs = if eb.kind == EvStmt and bn.isTag("asgn"): kid(bn, 0) else: default(Cursor)
          let slotOk = not lhs.cursorIsNil and
            (if codeOnly: lhs.isTag("tupat") and t.isResultSlot(kid(lhs, 0)) and kid(lhs, 1).kind == IntLit and
                          kid(lhs, 1).intVal == 0
             else: t.isResultSlot(lhs))
          if not (slotOk and t.ex(v, kid(bn, 1))):
            return t.miss(v, bn) or t.why("a `return` does not store its value in the result slot")
          eb = t.step(eb.pc, true)
      if eb.kind != EvExit:
        return t.miss(default(Cursor), bn) or
               t.why("the routine ends but its coroutine does not return to the caller")
    of EvCfInit:
      if eb.kind != EvStmt or not t.cfInit(an, bn):
        return t.miss(an, bn) or t.why("the loop does not set up its passive iterator")
      work.add Pair(a: ea.pc, b: eb.pc, d: t.d, park: t.park)
    of EvCfSwitch:
      # the iterator runs to its next `yield` or its end, then the loop
      # goes on in its own next state
      if eb.kind != EvSuspend or not isCall(bn) or kids(bn).len != 3 or
          not t.iterOp(an, bn, "iterSwitch"):
        return t.miss(an, bn) or t.why("the loop does not switch to its passive iterator")
      let k = t.contState(kid(bn, 2))
      if k.len == 0 or (t.park.len > 0 and t.park != k):
        return t.miss(an, bn) or t.why("the loop does not go on after its passive iterator ran")
      work.add Pair(a: ea.pc, b: t.startOf(t.states.getOrDefault(k)), d: initHashSet[SymId](), park: t.park)
    else:
      return t.why("unexpected event")
  result = true

# ---------------------------------------------------------------- coroutines

proc collectLocals(t: var TvCps; n: Cursor) =
  if n.kind != TagLit or isRoutineTag(tag(n)): return
  if tag(n) in ["var", "let", "cursor", "param", "result"] and kids(n).len >= 4 and
      kid(n, 0).kind == SymbolDef:
    t.locals.incl kid(n, 0).symId
    t.localType[kid(n, 0).symId] = kid(n, 3)
    if n.isTag("result"):
      # the eraiser widens the declaration, not the routine's header
      t.resultSym = kid(n, 0).symId
      t.resultIsTuple = kid(n, 3).isTag("tuple")
  for x in kids(n): t.collectLocals(x)

proc initWrapper(t: var TvCps; r: Routine; pa: seq[Cursor]; hasResult: bool): bool =
  ## `R`init(params…, [result], caller) = R(params…, cast[ptr R`coro](
  ## allocFrame(sizeof R`coro)), [result], caller)`
  let w = t.helpers.getOrDefault(t.helperName(r.name, "init"))
  if w.cursorIsNil: return t.why("the `init` wrapper is missing")
  let wr = asRoutine(w)
  let pw = kids(wr.params)
  let extra = (if hasResult: 2 else: 1)
  if pw.len != pa.len + extra or not t.sysSym(wr.retType, "Continuation"):
    return t.why("the `init` wrapper does not have the coroutine's signature")
  for j in 0 ..< pa.len:
    if not t.ex(pa[j], pw[j]): return false
  let names = (if hasResult: @["`result.0", "`caller.0"] else: @["`caller.0"])
  for j in 0 ..< extra:
    let q = pw[pa.len + j]
    if not (q.isTag("param") and t.p.symName(kid(q, 0).symId) == names[j]):
      return t.why("the `init` wrapper does not have the coroutine's signature")
  let wb = flatKids(wr.body)
  let c = if wb.len == 1 and wb[0].isTag("ret"): kid(wb[0], 0) else: default(Cursor)
  if c.cursorIsNil or not (c.isTag("proccall") or c.isTag("call")) or kids(c).len != pa.len + extra + 2 or
      kid(c, 0).kind != Symbol or kid(c, 0).symId != r.name:
    return t.why("the `init` wrapper does not call the coroutine's entry")
  let kc = kids(c)
  for j in 0 ..< pa.len:
    if not (kc[j+1].kind == Symbol and kid(pa[j], 0).kind == SymbolDef and kc[j+1].symId == kid(pa[j], 0).symId):
      return t.why("the `init` wrapper does not pass its parameters on")
  let frame = t.helperName(r.name, "coro")
  let a = kc[pa.len + 1]
  var ok = a.isTag("cast") and kid(a, 0).isTag("ptr") and kid(kid(a, 0), 0).kind == Symbol and
           t.qual(kid(kid(a, 0), 0).symId) == frame
  if ok:
    let al = kid(a, 1)
    ok = isCall(al) and t.sysSym(kid(al, 0), "allocFrame") and kids(al).len == 2 and
         kid(al, 1).isTag("sizeof") and kid(kid(al, 1), 0).kind == Symbol and
         t.qual(kid(kid(al, 1), 0).symId) == frame
  if not ok: return t.why("the `init` wrapper does not allocate the frame")
  for j in 0 ..< extra:
    let v = kc[pa.len + 2 + j]
    if not (v.kind == Symbol and t.p.symName(v.symId) == names[j]):
      return t.why("the `init` wrapper does not pass its result slot and caller on")
  result = true

proc coroutine(t: var TvCps; x, entry: Cursor): bool =
  let r = asRoutine(x)
  t.routine = t.p.baseName(r.name)
  t.nodes = @[]
  t.kidIds = @[]
  t.states = initTable[string, int]()
  t.locals = initHashSet[SymId]()
  t.localType = initTable[SymId, Cursor]()
  t.field = initTable[SymId, string]()
  t.owner = initTable[string, SymId]()
  t.kept = initHashSet[SymId]()
  t.fieldType = initTable[string, Cursor]()
  t.resultSym = NoSym
  t.self = r.name
  t.resultIsTuple = false
  # the frame type
  let frame = t.helpers.getOrDefault(t.helperName(r.name, "coro"))
  if frame.cursorIsNil or kids(frame).len < 5 or not kid(frame, 4).isTag("object"):
    return t.why("the frame type is missing")
  for f in kids(kid(frame, 4)):
    if f.isTag("fld") and kid(f, 0).kind == SymbolDef:
      t.fieldType[t.qual(kid(f, 0).symId)] = kid(f, 3)
  # the state procs, numbered with gaps
  let hs = t.helpers
  for name, h in hs:
    if isRoutineTag(tag(h)) and kids(h).len >= 9 and t.isHelperOf(kid(h, 0).symId, r.name) and
        name != t.helperName(r.name, "init"):
      t.states[name] = t.index(kid(h, 8))
  if t.states.len == 0: return t.why("the coroutine has no states")
  t.ty.register(x)
  t.ty.register(entry)
  t.collectLocals(r.params)
  t.collectLocals(r.body)
  # params are fields of the frame, so are their uses everywhere
  let hasResult = not (r.retType.isDot or r.retType.isTag("void")) or hasPragma(r.pragmas, "raises")
  let er = asRoutine(entry)
  let pa = kids(r.params)
  let pb = kids(er.params)
  if pb.len != pa.len + (if hasResult: 3 else: 2) or not t.sysSym(er.retType, "Continuation"):
    return t.miss(r.params, er.params) or t.why("the entry proc does not have the coroutine signature")
  for j in 0 ..< pa.len:
    if not t.ex(pa[j], pb[j]): return false
  # entry: fill the frame, then continue at s0
  let eb = flatKids(er.body)
  if eb.len != 3 or not eb[0].isTag("asgn") or not kid(eb[0], 1).isTag("oconstr") or
      not kid(eb[0], 0).isTag("deref") or kid(kid(eb[0], 0), 0).kind != Symbol or
      t.p.symName(kid(kid(eb[0], 0), 0).symId) != "`this.0" or kid(kid(eb[0], 1), 0).kind != Symbol or
      t.qual(kid(kid(eb[0], 1), 0).symId) != t.helperName(r.name, "coro"):
    return t.why("the entry proc does not fill the frame")
  var given = initHashSet[SymId]()
  var links = 0
  for kv in kids(kid(eb[0], 1)):
    if kv.isTag("kv") and kid(kv, 0).kind == Symbol:
      let f = kid(kv, 0).symId
      let v = kid(kv, 1)
      let name = t.p.symName(f)
      if v.kind == Symbol and v.symId in t.locals and t.fieldType.hasKey(t.qual(f)):
        if not t.bindField(v.symId, f): return false
        given.incl v.symId
      elif name in ["`result.0", "caller.0"]:
        # where the result goes and who runs next: the entry's own
        let param = if name == "caller.0": "`caller.0" else: name
        if not (v.kind == Symbol and t.p.symName(v.symId) == param):
          return t.why("the entry proc does not keep its " & param & " in the frame")
        inc links
      else:
        # what the other fields start with cannot be seen: a local is
        # written before it is read (nimony proves that), and the
        # `CoroutineBase` fields are the caller's and are checked where
        # they are used
        discard
  if links != (if hasResult: 2 else: 1):
    return t.why("the entry proc does not keep its result slot and caller in the frame")
  for p in pa:
    if kid(p, 0).kind == SymbolDef and kid(p, 0).symId notin given:
      return t.why("the parameter `" & t.p.baseName(kid(p, 0).symId) & "` is not copied into the frame")
  let s0 = t.contState(kid(eb[2], 0))
  if not eb[2].isTag("ret") or s0 != t.helperName(r.name, "s0"):
    return t.why("the entry proc does not continue at the first state")
  if not t.initWrapper(r, pa, hasResult): return false
  let body = t.index(r.body)
  result = t.simulate(t.startOf(body), t.startOf(t.states.getOrDefault(s0)))
  if result: inc t.coroutines

# ---------------------------------------------------------------- normal code

proc list(t: var TvCps; xs, ys: seq[Cursor]): bool
proc normalStmt(t: var TvCps; x: Cursor; ys: seq[Cursor]; j: var int): bool

proc normalEx(t: var TvCps; a, b: Cursor): bool =
  ## `ex` outside of coroutines, statement lists matched by `list`.
  if a.kind == TagLit and b.kind == TagLit and (a.isTag("stmts") or a.isTag("scope")) and
      a.cursorTagId == b.cursorTagId:
    return t.list(flatKids(a), flatKids(b))
  if a.kind == TagLit and b.kind == TagLit and a.cursorTagId == b.cursorTagId and
      not a.isTag("proctype") and not a.isTag("itertype"):
    let ka = kids(a)
    let kb = kids(b)
    if ka.len != kb.len: return t.miss(a, b)
    var hasList = false
    for k in ka:
      if k.isTag("stmts") or k.isTag("scope"): hasList = true
    if hasList:
      for i in 0 ..< ka.len:
        if not t.normalEx(ka[i], kb[i]): return false
      return true
  result = t.ex(a, b)

proc list(t: var TvCps; xs, ys: seq[Cursor]): bool =
  var j = 0
  result = true
  for x in xs:
    if j >= ys.len: return t.miss(x, default(Cursor))
    if not t.normalStmt(x, ys, j): return false
  if j != ys.len: result = t.miss(default(Cursor), ys[j])

proc driven(t: var TvCps; x, ic: Cursor; ys: seq[Cursor]; j: var int): bool =
  ## A passive call from normal code: `[var v . . T .] var cv = C`init(args,
  ## [addr v], (nil, nil)); complete(cv)`.
  let target = if x.isDecl: kid(x, 0) elif x.isTag("asgn"): kid(x, 0) else: default(Cursor)
  if x.isDecl:
    let y = ys[j]
    if not (y.isDecl and kid(y, 0).symId == kid(x, 0).symId and kid(y, 4).isDot):
      return t.miss(x, y)
    for i in 1 .. 3:
      if not t.ex(kid(x, i), kid(y, i)): return false
    inc j
  if j + 1 >= ys.len: return t.miss(x, default(Cursor))
  let d = ys[j]
  let c = ys[j+1]
  if not (d.isTag("var") and kids(d).len == 5 and kid(d, 0).kind == SymbolDef and
          t.sysSym(kid(d, 3), "Continuation") and isCall(kid(d, 4))):
    return t.miss(x, d) or t.why("a passive call from normal code is not driven")
  if not ((c.isTag("call") or c.isTag("cmd")) and t.sysSym(kid(c, 0), "complete") and
          kid(c, 1).kind == Symbol and kid(c, 1).symId == kid(d, 0).symId):
    return t.miss(x, c) or t.why("a passive call from normal code is not run to completion")
  let call = kid(d, 4)
  let ka = kids(ic)
  let kb = kids(call)
  let extra = (if target.cursorIsNil: 1 else: 2)
  if kb.len != ka.len + extra or not t.nilCont(kb[^1]): return t.miss(ic, call)
  let callee = ka[0]
  if callee.kind == Symbol and t.isPassiveRoutine(callee.symId):
    if not (kb[0].kind == Symbol and t.qual(kb[0].symId) == t.helperName(callee.symId, "init")):
      return t.miss(ic, call)
  elif not t.ex(callee, kb[0]): return false
  for i in 1 ..< ka.len:
    if not t.ex(ka[i], kb[i]): return false
  if not target.cursorIsNil:
    let slot = kb[ka.len]
    let ok = slot.isTag("addr") and
      (if target.kind == SymbolDef: kid(slot, 0).kind == Symbol and kid(slot, 0).symId == target.symId
       else: t.ex(target, kid(slot, 0)))
    if not ok: return t.miss(target, slot)
  j += 2
  inc t.passiveCalls
  result = true

proc normalCorofor(t: var TvCps; x: Cursor; ys: seq[Cursor]; j: var int): bool =
  ## `attach(addr cell, ITER`init(…)); (loop (scope (ite (not iterNext(addr
  ## cell)) (stmts (jmp E)) .) BODY (continue .))); (lab :E)`
  result = false
  if j + 2 >= ys.len: return t.miss(x, default(Cursor))
  if not t.cfInit(x, ys[j]): return t.miss(x, ys[j]) or t.why("the loop does not set up its passive iterator")
  let lp = ys[j+1]
  let lab = ys[j+2]
  let sc = if lp.isTag("loop") and kids(lp).len == 1: kid(lp, 0) else: default(Cursor)
  if sc.cursorIsNil or not sc.isTag("scope") or kids(sc).len != 3 or not lab.isTag("lab"):
    return t.miss(x, lp)
  let test = kid(sc, 0)
  let cont = kid(sc, 2)
  var ok = test.isTag("ite") and kid(test, 0).isTag("not") and t.iterOp(x, kid(kid(test, 0), 0), "iterNext") and
           kid(test, 2).isDot and cont.isTag("continue")
  if ok:
    let th = flatKids(kid(test, 1))
    ok = th.len == 1 and th[0].isTag("jmp") and kid(th[0], 0).kind == Symbol and
         kid(lab, 0).kind == SymbolDef and kid(th[0], 0).symId == kid(lab, 0).symId
  if not ok: return t.miss(x, lp) or t.why("the loop over a passive iterator does not stop when it finished")
  if not t.normalEx(kid(x, 1), kid(sc, 1)): return false
  j += 3
  result = true

proc normalStmt(t: var TvCps; x: Cursor; ys: seq[Cursor]; j: var int): bool =
  let y = ys[j]
  if x.isTag("template") or x.isTag("macro"):
    # never compiled: nothing of them reaches the code
    inc j
    return true
  if x.kind == TagLit and isRoutineTag(tag(x)) and kids(x).len >= 9:
    let r = asRoutine(x)
    if y.kind != TagLit or kids(y).len < 9 or kid(y, 0).kind != SymbolDef or kid(y, 0).symId != r.name:
      return t.miss(x, y)
    inc j
    if hasPragma(r.pragmas, "passive"):
      if r.typevars.isTag("typevars") or r.body.isDot:
        # never compiled, or nothing to transform
        return true
      let saved = t.routine
      result = t.coroutine(x, y)
      if result: t.routine = saved
      return result
    # a generic routine is never compiled: only its instances are
    if r.typevars.isTag("typevars"): return true
    # an ordinary routine: its header may mention passive proc types
    let saved = t.routine
    t.routine = t.p.baseName(r.name)
    t.resultSym = NoSym
    t.locals = initHashSet[SymId]()
    t.states = initTable[string, int]()   # no `delay()` outside of coroutines
    t.park = ""
    t.ty.register(x)
    t.ty.register(y)
    let ka = kids(x)
    let kb = kids(y)
    for i in 1 .. 7:
      if not t.ex(ka[i], kb[i]): return false
    result = t.normalEx(ka[8], kb[8])
    if result: t.routine = saved
    return result
  if x.isTag("corofor"):
    return t.normalCorofor(x, ys, j)
  let ic = t.passiveCallOf(x)
  if not ic.cursorIsNil:
    return t.driven(x, ic, ys, j)
  result = t.normalEx(x, y)
  inc j

# ---------------------------------------------------------------- driver

proc preload*(t: var TvCps; inputFile: string) =
  let a = t.p.loadFile(inputFile)
  t.modules[inputFile] = a
  let suffix = suffixOf(inputFile)
  for d in flatKids(a):
    if d.kind == TagLit and isRoutineTag(tag(d)) and kid(d, 0).kind == SymbolDef:
      var n = t.p.symName(kid(d, 0).symId)
      if n.endsWith('.'): n.add suffix
      t.extern[n] = d

proc report(t: var TvCps; where: Cursor) =
  t.err where, "the output does not do what the input does" &
    (if t.failWhy.len > 0: ": " & t.failWhy else: "") & "\n  input:  " &
    show(t.fail[0]) & "\n  output: " & show(t.fail[1])

proc checkModule*(t: var TvCps; inputFile, outputFile: string) =
  t.module = outputFile
  t.suffix = suffixOf(outputFile)
  t.isSystem = t.suffix == t.p.systemSuffix
  let a = if t.modules.hasKey(inputFile): t.modules.getOrDefault(inputFile)
          else: t.p.loadFile(inputFile)
  let b = t.p.loadFile(outputFile)
  t.routineDecls = initTable[SymId, Cursor]()
  for d in flatKids(a):
    if d.kind == TagLit and isRoutineTag(tag(d)) and kids(d).len >= 9 and kid(d, 0).kind == SymbolDef:
      t.routineDecls[kid(d, 0).symId] = d
  t.ty.register(a)
  t.ty.register(b)
  # the helpers of every coroutine leave the positional comparison
  var coros: seq[SymId] = @[]
  for d in flatKids(a):
    if d.kind == TagLit and isRoutineTag(tag(d)) and kids(d).len >= 9 and
        hasPragma(asRoutine(d).pragmas, "passive"):
      coros.add kid(d, 0).symId
  t.helpers = initTable[string, Cursor]()
  var ys: seq[Cursor] = @[]
  for y in flatKids(b):
    var isHelper = false
    if y.kind == TagLit and (isRoutineTag(tag(y)) or y.isTag("type")) and kid(y, 0).kind == SymbolDef:
      for r in coros:
        if t.isHelperOf(kid(y, 0).symId, r):
          isHelper = true
          break
    if isHelper: t.helpers[t.qual(kid(y, 0).symId)] = y
    else: ys.add y
  let xs = flatKids(a)
  var j = 0
  for x in xs:
    t.fail = (default(Cursor), default(Cursor))
    t.failWhy = ""
    t.routine = ""
    t.locals = initHashSet[SymId]()
    t.resultSym = NoSym
    if j >= ys.len:
      t.fail = (x, default(Cursor))
      t.report(x)
      return
    let start = j
    if not t.normalStmt(x, ys, j):
      t.report(if t.fail[1].cursorIsNil: x else: t.fail[1])
      if isRoutineTag(tag(x)) and isRoutineTag(tag(ys[start])): j = start + 1
      else: return
  if j != ys.len:
    t.routine = ""
    t.fail = (default(Cursor), ys[j])
    t.failWhy = "the output has statements the input does not account for"
    t.report(ys[j])
