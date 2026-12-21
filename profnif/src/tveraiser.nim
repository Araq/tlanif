#
#           profnif — translation validation of hexer's eraiser
#        (c) Copyright 2026 Andreas Rumpf
#
#    See the file "license.txt", included in this distribution.
#

## Checks one run of the eraiser: its input (`<m>.lambdalift.nif`) and its
## output (`<m>.eraiser.nif`). No hints.
##
## **Erasure** for the value half. A raising call becomes a temp of type
## `(tuple ErrorCode T)` and a check in front of its statement, and the call
## is `tmp[1]` where it stood. A local initialized by a raising call, and
## `result` in a `.raises` routine, hold the success tuple, so every use of
## them is `x[1]`. `result[0] = Success` follows `result`'s declaration.
##
## **Exception semantics** for the control half. The checker builds its
## own stack of `try` frames from the *input* and derives what every way out
## must do in the output: a raise (written, or a failing call's check)
## assigns the code to the catching `except`'s binding, runs every `finally`
## it leaves (innermost first, with the error in flight saved around them)
## and jumps to the handler, or leaves the routine with the code. `ret` and
## `jmp` run the `finally` bodies of the `try` regions they leave. A
## `finally` copy is checked against the input's `finally` body, with the
## locals and labels it declares renamed, under the frames outside its `try`.
##
## **Order.** A hoisted raising call now runs before the rest of its
## statement, so nothing that comes before it in evaluation order may be a
## call, and it may not come from a part that runs conditionally or
## repeatedly: a loop condition, the right operand of `and`/`or`, a branch.

import std / [tables, sets, assertions, os, strutils]
import ir, typer, tvdup

const NoSym = SymId(0)

type
  FrameKind = enum
    TryBody      ## the body of a `try`; it catches when `handler` is set
    TryHandler   ## an `except` body: a raise leaves it but owes the `finally`
    FinCopy      ## a copy of a `finally`: declares labels and nothing else

  Frame = object
    kind: FrameKind
    handler: SymId          ## TryBody: the output's label of the handler
    excVar: SymId           ## TryBody: the variable raise sites assign to
    reraise: SymId          ## TryHandler: what a bare `raise` raises again
    fin: Cursor             ## the input's `finally` body, nil if none
    labels: HashSet[SymId]  ## the input labels declared in the region
    outLabels: HashSet[SymId] ## FinCopy: the output labels the copy declares

  Pending = object
    sym: SymId              ## a hoisted temp
    init: Cursor            ## the raising call it holds (output)
    done: bool

  CodeKind = enum
    InputExpr               ## an input expression, matched by `ex`
    OutSym                  ## an output symbol
    OutTree                 ## an output tree such as `(tupat tmp 0)`
    OutSys                  ## system's symbol `name`

  Code = object
    kind: CodeKind
    c: Cursor
    s: SymId
    name: string

  TvRaise* = object
    p*: Program
    errors*: seq[string]
    ty*: Typer
    checks*: int            ## propagation checks validated
    tries*: int
    fins*: int              ## `finally` copies validated
    raises*: int
    routines*: int
    lowered*: int           ## routines lambdalifting had lowered already
    module: string
    isSystem: bool
    routine: string
    inputDefs: HashSet[SymId]
    routineDecls: Table[SymId, Cursor]
    canRaise: bool
    resultSym: SymId
    retType: Cursor
    tupleVars: HashSet[SymId]
    loopVarCalls: Table[SymId, Cursor]
    exits: seq[Frame]
    ren: Table[SymId, SymId]  ## output symbol -> input symbol, in copies
    copyDepth: int
    newRen: seq[SymId]
    pending: seq[Pending]
    nextPending: int
    inlineCalls: seq[int]     ## per evaluation level: calls evaluated so far
    cond: int                 ## > 0: in a conditionally evaluated part
    fail: (Cursor, Cursor)
    failWhy: string
    unknown: HashSet[SymId]   ## callees reported as unknown
    modules: Table[string, Cursor]  ## input file -> its tree, see `preload`
    extern: Table[string, Cursor]   ## qualified routine name -> declaration

proc err(t: var TvRaise; n: Cursor; msg: string) =
  var w = infoStr(n)
  if w.len == 0: w = t.module
  t.errors.add w & " Error: eraiser: " & (if t.routine.len > 0: t.routine & ": " else: "") & msg

proc why(t: var TvRaise; msg: string): bool =
  if t.failWhy.len == 0: t.failWhy = msg
  result = false

proc miss(t: var TvRaise; a, b: Cursor): bool =
  if t.fail[0].cursorIsNil and t.fail[1].cursorIsNil: t.fail = (a, b)
  result = false

proc sysSym(t: TvRaise; n: Cursor; name: string): bool =
  ## `n` is system's `name`.
  if n.kind != Symbol or t.p.baseName(n.symId) != name: return false
  let m = t.p.moduleOf(n.symId)
  result = (m.len > 0 and m == t.p.systemSuffix) or (m.len == 0 and t.isSystem)

proc mapped(t: TvRaise; s: SymId): SymId = t.ren.getOrDefault(s, s)

proc isVoid(n: Cursor): bool = n.cursorIsNil or n.isDot or n.isTag("void")

proc isCall(n: Cursor): bool =
  n.kind == TagLit and tag(n) in ["call", "cmd", "callstrlit", "infix", "prefix", "hcall"]

proc tupat(b: Cursor; i: int): SymId =
  ## `s` when `b` is `(tupat s i)`.
  result = NoSym
  if b.isTag("tupat"):
    let k = kids(b)
    if k.len == 2 and k[0].kind == Symbol and k[1].kind == IntLit and k[1].intVal == i:
      result = k[0].symId

proc collectRoutines(t: var TvRaise; n: Cursor) =
  if n.kind != TagLit: return
  if isRoutineTag(tag(n)) and kid(n, 0).kind == SymbolDef:
    t.routineDecls[kid(n, 0).symId] = n
  for x in kids(n): t.collectRoutines(x)

proc collectLabels(n: Cursor; acc: var HashSet[SymId]) =
  if n.kind != TagLit: return
  if n.isTag("lab") and kid(n, 0).kind == SymbolDef: acc.incl kid(n, 0).symId
  for x in kids(n): collectLabels(x, acc)

proc bodyStmts(n: Cursor): seq[Cursor] =
  if n.isTag("stmts"): result = flatKids(n)
  else: result = @[n]

proc labelsOf(n: Cursor): HashSet[SymId] =
  result = initHashSet[SymId]()
  collectLabels(n, result)

proc routineDecl(t: var TvRaise; s: SymId): Cursor =
  ## The routine `s`: of this module, of a module with a `.s.nif`, or of
  ## another module being validated (a plugin has no `.s.nif`).
  result = t.routineDecls.getOrDefault(s)
  if result.cursorIsNil and t.p.moduleOf(s).len > 0:
    # module-local symbols are not unique across modules: only qualified
    # ones are looked up elsewhere
    result = t.p.decl(s)
    if result.cursorIsNil or not isRoutineTag(tag(result)):
      result = t.extern.getOrDefault(t.p.symName(s))

proc calleePragmas(t: var TvRaise; callee: Cursor; found: var bool): Cursor =
  result = default(Cursor)
  found = false
  if callee.kind == Symbol:
    let d = t.routineDecl(callee.symId)
    if not d.cursorIsNil and isRoutineTag(tag(d)):
      found = true
      return asRoutine(d).pragmas
  var b = t.p.body(t.ty.typeOf(t.p, callee))
  if not b.cursorIsNil and b.isTag("closureTuple"): b = kid(b, 0)
  if b.cursorIsNil: discard
  elif b.isTag("proctype") or b.isTag("itertype"):
    let k = kids(b)
    if k.len >= 4:
      found = true
      result = k[3]
  elif isRoutineTag(tag(b)) and kids(b).len >= 9:
    # the type of a routine literal is its declaration
    found = true
    result = asRoutine(b).pragmas

proc raisesCall(t: var TvRaise; n: Cursor): bool =
  ## Does the input call `n` go to a `.raises` routine? Not knowing is an
  ## error: a call taken for one that cannot raise needs no check.
  var found = false
  let prag = t.calleePragmas(kid(n, 0), found)
  if not found:
    let c = kid(n, 0)
    if c.kind != Symbol or not t.unknown.containsOrIncl(c.symId):
      t.err n, "cannot tell whether `" & show(c) & "` raises"
  result = found and hasPragma(prag, "raises")

proc calleeRetType(t: var TvRaise; n: Cursor): Cursor =
  result = default(Cursor)
  let callee = kid(n, 0)
  if callee.kind == Symbol:
    let d = t.routineDecl(callee.symId)
    if not d.cursorIsNil and isRoutineTag(tag(d)): return asRoutine(d).retType
  var b = t.p.body(t.ty.typeOf(t.p, callee))
  if not b.cursorIsNil and b.isTag("closureTuple"): b = kid(b, 0)
  if b.cursorIsNil: discard
  elif (b.isTag("proctype") or b.isTag("itertype")) and kids(b).len >= 3: result = kid(b, 2)
  elif isRoutineTag(tag(b)) and kids(b).len >= 9: result = asRoutine(b).retType

proc successTuple(t: TvRaise; tt, typ: Cursor): bool =
  ## `tt` is the type a `typ` travels in with its code.
  if isVoid(typ): result = t.sysSym(tt, "ErrorCode")
  else:
    result = tt.isTag("tuple") and kids(tt).len == 2 and t.sysSym(kid(tt, 0), "ErrorCode") and
             eqTree(kid(tt, 1), typ)

proc projected(t: TvRaise; s: SymId): bool =
  s in t.tupleVars or (s != NoSym and s == t.resultSym and t.canRaise)

proc defs(t: var TvRaise; a, b: Cursor): bool =
  ## A declaration: the same symbol, or in a `finally` copy a fresh one.
  if b.kind != SymbolDef: return false
  if t.mapped(b.symId) == a.symId: return true
  result = t.copyDepth > 0 and b.symId notin t.inputDefs and not t.ren.hasKey(b.symId)
  if result:
    t.ren[b.symId] = a.symId
    t.newRen.add b.symId

proc sameMapped(t: TvRaise; a, b: Cursor): bool =
  ## `eqTree`, with the copy's renamings.
  if a.kind != b.kind: return false
  case a.kind
  of Symbol, SymbolDef: result = t.mapped(b.symId) == a.symId
  of TagLit:
    if a.cursorTagId != b.cursorTagId: return false
    let ka = kids(a)
    let kb = kids(b)
    if ka.len != kb.len: return false
    for i in 0 ..< ka.len:
      if not t.sameMapped(ka[i], kb[i]): return false
    result = true
  else: result = eqTree(a, b)

proc condKid(tg: string; i: int): bool =
  ## Is kid `i` of a `tg` evaluated conditionally or repeatedly?
  case tg
  of "while": result = true
  of "ite", "if", "case", "and", "or": result = i >= 1
  else: result = false

# ---------------------------------------------------------------- matching

proc ex(t: var TvRaise; a, b: Cursor): bool
proc list(t: var TvRaise; xs, ys: seq[Cursor]): bool
proc stmt(t: var TvRaise; x: Cursor; ys: seq[Cursor]; j: var int): bool

proc callKids(t: var TvRaise; a, b: Cursor): bool =
  if a.kind != TagLit or b.kind != TagLit or a.cursorTagId != b.cursorTagId: return false
  let ka = kids(a)
  let kb = kids(b)
  if ka.len != kb.len: return false
  for i in 0 ..< ka.len:
    if not t.ex(ka[i], kb[i]): return false
  result = true

proc hoisted(t: var TvRaise; a, b: Cursor): bool =
  ## The raising call `a` is the temp `b` = `(tupat tmp 1)`.
  let s = tupat(b, 1)
  var k = -1
  for i in 0 ..< t.pending.len:
    if t.pending[i].sym == s and not t.pending[i].done: k = i
  if k < 0: return t.why("a raising call has no temp and check of its own")
  if t.cond > 0:
    return t.why("a raising call in a part that runs conditionally or repeatedly was hoisted out of it")
  t.pending[k].done = true
  t.inlineCalls.add 0
  let init = t.pending[k].init
  let ok = t.callKids(a, init)
  discard t.inlineCalls.pop()
  if not ok: return false
  if k != t.nextPending: return t.why("raising calls hoisted out of their evaluation order")
  inc t.nextPending
  if t.inlineCalls[^1] > 0:
    return t.why("a raising call was hoisted before a call that is evaluated before it")
  result = true

proc ex(t: var TvRaise; a, b: Cursor): bool =
  ## Input expression `a` against output `b`.
  case a.kind
  of Symbol:
    if t.projected(a.symId):
      let s = tupat(b, 1)
      result = s != NoSym and t.mapped(s) == a.symId
    else:
      result = b.kind == Symbol and t.mapped(b.symId) == a.symId
  of SymbolDef:
    result = t.defs(a, b)
  of TagLit:
    if isCall(a) and t.raisesCall(a):
      result = t.hoisted(a, b)
    elif b.kind != TagLit or a.cursorTagId != b.cursorTagId:
      result = false
    else:
      let tg = tag(a)
      let ka = kids(a)
      let kb = kids(b)
      result = true
      if ka.len != kb.len and tg notin ["stmts", "scope"]: return t.miss(a, b)
      case tg
      of "typeof":
        result = t.sameMapped(a, b)
      of "dot", "ddot":
        # the selector is a field, not the local that shares its symbol
        result = t.ex(ka[0], kb[0])
        for i in 1 ..< ka.len:
          if result: result = eqTree(ka[i], kb[i])
      of "kv":
        result = eqTree(ka[0], kb[0])
        for i in 1 ..< ka.len:
          if result: result = t.ex(ka[i], kb[i])
      of "stmts", "scope":
        result = t.list(flatKids(a), flatKids(b))
        # statements in an expression run before what is hoisted after them
        if ka.len > 0: inc t.inlineCalls[^1]
      else:
        for i in 0 ..< ka.len:
          if not result: break
          let c = condKid(tg, i)
          if c: inc t.cond
          if ka[i].isTag("stmts") or ka[i].isTag("scope"):
            result = kb[i].kind == TagLit and ka[i].cursorTagId == kb[i].cursorTagId and
                     t.list(flatKids(ka[i]), flatKids(kb[i]))
          else:
            result = t.ex(ka[i], kb[i])
          if c: dec t.cond
        if result and isCall(a): inc t.inlineCalls[^1]
  of IntLit, UIntLit, FloatLit, CharLit, StrLit, Ident, DotToken:
    result = eqTree(a, b)
  else:
    result = false
  if not result: discard t.miss(a, b)

proc codeIs(t: var TvRaise; b: Cursor; code: Code): bool =
  case code.kind
  of InputExpr: result = t.ex(code.c, b)
  of OutSym: result = b.kind == Symbol and b.symId == code.s
  of OutTree: result = eqTree(code.c, b)
  of OutSys: result = t.sysSym(b, code.name)

# ---------------------------------------------------------------- exits

proc catching(t: TvRaise): int =
  result = -1
  var i = t.exits.len - 1
  while i >= 0:
    if t.exits[i].kind == TryBody and t.exits[i].handler != NoSym: return i
    dec i

proc finCopy(t: var TvRaise; ys: seq[Cursor]; j: var int; idx: int): bool =
  ## `(always COPY)`: the `finally` of frame `idx`, run once the frames from
  ## `idx` on are left.
  if j >= ys.len or not ys[j].isTag("always"):
    return t.why("a `finally` body is missing on a way out of its `try`")
  let fin = t.exits[idx].fin
  let saved = t.exits
  t.exits.setLen idx
  t.exits.add Frame(kind: FinCopy, labels: labelsOf(fin), outLabels: labelsOf(ys[j]))
  inc t.copyDepth
  let mark = t.newRen.len
  result = t.list(bodyStmts(fin), flatKids(ys[j]))
  for i in mark ..< t.newRen.len: t.ren.del t.newRen[i]
  t.newRen.setLen mark
  dec t.copyDepth
  t.exits = saved
  inc j
  inc t.fins

proc finsDownTo(t: var TvRaise; ys: seq[Cursor]; j: var int; stopAt: int): bool =
  result = true
  var i = t.exits.len - 1
  while i >= stopAt and result:
    if not t.exits[i].fin.cursorIsNil:
      result = t.finCopy(ys, j, i)
    dec i

proc finsOnRaise(t: var TvRaise; ys: seq[Cursor]; j: var int; stopAt: int): bool =
  ## With an error in flight the `finally` bodies run with `exc` moved out
  ## and back: `(scope (let s (ref Exception) exc) (asgn exc (nil)) FINS
  ## (asgn exc s))`.
  var any = false
  for i in stopAt ..< t.exits.len:
    if not t.exits[i].fin.cursorIsNil: any = true
  if not any: return true
  if j >= ys.len or not ys[j].isTag("scope"):
    return t.why("the error in flight is not saved around the `finally` bodies")
  let s = flatKids(ys[j])
  result = s.len >= 3
  var savedSym = NoSym
  if result:
    let d = s[0]
    result = d.isTag("let") and kids(d).len == 5 and kid(d, 0).kind == SymbolDef and
             kid(d, 0).symId notin t.inputDefs and kid(d, 3).isTag("ref") and
             t.sysSym(kid(kid(d, 3), 0), "Exception") and t.sysSym(kid(d, 4), "exc")
    if result: savedSym = kid(d, 0).symId
  if result:
    result = s[1].isTag("asgn") and t.sysSym(kid(s[1], 0), "exc") and kid(s[1], 1).isTag("nil")
  if not result: return t.why("the error in flight is not saved around the `finally` bodies")
  var k = 2
  if not t.finsDownTo(s, k, stopAt): return false
  if result:
    result = k == s.len - 1 and s[k].isTag("asgn") and t.sysSym(kid(s[k], 0), "exc") and
             kid(s[k], 1).kind == Symbol and kid(s[k], 1).symId == savedSym
  if not result: return t.why("the error in flight is not saved around the `finally` bodies")
  inc j

proc unwind(t: var TvRaise; ys: seq[Cursor]; j: var int; code: Code): bool =
  ## The way out for one error: the catching `except`'s binding gets the
  ## code, every `finally` left runs, then control goes to the handler or
  ## leaves the routine.
  inc t.raises
  let target = t.catching()
  if target >= 0 and t.exits[target].excVar != NoSym:
    if j >= ys.len or not ys[j].isTag("asgn") or kid(ys[j], 0).kind != Symbol or
        kid(ys[j], 0).symId != t.exits[target].excVar:
      return t.why("the error code is not handed to the `except` that catches it")
    if not t.codeIs(kid(ys[j], 1), code): return false
    inc j
  if not t.finsOnRaise(ys, j, (if target >= 0: target + 1 else: 0)): return false
  if j >= ys.len: return t.why("an error goes nowhere")
  let y = ys[j]
  if target >= 0:
    result = y.isTag("jmp") and kid(y, 0).kind == Symbol and kid(y, 0).symId == t.exits[target].handler
    if not result: return t.why("an error does not go to the `except` that catches it")
  elif not t.canRaise:
    return t.why("an error leaves a routine that does not raise")
  elif not isVoid(t.retType) and t.resultSym != NoSym:
    # `result[0] = code; return result`
    result = y.isTag("asgn") and tupat(kid(y, 0), 0) == t.resultSym and
             t.codeIs(kid(y, 1), code)
    inc j
    result = result and j < ys.len and ys[j].isTag("ret") and kid(ys[j], 0).kind == Symbol and
             kid(ys[j], 0).symId == t.resultSym
  elif isVoid(t.retType):
    result = y.isTag("ret") and t.codeIs(kid(y, 0), code)
  else:
    let v = kid(y, 0)
    result = y.isTag("ret") and v.isTag("tupconstr") and kids(v).len == 2 and
             t.successTuple(kid(v, 0), t.retType) and t.codeIs(kid(v, 1), code)
  if not result: return t.why("an error does not leave the routine with its code")
  inc j

proc check(t: var TvRaise; y: Cursor; s: SymId; isVoid: bool): bool =
  ## `(ite (tupat s 0) (stmts UNWIND) .)`, for a void call `(ite s …)`.
  let k = kids(y)
  if not y.isTag("ite") or k.len != 3 or not k[2].isDot:
    return t.why("a raising call is not followed by its check")
  let c = k[0]
  let ok = if isVoid: c.kind == Symbol and c.symId == s else: tupat(c, 0) == s
  if not ok: return t.why("the check after a raising call tests something else")
  let us = flatKids(k[1])
  var j = 0
  let code = Code(kind: OutTree, c: c)
  result = t.unwind(us, j, code)
  if result and j != us.len: return t.why("a check does more than propagate the error")
  inc t.checks

proc isHoist(t: TvRaise; d, c: Cursor): bool =
  ## `(var tmp . . (tuple ErrorCode T) CALL)` followed by its check.
  result = (d.isTag("var") or d.isTag("let")) and kids(d).len == 5 and
           kid(d, 0).kind == SymbolDef and kid(d, 0).symId notin t.inputDefs and
           isCall(kid(d, 4)) and kid(d, 3).isTag("tuple") and
           c.isTag("ite") and tupat(kid(c, 0), 0) == kid(d, 0).symId

# ---------------------------------------------------------------- statements

proc local(t: var TvRaise; x: Cursor; ys: seq[Cursor]; j: var int): bool =
  let y = ys[j]
  let kx = kids(x)
  let ky = kids(y)
  if y.kind != TagLit or x.cursorTagId != y.cursorTagId or kx.len != 5 or ky.len != 5:
    return t.miss(x, y)
  if not t.defs(kx[0], ky[0]) or not eqTree(kx[1], ky[1]) or not t.sameMapped(kx[2], ky[2]):
    return t.miss(x, y)
  let s = kx[0].symId
  let v = kx[4]
  let cr = isCall(v) and t.raisesCall(v)
  let loopCall = t.loopVarCalls.getOrDefault(s)
  let lv = not cr and not loopCall.cursorIsNil and t.raisesCall(loopCall)
  if cr or lv:
    t.tupleVars.incl s
    if not t.successTuple(ky[3], kx[3]):
      return t.why("a local that holds a raising call's result is not of the success tuple type")
  elif not t.sameMapped(kx[3], ky[3]):
    return t.miss(kx[3], ky[3])
  result = if cr: t.callKids(v, ky[4]) else: t.ex(v, ky[4])
  if not result: return false
  inc j
  if cr:
    if j >= ys.len: return t.why("a raising call is not followed by its check")
    result = t.check(ys[j], ky[0].symId, false)
    inc j

proc resultDecl(t: var TvRaise; x: Cursor; ys: seq[Cursor]; j: var int): bool =
  let y = ys[j]
  let kx = kids(x)
  let ky = kids(y)
  if not y.isTag("result") or kx.len != 5 or ky.len != 5 or not t.defs(kx[0], ky[0]):
    return t.miss(x, y)
  t.resultSym = kx[0].symId
  if not eqTree(kx[1], ky[1]) or not t.sameMapped(kx[2], ky[2]): return t.miss(x, y)
  if t.canRaise:
    if not t.successTuple(ky[3], kx[3]):
      return t.why("`result` of a raising routine is not of the success tuple type")
  elif not t.sameMapped(kx[3], ky[3]):
    return t.miss(x, y)
  if not t.ex(kx[4], ky[4]): return false
  inc j
  result = true
  if t.canRaise:
    # `result[0] = Success`
    result = j < ys.len and ys[j].isTag("asgn") and tupat(kid(ys[j], 0), 0) == ky[0].symId and
             t.sysSym(kid(ys[j], 1), "Success")
    if not result: return t.why("`result[0] = Success` does not follow `result`'s declaration")
    inc j

proc ret(t: var TvRaise; x: Cursor; ys: seq[Cursor]; j: var int): bool =
  if not t.finsDownTo(ys, j, 0): return false
  if j >= ys.len or not ys[j].isTag("ret"): return t.miss(x, (if j < ys.len: ys[j] else: default(Cursor)))
  let v = kid(x, 0)
  let w = kid(ys[j], 0)
  if not t.canRaise:
    result = t.ex(v, w)
  elif v.isDot:
    if t.resultSym != NoSym and not isVoid(t.retType):
      result = w.kind == Symbol and w.symId == t.resultSym
    else:
      result = t.sysSym(w, "Success")
  elif v.kind == Symbol and v.symId == t.resultSym:
    result = w.kind == Symbol and w.symId == t.resultSym
  elif not isVoid(t.retType):
    result = w.isTag("tupconstr") and kids(w).len == 3 and t.successTuple(kid(w, 0), t.retType) and
             t.sysSym(kid(w, 1), "Success") and t.ex(v, kid(w, 2))
  else:
    result = t.ex(v, w)
  if not result: return t.miss(x, ys[j])
  inc j

proc jmp(t: var TvRaise; x: Cursor; ys: seq[Cursor]; j: var int): bool =
  ## A `jmp` leaves the `try` regions that do not declare its label.
  let l = kid(x, 0)
  if l.kind != Symbol: return t.miss(x, ys[j])
  var i = t.exits.len - 1
  while i >= 0 and l.symId notin t.exits[i].labels: dec i
  if not t.finsDownTo(ys, j, i + 1): return false
  result = j < ys.len and ys[j].isTag("jmp") and kid(ys[j], 0).kind == Symbol
  if result:
    let o = kid(ys[j], 0).symId
    if not t.ren.hasKey(o) and o notin t.inputDefs:
      # a forward jump to a label of a `finally` copy, renamed in the copy
      var k = t.exits.len - 1
      while k >= 0 and not (t.exits[k].kind == FinCopy and l.symId in t.exits[k].labels):
        dec k
      if k >= 0 and o in t.exits[k].outLabels:
        t.ren[o] = l.symId
        t.newRen.add o
    result = t.mapped(o) == l.symId
  if not result: return t.miss(x, (if j < ys.len: ys[j] else: default(Cursor)))
  inc j

proc raiseStmt(t: var TvRaise; x: Cursor; ys: seq[Cursor]; j: var int): bool =
  let v = kid(x, 0)
  if not v.isDot:
    return t.unwind(ys, j, Code(kind: InputExpr, c: v))
  # a bare `raise` raises again what reached the innermost handler
  var reraise = NoSym
  var i = t.exits.len - 1
  while i >= 0 and reraise == NoSym:
    reraise = t.exits[i].reraise
    dec i
  if t.canRaise or t.catching() >= 0:
    if reraise != NoSym:
      result = t.unwind(ys, j, Code(kind: OutSym, s: reraise))
    else:
      # `Failure`: the exception itself stays in `exc`
      result = t.unwind(ys, j, Code(kind: OutSys, name: "Failure"))
  else:
    result = t.finsDownTo(ys, j, 0) and j < ys.len and ys[j].isTag("ret") and kid(ys[j], 0).isDot
    if not result: return t.miss(x, (if j < ys.len: ys[j] else: default(Cursor)))
    inc j

proc tryStmt(t: var TvRaise; x: Cursor; ys: seq[Cursor]; j: var int): bool =
  ## ```
  ##   <except binding>      # declared up front, the raise sites assign to it
  ##   (scope <body>)
  ##   (always <finally>)
  ##   (jmp END) (lab H)
  ##   (scope <handler>)
  ##   (always <finally>)
  ##   (lab END)
  ## ```
  inc t.tries
  let kx = kids(x)
  let body = kx[0]
  var excepts: seq[Cursor] = @[]
  var fin = default(Cursor)
  for i in 1 ..< kx.len:
    if kx[i].isTag("except"): excepts.add kx[i]
    elif kx[i].isTag("fin"): fin = kid(kx[i], 0)
  let hasExcept = excepts.len > 0
  var excVar = NoSym
  if hasExcept:
    if j >= ys.len: return t.why("the `except` binding is missing")
    let b = kid(excepts[0], 0)
    let y = ys[j]
    if b.isTag("let"):
      let kb = kids(b)
      let ky = kids(y)
      if not y.isTag("let") or kb.len != 5 or ky.len != 5 or not t.defs(kb[0], ky[0]) or
          not ky[4].isDot or not t.sameMapped(kb[3], ky[3]):
        return t.miss(b, y)
      excVar = ky[0].symId
    else:
      if not (y.isTag("var") and kids(y).len == 5 and kid(y, 0).kind == SymbolDef and
              kid(y, 0).symId notin t.inputDefs and t.sysSym(kid(y, 3), "ErrorCode") and
              kid(y, 4).isDot):
        return t.why("the code an `except` catches has no variable")
      excVar = kid(y, 0).symId
    inc j
  # the labels, before the body that jumps to them
  var handler = NoSym
  var endLab = NoSym
  let sc = j
  var q = j + 1
  if not fin.cursorIsNil: inc q
  if hasExcept:
    if q + 1 >= ys.len or not ys[q].isTag("jmp") or not ys[q+1].isTag("lab") or
        kid(ys[q], 0).kind != Symbol or kid(ys[q+1], 0).kind != SymbolDef:
      return t.why("a lowered `try` does not have its handler label")
    endLab = kid(ys[q], 0).symId
    handler = kid(ys[q+1], 0).symId
    if endLab in t.inputDefs or handler in t.inputDefs or endLab == handler:
      return t.why("a lowered `try` reuses a label")
  if sc >= ys.len or not ys[sc].isTag("scope"): return t.why("a `try` body is not a scope")
  t.exits.add Frame(kind: TryBody, handler: handler, excVar: excVar, fin: fin,
                    labels: labelsOf(body))
  result = t.list(bodyStmts(body), flatKids(ys[sc]))
  discard t.exits.pop()
  if not result: return false
  j = sc + 1
  if not fin.cursorIsNil:
    t.exits.add Frame(kind: TryBody, fin: fin)
    result = t.finCopy(ys, j, t.exits.len - 1)
    discard t.exits.pop()
    if not result: return false
  if hasExcept:
    j += 2
    for k in 0 ..< excepts.len:
      if k > 0:
        if j >= ys.len or not ys[j].isTag("jmp") or kid(ys[j], 0).kind != Symbol or
            kid(ys[j], 0).symId != endLab:
          return t.why("an `except` arm does not end at the end of its `try`")
        inc j
      let h = kid(excepts[k], 1)
      if j >= ys.len or not ys[j].isTag("scope"): return t.why("an `except` body is not a scope")
      t.exits.add Frame(kind: TryHandler, reraise: excVar, fin: fin, labels: labelsOf(h))
      result = t.list(bodyStmts(h), flatKids(ys[j]))
      discard t.exits.pop()
      if not result: return false
      inc j
      if not fin.cursorIsNil:
        t.exits.add Frame(kind: TryBody, fin: fin)
        result = t.finCopy(ys, j, t.exits.len - 1)
        discard t.exits.pop()
        if not result: return false
    if j >= ys.len or not ys[j].isTag("lab") or kid(ys[j], 0).kind != SymbolDef or
        kid(ys[j], 0).symId != endLab:
      return t.why("a lowered `try` does not end at its end label")
    inc j
  result = true

proc loopVarOf(call: Cursor): SymId =
  ## The `(haddr v)` second to last argument of a `corofor`'s call.
  result = NoSym
  let k = kids(call)
  if k.len >= 3:
    let a = k[^2]
    if a.isTag("haddr") and kid(a, 0).kind == Symbol: result = kid(a, 0).symId

proc collectLoopVars(t: var TvRaise; n: Cursor) =
  if n.kind != TagLit or isRoutineTag(tag(n)): return
  if n.isTag("corofor") and isCall(kid(n, 0)):
    let v = loopVarOf(kid(n, 0))
    if v != NoSym: t.loopVarCalls[v] = kid(n, 0)
  for x in kids(n): t.collectLoopVars(x)

proc corofor(t: var TvRaise; x: Cursor; ys: seq[Cursor]; j: var int): bool =
  ## The iterator call is the loop and gets no temp; the loop variable's
  ## address hands it the whole slot. A raising iterator's code is checked
  ## once the loop ends.
  let y = ys[j]
  let kx = kids(x)
  let ky = kids(y)
  if not y.isTag("corofor") or kx.len != ky.len or kx.len == 0: return t.miss(x, y)
  let ca = kx[0]
  let cb = ky[0]
  if not isCall(ca) or ca.kind != cb.kind or ca.cursorTagId != cb.cursorTagId: return t.miss(ca, cb)
  let ka = kids(ca)
  let kb = kids(cb)
  if ka.len != kb.len: return t.miss(ca, cb)
  for i in 0 ..< ka.len:
    let ok = if i == ka.len - 2 and i >= 1: t.sameMapped(ka[i], kb[i]) else: t.ex(ka[i], kb[i])
    if not ok: return false
  for i in 1 ..< kx.len:
    if not t.ex(kx[i], ky[i]): return false
  inc j
  let v = loopVarOf(ca)
  result = true
  if v != NoSym and v in t.tupleVars:
    if j >= ys.len: return t.why("a raising iterator's loop is not followed by its check")
    result = t.check(ys[j], v, false)
    inc j

proc loweredCall(t: var TvRaise; d: Cursor): bool =
  ## `d` declares a local initialized by a raising call.
  result = (d.isTag("var") or d.isTag("let")) and kids(d).len == 5 and isCall(kid(d, 4)) and
           t.raisesCall(kid(d, 4))

proc alreadyLowered(t: var TvRaise; n: Cursor): bool =
  ## A body lambdalifting had lowered already: no `try`, no `raise`, and
  ## every raising call initializes a success-tuple local whose check comes
  ## right after it.
  result = true
  if n.kind != TagLit: return
  if n.isTag("try") or n.isTag("raise"): return false
  if n.isTag("stmts") or n.isTag("scope"):
    let xs = flatKids(n)
    for i in 0 ..< xs.len:
      if t.loweredCall(xs[i]):
        let s = kid(xs[i], 0)
        if s.kind != SymbolDef or i + 1 >= xs.len or not xs[i+1].isTag("ite"):
          return false
        # `(ite (tupat tmp 0) …)`, for a void call `(ite tmp …)`
        let c = kid(xs[i+1], 0)
        if tupat(c, 0) != s.symId and not (c.kind == Symbol and c.symId == s.symId):
          return false
      if not t.alreadyLowered(xs[i]): return false
    return true
  if (n.isTag("var") or n.isTag("let")) and kids(n).len == 5 and isCall(kid(n, 4)):
    let v = kid(n, 4)
    if t.raisesCall(v) and not t.successTuple(kid(n, 3), t.calleeRetType(v)): return false
    for x in kids(v):
      if not t.alreadyLowered(x): return false
    return true
  if isCall(n) and t.raisesCall(n): return false
  for x in kids(n):
    if not t.alreadyLowered(x): return false

proc routine(t: var TvRaise; x, y: Cursor): bool =
  let kx = kids(x)
  let ky = kids(y)
  if y.kind != TagLit or x.cursorTagId != y.cursorTagId or kx.len != 9 or ky.len != 9:
    return t.miss(x, y)
  if not t.defs(kx[0], ky[0]): return t.miss(x, y)
  for i in 1 .. 7:
    if not t.sameMapped(kx[i], ky[i]): return t.miss(kx[i], ky[i])
  let r = asRoutine(x)
  if r.typevars.isTag("typevars") or hasPragma(r.pragmas, "assembler") or r.body.isDot:
    # generic, assembler or bodyless: passed through (an instance has
    # `(at generic args)` there)
    t.routine = t.p.baseName(r.name)
    result = t.sameMapped(r.body, ky[8])
    if not result: discard t.why("a routine that is passed through was changed")
    return result
  inc t.routines
  let saved = (t.canRaise, t.resultSym, t.retType, t.tupleVars, t.loopVarCalls, t.exits,
               t.pending, t.nextPending, t.inlineCalls, t.cond, t.routine)
  t.canRaise = hasPragma(r.pragmas, "raises")
  t.resultSym = NoSym
  t.retType = r.retType
  t.tupleVars = initHashSet[SymId]()
  t.loopVarCalls = initTable[SymId, Cursor]()
  t.collectLoopVars(r.body)
  t.exits = @[]
  t.cond = 0
  t.ty.register(x)
  t.ty.register(y)
  t.routine = t.p.baseName(r.name)
  let yb = ky[8]
  var ys = flatKids(yb)
  result = yb.isTag("stmts")
  if result and t.canRaise and isVoid(t.retType):
    # a void raising routine ends with "nothing went wrong"
    result = ys.len > 0 and ys[^1].isTag("ret") and t.sysSym(kid(ys[^1], 0), "Success")
    if result: ys.setLen ys.len - 1
    else: discard t.why("a void raising routine does not end with `return Success`")
  if result: result = t.list(bodyStmts(r.body), ys)
  if not result and t.sameMapped(r.body, yb) and t.alreadyLowered(r.body):
    result = true
    inc t.lowered
    t.fail = (default(Cursor), default(Cursor))
    t.failWhy = ""
  let name = t.routine
  (t.canRaise, t.resultSym, t.retType, t.tupleVars, t.loopVarCalls, t.exits,
   t.pending, t.nextPending, t.inlineCalls, t.cond, t.routine) = saved
  # a failure is reported with the innermost routine's name
  if not result: t.routine = name

proc stmt(t: var TvRaise; x: Cursor; ys: seq[Cursor]; j: var int): bool =
  ## Input statement `x` against the output from `ys[j]` on.
  t.pending = @[]
  t.nextPending = 0
  t.inlineCalls = @[0]
  t.cond = 0
  # the raising calls hoisted out of `x`, each with its check
  while j + 1 < ys.len and t.isHoist(ys[j], ys[j+1]):
    t.pending.add Pending(sym: kid(ys[j], 0).symId, init: kid(ys[j], 4))
    if not t.check(ys[j+1], kid(ys[j], 0).symId, false): return false
    j += 2
  if j >= ys.len: return t.miss(x, default(Cursor))
  let tg = if x.kind == TagLit: tag(x) else: ""
  case tg
  of "proc", "func", "converter", "method":
    result = t.routine(x, ys[j])
    inc j
  of "iterator":
    if hasPragma(asRoutine(x).pragmas, "passive"): result = t.routine(x, ys[j])
    else: result = t.ex(x, ys[j])
    inc j
  of "macro", "template", "type":
    result = t.sameMapped(x, ys[j])
    inc j
  of "var", "let", "cursor", "gvar", "glet", "tvar", "tlet", "patternvar", "const":
    result = t.local(x, ys, j)
  of "result":
    result = t.resultDecl(x, ys, j)
  of "try":
    result = t.tryStmt(x, ys, j)
  of "raise":
    result = t.raiseStmt(x, ys, j)
  of "ret":
    result = t.ret(x, ys, j)
  of "jmp":
    result = t.jmp(x, ys, j)
  of "corofor":
    result = t.corofor(x, ys, j)
  else:
    if isCall(x) and isVoid(t.calleeRetType(x)) and t.raisesCall(x):
      # `(var tmp . . ErrorCode CALL) (ite tmp (stmts UNWIND) .)`
      let d = ys[j]
      result = d.isTag("var") and kids(d).len == 5 and kid(d, 0).kind == SymbolDef and
               kid(d, 0).symId notin t.inputDefs and t.sysSym(kid(d, 3), "ErrorCode") and
               j + 1 < ys.len
      if not result: return t.why("a raising call has no temp and check of its own")
      if not t.callKids(x, kid(d, 4)): return false
      result = t.check(ys[j+1], kid(d, 0).symId, true)
      j += 2
    else:
      result = t.ex(x, ys[j])
      inc j
  if result:
    var stray = false
    for p in t.pending:
      if not p.done: stray = true
    if stray: result = t.why("a hoisted raising call does not belong to the statement after it")

proc list(t: var TvRaise; xs, ys: seq[Cursor]): bool =
  let saved = (t.pending, t.nextPending, t.inlineCalls, t.cond)
  var j = 0
  result = true
  for x in xs:
    if not t.stmt(x, ys, j):
      result = false
      break
  if result and j != ys.len:
    result = t.miss(default(Cursor), ys[j])
  (t.pending, t.nextPending, t.inlineCalls, t.cond) = saved

# ---------------------------------------------------------------- driver

proc report(t: var TvRaise; where: Cursor) =
  t.err where, "the output is not the input with its exceptions lowered" &
    (if t.failWhy.len > 0: ": " & t.failWhy else: "") & "\n  input:  " &
    show(t.fail[0]) & "\n  output: " & show(t.fail[1])

proc suffixOf(file: string): string =
  let name = extractFilename(file)
  result = name.substr(0, name.find('.') - 1)

proc preload*(t: var TvRaise; inputFile: string) =
  ## Loads an input before any module is checked, so that calls into it
  ## resolve from the other modules.
  let a = t.p.loadFile(inputFile)
  t.modules[inputFile] = a
  let suffix = suffixOf(inputFile)
  for d in flatKids(a):
    if d.kind == TagLit and isRoutineTag(tag(d)) and kid(d, 0).kind == SymbolDef:
      var n = t.p.symName(kid(d, 0).symId)
      if n.endsWith('.'): n.add suffix
      t.extern[n] = d

proc checkModule*(t: var TvRaise; inputFile, outputFile: string) =
  t.module = outputFile
  t.isSystem = suffixOf(outputFile) == t.p.systemSuffix
  let a = if t.modules.hasKey(inputFile): t.modules.getOrDefault(inputFile)
          else: t.p.loadFile(inputFile)
  let b = t.p.loadFile(outputFile)
  t.inputDefs = initHashSet[SymId]()
  collectDefs(t.inputDefs, a)
  t.routineDecls = initTable[SymId, Cursor]()
  t.collectRoutines(a)
  t.ty.register(a)
  t.ty.register(b)
  t.canRaise = false
  t.resultSym = NoSym
  t.retType = default(Cursor)
  # module-local symbols (`x.0`) are only unique within their module
  t.tupleVars = initHashSet[SymId]()
  t.ren = initTable[SymId, SymId]()
  t.exits = @[]
  t.loopVarCalls = initTable[SymId, Cursor]()
  t.collectLoopVars(a)
  let xs = flatKids(a)
  let ys = flatKids(b)
  var j = 0
  var i = 0
  while i < xs.len:
    t.fail = (default(Cursor), default(Cursor))
    t.failWhy = ""
    t.routine = ""
    let x = xs[i]
    let start = j
    if not t.stmt(x, ys, j):
      t.report(if t.fail[1].cursorIsNil: x else: t.fail[1])
      if isRoutineTag(tag(x)) and start < ys.len and isRoutineTag(tag(ys[start])):
        j = start + 1   # go on with the next routine
      else:
        return
    inc i
  if j != ys.len:
    t.fail = (default(Cursor), ys[j])
    t.failWhy = "the output has statements the input does not account for"
    t.routine = ""
    t.report(ys[j])
