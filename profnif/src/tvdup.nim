#
#           profnif — translation validation of hexer's duplifier
#        (c) Copyright 2026 Andreas Rumpf
#
#    See the file "license.txt", included in this distribution.
#

## Checks one run of the duplifier: its input (`<m>.eraiser.nif`) and its
## output (`<m>.duplifier.nif`). No hints: what the duplifier added is
## recognized by the hooks' names and by which locals are new.
##
## **Erasure.** Undo the duplifier on its output and compare with the input:
##
## - drop `=wasMoved`/`=destroy` calls;
## - a temp (a local the output declares and the input does not) is
##   replaced by its initializer at its use; `var lhs = addr(L)` makes
##   `deref lhs` stand for `L`;
## - `=dup(x)` is `x`, `=copy(d, s)` and `=sink(d, s)` are `d = s`;
## - `newobj` is lowered to `allocFixed`, a nil check and an `oconstr`;
## - a loop that only ran trivial hooks is gone: what is left of it only
##   counts (no calls; assignments only to locals used nowhere else; jumps
##   only to the label after it). That it would have stopped is taken on
##   trust.
##
## **Moves.** Putting a temp's initializer back is only right if nothing
## between the temp and its use changes it, and that is what a move does: it
## reads `x` into the temp and `=wasMoved(x)` empties it. So after an
## inserted `=wasMoved(x)`, `x` must not be read until it is assigned or
## destroyed.

import std / [tables, sets, strutils, assertions]
import ir, typer

const NoSym = SymId(0)

type
  Moves = object
    xs: seq[Cursor]            ## the statement list being checked
    slots: seq[seq[Cursor]]    ## per statement: what its `=wasMoved` calls empty
    used: seq[seq[bool]]       ## … and whether that is credited to a move yet

type
  TvDup* = object
    p*: Program
    errors*: seq[string]
    temps*: int                ## temps undone
    hooks*: int                ## hook calls undone
    module: string
    inputDefs: HashSet[SymId]
    subst: Table[SymId, Cursor]   ## temp -> its initializer
    addrOf: Table[SymId, Cursor]  ## `lhs = addr(L)` -> L
    newInit: Table[SymId, Cursor] ## lowered `newobj` temp -> its `(oconstr T …)`
    lastTemp: SymId               ## the temp `peel` last put back
    uses: Table[SymId, int]       ## temp -> times it was put back
    fail: (Cursor, Cursor)        ## the mismatch that made the check fail
    routine: string               ## the routine being checked
    failWhy: string               ## why, when it is not just different trees
    ty*: Typer
    tempInit: Table[SymId, Cursor] ## the output's temps -> their initializers
    outVals: Table[SymId, Cursor]  ## the output's locals -> their initializers
    moves*: int                   ## moves into owning positions checked
    stack: seq[Moves]             ## the statement lists being checked
    dropped*: int                 ## input `destroy`/`wasmoved` on trivial types dropped
    tracesDropped*: int           ## input `trace` calls dropped (the lifter's call)
    loopsDropped*: int            ## input loops dropped: they only ran trivial hooks
    inRoutine: Cursor             ## the input routine being checked

proc err(t: var TvDup; n: Cursor; msg: string) =
  var w = infoStr(n)
  if w.len == 0: w = t.module
  t.errors.add w & " Error: duplifier: " & (if t.routine.len > 0: t.routine & ": " else: "") & msg

proc hookName(t: TvDup; n: Cursor; prefixes: openArray[string]): bool =
  ## Is `n` a call of a hook whose name starts with one of `prefixes`?
  result = false
  if (n.isTag("call") or n.isTag("proccall") or n.isTag("cmd")):
    let h = sub(n)
    if h.kind == Symbol:
      let b = t.p.baseName(h.symId)
      for p in prefixes:
        if b.startsWith(p): return true

proc flatten(acc: var seq[Cursor]; n: Cursor) =
  if n.isTag("stmts"):
    for x in kids(n): flatten(acc, x)
  else:
    acc.add n

proc flatKids*(n: Cursor): seq[Cursor] =
  result = @[]
  for x in kids(n): flatten(result, x)

proc collectDefs*(acc: var HashSet[SymId]; n: Cursor) =
  ## Every symbol `n` declares.
  for x in kids(n):
    if x.kind == SymbolDef: acc.incl x.symId
    elif x.kind == TagLit: collectDefs(acc, x)

proc isTempDecl(t: TvDup; n: Cursor): bool =
  if n.isTag("cursor") or n.isTag("var") or n.isTag("let"):
    let s = sub(n)
    result = s.kind == SymbolDef and s.symId notin t.inputDefs
  else:
    result = false

proc isAllocCast(n: Cursor): bool =
  ## `(cast (ref T) (call allocFixed …))`
  result = false
  if not n.cursorIsNil and n.isTag("cast"):
    let k = kids(n)
    result = k.len == 2 and k[1].isTag("call") and kid(k[1], 0).kind == Symbol

proc isOomCheck(t: TvDup; n: Cursor): bool =
  ## `(ite (eq (pointer) tmp (nil)) (stmts (call panicOutOfMem…)) .)`
  result = false
  if n.isTag("ite"):
    let k = kids(n)
    if k.len >= 2 and k[0].isTag("eq"):
      for x in flatKids(k[1]):
        if x.isTag("call") and kid(x, 0).kind == Symbol and
            t.p.baseName(kid(x, 0).symId) == "panicOutOfMem":
          return true
        if x.isTag("raise") and kids(x).len == 1 and kid(x, 0).kind == Symbol and
            t.p.baseName(kid(x, 0).symId) == "OutOfMemError":
          return true
        if x.isTag("raise") and kids(x).len == 1 and kid(x, 0).isTag("tupconstr"):
          # a `.raises` routine returns `(OutOfMemError, …)` instead
          let tc = kids(kid(x, 0))
          if tc.len >= 2 and tc[1].kind == Symbol and
              t.p.baseName(tc[1].symId) == "OutOfMemError":
            return true

proc isRefData(t: TvDup; n: Cursor): bool =
  ## `(dot (deref r) d.00 0)`: the data part of a ref's `{r, d}` block
  result = false
  if n.isTag("dot"):
    let k = kids(n)
    result = k.len >= 2 and k[0].isTag("deref") and k[1].kind == Symbol and
             t.p.symName(k[1].symId) == "d.00"

proc peel(t: var TvDup; b: Cursor): Cursor =
  ## Undoes the duplifier at `b`: temps, `addr` aliases, `=dup`, the ref
  ## block layout.
  result = b
  while true:
    if result.kind == Symbol and t.subst.hasKey(result.symId):
      let s = result.symId
      t.uses[s] = t.uses.getOrDefault(s, 0) + 1
      t.lastTemp = s
      result = t.subst.getOrDefault(s)
    elif t.isRefData(result):
      result = kid(result, 0)
    elif result.isTag("deref") and kid(result, 0).kind == Symbol and
        t.addrOf.hasKey(kid(result, 0).symId):
      result = t.addrOf.getOrDefault(kid(result, 0).symId)
    elif t.hookName(result, ["=dup"]) and kids(result).len == 2:
      inc t.hooks
      result = kid(result, 1)
    else:
      break

proc newobjInit(t: var TvDup; n: Cursor): bool =
  ## `(asgn (deref tmp) (oconstr W (kv r.00 …) (kv d.00 INNER)))` for an
  ## `allocFixed` temp, alone or as the then-branch of its nil check.
  result = false
  if n.isTag("ite"):
    let k = kids(n)
    if k.len >= 2:
      let body = flatKids(k[1])
      if body.len == 1: result = t.newobjInit(body[0])
  elif n.isTag("asgn"):
    let k = kids(n)
    if k.len == 2 and k[0].isTag("deref") and kid(k[0], 0).kind == Symbol and
        isAllocCast(t.subst.getOrDefault(kid(k[0], 0).symId, default(Cursor))) and
        k[1].isTag("oconstr"):
      for kv in kids(k[1]):
        if kv.isTag("kv") and kid(kv, 0).kind == Symbol and t.p.symName(kid(kv, 0).symId) == "d.00":
          t.newInit[kid(k[0], 0).symId] = kid(kv, 1)
          result = true

proc same(t: var TvDup; a, b: Cursor; where: var Cursor): bool
proc sameImpl(t: var TvDup; a, b: Cursor; where: var Cursor): bool

proc injected(t: var TvDup; n: Cursor): bool =
  ## Statements the duplifier may insert; temps are remembered.
  result = true
  if n.kind != TagLit:
    result = false
  elif t.hookName(n, ["=wasMoved", "=wasmoved", "=destroy"]):
    inc t.hooks
  elif t.isTempDecl(n):
    let k = kids(n)
    let s = k[0].symId
    var v = k[^1]
    if v.isTag("addr") or v.isTag("haddr"):
      t.addrOf[s] = kid(v, 0)
    else:
      t.subst[s] = v
    inc t.temps
  elif t.newobjInit(n):
    discard "initializes a lowered `newobj`"
  elif t.isOomCheck(n):
    discard
  else:
    result = false

proc show*(n: Cursor): string =
  if n.cursorIsNil: return "<nothing>"
  result = toString(n).replace("\n", " ")
  var r = ""
  var skipInfo = false
  for c in result:
    if c in {'@', '~'}: skipInfo = true
    elif skipInfo and c in {' ', ')', '('}: skipInfo = false
    if not skipInfo: r.add c
  result = r
  while "  " in result: result = result.replace("  ", " ")
  if result.len > 300: result = result.substr(0, 299) & "…"

proc movedArg(t: TvDup; n: Cursor): SymId =
  ## `=wasMoved(haddr x)` -> x
  result = NoSym
  if t.hookName(n, ["=wasMoved", "=wasmoved"]) and kids(n).len == 2:
    var a = kid(n, 1)
    if a.isTag("haddr") or a.isTag("addr"): a = kid(a, 0)
    if a.kind == Symbol: result = a.symId

proc reads(n: Cursor; s: SymId): Cursor =
  ## The first occurrence of `s` in `n`, or nil.
  result = default(Cursor)
  if n.kind == Symbol and n.symId == s: return n
  if n.kind == TagLit:
    for x in kids(n):
      let r = reads(x, s)
      if not r.cursorIsNil: return r

proc writes(t: TvDup; n: Cursor; s: SymId): bool =
  ## Does statement `n` store a new value into `s`, reading nothing of it?
  result = false
  if n.isTag("asgn") and kid(n, 0).kind == Symbol and kid(n, 0).symId == s:
    result = reads(kid(n, 1), s).cursorIsNil
  elif t.hookName(n, ["=sink", "=copy"]) and kids(n).len == 3:
    var d = kid(n, 1)
    if d.isTag("haddr") or d.isTag("addr"): d = kid(d, 0)
    result = d.kind == Symbol and d.symId == s and reads(kid(n, 2), s).cursorIsNil

proc initializes(xs: seq[Cursor]; i: int; s: SymId): bool =
  ## Is the `=wasMoved(s)` at `xs[i]` the initialization of a local declared
  ## without a value just before (`result` among them), not a move?
  result = false
  var k = i - 1
  while k >= 0:
    let y = xs[k]
    if y.kind == TagLit and (y.isTag("var") or y.isTag("result") or y.isTag("let") or
        y.isTag("gvar") or y.isTag("tvar") or y.isTag("glet") or y.isTag("tlet")) and
        kid(y, 0).kind == SymbolDef and kid(y, 0).symId == s:
      return kids(y)[^1].kind == DotToken
    if not reads(y, s).cursorIsNil: return false
    dec k

proc isControl(n: Cursor): bool =
  n.isTag("ite") or n.isTag("if") or n.isTag("case") or n.isTag("loop") or
    n.isTag("while") or n.isTag("block") or n.isTag("lab") or n.isTag("jmp") or
    n.isTag("ret") or n.isTag("raise") or n.isTag("continue") or n.isTag("break")

proc isRoutineDecl(n: Cursor): bool =
  n.isTag("proc") or n.isTag("func") or n.isTag("iterator") or n.isTag("method") or
    n.isTag("converter") or n.isTag("template") or n.isTag("macro")

proc watch(t: var TvDup; ys: seq[Cursor]; k: int; s: SymId): bool =
  ## After an inserted `=wasMoved(s)`: `s` is not read until it gets a new
  ## value. Hook calls on `s` (`=destroy`, `=wasMoved`) may see it empty.
  ## Control flow ends the watch. Returns false when the watch ended.
  result = true
  var k = k
  while result and k < ys.len:
    let y = ys[k]
    if y.isTag("scope") or y.isTag("stmts"):
      result = t.watch(flatKids(y), 0, s)
    elif isRoutineDecl(y):
      discard "not run here"
    elif t.writes(y, s) or isControl(y):
      result = false
    elif t.hookName(y, ["=destroy", "=wasMoved", "=wasmoved"]):
      discard
    else:
      let r = reads(y, s)
      if not r.cursorIsNil:
        t.err r, "`" & t.p.baseName(s) & "` is read after its `=wasMoved`, by: " & show(y)
        result = false
    inc k

type
  Triviality = enum
    PlainCopy    ## `=dup` copies the bits
    PlainAssign  ## `=copy`, `=sink` copy the bits and destroy nothing
    NoDestructor ## `=destroy`, `=wasMoved` do nothing

proc trivial(t: var TvDup; x: Cursor; what: string; how: Triviality): bool =
  ## Is `what` on the location or value `x` a no-op or a plain copy, as `how`
  ## says? An expression whose type cannot be told is not trivial.
  var x = x
  if x.isTag("haddr") or x.isTag("addr"): x = kid(x, 0)
  let ty = t.ty.typeOf(t.p, x)
  let known = not ty.cursorIsNil
  var why = ""
  if not known:
    result = x.kind in {IntLit, UIntLit, FloatLit, CharLit}
  else:
    result = true
    if how in {PlainCopy, PlainAssign} and t.ty.copiesType(t.p, ty):
      result = false
      why = "` copies more than its bits"
    if how in {PlainAssign, NoDestructor} and t.ty.destroysType(t.p, ty):
      result = false
      why = "` has a destructor"
  if not result and t.failWhy.len == 0:
    t.failWhy = (if known: what & " of `" & show(x) & "` is gone, but its type `" & show(ty) & why
                 else: what & " of `" & show(x) & "` is gone, and its type cannot be told")

proc isDefault(n: Cursor): bool =
  ## A default value: zero, nil, false, or a constructor of defaults.
  case n.kind
  of IntLit: result = n.intVal == 0
  of UIntLit: result = n.uintVal == 0'u64
  of FloatLit: result = n.floatVal == 0.0
  of CharLit: result = n.charLit == '\0'
  of TagLit:
    if n.isTag("nil") or n.isTag("false"):
      result = true
    elif n.isTag("suf"):
      result = isDefault(kid(n, 0))
    elif n.isTag("conv") or n.isTag("hconv"):
      result = isDefault(kid(n, 1))
    elif n.isTag("oconstr"):
      result = true
      for x in kids(n):
        if x.isTag("kv") and not isDefault(kid(x, 1)): return false
    elif n.isTag("tupconstr") or n.isTag("aconstr"):
      result = true
      let k = kids(n)
      for i in 1 ..< k.len:
        if not isDefault(k[i]): return false
    else:
      result = false
  else: result = false

proc cellInit(t: TvDup; x: Cursor): Cursor =
  ## The `(oconstr T …)` the output initialized the new cell `x` holds with,
  ## when `x` was bound to a lowered `newobj`.
  result = default(Cursor)
  if x.kind == Symbol:
    var v = t.outVals.getOrDefault(x.symId, default(Cursor))
    if not v.cursorIsNil and v.kind == Symbol:
      result = t.newInit.getOrDefault(v.symId, default(Cursor))

proc foldedWasMoved(t: TvDup; a: Cursor): bool =
  ## `(wasmoved (haddr (dot (deref X) F)))` right after `X = newobj(…)`: the
  ## duplifier gives the field its default value in the cell's constructor.
  result = false
  var x = kid(a, 0)
  if x.isTag("haddr") or x.isTag("addr"): x = kid(x, 0)
  if x.isTag("dot") and kid(x, 0).isTag("deref") and kid(x, 1).isSym:
    let init = t.cellInit(kid(kid(x, 0), 0))
    if not init.cursorIsNil:
      for kv in kids(init):
        if kv.isTag("kv") and kid(kv, 0).isSym and kid(kv, 0).symId == kid(x, 1).symId:
          return isDefault(kid(kv, 1))

proc droppable(a: Cursor): bool =
  a.isTag("destroy") or a.isTag("wasmoved") or a.isTag("trace")

proc trivialMagic(t: var TvDup; a: Cursor): bool =
  ## An input hook magic the duplifier may drop: on a type that owns nothing
  ## it is a no-op.
  result = false
  if a.isTag("wasmoved") and t.foldedWasMoved(a):
    result = true
  elif a.isTag("destroy") or a.isTag("wasmoved"):
    result = t.trivial(kid(a, 0), "the `" & tag(a) & "`", NoDestructor)
    if result: inc t.dropped
  elif a.isTag("trace"):
    # the lifter decides which types the cycle collector traces; the
    # duplifier drops the call when it offers no `=trace`. Checking that
    # decision is checking the lifter.
    result = true
    inc t.tracesDropped

proc retViaResult(t: var TvDup; a: Cursor; ys: seq[Cursor]; j: var int; where: var Cursor): bool =
  ## `ret x` became `result = x; …; ret result`, with only injected
  ## statements (the move's `=wasMoved`) between the two.
  result = false
  if a.isTag("ret") and j + 1 < ys.len and ys[j].isTag("asgn") and kid(ys[j], 0).kind == Symbol:
    let r = kid(ys[j], 0).symId
    var k = j + 1
    while k < ys.len and not ys[k].isTag("ret") and t.injected(ys[k]): inc k
    if k < ys.len and ys[k].isTag("ret") and kid(ys[k], 0).kind == Symbol and
        kid(ys[k], 0).symId == r and t.same(kid(a, 0), kid(ys[j], 1), where):
      j = k + 1
      result = true

proc uses(n: Cursor; s: SymId): int =
  ## How often `n` reads or writes `s` (its declaration does not count).
  result = 0
  if n.kind == Symbol:
    if n.symId == s: result = 1
  elif n.kind == TagLit:
    for x in kids(n): result += uses(x, s)

proc collectLocals(acc: var HashSet[SymId]; n: Cursor) =
  ## The `var`/`let` locals `n` declares (`result` is not one of them).
  for x in kids(n):
    if x.kind == TagLit:
      if (x.isTag("var") or x.isTag("let")) and kid(x, 0).kind == SymbolDef:
        acc.incl kid(x, 0).symId
      collectLocals(acc, x)

proc onlyCounts(t: var TvDup; n, loop: Cursor; exit: SymId; locals: HashSet[SymId];
                hooks: var int): bool =
  ## Is the effect of `n` invisible outside of `loop`, once its trivial hooks
  ## are gone? It may assign locals that nothing outside of the loop uses, and
  ## jump only to `exit`.
  result = true
  if n.kind == TagLit:
    if droppable(n):
      # its operands are dropped with it
      result = t.trivialMagic(n)
      if result: inc hooks
    elif n.isTag("asgn"):
      let x = kid(n, 0)
      result = x.kind == Symbol and x.symId in locals and
        uses(t.inRoutine, x.symId) == uses(loop, x.symId) and
        t.onlyCounts(kid(n, 1), loop, exit, locals, hooks)
    elif n.isTag("jmp"):
      result = kid(n, 0).kind == Symbol and kid(n, 0).symId == exit
    else:
      const counting = ["scope", "stmts", "continue", "var", "let", "lab", "ite", "loop",
        "le", "lt", "eq", "neq", "not", "add", "sub", "mul", "par", "suf", "conv",
        "hconv", "dot", "deref", "hderef", "true", "false", "i", "u", "c", "f", "bool"]
      result = tag(n) in counting
      for x in kids(n):
        if result: result = t.onlyCounts(x, loop, exit, locals, hooks)

proc deadHookLoop(t: var TvDup; loop, after: Cursor): bool =
  ## `while i < s.len: =destroy(s[i]); inc i` exists to run the hook. When that
  ## is trivial and only the counting is left, the duplifier deletes the loop.
  ## `after` is the statement after it, which must be the loop's exit label.
  ## Taken on trust: that the loop terminated. The hooks' contracts bound the
  ## counters, and a loop that only counts cannot do anything but stop or not.
  result = false
  if loop.isTag("loop") and after.isTag("lab") and kid(after, 0).isSym and
      not t.inRoutine.cursorIsNil:
    var locals = initHashSet[SymId]()
    collectLocals(locals, t.inRoutine)
    var hooks = 0
    let before = (t.dropped, t.tracesDropped)
    result = t.onlyCounts(loop, loop, kid(after, 0).symId, locals, hooks) and hooks > 0
    if result:
      inc t.loopsDropped
    else:
      (t.dropped, t.tracesDropped) = before

proc sameList(t: var TvDup; xs, ys: seq[Cursor]; parent: Cursor; where: var Cursor): bool =
  var i = 0
  var j = 0
  result = true
  while j < ys.len:
    var w = parent
    if i < xs.len and t.same(xs[i], ys[j], w):
      inc i
      inc j
    elif i < xs.len and t.retViaResult(xs[i], ys, j, w):
      inc i
    elif i + 1 < xs.len and droppable(xs[i]) and t.same(xs[i+1], ys[j], w) and
        t.trivialMagic(xs[i]):
      # the input magic is gone and the next statement is here: try this
      # before taking the output statement for an inserted one
      t.fail = (default(Cursor), default(Cursor))
      t.failWhy = ""
      i += 2
      inc j
    elif i + 1 < xs.len and ys[j].kind == DotToken and t.deadHookLoop(xs[i], xs[i+1]):
      t.fail = (default(Cursor), default(Cursor))
      t.failWhy = ""
      inc i
      inc j
    elif t.injected(ys[j]):
      t.fail = (default(Cursor), default(Cursor))
      t.failWhy = ""
      let m = t.movedArg(ys[j])
      if m != NoSym and not initializes(ys, j, m):
        discard t.watch(ys, j + 1, m)
      inc j
    elif i < xs.len and t.trivialMagic(xs[i]):
      t.fail = (default(Cursor), default(Cursor))
      t.failWhy = ""
      inc i
      if ys[j].kind == DotToken: inc j   # it left an empty statement
    else:
      if t.fail[0].cursorIsNil:
        t.fail = ((if i < xs.len: xs[i] else: default(Cursor)), ys[j])
      if i < xs.len and xs[i].kind == TagLit and ys[j].kind == TagLit and
          xs[i].cursorTagId == ys[j].cursorTagId:
        where = w
      else:
        where = ys[j]
      return false
  while i < xs.len and t.trivialMagic(xs[i]): inc i
  if i < xs.len:
    where = (if ys.len > 0: ys[^1] else: parent)
    if t.fail[0].cursorIsNil: t.fail = (xs[i], where)
    result = false

proc same(t: var TvDup; a, b: Cursor; where: var Cursor): bool =
  result = t.sameImpl(a, b, where)
  if not result and t.fail[0].cursorIsNil: t.fail = (a, b)

proc magicHook(t: TvDup; a, b: Cursor): bool =
  ## An input magic `(destroy X)`, `(dup X)`, … and the output's call of the
  ## hook it stands for.
  result = false
  const magics = [("destroy", "=destroy"), ("dup", "=dup"), ("wasmoved", "=wasMoved"),
                  ("copy", "=copy"), ("sink", "=sink"), ("sinkh", "=sinkh"),
                  ("trace", "=trace")]
  if a.kind == TagLit:
    for (m, h) in magics:
      if a.isTag(m):
        return t.hookName(b, [h, h.toLowerAscii])

proc rawSame(t: var TvDup; a, b: Cursor; where: var Cursor): bool

proc sameImpl(t: var TvDup; a, b: Cursor; where: var Cursor): bool =
  if isRoutineDecl(a) and isRoutineDecl(b):
    # locals are unique only within their routine
    t.ty.register(a)
    t.ty.register(b)
    if kid(a, 0).isSym: t.routine = t.p.baseName(kid(a, 0).symId)
    t.inRoutine = a
  # what the input already has, the output keeps unchanged
  let mark = t.uses
  if a.kind == TagLit and b.kind == TagLit and a.cursorTagId == b.cursorTagId:
    var w = where
    if t.rawSame(a, b, w): return true
    t.uses = mark
  if t.magicHook(a, b):
    # the hook call's arguments are the magic's, perhaps through `haddr`
    let ka = kids(a)
    let kb = kids(b)
    if ka.len + 1 != kb.len: return false
    for i in 0 ..< ka.len:
      var x = kb[i+1]
      if (x.isTag("haddr") or x.isTag("addr")) and not (ka[i].isTag("haddr") or ka[i].isTag("addr")):
        x = kid(x, 0)
      if not t.same(ka[i], x, where): return false
    inc t.hooks
    return true
  if a.isTag("emove"):
    # a move is a read; the `=wasMoved` that makes it one is checked apart
    return t.same(kid(a, 0), b, where)
  if a.isTag("dup"):
    # `=dup` of a type that owns nothing is the value itself
    return t.same(kid(a, 0), b, where) and t.trivial(kid(a, 0), "the `=dup`", PlainCopy)
  if (a.isTag("copy") or a.isTag("sinkh")) and b.isTag("asgn") and
      t.trivial(kid(a, 0), "the `=" & (if a.isTag("copy"): "copy" else: "sink") & "`", PlainAssign):
    # `=copy` and `=sink` of a type that owns nothing are an assignment
    var d = kid(b, 0)
    if d.isTag("hderef") or d.isTag("deref"): d = kid(d, 0)
    var s = kid(a, 0)
    if s.isTag("haddr") or s.isTag("addr"):
      s = kid(s, 0)
      if s.isTag("hderef") or s.isTag("deref"): s = kid(s, 0); d = kid(b, 0)
    return t.same(s, d, where) and t.same(kid(a, 1), kid(b, 1), where)
  if b.isTag("expr") and not a.isTag("expr"):
    # `(expr (stmts S…) e)`: statements hoisted into an expression
    let kb = kids(b)
    for i in 0 ..< kb.len - 1:
      for x in flatKids(kb[i]):
        if not t.injected(x): return false
    return t.same(a, kb[^1], where)
  let b = t.peel(b)
  if a.isTag("asgn") and t.hookName(b, ["=copy", "=sink"]):
    # `d = s` became `=copy(d, s)`
    let ka = kids(a)
    var kb = kids(b)
    if ka.len == 2 and kb.len == 3:
      inc t.hooks
      var d = kb[1]
      if d.isTag("haddr") or d.isTag("addr"): d = kid(d, 0)
      return t.same(ka[0], d, where) and t.same(ka[1], kb[2], where)
  if a.isTag("newref") and isAllocCast(b):
    # `(newref (ref T) v)`: the block's data part is initialized with `v`
    if not t.same(kid(a, 0), kid(b, 0), where): return false
    let init = t.newInit.getOrDefault(t.lastTemp, default(Cursor))
    return not init.cursorIsNil and kids(a).len == 2 and t.same(kid(a, 1), init, where)
  if a.isTag("newobj") and isAllocCast(b):
    # its fields are in the `oconstr` that initialized the temp; the ones
    # `newobj` leaves out get their default values there
    if not t.same(kid(a, 0), kid(b, 0), where): return false
    let init = t.newInit.getOrDefault(t.lastTemp, default(Cursor))
    let ka = kids(a)
    if ka.len > 1:
      if init.cursorIsNil: return false
      var fields = initTable[SymId, Cursor]()
      for kv in kids(init):
        if kv.isTag("kv") and kid(kv, 0).kind == Symbol: fields[kid(kv, 0).symId] = kid(kv, 1)
      var given = initHashSet[SymId]()
      for i in 1 ..< ka.len:
        if not ka[i].isTag("kv") or kid(ka[i], 0).kind != Symbol: return false
        let f = kid(ka[i], 0).symId
        given.incl f
        if not fields.hasKey(f) or not t.same(kid(ka[i], 1), fields.getOrDefault(f), where):
          return false
      # the fields `newobj` leaves out get their default values
      for f, v in fields:
        if f notin given and not isDefault(v):
          if t.failWhy.len == 0:
            t.failWhy = "the new cell's field `" & t.p.baseName(f) & "` is not given a default value"
          return false
    elif not init.cursorIsNil:
      for kv in kids(init):
        if kv.isTag("kv") and not isDefault(kid(kv, 1)):
          if t.failWhy.len == 0:
            t.failWhy = "the new cell's field `" & show(kid(kv, 0)) & "` is not given a default value"
          return false
    return true
  if a.isTag("hderef") and b.isTag("deref"):
    return t.same(kid(a, 0), kid(b, 0), where)
  if a.isTag("haddr") and b.isTag("addr"):
    return t.same(kid(a, 0), kid(b, 0), where)
  result = t.rawSame(a, b, where)

proc rawSame(t: var TvDup; a, b: Cursor; where: var Cursor): bool =
  if a.kind != b.kind:
    where = b
    return false
  case a.kind
  of TagLit:
    if a.cursorTagId != b.cursorTagId:
      where = b
      result = false
    else:
      result = t.sameList(flatKids(a), flatKids(b), b, where)
  of Symbol, SymbolDef: result = a.symId == b.symId
  of IntLit: result = a.intVal == b.intVal
  of UIntLit: result = a.uintVal == b.uintVal
  of FloatLit: result = a.floatVal == b.floatVal
  of CharLit: result = a.charLit == b.charLit
  of StrLit, Ident: result = a.strVal == b.strVal
  of DotToken: result = true
  else: result = false
  if not result and where.cursorIsNil: where = b

# ---------------------------------------------------------------- ownership

proc stripValue(n: Cursor): Cursor =
  ## Looks through conversions and statement-list expressions at the value.
  result = n
  while true:
    if result.isTag("conv") or result.isTag("hconv") or result.isTag("dconv") or
        result.isTag("cast"):
      result = kid(result, 1)
    elif result.isTag("baseobj"):
      result = kids(result)[^1]
    elif result.isTag("expr"):
      result = kids(result)[^1]
    else:
      return

proc isLocation(t: var TvDup; n: Cursor): bool =
  if n.kind == Symbol:
    result = t.ty.isVariable(t.p, n.symId)
  else:
    result = n.isTag("dot") or n.isTag("tupat") or n.isTag("pat") or n.isTag("at") or
             n.isTag("arrat") or n.isTag("deref") or n.isTag("hderef")

proc movedTarget(t: TvDup; n: Cursor): Cursor =
  ## `=wasMoved(haddr L)` -> L
  result = default(Cursor)
  if t.hookName(n, ["=wasMoved", "=wasmoved"]) and kids(n).len == 2:
    result = kid(n, 1)
    if result.isTag("haddr") or result.isTag("addr"): result = kid(result, 0)

proc collectSlots(t: TvDup; n: Cursor; acc: var seq[Cursor]) =
  ## The locations the `=wasMoved` calls in `n` empty, in order; control
  ## flow and nested routines are not looked into.
  let tg = t.movedTarget(n)
  if not tg.cursorIsNil:
    acc.add tg
  elif n.kind == TagLit and not isControl(n) and not isRoutineDecl(n):
    for x in kids(n): t.collectSlots(x, acc)

proc credit(t: var TvDup; level, start: int; loc: Cursor): bool =
  ## Finds the `=wasMoved(loc)` that empties `loc` after a move out of it:
  ## in the statement list `level`, the first not yet credited one from
  ## statement `start` on, before control flow. It may sit inside a
  ## statement: the duplifier defers it past the call that takes the value.
  result = false
  var i = max(start, 0)
  while i < t.stack[level].xs.len:
    for j in 0 ..< t.stack[level].slots[i].len:
      if not t.stack[level].used[i][j] and eqTree(t.stack[level].slots[i][j], loc):
        t.stack[level].used[i][j] = true
        return true
    let x = t.stack[level].xs[i]
    if isControl(x) and not t.isOomCheck(x):
      return false   # the out-of-memory check does not come back
    inc i

proc rootIsResult(t: TvDup; n: Cursor): bool =
  var n = n
  while n.kind == TagLit and (n.isTag("dot") or n.isTag("tupat") or n.isTag("at") or
      n.isTag("arrat")):
    n = kid(n, 0)
  result = n.kind == Symbol and t.ty.isResult(n.symId)

proc refPointee(t: var TvDup; refType: Cursor): Cursor =
  ## `T` of `ref T`, through aliases.
  result = refType
  let b = body(t.p, refType)
  if not b.cursorIsNil and b.isTag("ref"): result = kid(b, 0)

proc isConstr(n: Cursor): bool =
  n.isTag("oconstr") or n.isTag("tupconstr") or n.isTag("aconstr") or
    n.isTag("newobj") or n.isTag("newref")

proc consume(t: var TvDup; k: int; v: Cursor; what: string)

proc owningParts(t: var TvDup; k: int; n: Cursor) =
  ## The parts of a constructor whose value is owned are owning positions.
  let kn = kids(n)
  case tag(n)
  of "oconstr", "newobj":
    var objType = kn[0]
    if n.isTag("newobj"): objType = t.refPointee(objType)
    for i in 1 ..< kn.len:
      if kn[i].isTag("kv") and kid(kn[i], 0).isSym:
        let f = fieldType(t.p, objType, kid(kn[i], 0).symId)
        if f.cursorIsNil or not hasPragma(kid(f, 2), "cursor"):
          t.consume(k, kid(kn[i], 1), "a field of `" & show(kn[0]) & "`")
  of "tupconstr", "aconstr":
    for i in 1 ..< kn.len: t.consume(k, kn[i], "an element of `" & show(kn[0]) & "`")
  of "newref":
    if kn.len == 2: t.consume(k, kn[1], "a new `ref`")
  else: discard

proc consume(t: var TvDup; k: int; v: Cursor; what: string) =
  ## `v` goes into an owning position in statement `k` of the innermost
  ## statement list.
  # a value that stays where it was is a copy: fine when copying the type
  # is copying its bits. Otherwise it is a move, and the source must not be
  # destroyed again: fine when it has no destructor.
  let vt = t.ty.typeOf(t.p, v)
  let known = not vt.cursorIsNil
  if known and not (t.ty.copiesType(t.p, vt) and t.ty.destroysType(t.p, vt)): return
  var src = stripValue(v)
  if isConstr(src):
    # a constructor in an owning position owns its parts
    t.owningParts(k, src)
    return
  var level = t.stack.len - 1
  let stmt = t.stack[level].xs[k]
  var start = k   # the consuming statement itself may hold the `=wasMoved`
  var steps = 0
  while src.kind == Symbol and t.tempInit.hasKey(src.symId) and steps < 20:
    # a temp: the move happened where it was bound, perhaps in an enclosing
    # statement list
    inc steps
    let init = stripValue(t.tempInit.getOrDefault(src.symId))
    var found = false
    var l = t.stack.len - 1
    while not found and l >= 0:
      for i in 0 ..< t.stack[l].xs.len:
        let d = t.stack[l].xs[i]
        if (d.isTag("cursor") or d.isTag("var") or d.isTag("let")) and
            kid(d, 0).kind == SymbolDef and kid(d, 0).symId == src.symId:
          start = i + 1
          level = l
          found = true
      dec l
    if not found:
      level = t.stack.len - 1
      start = 0
    src = init
  if isConstr(src) or not t.isLocation(src): return   # a fresh value
  if (stmt.isTag("ret") or stmt.isTag("raise")) and t.rootIsResult(src):
    return   # `result` is handed over, not destroyed
  inc t.moves
  if not t.credit(level, start, src):
    t.err src, (if known: "" else: "(type unknown) ") & "`" & show(src) & "` is moved into " &
      what & " but not emptied with `=wasMoved`, in: " & show(stmt)

proc sinkParams(t: var TvDup; callee: Cursor): seq[bool] =
  ## Which parameters of `callee` are `sink`?
  result = @[]
  if callee.kind == Symbol:
    let d = t.p.decl(callee.symId)
    if not d.cursorIsNil and isRoutineTag(tag(d)):
      for x in kids(asRoutine(d).params):
        if x.isTag("param"): result.add kid(x, 3).isTag("sink")
      return
    let pt = t.ty.typeOf(t.p, callee)
    var b = body(t.p, pt)
    if not b.cursorIsNil and b.isTag("closureTuple"): b = kid(b, 0)
    if not b.cursorIsNil and b.isTag("proctype"):
      for x in kids(kid(b, 1)):
        if x.isTag("param"): result.add kid(x, 3).isTag("sink")

proc ownList(t: var TvDup; n: Cursor)

proc ownExpr(t: var TvDup; k: int; n: Cursor) =
  ## The owning positions in `n`, part of statement `k`.
  if n.kind != TagLit: return
  if n.isTag("stmts") or n.isTag("scope"):
    t.ownList(n)
    return
  if isRoutineDecl(n):
    let r = asRoutine(n)
    if kid(n, 0).isSym: t.routine = t.p.baseName(kid(n, 0).symId)
    if not hasPragma(r.pragmas, "nodestroy") and r.typevars.isDot and
        not n.isTag("template") and not n.isTag("macro"):
      # the duplifier leaves `.nodestroy` routines (hooks among them),
      # generic ones and templates alone
      t.ty.register(n)
      t.ownList(r.body)
    return
  if n.isTag("type") or n.isTag("cursor"):
    return
  let kn = kids(n)
  case tag(n)
  of "var", "let", "gvar", "glet", "tvar", "tlet", "result":
    if kn.len >= 5 and not kn[4].isDot and t.ty.ownedType(t.p, kn[3]):
      t.consume(k, kn[4], "`" & t.p.baseName(kn[0].symId) & "`")
    if kn.len >= 5: t.ownExpr(k, kn[4])
    return
  of "asgn":
    var known = false
    if not t.ty.borrows(t.p, kn[0]) and t.ty.ownedExpr(t.p, kn[0], known):
      t.consume(k, kn[1], "`" & show(kn[0]) & "`")
  of "call", "cmd", "proccall":
    # the duplifier calls `=sink` only where the program does
    if not t.hookName(n, ["="]):
      let sinks = t.sinkParams(kn[0])
      for i in 1 ..< kn.len:
        if i - 1 < sinks.len and sinks[i-1]:
          t.consume(k, kn[i], "a sink parameter of `" & show(kn[0]) & "`")
  of "newobj", "newref":
    t.owningParts(k, n)   # the new cell owns its parts
  else: discard
  for x in kn: t.ownExpr(k, x)

proc ownList(t: var TvDup; n: Cursor) =
  var m = Moves(xs: flatKids(n))
  for x in m.xs:
    var acc: seq[Cursor] = @[]
    t.collectSlots(x, acc)
    m.used.add newSeq[bool](acc.len)
    m.slots.add acc
  t.stack.add m
  let level = t.stack.len - 1
  for k in 0 ..< t.stack[level].xs.len:
    let x = t.stack[level].xs[k]
    t.ownExpr(k, x)
  t.stack.setLen level

proc collectVals(t: var TvDup; n: Cursor) =
  if n.kind != TagLit: return
  if n.isTag("var") or n.isTag("let") or n.isTag("cursor"):
    let k = kids(n)
    if k.len >= 5 and k[0].kind == SymbolDef: t.outVals[k[0].symId] = k[4]
  for x in kids(n): t.collectVals(x)

proc checkModule*(t: var TvDup; inputFile, outputFile: string) =
  t.module = outputFile
  let a = t.p.loadFile(inputFile)
  let b = t.p.loadFile(outputFile)
  t.inputDefs = initHashSet[SymId]()
  collectDefs(t.inputDefs, a)
  t.subst = initTable[SymId, Cursor]()
  t.addrOf = initTable[SymId, Cursor]()
  t.newInit = initTable[SymId, Cursor]()
  t.uses = initTable[SymId, int]()
  var where = default(Cursor)
  t.fail = (default(Cursor), default(Cursor))
  t.failWhy = ""
  t.ty.register(a)
  t.ty.register(b)
  t.outVals = initTable[SymId, Cursor]()
  t.collectVals(b)
  if not t.sameList(flatKids(a), flatKids(b), b, where):
    t.err where, "the output is not the input with hook calls and temps added" &
      (if t.failWhy.len > 0: ": " & t.failWhy else: "") & "\n  input:  " &
      show(t.fail[0]) & "\n  output: " & show(t.fail[1])
  # temps from the output's declarations, not from the alignment: it may
  # have stopped early
  t.tempInit = initTable[SymId, Cursor]()
  for sym, v in t.outVals:
    if sym notin t.inputDefs: t.tempInit[sym] = v
  t.ownList(b)
