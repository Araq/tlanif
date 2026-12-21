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
## - `newobj` is lowered to `allocFixed`, a nil check and an `oconstr`.
##
## **Moves.** Putting a temp's initializer back is only right if nothing
## between the temp and its use changes it, and that is what a move does: it
## reads `x` into the temp and `=wasMoved(x)` empties it. So after an
## inserted `=wasMoved(x)`, `x` must not be read until it is assigned or
## destroyed.

import std / [tables, sets, strutils, assertions]
import ir

const NoSym = SymId(0)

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
    dropped*: int                 ## input hook magics on trivial types dropped

proc err(t: var TvDup; n: Cursor; msg: string) =
  var w = infoStr(n)
  if w.len == 0: w = t.module
  t.errors.add w & " Error: duplifier: " & msg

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

proc flatKids(n: Cursor): seq[Cursor] =
  result = @[]
  for x in kids(n): flatten(result, x)

proc collectDefs(t: var TvDup; n: Cursor) =
  for x in kids(n):
    if x.kind == SymbolDef: t.inputDefs.incl x.symId
    elif x.kind == TagLit: t.collectDefs(x)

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

proc show(n: Cursor): string =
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

proc trivialMagic(t: var TvDup; a: Cursor): bool =
  ## An input hook magic the duplifier may drop: on a type with nothing to
  ## destroy or trace it is a no-op. (Not checked yet: that the type is
  ## trivial.)
  result = a.isTag("destroy") or a.isTag("trace") or a.isTag("wasmoved")
  if result: inc t.dropped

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
    elif t.injected(ys[j]):
      t.fail = (default(Cursor), default(Cursor))
      let m = t.movedArg(ys[j])
      if m != NoSym and not initializes(ys, j, m):
        discard t.watch(ys, j + 1, m)
      inc j
    elif i < xs.len and t.trivialMagic(xs[i]):
      t.fail = (default(Cursor), default(Cursor))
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
  if a.isTag("emove") or a.isTag("dup"):
    # a move is a plain read; `=dup` of a trivial type is the value itself
    return t.same(kid(a, 0), b, where)
  if (a.isTag("copy") or a.isTag("sinkh")) and b.isTag("asgn"):
    # `=copy` and `=sink` of a trivial type are an assignment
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
      for i in 1 ..< ka.len:
        if not ka[i].isTag("kv") or kid(ka[i], 0).kind != Symbol: return false
        let f = kid(ka[i], 0).symId
        if not fields.hasKey(f) or not t.same(kid(ka[i], 1), fields.getOrDefault(f), where):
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

proc checkModule*(t: var TvDup; inputFile, outputFile: string) =
  t.module = outputFile
  let a = t.p.loadFile(inputFile)
  let b = t.p.loadFile(outputFile)
  t.inputDefs = initHashSet[SymId]()
  t.collectDefs(a)
  t.subst = initTable[SymId, Cursor]()
  t.addrOf = initTable[SymId, Cursor]()
  t.newInit = initTable[SymId, Cursor]()
  t.uses = initTable[SymId, int]()
  var where = default(Cursor)
  t.fail = (default(Cursor), default(Cursor))
  if not t.sameList(flatKids(a), flatKids(b), b, where):
    t.err where, "the output is not the input with hook calls and temps added\n  input:  " &
      show(t.fail[0]) & "\n  output: " & show(t.fail[1])
