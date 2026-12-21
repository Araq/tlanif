#
#           profnif — translation validation of hexer's destroyer
#        (c) Copyright 2026 Andreas Rumpf
#
#    See the file "license.txt", included in this distribution.
#

## Checks one run of the destroyer: its input (`<m>.duplifier.nif`) and its
## output (`<m>.destroyer.nif`), as `NIMONY_PASS_DUMP` writes them.
##
## 1. **Erasure.** Remove what the destroyer may insert, `=destroy` calls and
##    the `exitExc` save/restore around them, and treat `(stmts …)` as
##    transparent: the output must then be the input. Lifted hooks appended
##    at the end of the module are the only other addition.
## 2. **Linearity.** Every owned local, and every `sink` parameter, is
##    destroyed exactly once on every path: it is live when it is destroyed,
##    dead when its scope ends or a jump, `continue` or `ret` leaves it, the
##    same on both sides of every join, and never used after its destroy.
##
## Which types own something is decided here, not taken from the destroyer:
## a type with a lifecycle hook, a `ref`, a closure, or an aggregate with
## such a component (`{.cursor.}` fields do not count). A forgotten local is therefore a leak, not a silent
## agreement. The destroyer's moves need no special case: the duplifier
## already put `=wasMoved` after them, so the destroy still runs.

import std / [tables, sets, strutils, assertions]
import ir

const NoSym = SymId(0)

type
  Status = enum
    Live, Dead

  Flow = object
    st: Table[SymId, Status]   ## owned locals in scope; missing: not declared
    dead: bool                 ## control cannot reach this point

  ScopeKind = enum
    skOther, skLoop

  Scope = object
    kind: ScopeKind
    locals: seq[SymId]
    labels: seq[SymId]

  Tv* = object
    p*: Program
    errors*: seq[string]
    routines*: int             ## routines whose linearity was checked
    destroys*: int             ## destroy calls checked
    ownCache: Table[SymId, bool]
    inProgress: HashSet[SymId]
    module: string
    # per routine
    routine: string
    scopes: seq[Scope]
    pending: Table[SymId, Flow]
    loops: seq[(int, Flow)]    ## scope index of a loop, its entry state
    locals: HashSet[SymId]
    cursors: HashSet[SymId]    ## the duplifier destroys old values through them
    hooks: Table[SymId, SymId] ## local -> the destroy hook of its type
    types: Table[SymId, Cursor] ## owned local -> its type
    byAddr: HashSet[SymId]     ## destroyed through its address: may be clobbered
    inputRoutines: HashSet[SymId]

proc err(t: var Tv; n: Cursor; msg: string) =
  var w = infoStr(n)
  if w.len == 0: w = t.module
  t.errors.add w & " Error: destroyer: " & (if t.routine.len > 0: t.routine & ": " else: "") & msg

proc name(t: Tv; s: SymId): string = "`" & t.p.baseName(s) & "`"

# ---------------------------------------------------------------- ownership

proc ownedType(t: var Tv; n: Cursor): bool =
  ## Does a value of type `n` own something its destructor releases?
  result = false
  case n.kind
  of Symbol:
    let s = n.symId
    if t.ownCache.hasKey(s): return t.ownCache.getOrDefault(s)
    if s in t.inProgress: return false
    t.inProgress.incl s
    let d = t.p.decl(s)
    var r = false
    if not d.cursorIsNil and d.isTag("type"):
      let k = kids(d)
      if k.len >= 5:
        # any lifecycle hook makes a type a resource: the lifter derives the
        # missing ones, `=destroy` included
        for h in ["destroy", "wasmoved", "dup", "copy", "sink", "trace"]:
          if hasPragma(k[3], h): r = true
        if not r: r = t.ownedType(k[4])
    t.inProgress.excl s
    t.ownCache[s] = r
    result = r
  of TagLit:
    case tag(n)
    of "ref":
      result = true
    of "object":
      let k = kids(n)
      for i in 0 ..< k.len:
        if i == 0:
          if not k[0].isDot and t.ownedType(k[0]): return true
        elif k[i].isTag("fld"):
          # a `{.cursor.}` field is a non-owning alias
          if not hasPragma(kid(k[i], 2), "cursor") and t.ownedType(kid(k[i], 3)): return true
    of "tuple", "closureTuple":
      for x in kids(n):
        if x.isTag("fld"):
          if t.ownedType(kid(x, 3)): return true
        elif x.isTag("kv"):
          if t.ownedType(kid(x, 1)): return true     # a named field
        elif t.ownedType(x): return true
    of "array", "distinct", "sink":
      result = t.ownedType(kid(n, 0))
    of "proctype":
      for x in kids(n):
        if x.isTag("pragmas") and hasPragma(x, "closure"): return true
    else:
      result = false
  else:
    result = false

proc typeHook(t: var Tv; n: Cursor): SymId =
  ## The destroy hook a nominal type declares, or `NoSym`.
  result = NoSym
  if n.kind == Symbol:
    let d = t.p.decl(n.symId)
    if not d.cursorIsNil and d.isTag("type"):
      let k = kids(d)
      if k.len >= 5:
        let a = pragmaArgs(k[3], "destroy")
        if a.len > 0 and a[0].isSym: result = a[0].symId

# ---------------------------------------------------------------- shapes

proc destroyArg(t: Tv; n: Cursor; hook, arg: var SymId; byAddr: var bool): bool =
  ## `(call =destroy… x)` or `(call =destroy… (haddr x))`.
  result = false
  byAddr = false
  if n.isTag("call"):
    let k = kids(n)
    if k.len == 2 and k[0].kind == Symbol and t.p.baseName(k[0].symId).startsWith("=destroy"):
      var a = k[1]
      if a.isTag("haddr") or a.isTag("addr"):
        a = kid(a, 0)
        byAddr = true
      if a.kind == Symbol:
        hook = k[0].symId
        arg = a.symId
        result = true

proc isExitExc(t: Tv; s: SymId): bool =
  t.p.baseName(s).startsWith("`exitExc")

proc injected(t: Tv; n: Cursor; afterSave: var bool): bool =
  ## Statements the destroyer may insert.
  var h = NoSym
  var a = NoSym
  var byAddr = false
  result = false
  if t.destroyArg(n, h, a, byAddr):
    result = true
  elif n.isTag("let"):
    let k = kids(n)
    result = k.len >= 1 and k[0].kind == SymbolDef and t.isExitExc(k[0].symId)
    afterSave = result
  elif n.isTag("asgn"):
    let k = kids(n)
    if k.len == 2:
      if k[1].kind == Symbol and t.isExitExc(k[1].symId): result = true
      elif afterSave and k[1].isTag("nil"): result = true
    afterSave = false

proc collectLabelsInto(acc: var seq[SymId]; body: Cursor) =
  for x in kids(body):
    if x.isTag("lab"):
      let l = kid(x, 0)
      if l.isSym: acc.add l.symId
    elif x.isTag("stmts") or x.isTag("always"):
      collectLabelsInto(acc, x)

proc labelsOf(body: Cursor): seq[SymId] =
  result = @[]
  if body.isTag("stmts") or body.isTag("scope"): collectLabelsInto(result, body)

# ---------------------------------------------------------------- erasure

proc flatten(acc: var seq[Cursor]; n: Cursor) =
  if n.isTag("stmts"):
    for x in kids(n): flatten(acc, x)
  else:
    acc.add n

proc flatKids(n: Cursor): seq[Cursor] =
  result = @[]
  for x in kids(n): flatten(result, x)

proc sameTree(t: var Tv; a, b: Cursor; where: var Cursor): bool

proc sameList(t: var Tv; xs, ys: seq[Cursor]; atRoot: bool; parent: Cursor;
              where: var Cursor): bool =
  ## `ys` is `xs` with inserted statements.
  var i = 0
  var j = 0
  var afterSave = false
  result = true
  while j < ys.len:
    var w = parent
    if i < xs.len and t.sameTree(xs[i], ys[j], w):
      inc i
      inc j
      afterSave = false
    elif t.injected(ys[j], afterSave):
      inc j
    elif atRoot and i >= xs.len and ys[j].kind == TagLit and isRoutineTag(tag(ys[j])):
      inc j     # a lifted hook
    else:
      # descend into the matching statement for a precise location
      if i < xs.len and xs[i].kind == TagLit and ys[j].kind == TagLit and
          xs[i].cursorTagId == ys[j].cursorTagId:
        where = w
      else:
        where = ys[j]
      return false
  if i < xs.len:
    where = (if ys.len > 0: ys[^1] else: parent)
    result = false

proc sameTree(t: var Tv; a, b: Cursor; where: var Cursor): bool =
  if a.kind != b.kind:
    where = b
    return false
  case a.kind
  of TagLit:
    if a.cursorTagId != b.cursorTagId:
      where = b
      result = false
    else:
      result = t.sameList(flatKids(a), flatKids(b), false, b, where)
  of Symbol, SymbolDef: result = a.symId == b.symId
  of IntLit: result = a.intVal == b.intVal
  of UIntLit: result = a.uintVal == b.uintVal
  of FloatLit: result = a.floatVal == b.floatVal
  of CharLit: result = a.charLit == b.charLit
  of StrLit, Ident: result = a.strVal == b.strVal
  of DotToken: result = true
  else: result = false
  if not result and where.cursorIsNil: where = b

# ---------------------------------------------------------------- linearity

proc join(t: var Tv; a, b: Flow; at: Cursor): Flow =
  if a.dead: return b
  if b.dead: return a
  result = a
  for s, v in b.st:
    if not a.st.hasKey(s):
      t.err at, t.name(s) & " is declared on some paths into this point only"
    elif a.st.getOrDefault(s) != v:
      t.err at, t.name(s) & " is destroyed on some paths into this point only"
  for s, _ in a.st:
    if not b.st.hasKey(s):
      t.err at, t.name(s) & " is declared on some paths into this point only"

proc leaks(t: var Tv; f: Flow; fromScope: int; at: Cursor; how: string) =
  ## Locals of the scopes `fromScope..^1` must be dead when control leaves them.
  var live: seq[SymId] = @[]
  for i in fromScope ..< t.scopes.len:
    for s in t.scopes[i].locals:
      if f.st.getOrDefault(s, Dead) == Live: live.add s
  for s in live:
    t.err at, t.name(s) & " is not destroyed " & how

proc without(t: Tv; f: Flow; fromScope: int): Flow =
  ## `f` with the locals of scopes `fromScope..^1` gone.
  result = f
  for i in fromScope ..< t.scopes.len:
    for s in t.scopes[i].locals: result.st.del s

proc walk(t: var Tv; f: var Flow; n: Cursor)

proc openScope(t: var Tv; kind: ScopeKind; body: Cursor) =
  t.scopes.add Scope(kind: kind, locals: @[], labels: labelsOf(body))

proc closeScope(t: var Tv; f: var Flow; at: Cursor) =
  if not f.dead: t.leaks(f, t.scopes.len - 1, at, "at the end of its scope")
  f = t.without(f, t.scopes.len - 1)
  discard t.scopes.pop

proc nested(t: var Tv; f: var Flow; body: Cursor) =
  ## A branch or loop body: a scope of its own.
  t.openScope(skOther, body)
  t.walk(f, body)
  t.closeScope(f, body)

proc walkKids(t: var Tv; f: var Flow; n: Cursor) =
  for x in kids(n): t.walk(f, x)

proc declare(t: var Tv; f: var Flow; n: Cursor) =
  let k = kids(n)
  if k.len < 5 or k[0].kind != SymbolDef: return
  t.walk(f, k[4])
  let s = k[0].symId
  t.locals.incl s
  if t.isExitExc(s) or not t.ownedType(k[3]): return
  t.hooks[s] = t.typeHook(k[3])
  t.types[s] = k[3]
  if t.scopes.len > 0 and s notin t.scopes[^1].locals: t.scopes[^1].locals.add s
  if f.dead: return
  if f.st.getOrDefault(s, Dead) == Live and f.st.hasKey(s):
    t.err n, t.name(s) & " is declared again while it is still live"
  f.st[s] = Live

proc destroy(t: var Tv; f: var Flow; n: Cursor; hook, s: SymId) =
  if f.dead: return
  inc t.destroys
  if f.st.hasKey(s):
    if f.st.getOrDefault(s) == Dead:
      t.err n, t.name(s) & " is destroyed twice"
    f.st[s] = Dead
    let h = t.hooks.getOrDefault(s, NoSym)
    if h != NoSym and h != hook:
      t.err n, t.name(s) & " is destroyed by `" & t.p.symName(hook) &
               "`, its type's hook is `" & t.p.symName(h) & "`"
  elif s in t.cursors:
    discard "the duplifier's `=destroy` of an overwritten value"
  elif s in t.locals and s notin t.hooks:
    t.err n, "destroys " & t.name(s) & ", whose type owns nothing"
  elif s in t.locals:
    t.err n, "destroys " & t.name(s) & " outside of its scope"

proc branches(t: var Tv; f: var Flow; outs: seq[Flow]; at: Cursor) =
  var r = Flow(dead: true)
  for o in outs: r = t.join(r, o, at)
  f = r

proc plainComponent(t: var Tv; s: SymId; i: int): bool =
  ## Does component `i` of the tuple local `s` own nothing?
  result = false
  let typ = t.types.getOrDefault(s)
  if not typ.cursorIsNil and typ.isTag("tuple"):
    let k = kids(typ)
    if i < k.len:
      let c = if k[i].isTag("kv"): kid(k[i], 1) elif k[i].isTag("fld"): kid(k[i], 3) else: k[i]
      result = not t.ownedType(c)

proc walk(t: var Tv; f: var Flow; n: Cursor) =
  case n.kind
  of Symbol:
    if not f.dead and f.st.getOrDefault(n.symId, Live) == Dead and f.st.hasKey(n.symId):
      t.err n, t.name(n.symId) & " is used after its destroy"
  of TagLit:
    let tg = tag(n)
    case tg
    of "var", "let":
      t.declare(f, n)
    of "cursor", "result", "gvar", "glet", "tvar", "tlet", "const":
      let k = kids(n)
      if k.len >= 5:
        if k[0].kind == SymbolDef and tg in ["cursor", "result"]:
          t.locals.incl k[0].symId
          if tg == "cursor": t.cursors.incl k[0].symId
        t.walk(f, k[4])
    of "call":
      var h = NoSym
      var a = NoSym
      var byAddr = false
      if t.destroyArg(n, h, a, byAddr):
        if byAddr: t.byAddr.incl a
        t.destroy(f, n, h, a)
      else: t.walkKids(f, n)
    of "asgn":
      # the duplifier lowers `x = v` to `=destroy(x); x = v`: an owned local
      # is live again after it. Whether a live value is overwritten is the
      # duplifier's property, not the destroyer's.
      let k = kids(n)
      if k.len == 2 and k[0].kind == Symbol and f.st.hasKey(k[0].symId):
        t.walk(f, k[1])
        if not f.dead: f.st[k[0].symId] = Live
      else:
        t.walkKids(f, n)
    of "tupat":
      # `=destroy` takes a value: it leaves the local's own storage alone, so
      # a component that owns nothing can still be read (the eraiser's
      # `ret (tupat tmp 0)` reads the error code of a destroyed `tmp`)
      let k = kids(n)
      if k.len == 2 and k[0].kind == Symbol and k[1].kind == IntLit and
          f.st.getOrDefault(k[0].symId, Live) == Dead and k[0].symId notin t.byAddr and
          t.plainComponent(k[0].symId, int(k[1].intVal)):
        discard
      else:
        t.walkKids(f, n)
    of "stmts", "always":
      t.walkKids(f, n)
    of "scope":
      t.openScope(skOther, n)
      t.walkKids(f, n)
      t.closeScope(f, n)
    of "ite":
      let k = kids(n)
      t.walk(f, k[0])
      var a = f
      t.nested(a, k[1])
      var b = f
      if k.len > 2 and not k[2].isDot: t.nested(b, k[2])
      t.branches(f, @[a, b], n)
    of "if":
      var cur = f
      var outs: seq[Flow] = @[]
      var hasElse = false
      for br in kids(n):
        if br.isTag("elif"):
          t.walk(cur, kid(br, 0))
          var x = cur
          t.nested(x, kid(br, 1))
          outs.add x
        elif br.isTag("else"):
          var x = cur
          t.nested(x, kid(br, 0))
          outs.add x
          hasElse = true
      if not hasElse: outs.add cur
      t.branches(f, outs, n)
    of "case":
      let k = kids(n)
      t.walk(f, k[0])
      var outs: seq[Flow] = @[]
      var hasElse = false
      for i in 1 ..< k.len:
        var x = f
        if k[i].isTag("of"):
          t.nested(x, kid(k[i], 1))
          outs.add x
        elif k[i].isTag("else"):
          t.nested(x, kid(k[i], 0))
          outs.add x
          hasElse = true
      if not hasElse: outs.add f
      t.branches(f, outs, n)
    of "loop":
      t.openScope(skLoop, n)
      t.loops.add (t.scopes.len - 1, f)
      var body = f
      t.walkKids(body, n)
      if not body.dead:
        # falling off the end is a back-edge too
        let (li, entry) = t.loops[^1]
        let back = t.without(body, li + 1)
        for s, v in entry.st:
          if back.st.getOrDefault(s, v) != v:
            t.err n, t.name(s) & " changes its state in a loop iteration"
      discard t.loops.pop
      discard t.scopes.pop
      f.dead = true
    of "continue":
      if not f.dead:
        if t.loops.len == 0:
          t.err n, "`continue` outside of a loop"
        else:
          let (li, entry) = t.loops[^1]
          t.leaks(f, li + 1, n, "before `continue`")
          let back = t.without(f, li + 1)
          for s, v in entry.st:
            if back.st.getOrDefault(s, v) != v:
              t.err n, t.name(s) & " changes its state in a loop iteration"
      f.dead = true
    of "while":
      let k = kids(n)
      t.walk(f, k[0])
      var body = f
      t.nested(body, k[1])
      if not body.dead:
        for s, v in f.st:
          if body.st.getOrDefault(s, v) != v:
            t.err n, t.name(s) & " changes its state in a loop iteration"
    of "block":
      let k = kids(n)
      var body = f
      t.nested(body, k[^1])
      f = body
      if k[0].isSym and t.pending.hasKey(k[0].symId):
        f = t.join(f, t.pending.getOrDefault(k[0].symId), n)
        t.pending.del k[0].symId
    of "jmp":
      if not f.dead:
        let l = kid(n, 0).symId
        var owner = t.scopes.len - 1
        while owner >= 0 and l notin t.scopes[owner].labels: dec owner
        var g = f
        if owner >= 0:
          t.leaks(f, owner + 1, n, "before this jump")
          g = t.without(f, owner + 1)
        if t.pending.hasKey(l):
          g = t.join(t.pending.getOrDefault(l), g, n)
        t.pending[l] = g
      f.dead = true
    of "lab":
      let l = kid(n, 0).symId
      if t.pending.hasKey(l):
        f = t.join(f, t.pending.getOrDefault(l), n)
        t.pending.del l
    of "ret", "raise":
      t.walkKids(f, n)
      if not f.dead: t.leaks(f, 0, n, "before it leaves the routine")
      f.dead = true
    of "proc", "func", "converter", "method", "iterator":
      discard "checked on its own"
    of "type", "template", "macro", "pragmas", "importc":
      discard
    else:
      t.walkKids(f, n)
  else:
    discard

proc checkBody(t: var Tv; body: Cursor; params: Cursor; hasParams: bool) =
  var f = Flow()
  t.scopes = @[]
  t.pending = initTable[SymId, Flow]()
  t.loops = @[]
  t.locals = initHashSet[SymId]()
  t.cursors = initHashSet[SymId]()
  t.types = initTable[SymId, Cursor]()
  t.byAddr = initHashSet[SymId]()
  t.hooks = initTable[SymId, SymId]()
  t.openScope(skOther, body)
  if hasParams and params.isTag("params"):
    for p in kids(params):
      let k = kids(p)
      if k.len >= 4 and k[0].kind == SymbolDef:
        if k[3].isTag("sink") and t.ownedType(kid(k[3], 0)):
          let s = k[0].symId
          t.hooks[s] = t.typeHook(kid(k[3], 0))
          t.scopes[0].locals.add s
          f.st[s] = Live
  t.walkKids(f, body)
  t.closeScope(f, body)

proc checkRoutines(t: var Tv; n: Cursor) =
  ## Every routine of the output that the input has too, nested ones included.
  for x in kids(n):
    if x.kind == TagLit and tag(x) in ["proc", "func", "converter", "method", "iterator"]:
      let r = asRoutine(x)
      let generic = not r.typevars.isDot
      let opaque = hasPragma(r.pragmas, "nodestroy") or hasPragma(r.pragmas, "assembler")
      let skipIter = tag(x) == "iterator" and not (hasPragma(r.pragmas, "closure") or
                                                    hasPragma(r.pragmas, "passive"))
      if r.name in t.inputRoutines and not generic and not opaque and not skipIter and
          r.body.isTag("stmts"):
        t.routine = t.p.baseName(r.name)
        inc t.routines
        t.checkBody(r.body, r.params, true)
        t.routine = ""
        t.checkRoutines(r.body)
    elif x.kind == TagLit and tag(x) in ["stmts", "scope", "ite", "loop", "elif", "else",
                                         "of", "if", "case", "while", "block"]:
      t.checkRoutines(x)

proc collectRoutines(t: var Tv; n: Cursor) =
  for x in kids(n):
    if x.kind == TagLit:
      if isRoutineTag(tag(x)):
        let k = sub(x)
        if k.kind == SymbolDef: t.inputRoutines.incl k.symId
      t.collectRoutines(x)

proc checkModule*(t: var Tv; inputFile, outputFile: string) =
  t.module = outputFile
  let a = t.p.loadFile(inputFile)
  let b = t.p.loadFile(outputFile)
  var where = default(Cursor)
  if not t.sameList(flatKids(a), flatKids(b), true, b, where):
    t.err where, "the output differs from the input by more than inserted destroys"
  t.inputRoutines = initHashSet[SymId]()
  t.collectRoutines(a)
  # module-level statements form a scope of their own
  t.routine = ""
  t.checkBody(b, b, false)
  t.checkRoutines(b)
