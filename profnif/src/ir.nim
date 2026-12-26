#
#           profnif — reading nimony's Shoggoth IR
#        (c) Copyright 2026 Andreas Rumpf
#
#    See the file "license.txt", included in this distribution.
#

## Access to `.s.nif` files. Tags are compared by name: profnif does not link
## against nimony's tag tables, it only relies on the spellings documented in
## nimony's `doc/tags.md`.
##
## All modules share one pool, so a `SymId` means the same symbol in every
## module. A module is loaded the first time one of its symbols is looked up.

import std / [tables, syncio, strutils, os, assertions]
import "../../../nimony/src/lib/nifcoreparse"

export nifcoreparse

type
  Program* = object
    dirs*: seq[string]            ## where `<suffix>.s.nif` files live
    pool*: Pool
    tags*: TagPool
    bufs: seq[TokenBuf]
    loaded: Table[string, bool]
    decls: Table[SymId, Cursor]   ## top-level declarations of loaded modules
    systemSuffix*: string
    mainSuffix*: string
    main*: Cursor                 ## the `(stmts …)` of the main module

  Routine* = object
    name*: SymId
    typevars*, params*, retType*, pragmas*, body*: Cursor

  Local* = object
    name*: SymId
    typ*, val*: Cursor

proc fatal*(msg: string) {.noreturn.} =
  quit "Error: profnif: " & msg

# ------------------------------------------------------------ cursors

proc tag*(c: Cursor): string =
  if c.kind == TagLit: result = c.tags.tagName(c.cursorTagId)
  else: result = ""

proc isTag*(c: Cursor; t: string): bool =
  result = c.kind == TagLit and c.tags.tagName(c.cursorTagId) == t

proc isDot*(c: Cursor): bool = c.kind == DotToken

proc isSym*(c: Cursor): bool = c.kind in {Symbol, SymbolDef}

proc kids*(c: Cursor): seq[Cursor] =
  ## The children of a tag node.
  result = @[]
  if c.kind == TagLit:
    var x = sub(c)
    while x.hasMore:
      result.add x
      skip x

proc kid*(c: Cursor; i: int): Cursor =
  var x = sub(c)
  var k = 0
  while x.hasMore and k < i:
    skip x
    inc k
  if not x.hasMore: fatal "malformed IR: missing child " & $i & " of " & tag(c)
  result = x

proc eqTree*(a, b: Cursor): bool =
  ## Structural equality, line information ignored.
  if a.kind != b.kind: return false
  case a.kind
  of TagLit:
    if a.cursorTagId != b.cursorTagId: return false
    let ka = kids(a)
    let kb = kids(b)
    if ka.len != kb.len: return false
    for i in 0 ..< ka.len:
      if not eqTree(ka[i], kb[i]): return false
    result = true
  of Symbol, SymbolDef: result = a.symId == b.symId
  of IntLit: result = a.intVal == b.intVal
  of UIntLit: result = a.uintVal == b.uintVal
  of StrLit, Ident: result = a.strVal == b.strVal
  of CharLit: result = a.charLit == b.charLit
  of FloatLit: result = a.floatVal == b.floatVal
  of DotToken: result = true
  else: result = false

proc symName*(p: Program; s: SymId): string = p.pool.symString(s)
proc baseName*(p: Program; s: SymId): string = p.pool.symBasename(s)
proc moduleOf*(p: Program; s: SymId): string = p.pool.symModule(s)

proc infoStr*(c: Cursor): string =
  ## `file(line, col)` of `c`, or "" when it carries no line info.
  if c.cursorIsNil or not c.hasCurrentToken: return ""
  let li = rawLineInfo(c)
  if li.file.isValid:
    result = c.pool.filenames[li.file] & "(" & $li.line & ", " & $(li.col+1) & ")"
  else:
    result = ""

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

# ------------------------------------------------------------ declarations

proc asRoutine*(c: Cursor): Routine =
  ## `(proc :name export pattern typevars params ret pragmas effects body)`
  let k = kids(c)
  if k.len < 9: fatal "malformed routine " & tag(c)
  result = Routine(name: k[0].symId, typevars: k[3], params: k[4], retType: k[5],
                   pragmas: k[6], body: k[8])

proc asLocal*(c: Cursor): Local =
  ## `(var :name export pragmas type value)`; params and results alike.
  let k = kids(c)
  if k.len < 5: fatal "malformed local " & tag(c)
  result = Local(name: k[0].symId, typ: k[3], val: k[4])

proc isRoutineTag*(t: string): bool =
  t in ["proc", "func", "converter", "method", "iterator", "macro", "template"]

proc indexModule(p: var Program; root: Cursor) =
  ## Top-level declarations; an `include` leaves them in nested `(stmts …)`.
  for d in kids(root):
    let t = tag(d)
    if isRoutineTag(t) or t == "type" or t in ["const", "gvar", "glet", "tvar", "tlet"]:
      let first = sub(d)
      if first.kind == SymbolDef:
        p.decls[first.symId] = d
    elif t == "stmts":
      p.indexModule(d)

proc findModuleFile(p: Program; suffix: string): string =
  result = ""
  for d in p.dirs:
    let f = d / (suffix & ".s.nif")
    if fileExists(f): return f

proc loadFile*(p: var Program; file: string): Cursor =
  ## Parses `file` and indexes its top-level declarations.
  var buf = parseFromFile(file, 1000, p.pool, p.tags)
  p.bufs.add ensureMove(buf)
  result = beginRead(p.bufs[^1])
  if result.pool != p.pool and p.pool == nil:
    p.pool = result.pool
    p.tags = result.tags
  p.indexModule(result)

proc loadModule*(p: var Program; suffix: string): bool =
  if p.loaded.hasKey(suffix): return p.loaded.getOrDefault(suffix)
  let f = p.findModuleFile(suffix)
  result = f.len > 0
  p.loaded[suffix] = result
  if result: discard p.loadFile(f)

proc decl*(p: var Program; s: SymId): Cursor =
  ## The declaration of `s`, loading its module if needed. A nil cursor when
  ## there is none.
  if not p.decls.hasKey(s):
    let m = p.moduleOf(s)
    if m.len > 0: discard p.loadModule(m)
  result = p.decls.getOrDefault(s)

proc stdcacheFromBuild(dir, suffix: string): string =
  ## nimony records the stdlib cache in the module's build file.
  result = ""
  let f = dir / (suffix & ".build.nif")
  if fileExists(f):
    let s = try: readFile(f) except: ""
    let key = "stdcachedir\\3A"
    let i = s.find(key)
    if i >= 0:
      var j = i + key.len
      while j < s.len and s[j] notin {'"', ' ', ')'}:
        result.add s[j]
        inc j

proc openProgram*(mainFile: string; extraDirs: seq[string]): Program =
  result = Program(pool: newPool(), tags: newTagPool())
  var dir = parentDir(mainFile)
  if dir.len == 0: dir = "."
  var name = extractFilename(mainFile)
  if name.endsWith(".s.nif"): name.setLen name.len - ".s.nif".len
  result.dirs.add dir
  # the stdlib cache the module was built with comes before other variants
  let sc = stdcacheFromBuild(dir, name)
  if sc.len > 0: result.dirs.add sc
  for d in extraDirs: result.dirs.add d
  result.main = result.loadFile(mainFile)
  if not result.main.isTag("stmts"): fatal "not a module: " & mainFile
  result.mainSuffix = name
  result.loaded[name] = true
  for d in kids(result.main):
    if d.isTag("import"):
      for kv in kids(d):
        if kv.isTag("kv"):
          let k = kids(kv)
          if k.len >= 2 and k[1].kind == StrLit and k[1].strVal.endsWith("std/system.nim"):
            if k[0].kind == Ident: result.systemSuffix = k[0].strVal
            elif k[0].isSym: result.systemSuffix = result.pool.symString(k[0].symId)

# ------------------------------------------------------------ pragmas

proc pragmaArgs*(pragmas: Cursor; name: string): seq[Cursor] =
  ## The argument of every pragma `name` in a `(pragmas …)` section.
  result = @[]
  if pragmas.isTag("pragmas"):
    for p in kids(pragmas):
      if p.isTag(name):
        let k = kids(p)
        if k.len > 0: result.add k[0]

proc hasPragma*(pragmas: Cursor; name: string): bool =
  result = false
  if pragmas.isTag("pragmas"):
    for p in kids(pragmas):
      if p.isTag(name): return true

proc customPragmaArg*(p: Program; pragmas: Cursor; name: string): string =
  ## The string argument of custom pragma `name`: `(pragma name.0.mod "arg")`.
  result = ""
  if pragmas.isTag("pragmas"):
    for q in kids(pragmas):
      if q.isTag("pragma"):
        let k = kids(q)
        if k.len >= 2 and k[0].isSym and p.baseName(k[0].symId) == name and k[1].kind == StrLit:
          result = k[1].strVal

proc semanticsOf*(pragmas: Cursor): string =
  let a = pragmaArgs(pragmas, "semantics")
  result = if a.len > 0 and a[0].kind == StrLit: a[0].strVal else: ""
