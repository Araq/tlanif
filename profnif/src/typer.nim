#
#           profnif — types of hexer IR expressions
#        (c) Copyright 2026 Andreas Rumpf
#
#    See the file "license.txt", included in this distribution.
#

## The type of an expression in the IR between hexer's passes, and whether a
## type owns something. Translation validation decides these itself instead
## of trusting the pass it checks.
##
## `typeOf` returns the type as the IR spells it, or nil when it cannot tell;
## a caller must treat nil as "might own something". Locals get their types
## from their declarations (`register` collects them per file), fields from
## the object or tuple type of what they are selected from, calls from the
## routine's or the proc type's return type.

import std / [tables, sets, assertions]
import ir

const NoSym = SymId(0)

type
  Typer* = object
    locals: Table[SymId, Cursor]  ## local, parameter, global -> declared type
    results: HashSet[SymId]       ## the `result` locals
    cursors: HashSet[SymId]       ## locals declared `cursor`
    ownCache: Table[SymId, bool]
    traceCache: Table[SymId, bool]
    destroyCache: Table[SymId, bool]
    copyCache: Table[SymId, bool]
    missing*: HashSet[SymId]      ## types whose declaration was not found
    inProgress: HashSet[SymId]

const localTags = ["var", "let", "cursor", "result", "param", "gvar", "glet",
                   "tvar", "tlet", "const", "patternvar"]

proc register*(ty: var Typer; n: Cursor) =
  ## Remembers the declared type of every local in `n`. Symbols of locals
  ## are only unique within a routine (every lifted hook has its `dest.0`),
  ## so a checker registers each routine again when it enters it.
  if n.kind != TagLit: return
  var isLocal = false
  for t in localTags:
    if n.isTag(t): isLocal = true
  if isLocal:
    let k = kids(n)
    if k.len >= 4 and k[0].kind == SymbolDef:
      ty.locals[k[0].symId] = k[3]
      if n.isTag("result"): ty.results.incl k[0].symId
      if n.isTag("cursor"): ty.cursors.incl k[0].symId
      else: ty.cursors.excl k[0].symId
  for x in kids(n): ty.register(x)

proc isVariable*(ty: Typer; p: var Program; s: SymId): bool =
  ## Is `s` a local, a parameter or a global variable (not a routine, an
  ## enum value, a type)?
  result = ty.locals.hasKey(s)
  if not result:
    let d = p.decl(s)
    if not d.cursorIsNil:
      for t in ["gvar", "glet", "tvar", "tlet"]:
        if d.isTag(t): return true

proc isResult*(ty: Typer; s: SymId): bool = s in ty.results

proc borrows*(ty: var Typer; p: var Program; loc: Cursor): bool
  ## Is `loc` a location that does not own what it holds: a `cursor` local
  ## or a `{.cursor.}` field?

proc collectFields(n: Cursor; acc: var seq[Cursor]) =
  if n.isTag("fld"):
    acc.add n
  elif n.isTag("case") or n.isTag("of") or n.isTag("elif") or n.isTag("else") or
      n.isTag("stmts"):
    for x in kids(n): collectFields(x, acc)

proc objectFields*(obj: Cursor): seq[Cursor] =
  ## The `(fld …)` of an `(object …)`, those in the branches of a variant's
  ## `case` included; not inherited ones.
  result = @[]
  let k = kids(obj)
  for i in 1 ..< k.len: collectFields(k[i], result)

# ---------------------------------------------------------------- ownership

proc ownedType*(ty: var Typer; p: var Program; n: Cursor): bool =
  ## Does a value of type `n` own something its destructor releases? A type
  ## with a lifecycle hook, a `ref`, a closure, or an aggregate with such a
  ## component; `{.cursor.}` fields do not count.
  result = false
  case n.kind
  of Symbol:
    let s = n.symId
    if ty.ownCache.hasKey(s): return ty.ownCache.getOrDefault(s)
    if s in ty.inProgress: return false
    ty.inProgress.incl s
    let d = p.decl(s)
    var r = false
    if d.cursorIsNil:
      ty.missing.incl s
    elif d.isTag("type"):
      let k = kids(d)
      if k.len >= 5:
        # any lifecycle hook makes a type a resource: the lifter derives the
        # missing ones, `=destroy` included
        for h in ["destroy", "wasmoved", "dup", "copy", "sink", "trace"]:
          if hasPragma(k[3], h): r = true
        if not r: r = ty.ownedType(p, k[4])
    ty.inProgress.excl s
    ty.ownCache[s] = r
    result = r
  of TagLit:
    case tag(n)
    of "ref":
      result = true
    of "object":
      let k = kids(n)
      if k.len > 0 and not k[0].isDot and ty.ownedType(p, k[0]): return true
      for fl in objectFields(n):
        # a `{.cursor.}` field is a non-owning alias
        if not hasPragma(kid(fl, 2), "cursor") and ty.ownedType(p, kid(fl, 3)): return true
    of "tuple", "closureTuple":
      for x in kids(n):
        if x.isTag("fld"):
          if ty.ownedType(p, kid(x, 3)): return true
        elif x.isTag("kv"):
          if ty.ownedType(p, kid(x, 1)): return true     # a named field
        elif ty.ownedType(p, x): return true
    of "array", "distinct", "sink", "owned":
      result = ty.ownedType(p, kid(n, 0))
    of "proctype":
      for x in kids(n):
        if x.isTag("pragmas") and hasPragma(x, "closure"): return true
    else:
      result = false
  else:
    result = false

proc isUserHook(p: Program; hook: Cursor; name: string): bool =
  ## A hand-written hook (`=destroy.0.m`), not one the lifter synthesized
  ## from the components (`=destroy_<key>.0.m`).
  result = hook.isSym and p.baseName(hook.symId) == name

proc destroysType*(ty: var Typer; p: var Program; n: Cursor): bool =
  ## Does destroying a value of type `n` do anything? A `ref`, a closure, a
  ## type with a hand-written `=destroy`, or an aggregate with one of them.
  ## A lifted `=destroy` alone does not count: it only destroys components.
  result = false
  case n.kind
  of Symbol:
    let s = n.symId
    if ty.destroyCache.hasKey(s): return ty.destroyCache.getOrDefault(s)
    if s in ty.inProgress: return false
    ty.inProgress.incl s
    let d = p.decl(s)
    var r = false
    if d.cursorIsNil:
      ty.missing.incl s
      r = true
    elif d.isTag("type"):
      let k = kids(d)
      if k.len >= 5:
        let h = pragmaArgs(k[3], "destroy")
        r = (h.len > 0 and p.isUserHook(h[0], "=destroy")) or ty.destroysType(p, k[4])
    ty.inProgress.excl s
    ty.destroyCache[s] = r
    result = r
  of TagLit:
    case tag(n)
    of "ref":
      result = true
    of "object":
      let k = kids(n)
      if k.len > 0 and not k[0].isDot and ty.destroysType(p, k[0]): return true
      for fl in objectFields(n):
        # a `{.cursor.}` field is a non-owning alias
        if not hasPragma(kid(fl, 2), "cursor") and ty.destroysType(p, kid(fl, 3)): return true
    of "tuple", "closureTuple":
      for x in kids(n):
        if x.isTag("fld"):
          if ty.destroysType(p, kid(x, 3)): return true
        elif x.isTag("kv"):
          if ty.destroysType(p, kid(x, 1)): return true
        elif ty.destroysType(p, x): return true
    of "array", "distinct", "sink", "owned":
      result = ty.destroysType(p, kid(n, 0))
    of "proctype":
      for x in kids(n):
        if x.isTag("pragmas") and hasPragma(x, "closure"): return true
    else:
      result = false
  else:
    result = false

proc copiesType*(ty: var Typer; p: var Program; n: Cursor): bool =
  ## Is copying a value of type `n` more than copying its bits? A `ref` (its
  ## count), a closure, a type with a hand-written `=dup`, `=copy` or
  ## `=sink`, or an aggregate with one of them. Lifted hooks alone do not
  ## count: they copy component by component.
  result = false
  case n.kind
  of Symbol:
    let s = n.symId
    if ty.copyCache.hasKey(s): return ty.copyCache.getOrDefault(s)
    if s in ty.inProgress: return false
    ty.inProgress.incl s
    let d = p.decl(s)
    var r = false
    if d.cursorIsNil:
      ty.missing.incl s
      r = true
    elif d.isTag("type"):
      let k = kids(d)
      if k.len >= 5:
        for (h, name) in [("dup", "=dup"), ("copy", "=copy"), ("sinkh", "=sink"), ("sink", "=sink")]:
          let a = pragmaArgs(k[3], h)
          if a.len > 0 and p.isUserHook(a[0], name): r = true
        if not r: r = ty.copiesType(p, k[4])
    ty.inProgress.excl s
    ty.copyCache[s] = r
    result = r
  of TagLit:
    case tag(n)
    of "ref":
      result = true
    of "object":
      let k = kids(n)
      if k.len > 0 and not k[0].isDot and ty.copiesType(p, k[0]): return true
      for fl in objectFields(n):
        # a `{.cursor.}` field is a non-owning alias
        if not hasPragma(kid(fl, 2), "cursor") and ty.copiesType(p, kid(fl, 3)): return true
    of "tuple", "closureTuple":
      for x in kids(n):
        if x.isTag("fld"):
          if ty.copiesType(p, kid(x, 3)): return true
        elif x.isTag("kv"):
          if ty.copiesType(p, kid(x, 1)): return true
        elif ty.copiesType(p, x): return true
    of "array", "distinct", "sink", "owned":
      result = ty.copiesType(p, kid(n, 0))
    of "proctype":
      for x in kids(n):
        if x.isTag("pragmas") and hasPragma(x, "closure"): return true
    else:
      result = false
  else:
    result = false

proc tracedType*(ty: var Typer; p: var Program; n: Cursor): bool =
  ## Does the cycle collector have to trace a value of type `n`? A type with
  ## a `=trace` hook, a `ref`, a closure, or an aggregate with one of them.
  result = false
  case n.kind
  of Symbol:
    let s = n.symId
    if ty.traceCache.hasKey(s): return ty.traceCache.getOrDefault(s)
    if s in ty.inProgress: return false
    ty.inProgress.incl s
    let d = p.decl(s)
    var r = false
    if d.cursorIsNil:
      ty.missing.incl s
      r = true
    elif d.isTag("type"):
      let k = kids(d)
      if k.len >= 5:
        r = hasPragma(k[3], "trace") or ty.tracedType(p, k[4])
    ty.inProgress.excl s
    ty.traceCache[s] = r
    result = r
  of TagLit:
    case tag(n)
    of "ref":
      result = true
    of "object":
      let k = kids(n)
      if k.len > 0 and not k[0].isDot and ty.tracedType(p, k[0]): return true
      for fl in objectFields(n):
        # a `{.cursor.}` field is a non-owning alias
        if not hasPragma(kid(fl, 2), "cursor") and ty.tracedType(p, kid(fl, 3)): return true
    of "tuple", "closureTuple":
      for x in kids(n):
        if x.isTag("fld"):
          if ty.tracedType(p, kid(x, 3)): return true
        elif x.isTag("kv"):
          if ty.tracedType(p, kid(x, 1)): return true
        elif ty.tracedType(p, x): return true
    of "array", "distinct", "sink", "owned":
      result = ty.tracedType(p, kid(n, 0))
    of "proctype":
      for x in kids(n):
        if x.isTag("pragmas") and hasPragma(x, "closure"): return true
    else:
      result = false
  else:
    result = false

# ---------------------------------------------------------------- structure

proc body*(p: var Program; t: Cursor): Cursor =
  ## Looks through type aliases and `sink`/`lent`/`owned` wrappers: the
  ## structural type, or the nominal one when it is an object, enum or
  ## distinct type.
  result = t
  var steps = 0
  while not result.cursorIsNil and steps < 50:
    inc steps
    if result.kind == Symbol:
      let d = p.decl(result.symId)
      if d.cursorIsNil or not d.isTag("type") or kids(d).len < 5: return
      let b = kid(d, 4)
      if b.isTag("object") or b.isTag("enum") or b.isTag("distinct") or
          b.isTag("onum") or b.isDot:
        return
      result = b
    elif result.isTag("sink") or result.isTag("lent") or result.isTag("owned"):
      result = kid(result, 0)
    else:
      return

proc objectOf(p: var Program; t: Cursor): Cursor =
  ## The `(object …)` of a nominal object type, or nil.
  result = default(Cursor)
  let b = p.body(t)
  if not b.cursorIsNil and b.kind == Symbol:
    let d = p.decl(b.symId)
    if not d.cursorIsNil and d.isTag("type") and kids(d).len >= 5 and kid(d, 4).isTag("object"):
      result = kid(d, 4)
  elif not b.cursorIsNil and b.isTag("object"):
    result = b

proc findField(n: Cursor; field: SymId): Cursor =
  ## The `(fld …)` of `field` in `n`, looking into the branches of an object
  ## variant's `case`.
  result = default(Cursor)
  if n.isTag("fld"):
    if kid(n, 0).isSym and kid(n, 0).symId == field: result = n
  elif n.isTag("case") or n.isTag("of") or n.isTag("elif") or n.isTag("else") or
      n.isTag("stmts"):
    for x in kids(n):
      result = findField(x, field)
      if not result.cursorIsNil: return

proc fieldType*(p: var Program; objType: Cursor; field: SymId): Cursor =
  ## The declared type of `field` in the object type `objType` or one it
  ## inherits from; the field's `{.cursor.}` pragma goes in `cursorField`.
  result = default(Cursor)
  var o = p.objectOf(objType)
  var depth = 0
  while not o.cursorIsNil and depth < 50:
    inc depth
    let k = kids(o)
    for i in 1 ..< k.len:
      let f = findField(k[i], field)
      if not f.cursorIsNil: return f
    if k.len == 0 or k[0].isDot: return
    var parent = k[0]
    if parent.isTag("ref") or parent.isTag("ptr"): parent = kid(parent, 0)
    o = p.objectOf(parent)

proc tupleField(p: var Program; tupType: Cursor; i: int): Cursor =
  result = default(Cursor)
  let b = p.body(tupType)
  if not b.cursorIsNil and (b.isTag("tuple") or b.isTag("closureTuple")):
    let k = kids(b)
    if i >= 0 and i < k.len:
      let f = k[i]
      result = if f.isTag("fld"): kid(f, 3)
               elif f.isTag("kv"): kid(f, 1)
               else: f

proc pointee(p: var Program; t: Cursor): Cursor =
  ## `T` of `ptr T`, `ref T`, `mut T`, `out T`, `lent T`.
  result = default(Cursor)
  if t.cursorIsNil: return
  if t.isTag("lent") or t.isTag("mut") or t.isTag("out"): return kid(t, 0)
  let b = p.body(t)
  if not b.cursorIsNil and b.kind == TagLit:
    if b.isTag("ptr") or b.isTag("ref") or b.isTag("mut") or b.isTag("out") or b.isTag("lent"):
      result = kid(b, 0)

proc elementOf(p: var Program; t: Cursor): Cursor =
  ## The element type of an array, an unchecked array, or what a pointer to
  ## one of them points to.
  result = default(Cursor)
  var b = p.body(t)
  if not b.cursorIsNil and (b.isTag("ptr") or b.isTag("mut") or b.isTag("lent") or b.isTag("out")):
    b = p.body(kid(b, 0))
  if not b.cursorIsNil and (b.isTag("array") or b.isTag("uarray")):
    result = kid(b, 0)
  elif not b.cursorIsNil and b.isTag("cstring"):
    # a `char`; `(cstring)` stands in for it: neither owns anything
    result = b

proc returnType(p: var Program; callee: Cursor; calleeType: Cursor): Cursor =
  result = default(Cursor)
  if callee.kind == Symbol:
    let d = p.decl(callee.symId)
    if not d.cursorIsNil and isRoutineTag(tag(d)):
      return asRoutine(d).retType
  let b = p.body(calleeType)
  if not b.cursorIsNil:
    var pt = b
    if pt.isTag("closureTuple"): pt = kid(pt, 0)
    if pt.isTag("proctype"):
      let k = kids(pt)
      if k.len >= 3: result = k[2]

# ---------------------------------------------------------------- typeOf

proc typeOf*(ty: var Typer; p: var Program; n: Cursor): Cursor

proc borrows*(ty: var Typer; p: var Program; loc: Cursor): bool =
  result = false
  if loc.kind == Symbol:
    result = loc.symId in ty.cursors
  elif loc.isTag("dot") and kid(loc, 1).isSym:
    let f = p.fieldType(ty.typeOf(p, kid(loc, 0)), kid(loc, 1).symId)
    result = not f.cursorIsNil and hasPragma(kid(f, 2), "cursor")

proc typeOf*(ty: var Typer; p: var Program; n: Cursor): Cursor =
  ## The type of expression `n`, or nil when it cannot be told.
  result = default(Cursor)
  case n.kind
  of Symbol:
    let s = n.symId
    if ty.locals.hasKey(s): return ty.locals.getOrDefault(s)
    let d = p.decl(s)
    if not d.cursorIsNil:
      for t in localTags:
        if d.isTag(t): return kid(d, 3)
  of TagLit:
    case tag(n)
    of "dot":
      let f = kid(n, 1)
      if f.isSym and p.symName(f.symId) == "d.00":
        # the data part of a lowered ref cell: `deref` already gave its type
        result = ty.typeOf(p, kid(n, 0))
      elif f.isSym:
        let fl = p.fieldType(ty.typeOf(p, kid(n, 0)), f.symId)
        if not fl.cursorIsNil: result = kid(fl, 3)
    of "tupat":
      let i = kid(n, 1)
      if i.kind == IntLit: result = p.tupleField(ty.typeOf(p, kid(n, 0)), int(i.intVal))
    of "at", "pat", "arrat":
      result = p.elementOf(ty.typeOf(p, kid(n, 0)))
    of "deref", "hderef":
      let a = kid(n, 0)
      if a.isTag("addr") or a.isTag("haddr"): result = ty.typeOf(p, kid(a, 0))
      else: result = p.pointee(ty.typeOf(p, a))
    of "call", "cmd", "proccall", "infix", "prefix":
      let c = kid(n, 0)
      result = p.returnType(c, (if c.kind == Symbol: ty.typeOf(p, c) else: ty.typeOf(p, c)))
    of "oconstr", "tupconstr", "aconstr", "newobj", "newref", "cast", "conv", "hconv",
       "dconv", "nil", "suf", "baseobj", "add", "sub", "mul", "div", "mod",
       "shr", "shl", "bitand", "bitor", "bitxor", "bitnot", "neg", "sizeof":
      let k = kids(n)
      if k.len > 0 and not k[0].isDot: result = k[0]
    of "expr":
      let k = kids(n)
      if k.len > 0: result = ty.typeOf(p, k[^1])
    of "emove", "dup", "ensuremove":
      result = ty.typeOf(p, kid(n, 0))
    else:
      discard
  else:
    discard

proc ownedExpr*(ty: var Typer; p: var Program; n: Cursor; known: var bool): bool =
  ## Does the value of `n` own something? `known` is false when its type
  ## could not be told; the answer is then true, the safe side.
  case n.kind
  of IntLit, UIntLit, FloatLit, CharLit:
    known = true
    return false
  of StrLit:
    known = true
    return true
  else: discard
  if n.isTag("addr") or n.isTag("haddr") or n.isTag("true") or n.isTag("false") or
      n.isTag("eq") or n.isTag("le") or n.isTag("lt") or n.isTag("not") or
      n.isTag("and") or n.isTag("or"):
    known = true
    return false
  let t = ty.typeOf(p, n)
  known = not t.cursorIsNil
  result = if known: ty.ownedType(p, t) else: true
