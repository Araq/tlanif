#
#           profnif — obligations of Leng code over a byte-addressed heap
#        (c) Copyright 2026 Andreas Rumpf
#
#    See the file "license.txt", included in this distribution.
#

## The obligation generator for Leng, the IR lengcgen hands to the back
## ends, per instance (`seq[int]`'s `[]=` as it is compiled). Like `vcgen` it
## is trusted, makes no choices and has no search: the engine proves what it
## emits, the checker emits it again.
##
## **Memory.** Bytes at integer addresses; a pointer is its address, `nil`
## is 0, there is no provenance. A path owns a list of chunks:
##
## - a *cell*: `size` bytes at `base` holding one scalar value, or nothing
##   when nothing wrote it;
## - an *arr*: `len` elements of `size` bytes from `base`, initialized, with
##   the values `xs` (a sequence);
## - a *uarr*: `len` elements of `size` bytes from `base` nothing wrote;
## - an *alloc*: the allocation token of a block at `base` of `len` bytes.
##
## Chunks are disjoint. An access finds its chunk by the canonical linear form
## of its address: equal to a cell's base, or `base + size*j` of an arr, with
## `0 <= j < len` an obligation. A read of a uarr, or of memory no chunk
## covers, is an obligation that does not hold: reading what nothing wrote is
## an error, and so is touching what the routine does not own.
##
## **Contracts.** Leng has lost the source's contracts, so they come from a
## spec file (`seqspec.nif`) over the abstract values of the `seq`
## parameters: `xsN` on entry, `ysN` on exit. The representation predicate
## of `seq[T]` with value `v` and abstract value `xs`:
##
##   v.len = slen(xs), and either v.data = nil and v.len = 0, or v.data is
##   an allocation of c bytes holding arr(v.data, v.len, xs) followed by
##   uarr(v.data + v.len*sizeof(T), cap - v.len), where cap = c div sizeof(T)
##   and allocatedSize(v.data) = c.
##
## On entry it is unfolded into its two cases, two paths; on exit it is
## folded again: an alloc chunk at the data pointer selects the second case.
## Every chunk must be accounted for then: what is left over leaked.
##
## Integers are mathematical; every arithmetic operation owes an obligation
## that its result fits its type, so machine arithmetic, wrapping or not,
## agrees. A call to `panic` ends the path: the program stops.

import std / [tables, sets, syncio, strutils, assertions, compilation]
import terms, ir, logicio, vcgen

const
  SpecText* = staticRead("seqspec.nif")
  PtrSize = 8

type
  LType = object
    size: int         ## bytes
    isObj: bool
    fields: seq[(string, int, Cursor)]  ## object: field name, offset, type
    elem: Cursor      ## ptr/aptr: what it points to
    isBool: bool
    bits: int         ## integers: width, for range obligations; 0 otherwise

  ChunkKind = enum
    ckCell, ckArr, ckUArr, ckAlloc

  Chunk = object
    kind: ChunkKind
    base: Term
    size: int         ## cell: its size; arr/uarr: an element's size
    val: Term         ## cell: its value or NoTerm; arr: the elements (a seq)
    len: Term         ## arr/uarr: element count; alloc: bytes

  Value = object
    ## A scalar is `t`; an object is its fields.
    t: Term
    fields: Table[string, Term]

  Frame = object
    list: Cursor
    idx: int

  Path = object
    env: Table[SymId, Value]
    defined: HashSet[SymId]
    types: Table[SymId, Cursor]
    heap: seq[Chunk]
    hyps: seq[Term]
    frames: seq[Frame]
    done: bool

  ParamKind = enum
    pkInt, pkSeqVal, pkSeqRef, pkOther

  Contract = object
    name: string
    kinds: seq[ParamKind]
    requires, ensures: Cursor

  SeqParam = object
    idx: int
    kind: ParamKind
    sym: SymId
    p: Term           ## seqref: the object's address
    xs: Term

  Lg* = object
    g*: Gen
    contracts: seq[Contract]
    specBuf: TokenBuf
    types: Table[string, Cursor]   ## type declarations of the module
    routine: string
    where: string
    seqParams: seq[SeqParam]
    paramTerms: seq[Term]
    resultSort: Sort
    checked*: seq[string]          ## the routines with a contract
    cur: Contract
    names: Table[string, int]
    binding: Table[string, Term]   ## spec variable -> its term on entry
    vars: seq[(string, Sort)]      ## the variables of the routine so far
    resultUsed: bool

proc failL(msg: string; n: Cursor) {.noreturn.} =
  fatal "leng: " & msg & " " & infoStr(n)

# ---------------------------------------------------------------- types

proc typeDecl(l: Lg; s: SymId; n: Cursor): Cursor =
  result = l.types.getOrDefault(l.g.p.symName(s))
  if result.cursorIsNil: failL "unknown type " & l.g.p.symName(s), n

proc layout(l: Lg; t: Cursor): LType =
  case t.kind
  of Symbol:
    let d = l.typeDecl(t.symId, t)
    let body = kids(d)[^1]
    if not body.isTag("object"): failL "unsupported type", d
    result = LType(isObj: true)
    var off = 0
    for f in kids(body):
      if f.isTag("fld"):
        let ft = l.layout(kids(f)[^1])
        let a = max(1, min(ft.size, PtrSize))
        off = (off + a - 1) div a * a
        result.fields.add (l.g.p.symName(kid(f, 0).symId), off, kids(f)[^1])
        off += ft.size
      elif not f.isDot:
        failL "unsupported object", f
    result.size = (off + PtrSize - 1) div PtrSize * PtrSize
  of TagLit:
    case tag(t)
    of "i", "u":
      var bits = int(kid(t, 0).intVal)
      if bits < 0: bits = PtrSize * 8
      result = LType(size: bits div 8, bits: bits)
    of "bool": result = LType(size: 1, isBool: true)
    of "ptr", "aptr": result = LType(size: PtrSize, elem: kid(t, 0))
    else: failL "unsupported type " & tag(t), t
  else:
    failL "unsupported type", t

proc fieldOf(l: Lg; lt: LType; f: SymId; n: Cursor): (int, Cursor) =
  let name = l.g.p.symName(f)
  for (fn, off, ft) in lt.fields:
    if fn == name: return (off, ft)
  failL "unknown field " & name, n

proc isSeqType(l: Lg; t: Cursor): bool =
  ## `(object (fld len (i 64)) (fld data (aptr (i 64))))`, `seq[int]`'s layout
  result = false
  if t.kind == Symbol:
    let d = l.types.getOrDefault(l.g.p.symName(t.symId))
    if d.cursorIsNil: return
    let body = kids(d)[^1]
    if not body.isTag("object"): return
    var fs: seq[Cursor] = @[]
    for f in kids(body):
      if f.isTag("fld"): fs.add f
    result = fs.len == 2 and l.g.p.baseName(kid(fs[0], 0).symId) == "len" and
             l.g.p.baseName(kid(fs[1], 0).symId) == "data" and
             kids(fs[0])[^1].isTag("i") and kids(fs[1])[^1].isTag("aptr") and
             kid(kids(fs[1])[^1], 0).isTag("i") and kid(kid(kids(fs[1])[^1], 0), 0).intVal == 64

# ---------------------------------------------------------------- obligations

proc fresh(l: var Lg; base: string; sort: Sort): Term =
  var b = ""
  for ch in base:
    if ch in {'a'..'z', 'A'..'Z', '0'..'9'}: b.add ch
  if b.len == 0 or b[0] in {'0'..'9'}: b = "v" & b
  let k = l.names.getOrDefault(b) + 1
  l.names[b] = k
  let name = b & "." & $k
  l.vars.add (name, sort)
  result = l.g.s.mkVar(name, sort)

proc vc(l: var Lg; p: Path; goal: Term; kind, desc: string; n: Cursor) =
  let w = infoStr(n)
  l.g.vcs.add Vc(name: "vc." & $l.g.vcs.len, kind: kind, where: (if w.len > 0: w else: l.where),
                 desc: desc, routine: l.routine, vars: l.vars, hyps: p.hyps, goal: goal)

proc rangeGoal(l: var Lg; x: Term; lt: LType): Term =
  ## As in `vcgen`: a 64-bit result must stay within 2^62, which every
  ## canonical term can express.
  let s = addr l.g.s
  if lt.bits >= 64:
    let b = 1'i64 shl 62
    result = s[].mkAnd(s[].mkLe(s[].mkInt(0 - b), x), s[].mkLe(x, s[].mkInt(b)))
  elif lt.bits > 0:
    let half = 1'i64 shl (lt.bits - 1)
    result = s[].mkAnd(s[].mkLe(s[].mkInt(0 - half), x), s[].mkLe(x, s[].mkInt(half - 1)))
  else:
    result = s[].mkTrue()

# ---------------------------------------------------------------- the heap

proc divLin(l: var Lg; d: Term; k: int): Term =
  ## `d div k` when every part of `d` is a multiple of `k`, else NoTerm.
  let lin = l.g.s.linOf(d)
  if lin.c mod k != 0: return NoTerm
  var r = Lin(c: lin.c div k)
  for (c, a) in lin.items:
    if c mod k != 0: return NoTerm
    r.items.add (c div k, a)
  result = l.g.s.mkLinRaw(r)

proc findChunk(l: var Lg; p: Path; a: Term; size: int; j: var Term): int =
  ## The chunk `a` falls into, and the element index for arrays.
  for i, c in p.heap:
    case c.kind
    of ckCell:
      if c.base == a and c.size == size: return i
    of ckArr, ckUArr:
      if c.size == size:
        let idx = l.divLin(l.g.s.mkSub(a, c.base), size)
        if idx != NoTerm:
          j = idx
          return i
    of ckAlloc: discard
  result = -1

proc load(l: var Lg; p: var Path; a: Term; lt: LType; n: Cursor): Term =
  var j = NoTerm
  let i = l.findChunk(p, a, lt.size, j)
  let sort = if lt.isBool: SBool else: SInt
  if i < 0:
    l.vc(p, l.g.s.mkFalse(), "memory", "the routine owns the memory it reads", n)
    p.done = true
    return l.fresh("unowned", sort)
  let c = p.heap[i]
  case c.kind
  of ckCell:
    if c.val == NoTerm:
      l.vc(p, l.g.s.mkFalse(), "memory", "nothing reads memory before it is written", n)
      p.done = true
      result = l.fresh("uninit", sort)
    else:
      result = c.val
  of ckArr:
    l.vc(p, l.g.s.mkAnd(l.g.s.mkLe(l.g.s.mkInt(0), j), l.g.s.mkLt(j, c.len)), "memory",
         "the element read is within its array", n)
    result = l.g.s.mkApp("sat", @[c.val, j], SInt)
  else:
    l.vc(p, l.g.s.mkFalse(), "memory", "nothing reads memory before it is written", n)
    p.done = true
    result = l.fresh("uninit", sort)

proc store(l: var Lg; p: var Path; a: Term; lt: LType; v: Term; n: Cursor) =
  var j = NoTerm
  let i = l.findChunk(p, a, lt.size, j)
  if i < 0:
    l.vc(p, l.g.s.mkFalse(), "memory", "the routine owns the memory it writes", n)
    p.done = true
    return
  case p.heap[i].kind
  of ckCell:
    p.heap[i].val = v
  of ckArr:
    l.vc(p, l.g.s.mkAnd(l.g.s.mkLe(l.g.s.mkInt(0), j), l.g.s.mkLt(j, p.heap[i].len)), "memory",
         "the element written is within its array", n)
    p.heap[i].val = l.g.s.mkApp("supd", @[p.heap[i].val, j, v], SSeq)
  else:
    l.vc(p, l.g.s.mkFalse(), "memory", "a write into memory nothing wrote yet is supported", n)
    p.done = true

# ---------------------------------------------------------------- expressions

proc typeOf(l: Lg; p: Path; n: Cursor): Cursor =
  case n.kind
  of Symbol:
    result = p.types.getOrDefault(n.symId)
    if result.cursorIsNil: failL "unknown local " & l.g.p.symName(n.symId), n
  of TagLit:
    case tag(n)
    of "deref":
      let x = kid(n, 0)
      if x.isTag("addr") or x.isTag("haddr"): return l.typeOf(p, kid(x, 0))
      let pt = l.typeOf(p, x)
      if not (pt.isTag("ptr") or pt.isTag("aptr")): failL "deref of a non-pointer", n
      result = kid(pt, 0)
    of "dot":
      let (_, ft) = l.fieldOf(l.layout(l.typeOf(p, kid(n, 0))), kid(n, 1).symId, n)
      result = ft
    of "pat":
      let pt = l.typeOf(p, kid(n, 0))
      result = kid(pt, 0)
    of "cast", "conv", "add", "sub", "mul", "div", "mod", "neg", "nil", "oconstr":
      result = kid(n, 0)
    of "par": result = l.typeOf(p, kid(n, 0))
    else: failL "cannot type " & tag(n), n
  else:
    failL "cannot type", n

proc ev(l: var Lg; p: var Path; n: Cursor): Term
proc evObj(l: var Lg; p: var Path; n: Cursor): Value

proc addrOf(l: var Lg; p: var Path; n: Cursor): Term =
  ## The address of lvalue `n` in memory.
  case tag(n)
  of "deref": result = l.ev(p, kid(n, 0))
  of "dot":
    let (off, _) = l.fieldOf(l.layout(l.typeOf(p, kid(n, 0))), kid(n, 1).symId, n)
    result = l.g.s.mkAdd(l.addrOf(p, kid(n, 0)), l.g.s.mkInt(off))
  of "pat":
    let et = l.layout(kid(l.typeOf(p, kid(n, 0)), 0))
    result = l.g.s.mkAdd(l.ev(p, kid(n, 0)), l.g.s.mkMul(l.ev(p, kid(n, 1)), l.g.s.mkInt(et.size)))
  of "par": result = l.addrOf(p, kid(n, 0))
  else: failL "the address of this is not supported", n

proc inMemory(l: Lg; p: Path; n: Cursor): bool =
  ## Is lvalue `n` in memory (rather than a local)?
  case n.kind
  of Symbol: result = false
  of TagLit:
    case tag(n)
    of "deref", "pat": result = true
    of "dot", "par": result = l.inMemory(p, kid(n, 0))
    else: result = false
  else: result = false

proc local(l: var Lg; p: var Path; s: SymId; n: Cursor): Value =
  if s notin p.defined:
    l.vc(p, l.g.s.mkFalse(), "memory", "nothing reads a local before it is written", n)
    p.done = true
  result = p.env.getOrDefault(s)

proc arith(l: var Lg; p: var Path; n: Cursor; r: Term): Term =
  let lt = l.layout(kid(n, 0))
  let g = l.rangeGoal(r, lt)
  if l.g.s.op(g) != TTrue:
    l.vc(p, g, "overflow", "no overflow in " & tag(n), n)
  result = r

proc ev(l: var Lg; p: var Path; n: Cursor): Term =
  let s = addr l.g.s
  case n.kind
  of IntLit: result = s[].mkInt(n.intVal)
  of UIntLit: result = s[].mkInt(int64(n.uintVal))
  of CharLit: result = s[].mkInt(int64(ord(n.charLit)))
  of Symbol:
    let v = l.local(p, n.symId, n)
    if v.t == NoTerm: failL "an object used as a scalar", n
    result = v.t
  of TagLit:
    case tag(n)
    of "suf": result = l.ev(p, kid(n, 0))
    of "par": result = l.ev(p, kid(n, 0))
    of "true": result = s[].mkTrue()
    of "false": result = s[].mkFalse()
    of "nil": result = s[].mkInt(0)
    of "sizeof": result = s[].mkInt(l.layout(kid(n, 0)).size)
    of "cast", "conv":
      # pointers are their addresses; numeric conversions keep the value,
      # and its range is the target's to check
      result = l.ev(p, kid(n, 1))
      let lt = l.layout(kid(n, 0))
      if lt.bits > 0:
        let g = l.rangeGoal(result, lt)
        if s[].op(g) != TTrue: l.vc(p, g, "overflow", "the value fits its new type", n)
    of "add": result = l.arith(p, n, s[].mkAdd(l.ev(p, kid(n, 1)), l.ev(p, kid(n, 2))))
    of "sub": result = l.arith(p, n, s[].mkSub(l.ev(p, kid(n, 1)), l.ev(p, kid(n, 2))))
    of "mul": result = l.arith(p, n, s[].mkMul(l.ev(p, kid(n, 1)), l.ev(p, kid(n, 2))))
    of "neg": result = l.arith(p, n, s[].mkNeg(l.ev(p, kid(n, 1))))
    of "eq", "neq", "lt", "le":
      let a = l.ev(p, kid(n, 0))
      let b = l.ev(p, kid(n, 1))
      case tag(n)
      of "eq": result = s[].mkEq(a, b)
      of "neq": result = s[].mkNot(s[].mkEq(a, b))
      of "lt": result = s[].mkLt(a, b)
      else: result = s[].mkLe(a, b)
    of "not": result = s[].mkNot(l.ev(p, kid(n, 0)))
    of "and", "or":
      # both sides are side-effect free in Leng's conditions: lengcgen
      # lowers short-circuit evaluation of calls to statements
      let a = l.ev(p, kid(n, 0))
      let b = l.ev(p, kid(n, 1))
      result = if tag(n) == "and": s[].mkAnd(a, b) else: s[].mkOr(a, b)
    of "addr", "haddr":
      result = l.addrOf(p, kid(n, 0))
    of "deref", "dot", "pat":
      if l.inMemory(p, n):
        result = l.load(p, l.addrOf(p, n), l.layout(l.typeOf(p, n)), n)
      else:
        # a field of an object held in a local
        let o = l.evObj(p, kid(n, 0))
        let f = l.g.p.symName(kid(n, 1).symId)
        if not o.fields.hasKey(f): failL "unknown field " & f, n
        result = o.fields.getOrDefault(f)
    else: failL "unsupported expression " & tag(n), n
  else:
    failL "unsupported expression", n

proc evObj(l: var Lg; p: var Path; n: Cursor): Value =
  ## The value of an object-typed expression, field by field.
  result = Value(t: NoTerm)
  case n.kind
  of Symbol:
    result = l.local(p, n.symId, n)
  of TagLit:
    case tag(n)
    of "oconstr":
      let lt = l.layout(kid(n, 0))
      for (f, _, _) in lt.fields: result.fields[f] = l.g.s.mkInt(0)
      for kv in kids(n):
        if kv.isTag("kv"):
          result.fields[l.g.p.symName(kid(kv, 0).symId)] = l.ev(p, kid(kv, 1))
    of "deref", "dot", "pat", "par":
      let lt = l.layout(l.typeOf(p, n))
      let a = l.addrOf(p, n)
      for (f, off, ft) in lt.fields:
        result.fields[f] = l.load(p, l.g.s.mkAdd(a, l.g.s.mkInt(off)), l.layout(ft), n)
    else: failL "unsupported object expression " & tag(n), n
  else:
    failL "unsupported object expression", n

# ---------------------------------------------------------------- statements

proc isObjType(l: Lg; t: Cursor): bool = t.kind == Symbol and l.layout(t).isObj

proc assign(l: var Lg; p: var Path; lhs, rhs: Cursor) =
  let t = l.typeOf(p, lhs)
  if l.isObjType(t):
    let v = l.evObj(p, rhs)
    if lhs.kind == Symbol:
      p.env[lhs.symId] = v
      p.defined.incl lhs.symId
    else:
      let a = l.addrOf(p, lhs)
      for (f, off, ft) in l.layout(t).fields:
        l.store(p, l.g.s.mkAdd(a, l.g.s.mkInt(off)), l.layout(ft), v.fields.getOrDefault(f), lhs)
  else:
    let v = l.ev(p, rhs)
    if lhs.kind == Symbol:
      p.env[lhs.symId] = Value(t: v)
      p.defined.incl lhs.symId
    elif l.inMemory(p, lhs):
      l.store(p, l.addrOf(p, lhs), l.layout(t), v, lhs)
    elif lhs.isTag("dot") and kid(lhs, 0).kind == Symbol:
      let s = kid(lhs, 0).symId
      var o = l.local(p, s, lhs)
      o.fields[l.g.p.symName(kid(lhs, 1).symId)] = v
      p.env[s] = o
    else:
      failL "unsupported assignment", lhs

proc exitPath(l: var Lg; p: var Path; res: Term; n: Cursor)

proc unwindTo(p: var Path; lab: SymId): bool =
  result = false
  while p.frames.len > 0:
    let ks = kids(p.frames[^1].list)
    for i in 0 ..< ks.len:
      if ks[i].isTag("lab") and kid(ks[i], 0).symId == lab:
        p.frames[^1].idx = i + 1
        return true
    discard p.frames.pop()

proc run(l: var Lg; p: Path)

proc exec(l: var Lg; p: var Path; n: Cursor) =
  ## One statement; forks go onto the work list through `run`.
  case tag(n)
  of "stmts", "scope":
    p.frames.add Frame(list: n, idx: 0)
  of "var":
    let k = kids(n)
    let s = k[0].symId
    p.types[s] = k[2]
    if k.len > 3 and not k[3].isDot:
      l.assign(p, k[0], k[3])
    elif l.isObjType(k[2]):
      p.env[s] = Value(t: NoTerm)
  of "asgn":
    l.assign(p, kid(n, 0), kid(n, 1))
  of "discard":
    discard l.ev(p, kid(n, 0))
  of "lab":
    discard
  of "jmp":
    if not p.unwindTo(kid(n, 0).symId): failL "jump to a label not in scope", n
  of "ite":
    let c = l.ev(p, kid(n, 0))
    var q = p
    q.hyps.add l.g.s.mkNot(c)
    if not kid(n, 2).isDot: q.frames.add Frame(list: kid(n, 2), idx: 0)
    p.hyps.add c
    p.frames.add Frame(list: kid(n, 1), idx: 0)
    if not q.done: l.run(q)
  of "ret":
    let v = kid(n, 0)
    let r = if v.isDot: NoTerm else: l.ev(p, v)
    l.exitPath(p, r, n)
    p.done = true
  of "call":
    let f = kid(n, 0)
    if f.kind == Symbol and l.g.p.baseName(f.symId) == "panic":
      p.done = true   # the program stops
    else:
      l.vc(p, l.g.s.mkFalse(), "call", "a call has a contract", n)
      p.done = true
  else:
    failL "unsupported statement " & tag(n), n

proc run(l: var Lg; p: Path) =
  var p = p
  while not p.done:
    if p.frames.len == 0:
      l.exitPath(p, NoTerm, default(Cursor))
      return
    let f = p.frames[^1]
    let ks = kids(f.list)
    if f.idx >= ks.len:
      discard p.frames.pop()
      continue
    inc p.frames[^1].idx
    l.exec(p, ks[f.idx])

# ---------------------------------------------------------------- contracts

proc specScope(l: Lg): Scope =
  ## Spec variables are parsed as bound and then replaced by their terms.
  result = Scope()
  for i, k in l.cur.kinds:
    result.bound["p" & $i & ".0"] = SInt
    if k in {pkSeqVal, pkSeqRef}:
      result.bound["xs" & $i & ".0"] = SSeq
      result.bound["ys" & $i & ".0"] = SSeq
      result.bound["len" & $i & ".0"] = SInt
      result.bound["data" & $i & ".0"] = SInt
  result.bound["result.0"] = l.resultSort

proc unfold(l: var Lg; p: Path; v: Value; xs: Term): seq[Path] =
  ## The two cases of `seq[int]`'s representation predicate.
  let s = addr l.g.s
  let ln = v.fields.getOrDefault("len.0")
  let d = v.fields.getOrDefault("data.0")
  var a = p
  a.hyps.add s[].mkEq(s[].mkApp("slen", @[xs], SInt), ln)
  var b = a
  a.hyps.add s[].mkEq(d, s[].mkInt(0))
  a.hyps.add s[].mkEq(ln, s[].mkInt(0))
  a.hyps.add s[].mkEq(xs, s[].mkApp("snil.0", @[], SSeq))
  let c = l.fresh("cap", SInt)
  let bytes = l.fresh("bytes", SInt)
  b.hyps.add s[].mkLt(s[].mkInt(0), d)
  b.hyps.add s[].mkLe(s[].mkInt(0), ln)
  b.hyps.add s[].mkLe(ln, c)
  b.hyps.add s[].mkLe(s[].mkMul(c, s[].mkInt(8)), bytes)
  b.hyps.add s[].mkLt(bytes, s[].mkAdd(s[].mkMul(c, s[].mkInt(8)), s[].mkInt(8)))
  b.hyps.add s[].mkEq(s[].mkApp("allocatedSize.0", @[d], SInt), bytes)
  b.heap.add Chunk(kind: ckAlloc, base: d, len: bytes)
  b.heap.add Chunk(kind: ckArr, base: d, size: 8, val: xs, len: ln)
  b.heap.add Chunk(kind: ckUArr, base: s[].mkAdd(d, s[].mkMul(ln, s[].mkInt(8))), size: 8,
                   len: s[].mkSub(c, ln))
  result = @[a, b]

proc fold(l: var Lg; p: var Path; v: Value; n: Cursor): Term =
  ## The abstract value of the `seq` value `v`, taking its chunks out of the
  ## heap. Obligations for what the predicate demands.
  let s = addr l.g.s
  let ln = v.fields.getOrDefault("len.0")
  let d = v.fields.getOrDefault("data.0")
  var ia = -1
  for i, c in p.heap:
    if c.kind == ckAlloc and c.base == d: ia = i
  if ia < 0:
    l.vc(p, s[].mkAnd(s[].mkEq(d, s[].mkInt(0)), s[].mkEq(ln, s[].mkInt(0))), "fold",
         "a seq without a buffer is empty", n)
    result = s[].mkApp("snil.0", @[], SSeq)
    p.hyps.add s[].mkEq(s[].mkApp("slen", @[result], SInt), s[].mkInt(0))
    return
  result = l.fresh("ys", SSeq)
  let bytes = p.heap[ia].len
  var iarr = -1
  var iu = -1
  let tail = s[].mkAdd(d, s[].mkMul(ln, s[].mkInt(8)))
  for i, c in p.heap:
    if c.kind == ckArr and c.base == d and c.size == 8: iarr = i
    elif c.kind == ckUArr and c.base == tail and c.size == 8: iu = i
  if iarr < 0 or iu < 0:
    l.vc(p, s[].mkFalse(), "fold", "the buffer holds the seq's elements and its free capacity", n)
    return
  let arr = p.heap[iarr]
  let ua = p.heap[iu]
  let cap = s[].mkAdd(arr.len, ua.len)
  l.vc(p, s[].mkAnd(@[s[].mkEq(arr.len, ln), s[].mkLt(s[].mkInt(0), d), s[].mkLe(s[].mkInt(0), ln),
                      s[].mkLe(ln, cap), s[].mkLe(s[].mkMul(cap, s[].mkInt(8)), bytes),
                      s[].mkLt(bytes, s[].mkAdd(s[].mkMul(cap, s[].mkInt(8)), s[].mkInt(8)))]),
       "fold", "the buffer holds the seq's elements and its free capacity", n)
  p.hyps.add s[].mkEq(result, arr.val)
  var rest: seq[Chunk] = @[]
  for i, c in p.heap:
    if i notin [ia, iarr, iu]: rest.add c
  p.heap = rest

proc exitPath(l: var Lg; p: var Path; res: Term; n: Cursor) =
  ## Fold the representations back, check that nothing leaked and that the
  ## postcondition holds.
  let s = addr l.g.s
  var m = l.binding
  let sps = l.seqParams
  for sp in sps:
    var v = Value(t: NoTerm)
    case sp.kind
    of pkSeqRef:
      v.fields["len.0"] = l.load(p, sp.p, LType(size: 8, bits: 64), n)
      v.fields["data.0"] = l.load(p, s[].mkAdd(sp.p, s[].mkInt(8)), LType(size: 8), n)
    else:
      v = p.env.getOrDefault(sp.sym)
    m["ys" & $sp.idx & ".0"] = l.fold(p, v, n)
  for sp in sps:
    if sp.kind == pkSeqRef:
      # the object itself goes back to the caller
      var rest: seq[Chunk] = @[]
      for ch in p.heap:
        if not (ch.kind == ckCell and (ch.base == sp.p or ch.base == s[].mkAdd(sp.p, s[].mkInt(8)))):
          rest.add ch
      p.heap = rest
  if p.heap.len > 0:
    l.vc(p, s[].mkFalse(), "leak", "the routine gives back or frees all the memory it owns", n)
  if res != NoTerm: m["result.0"] = res
  elif l.resultUsed: l.vc(p, s[].mkFalse(), "ensures", "the routine returns a value", n)
  if not l.cur.ensures.cursorIsNil:
    let goal = s[].subst(s[].parseTerm(l.cur.ensures, l.specScope), m)
    l.vc(p, goal, "ensures", "the contract of `" & l.cur.name & "` holds", n)

proc paramKind(l: Lg; t: Cursor): ParamKind =
  if t.isTag("ptr") and l.isSeqType(kid(t, 0)): pkSeqRef
  elif l.isSeqType(t): pkSeqVal
  elif t.isTag("i") and kid(t, 0).intVal == 64: pkInt
  else: pkOther   # matches no contract

proc verify(l: var Lg; decl: Cursor; c: Contract) =
  ## `(proc :name (params (param :x pragmas T)*) Ret pragmas body)`
  let k = kids(decl)
  let s = addr l.g.s
  l.cur = c
  l.routine = l.g.p.symName(k[0].symId)
  l.where = infoStr(decl)
  l.vars = @[]
  l.names = initTable[string, int]()
  l.seqParams = @[]
  l.binding = initTable[string, Term]()
  l.resultUsed = not (k[2].isDot or k[2].isTag("void"))
  l.resultSort = SInt
  var p = Path()
  var paths: seq[Path] = @[]
  var i = 0
  for prm in kids(k[1]):
    let pk = kids(prm)
    let sym = pk[0].symId
    let t = pk[2]
    p.types[sym] = t
    p.defined.incl sym
    let base = l.g.p.baseName(sym)
    case c.kinds[i]
    of pkInt, pkOther:
      let x = l.fresh(base, SInt)
      let lt = l.layout(t)
      if lt.bits < 64: p.hyps.add l.rangeGoal(x, lt)  # exact below 64 bits
      p.env[sym] = Value(t: x)
      l.binding["p" & $i & ".0"] = x
    of pkSeqRef:
      # a `var`/constref seq: the object at an address the routine owns
      let a = l.fresh(base, SInt)
      p.hyps.add s[].mkLt(s[].mkInt(0), a)
      p.env[sym] = Value(t: a)
      let ln = l.fresh("len", SInt)
      let d = l.fresh("data", SInt)
      p.heap.add Chunk(kind: ckCell, base: a, size: 8, val: ln)
      p.heap.add Chunk(kind: ckCell, base: s[].mkAdd(a, s[].mkInt(8)), size: 8, val: d)
      let xs = l.fresh("xs", SSeq)
      l.seqParams.add SeqParam(idx: i, kind: pkSeqRef, sym: sym, p: a, xs: xs)
      l.binding["p" & $i & ".0"] = a
      l.binding["xs" & $i & ".0"] = xs
      l.binding["len" & $i & ".0"] = ln
      l.binding["data" & $i & ".0"] = d
    of pkSeqVal:
      let ln = l.fresh("len", SInt)
      let d = l.fresh("data", SInt)
      var v = Value(t: NoTerm)
      v.fields["len.0"] = ln
      v.fields["data.0"] = d
      p.env[sym] = v
      let xs = l.fresh("xs", SSeq)
      l.seqParams.add SeqParam(idx: i, kind: pkSeqVal, sym: sym, xs: xs)
      l.binding["p" & $i & ".0"] = s[].mkInt(0)
      l.binding["xs" & $i & ".0"] = xs
      l.binding["len" & $i & ".0"] = ln
      l.binding["data" & $i & ".0"] = d
    inc i
  paths.add p
  let sps = l.seqParams
  for sp in sps:
    var next: seq[Path] = @[]
    for q in paths:
      let v = if sp.kind == pkSeqVal: q.env.getOrDefault(sp.sym)
              else: Value(t: NoTerm, fields: toTable({"len.0": l.binding.getOrDefault("len" & $sp.idx & ".0"),
                                                       "data.0": l.binding.getOrDefault("data" & $sp.idx & ".0")}))
      for r in l.unfold(q, v, sp.xs): next.add r
    paths = next
  if not c.requires.cursorIsNil:
    let pre = s[].subst(s[].parseTerm(c.requires, l.specScope), l.binding)
    for q in paths.mitems: q.hyps.add pre
  for q in paths.mitems:
    q.frames.add Frame(list: k[4], idx: 0)
    l.run(q)
  l.checked.add l.routine

proc loadSpec(l: var Lg) =
  l.specBuf = parseFromBuffer(SpecText, "seqspec")
  let root = beginRead(l.specBuf)
  for d in kids(root):
    if d.isTag("contract"):
      var c = Contract(name: kid(d, 0).strVal)
      for x in kids(d):
        if x.isTag("params"):
          for q in kids(x):
            let t = if q.kind == Ident: q.strVal else: symText(q)
            c.kinds.add(case t
                        of "seqval": pkSeqVal
                        of "seqref": pkSeqRef
                        else: pkInt)
        elif x.isTag("requires"): c.requires = kid(x, 0)
        elif x.isTag("ensures"): c.ensures = kid(x, 0)
      l.contracts.add c

proc generateLeng*(file: string; checked: var seq[string]): Gen =
  ## The obligations of every routine of Leng module `file` that has a
  ## contract in the spec.
  var l = Lg(g: Gen(p: Program(pool: newPool(), tags: newTagPool())))
  l.g.s.loadPrelude(l.g.th, PreludeText)
  l.g.s.fns["allocatedSize.0"] = FnSig(args: @[SInt], res: SInt)
  l.g.s.fns["snil.0"] = FnSig(res: SSeq)   # the empty sequence
  let root = l.g.p.loadFile(file)
  l.loadSpec()
  for d in kids(root):
    if d.isTag("type"): l.types[l.g.p.symName(kid(d, 0).symId)] = d
  # instances keep their type declarations next to their first user
  proc collect(l: var Lg; n: Cursor) =
    for d in kids(n):
      if d.isTag("type"): l.types[l.g.p.symName(kid(d, 0).symId)] = d
  collect(l, root)
  for d in kids(root):
    if d.isTag("proc") and kids(d).len == 5 and kids(d)[4].isTag("stmts"):
      let name = l.g.p.baseName(kid(d, 0).symId)
      var kinds: seq[ParamKind] = @[]
      for prm in kids(kid(d, 1)): kinds.add l.paramKind(kids(prm)[2])
      let cs = l.contracts
      for c in cs:
        if c.name == name and c.kinds == kinds:
          l.verify(d, c)
          break
  checked = l.checked
  result = l.g
