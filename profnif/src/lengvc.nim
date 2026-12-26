#
#           profnif — obligations of Leng code over a byte-addressed heap
#        (c) Copyright 2026 Andreas Rumpf
#
#    See the file "license.txt", included in this distribution.
#

## The obligation generator for Leng, the IR lengcgen hands to the back
## ends, per instance (`seq[int]`'s `add` as it is compiled). Like `vcgen` it
## is trusted, makes no choices and has no search: the engine proves what it
## emits, the checker emits it again.
##
## **Memory.** Bytes at integer addresses; a pointer is its address, `nil`
## is 0, there is no provenance. A path owns a list of disjoint chunks:
##
## - a *cell*: `size` bytes at `base` holding one scalar value;
## - an *arr*: `len` elements of `size` bytes from `base`, initialized, with
##   the values `xs` (a sequence);
## - a *raw* region: `len` bytes from `base` that nothing wrote;
## - an *alloc*: the allocation token of a block at `base` of `len` bytes.
##
## An access finds its chunk by the canonical linear form of its address:
## equal to a cell's base, `base + size*j` of an arr (`0 <= j < len` is an
## obligation), or a constant offset into a raw region. A read of raw memory
## or of memory no chunk covers is an obligation that does not hold: reading
## what nothing wrote is an error, and so is touching what the routine does
## not own. A write into a raw region splits it around a new cell.
##
## **Contracts.** Leng has lost the source's contracts, so they come from a
## spec file (`seqspec.nif`) over the abstract values of the `seq`
## parameters: `xsN` on entry, `ysN` on exit. The representation predicate
## of `seq[int]` with value `v` and abstract value `xs`:
##
##   v.len = slen(xs), and either v.data = nil, v.len = 0 and xs = snil, or
##   v.data is a block of c bytes (its alloc token) holding
##   arr(v.data, v.len, xs) followed by raw(v.data + 8*v.len, c - 8*v.len).
##
## On entry it is unfolded into its two cases, two paths. On exit it is
## folded again: the buffer is walked from `v.data`, an arr, then cells
## (appended with `sadd`), then the raw tail up to the block's end. Every
## chunk must be accounted for then: what is left over leaked. A `seq` the
## routine takes over (`seqown`, a destructor's parameter) is not folded: it
## must be gone.
##
## **Calls.** Calls are inlined, from the module or the Leng of the module
## that defines the callee (next to the main one), each with an environment of
## its own. The allocator is outside the island; its contracts are trusted:
##
## - `alloc(n)`: nil, or a new block of `c` bytes, `n <= c <= 2^53`, raw;
## - `realloc(p, n)`: `alloc(n)` when `p` is nil; else nil with the block
##   untouched, or a new block of `c` bytes, `n <= c <= 2^53`, holding the
##   block's contiguous initialized prefix (which must fit into `n` bytes);
## - `dealloc(p)`: frees the block and everything in it;
## - `allocatedSize(p)`: the block's size;
## - `oomHandler(n)` returns and does not touch the routine's memory. It
##   reports the failure (nimony's sticky error slot, `threadOutOfMem`):
##   the ghost flag `oom.0` of a contract is true when it ran during the
##   call. A seq keeps what it had, or a fresh one is empty, only after
##   that report. A summary's flag passes up to its caller; an opaque call
##   does not set it (claiming less is sound).
##
## A call to `panic` ends the path: the program stops. A call into another
## module that is given only scalars, constants and globals is opaque: it
## cannot reach the memory the routine owns (that every routine respects
## ownership is what these checks establish, one at a time), and a scalar
## result is arbitrary. A local whose address is taken lives in a stack
## slot, which is gone when its routine returns.
##
## **Summaries.** A contract marked `(summary)` stands for its routine at
## call sites, with `var seq` and `int` parameters: each `seq` is folded at
## the call (`capN` is its block's size), changed as the contract allows
## (`ysN`, `capyN`) and unfolded again; the rest of the heap stays. The
## routine itself, an instance of this module or a routine of `std/system`,
## is proven against the contract in the same run. `(keeps lenN)` reuses
## the length's term, with the obligation that the contract implies it.
##
## **Routines.** Those with a contract in the spec, and the module's own
## routines whose parameters are `int`s and `seq[int]`s, under no contract:
## memory safety and no leaks. A `seq` result goes to the caller. A `var seq`
## is the caller's object. A `sink seq` is owned: the routine frees it or
## passes it on. A plain `seq` is borrowed, and goes back to the caller as
## the value it passed. Leng passes `sink` and borrowed seqs alike, so which
## is which comes from the main module's `.s.nif`. A parameter whose address
## the routine takes lives in a stack slot, like a local's.
##
## **User contracts.** A routine of the module with `requires`/`ensures`
## has them proven on its Leng code: `vcgen` translates them from the
## routine's `.s.nif` over the spec variables, a seq parameter as its
## abstract value. Its loop invariants are matched to Leng's loops by source
## position; see `userLoop`. A generic instance is inlined wherever it lands
## (`len` for `seq[int]` in leanspec's module): its code is the generic's.
##
## **Integers** are mathematical. Arithmetic wraps around: a result is
## `wrapN(exact)`, which the prelude says is `exact` when that fits the type
## and a value of the type otherwise, so a proof that needs the exact value
## has to show that it fits. For 64 bits "fits" means within 2^56 (see
## `Big`), and `wrap64` says nothing about values beyond it.
## `keepovf` sets the overflow flag only when its result leaves that range,
## and keeps the exact result when the flag is clear. `div` and `shr` by a
## constant are floor division, with an obligation that the operand is not
## negative.
##
## **Loops** have the form lengcgen gives `while`,
## `ite C (loop (BODY (continue C)))`. A body may compute locals (calls
## included) and write one array, `D[i] = V` with `i` counting up by one:
## into the free memory after its elements (it fills), or into its elements
## (it overwrites); it does not leave. The invariant is chosen (see `loop`)
## and then checked like any other obligation, on entry and at `continue`
## after a run of the body from an arbitrary state that satisfies it: a
## wrong choice can only make proofs fail. Memory the body does not write
## must be exactly as it was. After the loop, a counter with a bound `E` is
## `E` (an obligation), and the state is written with `E` for it.
##
## **Blocks** the routine owns do not overlap, and each has an address of
## its own, even an empty one (trusted allocator contract). A seq's length
## may be below the count of the elements in its buffer: those beyond it
## are free capacity again (`shrink` and `=copy` write only the length).
##
## **Arrays** held in locals (`@`'s parameter) are sequences of known length;
## an index out of range is an obligation.
##
## **Goals.** A universal quantifier in a positive position of a goal becomes
## a fresh variable. Sequences are extensional: an equality of sequences
## there may also be shown element by element, at an arbitrary index.

import std / [tables, sets, syncio, strutils, assertions, compilation, os]
import terms, ir, logicio, vcgen

const
  SpecText* = staticRead("seqspec.nif")
  PtrSize = 8
  MaxBlock = 1'i64 shl 53        ## no block is larger (trusted allocator contract)
  MaxInline = 16                 ## nested inlined calls
  Big = 1'i64 shl 56             ## 64-bit values are kept within this

type
  LType = object
    size: int         ## bytes
    isObj: bool
    fields: seq[(string, int, Cursor)]  ## object: field name, offset, type
    isBool: bool
    bits: int         ## integers: width, for range obligations; 0 otherwise
    isArr: bool       ## an array of `count` 64-bit integers, held as a sequence
    count: int

  ChunkKind = enum
    ckCell, ckArr, ckRaw, ckAlloc

  Chunk = object
    kind: ChunkKind
    base: Term
    size: int         ## cell: its size; arr: an element's size
    val: Term         ## cell: its value; arr: the elements (a seq)
    len: Term         ## arr: element count; raw, alloc: bytes

  Value = object
    ## A scalar is `t`; an object is its fields.
    t: Term
    fields: Table[string, Term]

  Frame = object
    list: Cursor
    idx: int
    call: bool                      ## an inlined call: what to restore
    dest: Cursor                    ## the local its result goes to, or nil
    env: Table[SymId, Value]
    defined: HashSet[SymId]
    types: Table[SymId, Cursor]
    boxes: Table[SymId, Term]
    taken: HashSet[SymId]
    userLoop: bool                  ## the body of a loop with a user invariant
    cut: int                        ## ... the index of its cut
    passCut: bool                   ## ... havoced at the cut: run on

  LoopInv = object
    ## What a loop body must re-establish at `continue`.
    active: bool
    hasCounter: bool
    counter: SymId
    iVar, ysVar: string             ## the head's counter and elements
    conj: seq[Term]                 ## the invariant, over `iVar` and `ysVar`
    target: bool                    ## the loop writes an array at `d`
    update: bool                    ## ... into its `n0` elements, not after them
    d, i0, r0, n0: Term
    keep: seq[(SymId, Term)]        ## locals the body recomputes to their value
    frame: seq[Chunk]               ## the memory it does not touch
    user: bool                      ## the invariant is the user's, `conjU`
    conjU: Term                     ## over `L:<local>` and the spec variables
    boxes: seq[Term]                ## stack slots that exist at the head
    havoced: bool                   ## past the cut once: arbitrary iteration

  Path = object
    env: Table[SymId, Value]
    defined: HashSet[SymId]
    types: Table[SymId, Cursor]
    boxes: Table[SymId, Term]       ## locals in memory: their stack slots
    taken: HashSet[SymId]           ## the routine's locals whose address it takes
    heap: seq[Chunk]
    hyps: seq[Term]
    frames: seq[Frame]
    ovf: Term                       ## the overflow flag, NoTerm before `keepovf`
    loopBody: bool                  ## checking a loop body: it ends at `continue`
    oom: Term                       ## the out-of-memory handler ran (ghost);
                                    ## NoTerm: it did not
    inv: LoopInv
    outer: seq[(LoopInv, bool)]     ## enclosing user loops: `inv`, `loopBody`
    done: bool

  ParamKind = enum
    pkInt, pkSeqVal, pkSeqRef, pkSeqOwn, pkArr, pkOther

  Contract = object
    name: string
    kinds: seq[ParamKind]
    requires, ensures: Cursor
    summary: bool        ## call sites use the contract instead of the body
    keeps: seq[string]   ## `len<i>.0`: the seq's length is unchanged
    user: bool           ## a user routine's contract, from its `.s.nif`:
    pre, post: Term      ## ... over the spec variables
    loops: seq[(string, Term)] ## its loops' invariants, by source position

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
    dir: string                    ## where the Leng modules are
    types: Table[string, Cursor]   ## type declarations, by symbol
    procs: Table[string, Cursor]   ## routines with a body, by symbol
    loaded: HashSet[string]        ## modules loaded for their routines
    routine: string
    where: string
    seqParams: seq[SeqParam]
    resultSort: Sort
    seqResult: bool                ## the routine returns a `seq`
    checked*: seq[string]          ## the routines with a contract
    cur: Contract
    names: Table[string, int]
    binding: Table[string, Term]   ## spec variable -> its term on entry
    vars: seq[(string, Sort)]      ## the variables of the routine so far
    resultUsed: bool
    huge: Table[int64, Term]       ## literals beyond `Big`, as variables
    globals: Table[string, Term]   ## the addresses of globals
    sysSuffix: string              ## `std/system`'s module suffix
    mainSuffix: string             ## the main module's suffix
    opaque*: int                   ## calls into other modules taken as opaque
    pending: seq[(Cursor, Contract)] ## `std/system` routines used by contract, to prove
    scheduled: HashSet[string]
    sinks: Table[string, seq[bool]] ## the main module's routines: which params are `sink`
    sg: Gen                        ## the main module's `.s.nif`, for user contracts
    sdecls: Table[string, Cursor]  ## its routines, by symbol

proc failL(msg: string; n: Cursor) {.noreturn.} =
  fatal "leng: " & msg & ": " & (let i = infoStr(n); if i.len > 0: i else: show(n))

# ---------------------------------------------------------------- modules

proc fullName(l: Lg; s: SymId; suffix: string): string =
  ## A module's own definitions are written without the module suffix.
  result = l.g.p.symName(s)
  if result.endsWith(".") and suffix.len > 0: result.add suffix

proc index(l: var Lg; root: Cursor; suffix: string) =
  for d in kids(root):
    if d.isTag("type"):
      l.types[l.fullName(kid(d, 0).symId, suffix)] = d
      l.types[l.g.p.symName(kid(d, 0).symId)] = d
    elif d.isTag("proc") and kids(d).len == 5 and kids(d)[4].isTag("stmts"):
      l.procs[l.fullName(kid(d, 0).symId, suffix)] = d
    elif d.isTag("stmts"):
      l.index(d, suffix)

proc moduleOfName(name: string): string =
  ## `recalcCap.0.sysvq0asl` -> `sysvq0asl`
  let i = name.rfind('.')
  result = if i >= 0: name.substr(i + 1) else: ""

proc loadModuleOf(l: var Lg; name: string) =
  ## Index the Leng of the module that defines `name`, next to the main one.
  let m = moduleOfName(name)
  if m.len > 0 and not l.loaded.containsOrIncl(m):
    let f = l.dir / (m & ".c.nif")
    if fileExists(f): l.index(l.g.p.loadFile(f), m)

proc findProc(l: var Lg; s: SymId): Cursor =
  let name = l.g.p.symName(s)
  if not l.procs.hasKey(name): l.loadModuleOf(name)
  result = l.procs.getOrDefault(name)

# ---------------------------------------------------------------- types

proc typeDecl(l: var Lg; s: SymId; n: Cursor): Cursor =
  if not l.types.hasKey(l.g.p.symName(s)): l.loadModuleOf(l.g.p.symName(s))
  result = l.types.getOrDefault(l.g.p.symName(s))
  if result.cursorIsNil: failL "unknown type " & l.g.p.symName(s), n

proc layout(l: var Lg; t: Cursor): LType =
  case t.kind
  of Symbol:
    let d = l.typeDecl(t.symId, t)
    let body = kids(d)[^1]
    if body.isTag("array"):
      let et = kid(body, 0)
      if not (et.isTag("i") and kid(et, 0).intVal == 64 and kid(body, 1).kind == IntLit):
        failL "only arrays of `int` are supported", d
      let k = int(kid(body, 1).intVal)
      return LType(size: 8 * k, isArr: true, count: k)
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
    of "ptr", "aptr": result = LType(size: PtrSize)
    else: failL "unsupported type " & tag(t), t
  else:
    failL "unsupported type", t

proc fieldOf(l: Lg; lt: LType; f: SymId; n: Cursor): (int, Cursor) =
  let name = l.g.p.symName(f)
  for (fn, off, ft) in lt.fields:
    if fn == name: return (off, ft)
  failL "unknown field " & name, n

proc arrayElem(l: var Lg; t: Cursor): Cursor =
  ## The element type of array type `t`.
  result = default(Cursor)
  if t.kind == Symbol:
    if not l.types.hasKey(l.g.p.symName(t.symId)): l.loadModuleOf(l.g.p.symName(t.symId))
    let d = l.types.getOrDefault(l.g.p.symName(t.symId))
    if not d.cursorIsNil and kids(d)[^1].isTag("array"): result = kid(kids(d)[^1], 0)

proc isSeqType(l: var Lg; t: Cursor): bool =
  ## `(object (fld len (i 64)) (fld data (aptr (i 64))))`, `seq[int]`'s layout
  result = false
  if t.kind == Symbol:
    if not l.types.hasKey(l.g.p.symName(t.symId)): l.loadModuleOf(l.g.p.symName(t.symId))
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

proc assume(l: Lg; p: var Path; t: Term) =
  ## A hypothesis; `false` ends the path: it cannot happen.
  case l.g.s.op(t)
  of TTrue: discard
  of TFalse: p.done = true
  else: p.hyps.add t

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

proc skolemGoal(l: var Lg; t: Term): Term =
  ## A goal with its universal quantifiers in positive positions replaced by
  ## fresh variables: it holds for arbitrary values if it holds for all.
  ## Sequences are extensional: an equality of sequences in a positive
  ## position may also be shown element by element, at an arbitrary index.
  let s = addr l.g.s
  let op = s[].op(t)
  var args: seq[Term] = @[]
  for a in s[][t].args: args.add a
  case op
  of TForall:
    var binders: seq[(string, Sort)] = @[]
    for b in s[][t].binders: binders.add b
    var m = initTable[string, Term]()
    for (b, so) in binders: m[b] = l.fresh(b, so)
    result = l.skolemGoal(s[].subst(args[0], m))
  of TAnd, TOr:
    var xs: seq[Term] = @[]
    for a in args: xs.add l.skolemGoal(a)
    result = if op == TAnd: s[].mkAnd(xs) else: s[].mkOr(xs)
  of TImplies:
    result = s[].mkImplies(args[0], l.skolemGoal(args[1]))
  of TEq:
    if s[].sort(args[0]) == SSeq:
      let k = l.fresh("k", SInt)
      let la = s[].mkApp("slen", @[args[0]], SInt)
      result = s[].mkOr(t, s[].mkAnd(s[].mkEq(la, s[].mkApp("slen", @[args[1]], SInt)),
        s[].mkImplies(s[].mkAnd(s[].mkLe(s[].mkInt(0), k), s[].mkLt(k, la)),
          s[].mkEq(s[].mkApp("sat", @[args[0], k], SInt), s[].mkApp("sat", @[args[1], k], SInt)))))
    else:
      result = t
  else:
    result = t

proc vc(l: var Lg; p: var Path; goal: Term; kind, desc: string; n: Cursor) =
  ## An obligation; the path goes on assuming it (if it does not hold, the
  ## program is rejected anyway). `true` needs no proof, a path that cannot
  ## happen none at all.
  if p.done or l.g.s.op(goal) == TTrue: return
  let w = infoStr(n)
  let g = l.skolemGoal(goal)
  if l.g.s.op(g) == TTrue: return
  l.g.vcs.add Vc(name: "vc." & $l.g.vcs.len, kind: kind, where: (if w.len > 0: w else: l.where),
                 desc: desc, routine: l.routine, vars: l.vars, hyps: p.hyps, goal: g)
  if l.g.s.op(goal) != TFalse: p.hyps.add goal

proc stop(l: var Lg; p: var Path; desc: string; n: Cursor) =
  ## An obligation that does not hold: the path ends with it.
  l.vc(p, l.g.s.mkFalse(), "memory", desc, n)
  p.done = true

proc rangeGoal(l: var Lg; x: Term; lt: LType): Term =
  ## A 64-bit result must stay within 2^56, a stronger demand than its type
  ## makes: int64 proofs must still be able to scale such a bound by small
  ## factors (an element's size).
  let s = addr l.g.s
  if lt.bits >= 64:
    let b = Big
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
  ## The chunk `a` falls into: the element index for arrays, the byte
  ## offset for raw regions. Cells first, then raw regions at a constant
  ## offset, then arrays: `data + 8*len` is the free capacity's start, not an
  ## element past the array's end.
  for i, c in p.heap:
    if c.kind == ckCell and c.base == a and c.size == size: return i
  for i, c in p.heap:
    if c.kind == ckRaw:
      let off = l.g.s.mkSub(a, c.base)
      if l.g.s.op(off) == TInt and l.g.s[off].val >= 0:
        j = off
        return i
  for i, c in p.heap:
    if c.kind == ckArr and c.size == size:
      let idx = l.divLin(l.g.s.mkSub(a, c.base), size)
      if idx != NoTerm:
        j = idx
        return i
  result = -1

proc inBlock(l: Lg; c: Chunk; b: Term): bool =
  ## Does chunk `c` lie in the block at `b`: is its base `b + something`?
  result = false
  if c.base == b: return true
  for (k, a) in l.g.s.linOf(c.base).items:
    if a == b and k == 1: return true

proc allocAt(p: Path; b: Term): int =
  result = -1
  for i, c in p.heap:
    if c.kind == ckAlloc and c.base == b: return i

proc load(l: var Lg; p: var Path; a: Term; lt: LType; n: Cursor): Term =
  var j = NoTerm
  let i = l.findChunk(p, a, lt.size, j)
  let sort = if lt.isBool: SBool else: SInt
  if i < 0:
    l.stop(p, "the routine owns the memory it reads", n)
    return l.fresh("unowned", sort)
  let c = p.heap[i]
  case c.kind
  of ckCell:
    result = c.val
  of ckArr:
    l.vc(p, l.g.s.mkAnd(l.g.s.mkLe(l.g.s.mkInt(0), j), l.g.s.mkLt(j, c.len)), "memory",
         "the element read is within its array", n)
    result = l.g.s.mkApp("sat", @[c.val, j], SInt)
  else:
    l.stop(p, "nothing reads memory before it is written", n)
    result = l.fresh("uninit", sort)

proc store(l: var Lg; p: var Path; a: Term; lt: LType; v: Term; n: Cursor) =
  let s = addr l.g.s
  var j = NoTerm
  let i = l.findChunk(p, a, lt.size, j)
  if i < 0:
    l.stop(p, "the routine owns the memory it writes", n)
    return
  case p.heap[i].kind
  of ckCell:
    p.heap[i].val = v
  of ckArr:
    l.vc(p, s[].mkAnd(s[].mkLe(s[].mkInt(0), j), s[].mkLt(j, p.heap[i].len)), "memory",
         "the element written is within its array", n)
    p.heap[i].val = s[].mkApp("supd", @[p.heap[i].val, j, v], SSeq)
  of ckRaw:
    # raw(b, k) cell(a) raw(a + size, len - k - size)
    let r = p.heap[i]
    let sz = s[].mkInt(lt.size)
    l.vc(p, s[].mkLe(s[].mkAdd(j, sz), r.len), "memory", "the write is within the block", n)
    var parts: seq[Chunk] = @[]
    if s[].op(j) != TInt or s[][j].val != 0:
      parts.add Chunk(kind: ckRaw, base: r.base, len: j)
    parts.add Chunk(kind: ckCell, base: a, size: lt.size, val: v)
    parts.add Chunk(kind: ckRaw, base: s[].mkAdd(a, sz), len: s[].mkSub(s[].mkSub(r.len, j), sz))
    p.heap.delete i
    for c in parts: p.heap.add c
  of ckAlloc: discard

proc chain(l: var Lg; p: Path; b: Term; elems: var Term; count, stop: var Term): seq[int] =
  ## The initialized prefix of the block at `b`: an arr, then cells of 8
  ## bytes, each right after the other. Its elements, their count and where
  ## it stops.
  let s = addr l.g.s
  result = @[]
  var pos = b
  elems = s[].mkApp("snil.0", @[], SSeq)
  count = s[].mkInt(0)
  var first = true
  while true:
    var found = -1
    for i, c in p.heap:
      if c.base == pos and i notin result and
          ((c.kind == ckArr and c.size == 8 and first) or (c.kind == ckCell and c.size == 8)):
        found = i
        break
    if found < 0: break
    let c = p.heap[found]
    result.add found
    if c.kind == ckArr:
      elems = c.val
      count = c.len
      pos = s[].mkAdd(pos, s[].mkMul(c.len, s[].mkInt(8)))
    else:
      elems = s[].mkApp("sadd.0", @[elems, c.val], SSeq)
      count = s[].mkAdd(count, s[].mkInt(1))
      pos = s[].mkAdd(pos, s[].mkInt(8))
    first = false
  stop = pos

# ---------------------------------------------------------------- expressions

proc typeOf(l: var Lg; p: Path; n: Cursor): Cursor =
  case n.kind
  of Symbol, SymbolDef:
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
    of "at":
      result = l.arrayElem(l.typeOf(p, kid(n, 0)))
      if result.cursorIsNil: failL "indexing a non-array", n
    of "cast", "conv", "add", "sub", "mul", "div", "mod", "shr", "neg", "nil", "oconstr", "aconstr":
      result = kid(n, 0)
    of "par": result = l.typeOf(p, kid(n, 0))
    else: failL "cannot type " & tag(n), n
  else:
    failL "cannot type", n

proc ev(l: var Lg; p: var Path; n: Cursor): Term
proc evObj(l: var Lg; p: var Path; n: Cursor): Value

proc addrOf(l: var Lg; p: var Path; n: Cursor): Term =
  ## The address of lvalue `n` in memory. A global's is some address other
  ## than nil: the routine does not own its memory, so all it can do with it
  ## is pass it on.
  if n.kind == Symbol and p.boxes.hasKey(n.symId):
    return p.boxes.getOrDefault(n.symId)
  if n.kind == Symbol and not p.types.hasKey(n.symId):
    let name = l.g.p.symName(n.symId)
    result = l.globals.getOrDefault(name, NoTerm)
    if result == NoTerm:
      result = l.fresh("global", SInt)
      l.globals[name] = result
    l.assume(p, l.g.s.mkLt(l.g.s.mkInt(0), result))
    return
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
  of Symbol: result = p.boxes.hasKey(n.symId)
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

proc binop(l: var Lg; op: string; a, b: Term; wrapped: var bool): Term =
  ## `a op b`; `wrapped` when the constants involved left int64, so the
  ## term is meaningless.
  let s = addr l.g.s
  let before = s[].overflow
  s[].overflow = false
  case op
  of "add": result = s[].mkAdd(a, b)
  of "sub": result = s[].mkSub(a, b)
  of "mul": result = s[].mkMul(a, b)
  else: result = s[].mkNeg(a)
  wrapped = s[].overflow
  s[].overflow = before

proc arith(l: var Lg; p: var Path; n: Cursor): Term =
  ## `(op T a b)` wraps around: its result is the exact one when that fits
  ## `T` (within `Big`), else some value of `T`.
  let s = addr l.g.s
  let lt = l.layout(kid(n, 0))
  let a = l.ev(p, kid(n, 1))
  let b = if tag(n) == "neg": a else: l.ev(p, kid(n, 2))
  var wrapped = false
  let r = l.binop(tag(n), a, b, wrapped)
  if wrapped:
    result = l.fresh("r", SInt)
    if lt.bits < 64: l.assume(p, l.rangeGoal(result, lt))
  elif s[].op(l.rangeGoal(r, lt)) == TTrue:
    result = r
  else:
    # `wrapN(x) = x` when `x` fits, see the prelude
    let bits = if lt.bits <= 8: 8 elif lt.bits <= 16: 16 elif lt.bits <= 32: 32 else: 64
    result = s[].mkApp("wrap" & $bits & ".0", @[r], SInt)

proc floorDiv(l: var Lg; p: var Path; x: Term; k: int64; n: Cursor): Term =
  ## `x div k` for a constant `k > 0` and `x >= 0` (an obligation).
  let s = addr l.g.s
  l.vc(p, s[].mkLe(s[].mkInt(0), x), "overflow", "the operand of " & tag(n) & " is not negative", n)
  result = l.fresh("q", SInt)
  l.assume(p, s[].mkLe(s[].mkInt(0), result))
  l.assume(p, s[].mkLe(s[].mkMul(s[].mkInt(k), result), x))
  l.assume(p, s[].mkLe(x, s[].mkAdd(s[].mkMul(s[].mkInt(k), result), s[].mkInt(k - 1))))
proc literal(l: var Lg; p: var Path; v: int64): Term =
  ## A literal beyond `Big` is only known to be beyond it: `high(int)` and
  ## friends would make proofs scale constants out of int64.
  let s = addr l.g.s
  if v >= -Big and v <= Big:
    result = s[].mkInt(v)
  else:
    result = l.huge.getOrDefault(v, NoTerm)
    if result == NoTerm:
      result = l.fresh("huge", SInt)
      l.huge[v] = result
    l.assume(p, if v > 0: s[].mkLe(s[].mkInt(Big), result) else: s[].mkLe(result, s[].mkInt(-Big)))
proc ev(l: var Lg; p: var Path; n: Cursor): Term =
  let s = addr l.g.s
  case n.kind
  of IntLit: result = l.literal(p, n.intVal)
  of UIntLit:
    if n.uintVal > uint64(high(int64)): failL "unsigned literal out of range", n
    result = l.literal(p, int64(n.uintVal))
  of CharLit: result = s[].mkInt(int64(ord(n.charLit)))
  of Symbol:
    if p.boxes.hasKey(n.symId):
      result = l.load(p, p.boxes.getOrDefault(n.symId), l.layout(l.typeOf(p, n)), n)
    else:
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
    of "ovf":
      if p.ovf == NoTerm: failL "`ovf` without `keepovf`", n
      result = p.ovf
    of "cast", "conv":
      # pointers are their addresses; numeric conversions keep the value,
      # and its range is the target's to check
      result = l.ev(p, kid(n, 1))
      let lt = l.layout(kid(n, 0))
      if lt.bits > 0:
        let g = l.rangeGoal(result, lt)
        if s[].op(g) != TTrue: l.vc(p, g, "overflow", "the value fits its new type", n)
    of "add", "sub", "mul", "neg": result = l.arith(p, n)
    of "div", "shr":
      let x = l.ev(p, kid(n, 1))
      let y = l.ev(p, kid(n, 2))
      if s[].op(y) != TInt: failL "only " & tag(n) & " by a constant is supported", n
      let k = s[][y].val
      if tag(n) == "div":
        if k <= 0: failL "only div by a positive constant is supported", n
        result = l.floorDiv(p, x, k, n)
      else:
        if k < 0 or k > 62: failL "shift amount out of range", n
        result = l.floorDiv(p, x, 1'i64 shl k, n)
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
    of "at":
      # an array held in a local is a sequence of known length
      let a = kid(n, 0)
      let lt = l.layout(l.typeOf(p, a))
      if a.kind != Symbol: failL "only indexing an array local is supported", n
      let av = l.local(p, a.symId, a).t
      let j = l.ev(p, kid(n, 1))
      l.vc(p, s[].mkAnd(s[].mkLe(s[].mkInt(0), j), s[].mkLt(j, s[].mkInt(lt.count))), "memory",
           "the index is within the array", n)
      result = s[].mkApp("sat", @[av, j], SInt)
    of "aconstr":
      result = s[].mkApp("snil.0", @[], SSeq)
      for i in 1 ..< kids(n).len:
        result = s[].mkApp("sadd.0", @[result, l.ev(p, kids(n)[i])], SSeq)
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
    if p.boxes.hasKey(n.symId):
      let a = p.boxes.getOrDefault(n.symId)
      for (f, off, ft) in l.layout(l.typeOf(p, n)).fields:
        result.fields[f] = l.load(p, l.g.s.mkAdd(a, l.g.s.mkInt(off)), l.layout(ft), n)
    else:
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

proc isObjType(l: var Lg; t: Cursor): bool = t.kind == Symbol and l.layout(t).isObj

proc setLocal(p: var Path; s: SymId; v: Value) =
  p.env[s] = v
  p.defined.incl s

proc storeValue(l: var Lg; p: var Path; a: Term; t: Cursor; v: Value; n: Cursor) =
  ## Value `v` of type `t` into memory at `a`.
  if l.isObjType(t):
    for (f, off, ft) in l.layout(t).fields:
      l.store(p, l.g.s.mkAdd(a, l.g.s.mkInt(off)), l.layout(ft), v.fields.getOrDefault(f), n)
  else:
    l.store(p, a, l.layout(t), v.t, n)

proc collectTaken(n: Cursor; acc: var HashSet[SymId]) =
  ## The locals whose address `n` takes.
  if n.kind == TagLit:
    if (n.isTag("haddr") or n.isTag("addr")) and kid(n, 0).kind == Symbol:
      acc.incl kid(n, 0).symId
    for k in kids(n): collectTaken(k, acc)

proc box(l: var Lg; p: var Path; s: SymId) =
  ## A stack slot for local `s`, nothing written into it yet.
  let a = l.fresh("stack", SInt)
  l.assume(p, l.g.s.mkLt(l.g.s.mkInt(0), a))
  p.heap.add Chunk(kind: ckRaw, base: a,
                   len: l.g.s.mkInt(l.layout(p.types.getOrDefault(s)).size))
  p.boxes[s] = a

proc unboxAll(l: var Lg; p: var Path) =
  ## The routine returns: its stack slots are gone, with what they hold.
  var rest: seq[Chunk] = @[]
  for c in p.heap:
    var mine = false
    for _, a in p.boxes:
      if c.base == a or l.inBlock(c, a): mine = true
    if not mine: rest.add c
  p.heap = rest
  p.boxes = initTable[SymId, Term]()

proc assignValue(l: var Lg; p: var Path; lhs: Cursor; v: Value) =
  ## `lhs = v` for a value already computed.
  let t = l.typeOf(p, lhs)
  if lhs.isSym and p.boxes.hasKey(lhs.symId):
    l.storeValue(p, p.boxes.getOrDefault(lhs.symId), t, v, lhs)
  elif l.isObjType(t):
    if lhs.isSym:
      p.setLocal(lhs.symId, v)
    else:
      let a = l.addrOf(p, lhs)
      for (f, off, ft) in l.layout(t).fields:
        l.store(p, l.g.s.mkAdd(a, l.g.s.mkInt(off)), l.layout(ft), v.fields.getOrDefault(f), lhs)
  elif lhs.isSym:
    p.setLocal(lhs.symId, v)
  elif l.inMemory(p, lhs):
    l.store(p, l.addrOf(p, lhs), l.layout(t), v.t, lhs)
  elif lhs.isTag("dot") and kid(lhs, 0).kind == Symbol:
    let s = kid(lhs, 0).symId
    var o = l.local(p, s, lhs)
    o.fields[l.g.p.symName(kid(lhs, 1).symId)] = v.t
    p.env[s] = o
  else:
    failL "unsupported assignment", lhs

proc evAny(l: var Lg; p: var Path; t, n: Cursor): Value =
  if l.isObjType(t): l.evObj(p, n) else: Value(t: l.ev(p, n))

proc unwindTo(p: var Path; lab: SymId): bool =
  ## Labels are local to their routine: an inlined call is not left.
  result = false
  while p.frames.len > 0 and not p.frames[^1].call:
    let ks = kids(p.frames[^1].list)
    for i in 0 ..< ks.len:
      if ks[i].isTag("lab") and kid(ks[i], 0).symId == lab:
        p.frames[^1].idx = i + 1
        return true
    let f = p.frames.pop()
    if f.userLoop:
      # a jump out of a loop with a user invariant
      (p.inv, p.loopBody) = p.outer.pop()

proc exitPath(l: var Lg; p: var Path; res: Value; n: Cursor)
proc run(l: var Lg; p: Path)

proc returnFrom(l: var Lg; p: var Path; res: Value; n: Cursor) =
  ## `ret`: back to the innermost inlined call, or out of the routine.
  var i = p.frames.len - 1
  while i >= 0 and not p.frames[i].call: dec i
  if i < 0:
    l.exitPath(p, res, n)
    p.done = true
  else:
    let f = p.frames[i]
    p.frames.setLen i
    l.unboxAll(p)
    p.boxes = f.boxes
    p.taken = f.taken
    p.env = f.env
    p.defined = f.defined
    p.types = f.types
    if not f.dest.cursorIsNil:
      if res.t == NoTerm and res.fields.len == 0: failL "the call returns no value", n
      l.assignValue(p, f.dest, res)

proc sym(l: Lg; f: Cursor): string =
  if f.kind == Symbol: l.g.p.symName(f.symId) else: ""

proc addBlock(l: var Lg; p: var Path; base, size: Term) =
  ## A live block of `size` bytes at `base`: it does not overlap the others,
  ## and has an address of its own even when it is empty (trusted allocator
  ## contract).
  let s = addr l.g.s
  var apart: seq[Term] = @[]
  for c in p.heap:
    if c.kind == ckAlloc:
      apart.add s[].mkOr(s[].mkAnd(s[].mkLt(base, c.base), s[].mkLe(s[].mkAdd(base, size), c.base)),
                         s[].mkAnd(s[].mkLt(c.base, base), s[].mkLe(s[].mkAdd(c.base, c.len), base)))
  for t in apart: l.assume(p, t)
  p.heap.add Chunk(kind: ckAlloc, base: base, len: size)

proc newBlock(l: var Lg; p: var Path; size: Term): Term =
  ## The success case of the allocator: a new block of at least `size` bytes.
  let s = addr l.g.s
  result = l.fresh("blk", SInt)
  let c = l.fresh("bytes", SInt)
  l.assume(p, s[].mkLt(s[].mkInt(0), result))
  l.assume(p, s[].mkLe(size, c))
  l.assume(p, s[].mkLe(s[].mkInt(0), c))
  l.assume(p, s[].mkLe(c, s[].mkInt(MaxBlock)))
  l.addBlock(p, result, c)
  p.heap.add Chunk(kind: ckRaw, base: result, len: c)

proc isSystem(l: Lg; f: Cursor): bool =
  result = f.kind == Symbol and moduleOfName(l.g.p.symName(f.symId)) == l.sysSuffix

proc isInstance(name: string): bool =
  ## `len.3.I12oavy1.lea0ockra1`: an instance of a generic routine, which
  ## lands in the module that first needs it.
  let parts = name.split('.')
  result = parts.len == 4 and parts[2].len > 1 and parts[2][0] == 'I'

proc isForeign(l: Lg; f: Cursor): bool =
  ## A routine of a module other than the main one and `std/system`, and not
  ## an instance (whose code is a generic's, wherever it lands).
  result = false
  if f.kind == Symbol:
    let name = l.g.p.symName(f.symId)
    let m = moduleOfName(name)
    result = m.len > 0 and m != l.mainSuffix and m != l.sysSuffix and not isInstance(name)

proc isScalar(t: Cursor): bool =
  t.isTag("i") or t.isTag("u") or t.isTag("c") or t.isTag("f") or t.isTag("bool")

proc isConstant(n: Cursor): bool =
  ## A literal, or an object or array built only from literals (a short
  ## string literal is `(oconstr string (kv bytes 8193u) (kv more nil))`).
  case n.kind
  of IntLit, UIntLit, CharLit, FloatLit, StrLit: result = true
  of TagLit:
    case tag(n)
    of "nil", "true", "false": result = true
    of "suf": result = isConstant(kid(n, 0))
    of "conv", "cast": result = isConstant(kid(n, 1))
    of "kv": result = isConstant(kid(n, 1))
    of "oconstr", "aconstr":
      result = true
      let k = kids(n)
      for i in 1 ..< k.len:
        if not isConstant(k[i]): result = false
    else: result = false
  else: result = false

proc opaqueCall(l: var Lg; p: var Path; n, dest: Cursor) =
  ## A routine of another module that is given only scalars, constants and
  ## globals: it
  ## cannot reach the memory this one owns, which is not reachable from a
  ## global either (the routine cannot write to a global's memory). A scalar
  ## result is arbitrary.
  let k = kids(n)
  for i in 1 ..< k.len:
    let a = k[i]
    if p.done: discard
    elif isConstant(a): discard
    elif a.kind == Symbol and not p.types.hasKey(a.symId): discard  # a global, passed on
    elif isScalar(l.typeOf(p, a)): discard l.ev(p, a)
    else:
      l.stop(p, "the routine of another module is given only scalars, constants and globals", a)
  if not p.done:
    inc l.opaque
    if not dest.cursorIsNil:
      let t = l.typeOf(p, dest)
      if not isScalar(t):
        l.stop(p, "the routine of another module returns a scalar", n)
      else:
        let x = l.fresh("r", if t.isTag("bool"): SBool else: SInt)
        if t.isTag("i") or t.isTag("u"):
          let lt = l.layout(t)
          if lt.bits < 64: l.assume(p, l.rangeGoal(x, lt))
        l.assignValue(p, dest, Value(t: x))

proc byContract(l: var Lg; p: var Path; n, dest, decl: Cursor): bool

proc call(l: var Lg; p: var Path; n: Cursor; dest: Cursor) =
  ## `dest = n` or the statement `n`, `n` a call.
  let s = addr l.g.s
  let k = kids(n)
  let f = k[0]
  let name = if f.kind == Symbol: l.g.p.baseName(f.symId) else: ""
  let sysCall = l.isSystem(f)
  var args: seq[Term] = @[]
  if sysCall and name in ["alloc", "realloc", "dealloc", "allocatedSize", "oomHandler"]:
    for i in 1 ..< k.len: args.add l.ev(p, k[i])
    if p.done: return
  if sysCall and name == "panic":
    p.done = true   # the program stops
  elif sysCall and name == "oomHandler":
    p.oom = s[].mkTrue()   # the failure is reported: the sticky error slot
  elif sysCall and name == "allocatedSize":
    let i = allocAt(p, args[0])
    if i < 0: l.stop(p, "`allocatedSize` of a block the routine owns", n)
    elif not dest.cursorIsNil: l.assignValue(p, dest, Value(t: p.heap[i].len))
  elif sysCall and name == "dealloc":
    let i = allocAt(p, args[0])
    if i < 0:
      l.stop(p, "`dealloc` of a block the routine owns", n)
    else:
      var rest: seq[Chunk] = @[]
      for c in p.heap:
        if not l.inBlock(c, args[0]): rest.add c
      p.heap = rest
  elif sysCall and name == "alloc":
    l.vc(p, s[].mkLe(s[].mkInt(0), args[0]), "memory", "the size to allocate is not negative", n)
    var q = p
    if not dest.cursorIsNil: l.assignValue(q, dest, Value(t: s[].mkInt(0)))
    l.run(q)
    let b = l.newBlock(p, args[0])
    if not dest.cursorIsNil: l.assignValue(p, dest, Value(t: b))
  elif sysCall and name == "realloc":
    let old = args[0]
    let size = args[1]
    l.vc(p, s[].mkLe(s[].mkInt(0), size), "memory", "the size to allocate is not negative", n)
    # `p = nil`: like `alloc`
    var z = p
    l.assume(z, s[].mkEq(old, s[].mkInt(0)))
    var zf = z
    if not dest.cursorIsNil: l.assignValue(zf, dest, Value(t: s[].mkInt(0)))
    l.run(zf)
    let zb = l.newBlock(z, size)
    if not dest.cursorIsNil: l.assignValue(z, dest, Value(t: zb))
    l.run(z)
    # a block the routine owns
    l.assume(p, s[].mkNot(s[].mkEq(old, s[].mkInt(0))))
    let ia = allocAt(p, old)
    if ia < 0:
      l.stop(p, "`realloc` of a block the routine owns", n)
      return
    var fl = p   # refused: the block stays as it is
    if not dest.cursorIsNil: l.assignValue(fl, dest, Value(t: s[].mkInt(0)))
    l.run(fl)
    var elems = NoTerm
    var count = NoTerm
    var stop = NoTerm
    let pre = l.chain(p, old, elems, count, stop)
    var beyond = false
    for i, c in p.heap:
      if l.inBlock(c, old) and c.kind in {ckCell, ckArr} and i notin pre: beyond = true
    if beyond:
      l.stop(p, "`realloc` of a block that is initialized beyond its prefix", n)
      return
    let used = s[].mkSub(stop, old)
    l.vc(p, s[].mkLe(used, size), "memory", "`realloc` keeps the initialized prefix", n)
    var rest: seq[Chunk] = @[]
    for c in p.heap:
      if not l.inBlock(c, old): rest.add c
    p.heap = rest
    let b = l.newBlock(p, size)
    let raw = p.heap.pop()
    let blkLen = raw.len
    if s[].op(count) != TInt or s[][count].val != 0:
      p.heap.add Chunk(kind: ckArr, base: b, size: 8, val: elems, len: count)
      l.assume(p, s[].mkEq(s[].mkApp("slen", @[elems], SInt), count))
    p.heap.add Chunk(kind: ckRaw, base: s[].mkAdd(b, used), len: s[].mkSub(blkLen, used))
    if not dest.cursorIsNil: l.assignValue(p, dest, Value(t: b))
  elif l.isForeign(f):
    l.opaqueCall(p, n, dest)
  else:
    let decl = if f.kind == Symbol: l.findProc(f.symId) else: default(Cursor)
    if decl.cursorIsNil:
      l.stop(p, "the callee `" & l.sym(f) & "` is known", n)
      return
    if l.byContract(p, n, dest, decl): return
    var depth = 0
    for fr in p.frames:
      if fr.call: inc depth
    if depth >= MaxInline: failL "calls nested too deeply", n
    let dk = kids(decl)
    let params = kids(dk[1])
    if params.len != k.len - 1: failL "wrong number of arguments", n
    var vals: seq[Value] = @[]
    for i in 0 ..< params.len:
      vals.add l.evAny(p, kids(params[i])[2], k[i + 1])
    if p.done: return
    p.frames.add Frame(call: true, dest: dest, env: p.env, defined: p.defined, types: p.types,
                       boxes: p.boxes, taken: p.taken)
    p.env = initTable[SymId, Value]()
    p.defined = initHashSet[SymId]()
    p.types = initTable[SymId, Cursor]()
    p.boxes = initTable[SymId, Term]()
    p.taken = initHashSet[SymId]()
    collectTaken(dk[4], p.taken)
    for i in 0 ..< params.len:
      let ps = kids(params[i])[0].symId
      p.types[ps] = kids(params[i])[2]
      if ps in p.taken:
        l.box(p, ps)
        l.storeValue(p, p.boxes.getOrDefault(ps), p.types.getOrDefault(ps), vals[i], n)
      else:
        p.setLocal(ps, vals[i])
    p.frames.add Frame(list: dk[4], idx: 0)

proc keepovf(l: var Lg; p: var Path; n: Cursor) =
  ## `(keepovf (op T a b) dest)` stores the result and sets the overflow
  ## flag when it does not fit `T`. Three paths with a constant flag cover
  ## that: the result within `Big` (clear, exact), beyond it and overflowed
  ## (set, `dest` arbitrary), beyond it and still fitting 64 bits (clear,
  ## exact).
  let s = addr l.g.s
  let e = kid(n, 0)
  let lt = l.layout(kid(e, 0))
  if tag(e) notin ["add", "sub", "mul"]: failL "unsupported keepovf operation " & tag(e), e
  let a = l.ev(p, kid(e, 1))
  let b = l.ev(p, kid(e, 2))
  if p.done: return
  var wrapped = false
  let r = l.binop(tag(e), a, b, wrapped)
  var over = p
  over.ovf = s[].mkTrue()
  let v = l.fresh("r", SInt)
  if lt.bits < 64: l.assume(over, l.rangeGoal(v, lt))
  l.assignValue(over, kid(n, 1), Value(t: v))
  if wrapped:
    # the result does not even fit int64
    p = over
  else:
    let fits = l.rangeGoal(r, lt)
    l.assume(over, s[].mkNot(fits))
    var big = p
    l.assume(big, s[].mkNot(fits))
    big.ovf = s[].mkFalse()
    l.assignValue(big, kid(n, 1), Value(t: r))
    l.run(over)
    l.run(big)
    l.assume(p, fits)
    p.ovf = s[].mkFalse()
    l.assignValue(p, kid(n, 1), Value(t: r))

proc loopShape(l: Lg; n: Cursor; acc: var seq[SymId]; writes: var seq[Cursor]): bool =
  ## The locals a loop body assigns and its writes to memory; false when it
  ## does more than that or leaves. A call may only give a local its value:
  ## the run of the body checks what it does, and `continue` that it leaves
  ## all memory but the array alone.
  result = true
  case tag(n)
  of "stmts", "scope":
    for x in kids(n):
      if not l.loopShape(x, acc, writes): return false
  of "ite":
    if not l.loopShape(kid(n, 1), acc, writes): return false
    if not kid(n, 2).isDot and not l.loopShape(kid(n, 2), acc, writes): return false
  of "asgn":
    if kid(n, 0).kind == Symbol: acc.add kid(n, 0).symId
    elif l.inMemory(Path(), kid(n, 0)) and not kid(n, 1).isTag("call"): writes.add n
    else: return false
  of "var", "continue", "lab", "discard": discard
  else: result = false

proc mentions(n: Cursor; xs: seq[SymId]): bool =
  ## Does `n` use one of the locals `xs`?
  result = false
  case n.kind
  of Symbol: result = n.symId in xs
  of TagLit:
    for k in kids(n):
      if mentions(k, xs): return true
  else: discard

proc countsByOne(n: Cursor; x: SymId): bool =
  ## Is every assignment to `x` in `n` an `x = x + 1`?
  result = true
  case tag(n)
  of "stmts", "scope", "ite":
    for k in kids(n):
      if k.kind == TagLit and not countsByOne(k, x): return false
  of "asgn":
    if kid(n, 0).kind == Symbol and kid(n, 0).symId == x:
      let r = kid(n, 1)
      result = r.isTag("add") and kid(r, 1).kind == Symbol and kid(r, 1).symId == x and
               kid(r, 2).kind == IntLit and kid(r, 2).intVal == 1
  else: discard

proc steps(l: Lg; n: Cursor; x: SymId; dir: var int) =
  ## The direction every assignment to `x` in `n` moves it: 1 for
  ## `x = x + k` only, -1 for `x = x - k` only (`k` a positive literal), 0
  ## otherwise.
  case tag(n)
  of "stmts", "scope":
    for y in kids(n): l.steps(y, x, dir)
  of "ite":
    l.steps(kid(n, 1), x, dir)
    if not kid(n, 2).isDot: l.steps(kid(n, 2), x, dir)
  of "asgn":
    if kid(n, 0).kind == Symbol and kid(n, 0).symId == x:
      let r = kid(n, 1)
      var d = 0
      if (r.isTag("add") or r.isTag("sub")) and kid(r, 1).kind == Symbol and
          kid(r, 1).symId == x and kid(r, 2).kind == IntLit and kid(r, 2).intVal > 0:
        d = if r.isTag("add"): 1 else: -1
      if dir == 2: dir = d
      elif dir != d: dir = 0
  else: discard

proc stable(n: Cursor; x: SymId; acc: seq[SymId]): bool =
  ## Is every value the loop body `n` gives `x` computed from what it does
  ## not assign?
  result = true
  case tag(n)
  of "stmts", "scope", "ite":
    for k in kids(n):
      if k.kind == TagLit and not stable(k, x, acc): return false
  of "asgn":
    if kid(n, 0).kind == Symbol and kid(n, 0).symId == x: result = not mentions(kid(n, 1), acc)
  else: discard

proc sameElems(s: var Store; ys, xs, lo, hi: Term): Term =
  ## `forall j: lo <= j < hi -> ys[j] = xs[j]`
  let j = s.mkBound("j.0", SInt)
  result = s.mkQuant(TForall, @[("j.0", SInt)], @[@[s.mkApp("sat", @[ys, j], SInt)]], s.mkImplies(
    s.mkAnd(s.mkLe(lo, j), s.mkLt(j, hi)),
    s.mkEq(s.mkApp("sat", @[ys, j], SInt), s.mkApp("sat", @[xs, j], SInt))))

proc sameChunk(a, b: Chunk): bool =
  a.kind == b.kind and a.base == b.base and a.size == b.size and a.val == b.val and a.len == b.len

type LoopMode = enum lmAny, lmFill, lmUpdate

proc loop(l: var Lg; p: var Path; c: Cursor; body: Cursor; n: Cursor; mode = lmAny) =
  ## `ite C (loop (BODY (continue C)))` on the path where `C` held. The body
  ## computes locals and fills at most one array, `D[i] = V` with `i` counting
  ## up by one, into the raw memory after `D`'s initialized elements. The
  ## invariant is chosen, then checked like any other obligation: on entry,
  ## and at `continue` after one run of the body from an arbitrary state that
  ## satisfies it. A wrong choice can only make proofs fail.
  ##
  ## - the locals the body assigns are arbitrary; a counter keeps its
  ##   direction; a local `C` reads that the body only recomputes from what
  ##   it does not assign keeps its value;
  ## - when `i0` is where `D`'s elements stop (when that is not the same term,
  ##   the path forks on it), the loop fills: the array is
  ##   `arr(d, 8, i, ys)` then `raw(d + 8i, r0 - 8(i - i0))`, `slen(ys) = i`;
  ## - otherwise it overwrites: the array is `arr(d, 8, n0, ys)`, `n0` the
  ##   elements on entry, `slen(ys) = n0`, and those from `i` on are the
  ##   elements on entry;
  ## - either way, `ys`'s first `i0` elements are those on entry, and element
  ##   `j` from `i0` up to `i` is `V` with `i` replaced by `j` (when `V` is
  ##   computed from what the loop does not change);
  ## - `i <= E` when `C` is `i < E`;
  ## - all other memory is unchanged.
  let s = addr l.g.s
  var acc: seq[SymId] = @[]
  var writes: seq[Cursor] = @[]
  if not l.loopShape(body, acc, writes):
    l.stop(p, "a loop body only computes locals and fills an array", n)
    return
  var inv = LoopInv(active: true, d: NoTerm, i0: NoTerm, r0: NoTerm, n0: NoTerm)
  # the locals that change: all the body assigns but those `C` reads that
  # it recomputes to their value
  var free: seq[SymId] = @[]
  for x in acc:
    if c.isTag("lt") and x in p.defined and mentions(kid(c, 1), @[x]) and stable(body, x, acc):
      var dup = false
      for (y, _) in inv.keep:
        if y == x: dup = true
      if not dup: inv.keep.add (x, l.local(p, x, c).t)
    else:
      free.add x
  var V = default(Cursor)
  var elems0 = NoTerm
  var pre: seq[int] = @[]
  var ri = -1
  if writes.len > 0:
    let lhs = kid(writes[0], 0)
    if writes.len > 1 or not lhs.isTag("pat") or kid(lhs, 1).kind != Symbol or
        kid(lhs, 1).symId notin free or not countsByOne(body, kid(lhs, 1).symId) or
        mentions(kid(lhs, 0), free) or
        l.layout(kid(l.typeOf(p, kid(lhs, 0)), 0)).size != 8:
      l.stop(p, "a loop writes memory only as `a[i] = v`, `i` counting up by one", n)
      return
    inv.target = true
    inv.hasCounter = true
    inv.counter = kid(lhs, 1).symId
    V = kid(writes[0], 1)
    inv.d = l.ev(p, kid(lhs, 0))
    inv.i0 = l.local(p, inv.counter, lhs).t
    if p.done: return
    var count = NoTerm
    var stop = NoTerm
    pre = l.chain(p, inv.d, elems0, count, stop)
    for i, ch in p.heap:
      if ch.kind == ckRaw and ch.base == stop: ri = i
    let at = s[].mkEq(count, inv.i0)
    if mode == lmAny and count != inv.i0 and pre.len > 0 and ri >= 0:
      var q = p
      l.assume(q, at)
      l.loop(q, c, body, n, lmFill)
      l.run(q)
      l.assume(p, s[].mkNot(at))
      l.loop(p, c, body, n, lmUpdate)
      return
    if mode == lmUpdate or (count != inv.i0 and pre.len > 0 and ri < 0):
      inv.update = true
      inv.n0 = count
      ri = -1
    elif ri < 0:
      l.stop(p, "a loop fills the free memory after an array's elements", n)
      return
    else:
      if mode == lmAny: l.vc(p, at, "loop", "the loop starts after the array's elements", n)
      inv.r0 = p.heap[ri].len
  elif c.isTag("lt") and kid(c, 0).kind == Symbol and kid(c, 0).symId in free and
      countsByOne(body, kid(c, 0).symId):
    inv.hasCounter = true
    inv.counter = kid(c, 0).symId
    inv.i0 = l.local(p, inv.counter, c).t
    if p.done: return
  var bound = NoTerm
  if inv.hasCounter and c.isTag("lt") and kid(c, 0).kind == Symbol and
      kid(c, 0).symId == inv.counter and not mentions(kid(c, 1), free):
    bound = l.ev(p, kid(c, 1))
  # the head: arbitrary values for what the body assigns
  let entry = p
  var havoc = initTable[SymId, Term]()
  for x in free:
    if x in p.defined and not havoc.hasKey(x):
      let lt = l.layout(p.types.getOrDefault(x))
      let old = p.env.getOrDefault(x).t
      let v = l.fresh(l.g.p.baseName(x), if lt.isBool: SBool else: SInt)
      havoc[x] = v
      if lt.bits > 0 and lt.bits < 64: l.assume(p, l.rangeGoal(v, lt))
      # a counter keeps its direction: an invariant without a fixpoint
      var dir = 2
      l.steps(body, x, dir)
      if old != NoTerm and dir == 1: l.assume(p, s[].mkLe(old, v))
      elif old != NoTerm and dir == -1: l.assume(p, s[].mkLe(v, old))
      p.setLocal(x, Value(t: v))
  let i = if inv.hasCounter: havoc.getOrDefault(inv.counter, NoTerm) else: NoTerm
  if i == NoTerm and (inv.target or bound != NoTerm):
    l.stop(p, "a loop's counter is a local defined before it", n)
    return
  if i != NoTerm: inv.iVar = s[][i].name
  if bound != NoTerm: inv.conj.add s[].mkLe(i, bound)
  var subEntry = initTable[string, Term]()
  if i != NoTerm: subEntry[inv.iVar] = inv.i0
  if inv.target:
    let ys = l.fresh("ys", SSeq)
    inv.ysVar = s[][ys].name
    subEntry[inv.ysVar] = elems0
    let eight = s[].mkInt(8)
    let j = s[].mkBound("j.0", SInt)
    let trig = @[@[s[].mkApp("sat", @[ys, j], SInt)]]
    if not (s[].op(inv.i0) == TInt and s[][inv.i0].val == 0):
      inv.conj.add sameElems(s[], ys, elems0, s[].mkInt(0), inv.i0)
    var rest: seq[Chunk] = @[]
    for k, ch in p.heap:
      if k != ri and k notin pre: rest.add ch
    inv.frame = rest
    p.heap = rest
    if inv.update:
      inv.conj.add s[].mkEq(s[].mkApp("slen", @[ys], SInt), inv.n0)
      inv.conj.add sameElems(s[], ys, elems0, i, inv.n0)
      p.heap.add Chunk(kind: ckArr, base: inv.d, size: 8, val: ys, len: inv.n0)
    else:
      let rawLen = s[].mkSub(inv.r0, s[].mkMul(eight, s[].mkSub(i, inv.i0)))
      inv.conj.add s[].mkEq(s[].mkApp("slen", @[ys], SInt), i)
      inv.conj.add s[].mkLe(s[].mkInt(0), rawLen)
      p.heap.add Chunk(kind: ckArr, base: inv.d, size: 8, val: ys, len: i)
      p.heap.add Chunk(kind: ckRaw, base: s[].mkAdd(inv.d, s[].mkMul(eight, i)), len: rawLen)
    # the value written, from one run of `V` at the head; only kept when it
    # is computed from what the loop does not change
    let nv = l.g.vcs.len
    let nvars = l.vars.len
    let names = l.names
    var q = p
    l.assume(q, l.ev(q, c))
    let v = l.ev(q, V)
    var known = initHashSet[string]()
    for k in 0 ..< nvars: known.incl l.vars[k][0]
    for h in havoc.values: known.excl s[][h].name
    known.excl inv.ysVar
    known.incl inv.iVar
    var fv = initTable[string, Sort]()
    if not q.done: s[].freeVars(v, fv)
    var ok = not q.done
    for name in fv.keys:
      if name notin known: ok = false
    l.g.vcs.setLen nv
    l.vars.setLen nvars
    l.names = names
    if ok:
      var toJ = initTable[string, Term]()
      toJ[inv.iVar] = j
      let vj = s[].substVars(v, toJ)
      inv.conj.add s[].mkQuant(TForall, @[("j.0", SInt)], trig, s[].mkImplies(
        s[].mkAnd(s[].mkLe(inv.i0, j), s[].mkLt(j, i)),
        s[].mkEq(s[].mkApp("sat", @[ys, j], SInt), vj)))
  else:
    inv.frame = p.heap
  # on entry
  var e = entry
  for t in inv.conj:
    l.vc(e, s[].substVars(t, subEntry), "loop", "the loop invariant holds on entry", n)
  for t in inv.conj: l.assume(p, t)
  var b = p
  l.assume(b, l.ev(b, c))
  b.loopBody = true
  b.inv = inv
  b.frames = @[Frame(list: body, idx: 0)]
  l.run(b)
  l.assume(p, s[].mkNot(l.ev(p, c)))
  if bound != NoTerm and not p.done:
    # the counter stopped at the bound: what follows computes from `E`, and
    # finds the chunks the loop left by that term
    l.vc(p, s[].mkEq(i, bound), "loop", "the loop stops at its bound", n)
    var sub = initTable[string, Term]()
    sub[inv.iVar] = bound
    for ch in p.heap.mitems:
      ch.base = s[].substVars(ch.base, sub)
      if ch.val != NoTerm: ch.val = s[].substVars(ch.val, sub)
      if ch.len != NoTerm: ch.len = s[].substVars(ch.len, sub)
    for x, v in p.env.mpairs:
      if v.t != NoTerm: v.t = s[].substVars(v.t, sub)
      for f, t in v.fields.mpairs: t = s[].substVars(t, sub)

proc closeLoop(l: var Lg; p: var Path; n: Cursor) =
  ## `continue`: the body re-establishes the loop's invariant.
  let s = addr l.g.s
  let inv = p.inv
  var sub = initTable[string, Term]()
  if inv.iVar.len > 0: sub[inv.iVar] = l.local(p, inv.counter, n).t
  for (x, v) in inv.keep:
    l.vc(p, s[].mkEq(l.local(p, x, n).t, v), "loop",
         "the loop recomputes `" & l.g.p.baseName(x) & "` to its value", n)
  var rest = p.heap
  if inv.target:
    let i = sub.getOrDefault(inv.iVar)
    var elems = NoTerm
    var count = NoTerm
    var stop = NoTerm
    let pre = l.chain(p, inv.d, elems, count, stop)
    var ri = -1
    if inv.update:
      l.vc(p, s[].mkEq(count, inv.n0), "loop", "the loop overwrites its array in place", n)
    else:
      for k, ch in p.heap:
        if ch.kind == ckRaw and ch.base == stop: ri = k
      if ri < 0:
        l.stop(p, "a loop keeps the free memory after the array it fills", n)
        return
      l.vc(p, s[].mkAnd(s[].mkEq(count, i),
             s[].mkEq(p.heap[ri].len, s[].mkSub(inv.r0, s[].mkMul(s[].mkInt(8), s[].mkSub(i, inv.i0))))),
           "loop", "the loop fills its array element by element", n)
    sub[inv.ysVar] = elems
    rest = @[]
    for k, ch in p.heap:
      if k != ri and k notin pre: rest.add ch
  var same = rest.len == inv.frame.len
  if same:
    for ch in rest:
      var found = false
      for f in inv.frame:
        if sameChunk(ch, f): found = true
      if not found: same = false
  if not same:
    l.stop(p, "a loop changes no memory but the array it fills", n)
    return
  for t in inv.conj:
    l.vc(p, s[].substVars(t, sub), "loop", "the loop invariant is preserved", n)

# ---------------------------------------------------------------- user loops

proc boundNames(s: Store; t: Term; acc: var seq[string]) =
  ## The bound variables `L:<local>` that occur in `t`.
  let n = s[t]
  if n.op == TBound:
    if n.name.startsWith("L:") and n.name notin acc: acc.add n.name
  else:
    for a in n.args: boundNames(s, a, acc)

proc localNamed(l: Lg; p: Path; name: string): SymId =
  result = SymId(0)
  for k in p.env.keys:
    if l.g.p.symName(k) == name: result = k

proc seqParamOf(l: Lg; x: SymId): int =
  ## The `var seq` parameter `x` is, or -1.
  result = -1
  for i, sp in l.seqParams:
    if sp.kind == pkSeqRef and sp.sym == x: result = i

proc seqValue(l: var Lg; p: var Path; x: SymId; n: Cursor): Value =
  ## The representation of the seq local or `var seq` parameter `x`.
  let i = l.seqParamOf(x)
  if i >= 0:
    let a = l.seqParams[i].p
    result = Value(t: NoTerm)
    result.fields["len.0"] = l.load(p, a, LType(size: 8, bits: 64), n)
    result.fields["data.0"] = l.load(p, l.g.s.mkAdd(a, l.g.s.mkInt(8)), LType(size: 8), n)
  else:
    result = l.local(p, x, n)
    if not (result.fields.hasKey("len.0") and result.fields.hasKey("data.0")):
      failL "a loop invariant names `" & l.g.p.symName(x) & "` as a seq, which it is not", n

proc collectAssigned(n: Cursor; acc: var seq[SymId]) =
  if n.kind != TagLit: return
  if n.isTag("asgn") and kid(n, 0).kind == Symbol and kid(n, 0).symId notin acc:
    acc.add kid(n, 0).symId
  for k in kids(n): collectAssigned(k, acc)

proc isSeqLocal(l: var Lg; p: Path; x: SymId): bool =
  l.isSeqType(p.types.getOrDefault(x)) or l.seqParamOf(x) >= 0

proc changes(l: var Lg; p: Path; x: SymId; body: Cursor): bool =
  ## May the loop `body` change the seq `x`? A `var seq` parameter, or a
  ## local the body assigns.
  var assigned: seq[SymId] = @[]
  collectAssigned(body, assigned)
  result = l.seqParamOf(x) >= 0 or x in assigned

proc userMap(l: var Lg; p: var Path; names: seq[string]; body, n: Cursor): Table[string, Term] =
  ## The invariant's variables at this point: the spec variables, each
  ## local's value, each seq folded; the chunks of those the loop changes
  ## leave the heap.
  result = l.binding
  for nm in names:
    let x = l.localNamed(p, nm.substr(2))
    if x == SymId(0):
      failL "a loop invariant names `" & nm.substr(2) & "`, which the Leng code does not have", n
    if p.done: return
    if l.isSeqLocal(p, x):
      var cap = NoTerm
      let v = l.seqValue(p, x, n)
      if p.done: return
      if l.changes(p, x, body):
        result[nm] = l.fold(p, v, n, cap)
      else:
        var probe = p
        result[nm] = l.fold(probe, v, n, cap)
        p.hyps = probe.hyps
        if probe.done: p.done = true
    else:
      result[nm] = l.local(p, x, n).t

proc seqCells(l: var Lg; p: Path; names: seq[string]): seq[Term] =
  ## The addresses of the `len` and `data` of the `var seq` parameters the
  ## invariant names: their values change, they stay.
  result = @[]
  for nm in names:
    let i = l.seqParamOf(l.localNamed(p, nm.substr(2)))
    if i >= 0:
      let a = l.seqParams[i].p
      result.add a
      result.add l.g.s.mkAdd(a, l.g.s.mkInt(8))

proc framed(heap: seq[Chunk]; cells, boxes: seq[Term]): seq[Chunk] =
  result = @[]
  for ch in heap:
    if not (ch.kind == ckCell and ch.base in cells) and ch.base notin boxes: result.add ch

proc computesGuard(n, c: Cursor): bool =
  ## Does statement `n` only compute locals that the guard `c` reads (an
  ## inlined `len(s)`: assignments, scopes and labels)? Any cut is sound;
  ## this one is where the source has the invariant.
  case tag(n)
  of "asgn": result = kid(n, 0).kind == Symbol and mentions(c, @[kid(n, 0).symId])
  of "scope", "stmts":
    result = true
    for k in kids(n):
      if not computesGuard(k, c): result = false
  of "lab": result = true
  else: result = false

proc userLoop(l: var Lg; p: var Path; c, body: Cursor; conj: Term; n: Cursor) =
  ## A loop with the user's invariant `conj`, from the `.s.nif`: `ite C
  ## (loop (BODY (continue C)))` on the path where `C` held (`c`), or
  ## `(loop BODY)` that leaves by jumps (`c` is nil). The invariant holds
  ## where the source evaluates the guard: before the statements at the end
  ## of the body that compute what `C` reads (`x = len(s)`), at its
  ## `continue` for a loop that leaves by jumps. That point is the *cut*.
  ##
  ## The invariant holds on entry. The first iteration runs from there to
  ## the cut, where the invariant must hold again and all memory but that of
  ## the seqs the invariant names must be as on entry. An arbitrary
  ## iteration starts at the cut, from the entry state with arbitrary values
  ## for the locals the body assigns and arbitrary representations
  ## (unfolded) for the seqs the invariant names that the loop may change,
  ## assuming the invariant: the rest of the body, `continue` (back to the
  ## top of the body, or out of the loop) and the body again up to the cut
  ## run from there, with the routine's frames around them, so that what
  ## leaves the loop goes on after it. At the cut, the same as after the
  ## first iteration must hold.
  let s = addr l.g.s
  var names: seq[string] = @[]
  boundNames(s[], conj, names)
  let cells = l.seqCells(p, names)
  var boxes: seq[Term] = @[]
  for _, a in p.boxes: boxes.add a
  var h = p
  let m0 = l.userMap(h, names, body, n)
  if h.done:
    p.done = true
    return
  l.vc(h, s[].subst(conj, m0), "loop", "the loop invariant holds on entry", n)
  # the first iteration knows it too: the folds only added facts about the
  # chunks it still has
  p.hyps = h.hyps
  let ks = kids(body)
  var cut = ks.len - 1
  if not c.cursorIsNil:
    while cut > 0 and computesGuard(ks[cut-1], c): dec cut
  let inv = LoopInv(active: true, user: true, conjU: conj, frame: framed(h.heap, cells, boxes),
                    boxes: boxes, d: NoTerm, i0: NoTerm, r0: NoTerm, n0: NoTerm)
  # an arbitrary iteration, from the cut
  var assigned: seq[SymId] = @[]
  collectAssigned(body, assigned)
  for x in assigned:
    if x in h.defined and not h.boxes.hasKey(x) and not l.isSeqLocal(h, x):
      let t = h.types.getOrDefault(x)
      if l.isObjType(t): failL "a loop assigns `" & l.g.p.symName(x) & "`, an object", n
      h.setLocal(x, Value(t: l.fresh(l.g.p.baseName(x), if t.isTag("bool"): SBool else: SInt)))
  var paths = @[h]
  for nm in names:
    let x = l.localNamed(h, nm.substr(2))
    if l.isSeqLocal(h, x) and l.changes(h, x, body):
      let ln = l.fresh("len", SInt)
      let d = l.fresh("data", SInt)
      let cap = l.fresh("cap", SInt)
      let xs = l.fresh("xs", SSeq)
      var v = Value(t: NoTerm)
      v.fields["len.0"] = ln
      v.fields["data.0"] = d
      let i = l.seqParamOf(x)
      var next: seq[Path] = @[]
      for q0 in paths:
        var q = q0
        if i >= 0:
          let a = l.seqParams[i].p
          for ch in q.heap.mitems:
            if ch.kind == ckCell and ch.base == a: ch.val = ln
            elif ch.kind == ckCell and ch.base == s[].mkAdd(a, s[].mkInt(8)): ch.val = d
        else:
          q.setLocal(x, v)
        var rs = l.unfold(q, v, xs, cap)
        let zero = s[].mkInt(0)
        if i >= 0:
          let a = l.seqParams[i].p
          for ch in rs[0].heap.mitems:
            if ch.kind == ckCell and (ch.base == a or ch.base == s[].mkAdd(a, s[].mkInt(8))):
              ch.val = zero
        else:
          var z = Value(t: NoTerm)
          z.fields["len.0"] = zero
          z.fields["data.0"] = zero
          rs[0].env[x] = z
        for r in rs: next.add r
      paths = next
  for q in paths.mitems:
    var probe = q
    let m = l.userMap(probe, names, body, n)
    if probe.done: continue
    l.assume(q, s[].subst(conj, m))
    # an earlier iteration may have reported a failure
    let oom = l.fresh("oom", SBool)
    q.oom = if q.oom == NoTerm: oom else: s[].mkOr(q.oom, oom)
    q.outer.add (q.inv, q.loopBody)
    q.inv = inv
    q.inv.havoced = true
    q.loopBody = true
    q.frames.add Frame(list: body, idx: cut, userLoop: true, cut: cut, passCut: true)
    l.run(q)
  # the first iteration, on this path
  p.outer.add (p.inv, p.loopBody)
  p.inv = inv
  p.loopBody = true
  p.frames.add Frame(list: body, idx: 0, userLoop: true, cut: cut)

proc closeUser(l: var Lg; p: var Path; n: Cursor) =
  ## The cut of a loop with a user invariant, after the first or an
  ## arbitrary iteration: see `userLoop`.
  let s = addr l.g.s
  let inv = p.inv
  var names: seq[string] = @[]
  boundNames(s[], inv.conjU, names)
  let cells = l.seqCells(p, names)
  let body = p.frames[^1].list
  let m = l.userMap(p, names, body, n)
  if p.done: return
  let rest = framed(p.heap, cells, inv.boxes)
  var same = true
  for ch in rest:
    var found = false
    for f in inv.frame:
      if sameChunk(ch, f): found = true
    if not found:
      # a stack slot of a local the body declared is not part of the frame
      var mine = false
      for x, a in p.boxes:
        if a notin inv.boxes and (ch.base == a or l.inBlock(ch, a)): mine = true
      if not mine: same = false
  for f in inv.frame:
    var found = false
    for ch in rest:
      if sameChunk(ch, f): found = true
    if not found: same = false
  if not same:
    l.stop(p, "a loop changes no memory but that of the seqs its invariant names", n)
    return
  l.vc(p, s[].subst(inv.conjU, m), "loop",
       if inv.havoced: "the loop invariant is preserved" else: "the first iteration establishes the loop invariant", n)
  p.done = true

proc leaveUser(p: var Path) =
  ## Out of the innermost loop with a user invariant: what follows it runs.
  var f = p.frames.pop()
  while not f.userLoop: f = p.frames.pop()
  (p.inv, p.loopBody) = p.outer.pop()

proc continueUser(l: var Lg; p: var Path; n: Cursor) =
  ## `continue C` of a loop with a user invariant, past its cut: out of the
  ## loop when `C` fails, else back to the top of the body.
  let c = kid(n, 0)
  if not c.isDot:
    let cv = l.ev(p, c)
    if p.done: return
    var q = p
    l.assume(q, l.g.s.mkNot(cv))
    q.leaveUser()
    l.run(q)
    l.assume(p, cv)
  p.frames[^1].idx = 0

proc userInvariant(l: Lg; p: Path; lp, outer: Cursor; conj: var Term): bool =
  ## Does the loop `lp` (in `outer`, the `ite` of a `while`) have an
  ## invariant in the `.s.nif`? Only the routine's own loops do, not those
  ## of inlined calls.
  result = false
  if not l.cur.user: return
  for f in p.frames:
    if f.call: return
  var pos = infoStr(lp)
  if pos.len == 0 and not outer.cursorIsNil: pos = infoStr(outer)
  for (w, t) in l.cur.loops:
    if w == pos:
      conj = t
      result = true

proc exec(l: var Lg; p: var Path; n: Cursor) =
  ## One statement; forks run through `run`.
  case tag(n)
  of "stmts", "scope":
    p.frames.add Frame(list: n, idx: 0)
  of "var":
    let k = kids(n)
    let s = k[0].symId
    p.types[s] = k[2]
    p.defined.excl s
    if s in p.taken: l.box(p, s)
    if k.len > 3 and k[3].isTag("call"):
      l.call(p, k[3], k[0])
    elif k.len > 3 and not k[3].isDot:
      l.assignValue(p, k[0], l.evAny(p, k[2], k[3]))
  of "asgn":
    if kid(n, 1).isTag("call"):
      l.call(p, kid(n, 1), kid(n, 0))
    else:
      l.assignValue(p, kid(n, 0), l.evAny(p, l.typeOf(p, kid(n, 0)), kid(n, 1)))
  of "call":
    l.call(p, n, default(Cursor))
  of "keepovf":
    l.keepovf(p, n)
  of "discard":
    discard l.ev(p, kid(n, 0))
  of "lab":
    discard
  of "jmp":
    if not p.unwindTo(kid(n, 0).symId): failL "jump to a label not in scope", n
  of "continue":
    if not p.loopBody: failL "`continue` outside of a loop", n
    if p.inv.user:
      l.continueUser(p, n)
    else:
      l.closeLoop(p, n)
      p.done = true
  of "ite":
    let c = l.ev(p, kid(n, 0))
    if p.done: return
    if l.g.s.op(c) == TFalse:
      # decided: only the else branch exists
      if not kid(n, 2).isDot: p.frames.add Frame(list: kid(n, 2), idx: 0)
      return
    var q = p
    l.assume(q, l.g.s.mkNot(c))
    if not kid(n, 2).isDot: q.frames.add Frame(list: kid(n, 2), idx: 0)
    l.assume(p, c)
    let th = kids(kid(n, 1))
    if th.len == 1 and th[0].isTag("loop"):
      let body = kid(th[0], 0)
      let bk = kids(body)
      if not (bk.len > 0 and bk[^1].isTag("continue") and eqTree(kid(bk[^1], 0), kid(n, 0))):
        failL "unsupported loop", th[0]
      var conj = NoTerm
      if l.userInvariant(p, th[0], n, conj):
        l.userLoop(p, kid(n, 0), body, conj, th[0])
      else:
        l.loop(p, kid(n, 0), body, th[0])
    else:
      p.frames.add Frame(list: kid(n, 1), idx: 0)
    if l.g.s.op(c) != TTrue: l.run(q)
  of "loop":
    var conj = NoTerm
    if l.userInvariant(p, n, default(Cursor), conj):
      l.userLoop(p, default(Cursor), kid(n, 0), conj, n)
    else:
      failL "unsupported loop", n
  of "ret":
    let v = kid(n, 0)
    var r = Value(t: NoTerm)
    if not v.isDot:
      r = if v.kind == Symbol and l.isObjType(p.types.getOrDefault(v.symId)): l.evObj(p, v)
          else: Value(t: l.ev(p, v))
    if not p.done: l.returnFrom(p, r, n)
  else:
    failL "unsupported statement " & tag(n), n

proc run(l: var Lg; p: Path) =
  var p = p
  while not p.done:
    if p.frames.len == 0:
      if p.loopBody: failL "a loop body without `continue`", default(Cursor)
      l.exitPath(p, Value(t: NoTerm), default(Cursor))
      return
    let f = p.frames[^1]
    if f.call:
      # the callee ends without `ret`
      l.returnFrom(p, Value(t: NoTerm), default(Cursor))
      continue
    let ks = kids(f.list)
    if f.idx >= ks.len:
      if f.userLoop: failL "a loop body without `continue`", f.list
      discard p.frames.pop()
      continue
    if f.userLoop and f.idx == f.cut:
      if f.passCut:
        p.frames[^1].passCut = false
      else:
        l.closeUser(p, ks[f.idx])
        continue
    inc p.frames[^1].idx
    l.exec(p, ks[f.idx])

# ---------------------------------------------------------------- contracts

proc specScope(c: Contract; resultSort: Sort): Scope =
  ## Spec variables are parsed as bound and then replaced by their terms.
  result = Scope()
  for i, k in c.kinds:
    result.bound["p" & $i & ".0"] = SInt
    if k == pkArr:
      result.bound["xs" & $i & ".0"] = SSeq
    if k in {pkSeqVal, pkSeqRef, pkSeqOwn}:
      result.bound["xs" & $i & ".0"] = SSeq
      result.bound["ys" & $i & ".0"] = SSeq
      result.bound["len" & $i & ".0"] = SInt
      result.bound["data" & $i & ".0"] = SInt
      result.bound["cap" & $i & ".0"] = SInt
      result.bound["capy" & $i & ".0"] = SInt
  result.bound["result.0"] = resultSort
  result.bound["oom.0"] = SBool

proc specScope(l: Lg): Scope = specScope(l.cur, l.resultSort)

proc unfold(l: var Lg; p: Path; v: Value; xs, cap: Term): seq[Path] =
  ## The two cases of `seq[int]`'s representation predicate; `cap` is the
  ## block's size, 0 without one.
  let s = addr l.g.s
  let ln = v.fields.getOrDefault("len.0")
  let d = v.fields.getOrDefault("data.0")
  var a = p
  l.assume(a, s[].mkEq(s[].mkApp("slen", @[xs], SInt), ln))
  var b = a
  l.assume(a, s[].mkEq(d, s[].mkInt(0)))
  l.assume(a, s[].mkEq(ln, s[].mkInt(0)))
  l.assume(a, s[].mkEq(xs, s[].mkApp("snil.0", @[], SSeq)))
  l.assume(a, s[].mkEq(cap, s[].mkInt(0)))
  let bytes = cap
  let used = s[].mkMul(ln, s[].mkInt(8))
  l.assume(b, s[].mkLt(s[].mkInt(0), d))
  l.assume(b, s[].mkLe(s[].mkInt(0), ln))
  l.assume(b, s[].mkLe(used, bytes))
  l.assume(b, s[].mkLe(bytes, s[].mkInt(MaxBlock)))
  l.addBlock(b, d, bytes)
  b.heap.add Chunk(kind: ckArr, base: d, size: 8, val: xs, len: ln)
  b.heap.add Chunk(kind: ckRaw, base: s[].mkAdd(d, used), len: s[].mkSub(bytes, used))
  result = @[a, b]

proc fold(l: var Lg; p: var Path; v: Value; n: Cursor; cap: var Term): Term =
  ## The abstract value of the `seq` value `v`, taking its chunks out of the
  ## heap, and its block's size in `cap`. Obligations for what the predicate
  ## demands.
  let s = addr l.g.s
  let ln = v.fields.getOrDefault("len.0")
  let d = v.fields.getOrDefault("data.0")
  let ia = allocAt(p, d)
  if ia < 0:
    l.vc(p, s[].mkAnd(s[].mkEq(d, s[].mkInt(0)), s[].mkEq(ln, s[].mkInt(0))), "fold",
         "a seq without a buffer is empty", n)
    cap = s[].mkInt(0)
    return s[].mkApp("snil.0", @[], SSeq)
  let bytes = p.heap[ia].len
  cap = bytes
  var elems = NoTerm
  var count = NoTerm
  var stop = NoTerm
  let pre = l.chain(p, d, elems, count, stop)
  var it = -1
  for i, c in p.heap:
    if c.kind == ckRaw and c.base == stop: it = i
  if it < 0:
    l.vc(p, s[].mkEq(s[].mkSub(stop, d), bytes), "fold",
         "the buffer holds the seq's elements and its free capacity", n)
  else:
    let tail = p.heap[it]
    l.vc(p, s[].mkAnd(s[].mkEq(s[].mkAdd(tail.base, tail.len), s[].mkAdd(d, bytes)),
                      s[].mkLe(s[].mkInt(0), tail.len)),
         "fold", "the buffer holds the seq's elements and its free capacity", n)
  if count == ln:
    l.vc(p, s[].mkAnd(s[].mkEq(s[].mkApp("slen", @[elems], SInt), ln), s[].mkLt(s[].mkInt(0), d)),
         "fold", "the seq's length is the number of its elements", n)
    result = elems
  else:
    # a length below the elements' count: those beyond it are free capacity
    # now (`shrink` and `=copy` of trivial elements write only the length).
    # The seq is the prefix, a fresh variable defined by its length and
    # elements.
    l.vc(p, s[].mkAnd(@[s[].mkLe(s[].mkInt(0), ln), s[].mkLe(ln, count),
                        s[].mkEq(s[].mkApp("slen", @[elems], SInt), count),
                        s[].mkLt(s[].mkInt(0), d)]),
         "fold", "the seq's length is at most the number of its elements", n)
    result = l.fresh("zs", SSeq)
    l.assume(p, s[].mkEq(s[].mkApp("slen", @[result], SInt), ln))
    l.assume(p, sameElems(s[], result, elems, s[].mkInt(0), ln))
  var rest: seq[Chunk] = @[]
  for i, c in p.heap:
    if i != ia and i != it and i notin pre: rest.add c
  p.heap = rest

proc exitPath(l: var Lg; p: var Path; res: Value; n: Cursor) =
  ## Fold the representations back, check that nothing leaked and that the
  ## postcondition holds.
  let s = addr l.g.s
  l.unboxAll(p)
  var m = l.binding
  let sps = l.seqParams
  for sp in sps:
    var v = Value(t: NoTerm)
    case sp.kind
    of pkSeqRef:
      v.fields["len.0"] = l.load(p, sp.p, LType(size: 8, bits: 64), n)
      v.fields["data.0"] = l.load(p, s[].mkAdd(sp.p, s[].mkInt(8)), LType(size: 8), n)
    of pkSeqVal:
      # borrowed: the caller still has the value it passed
      v.fields["len.0"] = l.binding.getOrDefault("len" & $sp.idx & ".0")
      v.fields["data.0"] = l.binding.getOrDefault("data" & $sp.idx & ".0")
    else: continue
    if p.done: return
    var cap = NoTerm
    m["ys" & $sp.idx & ".0"] = l.fold(p, v, n, cap)
    m["capy" & $sp.idx & ".0"] = cap
  for sp in sps:
    if sp.kind == pkSeqRef:
      # the object itself goes back to the caller
      var rest: seq[Chunk] = @[]
      for ch in p.heap:
        if not (ch.kind == ckCell and (ch.base == sp.p or ch.base == s[].mkAdd(sp.p, s[].mkInt(8)))):
          rest.add ch
      p.heap = rest
  if l.seqResult and not p.done:
    if res.fields.len == 0: failL "a seq result without a value", n
    var cap = NoTerm
    m["result.0"] = l.fold(p, res, n, cap)
  if p.heap.len > 0:
    l.vc(p, s[].mkFalse(), "leak", "the routine gives back or frees all the memory it owns", n)
  m["oom.0"] = if p.oom == NoTerm: s[].mkFalse() else: p.oom
  if l.seqResult: discard
  elif res.t != NoTerm: m["result.0"] = res.t
  elif l.resultUsed: failL "only scalar and seq results are supported", n
  if l.cur.user:
    l.vc(p, s[].subst(l.cur.post, m), "ensures", "the postcondition of `" & l.cur.name & "` holds", n)
  elif not l.cur.ensures.cursorIsNil:
    let goal = s[].subst(s[].parseTerm(l.cur.ensures, l.specScope), m)
    l.vc(p, goal, "ensures", "the contract of `" & l.cur.name & "` holds", n)

proc paramKind(l: var Lg; t: Cursor): ParamKind =
  if t.isTag("ptr") and l.isSeqType(kid(t, 0)): pkSeqRef
  elif l.isSeqType(t): pkSeqVal
  elif t.isTag("i") and kid(t, 0).intVal == 64: pkInt
  elif not l.arrayElem(t).cursorIsNil: pkArr
  else: pkOther   # matches no contract

proc matches(want, have: ParamKind): bool =
  ## A destructor takes its `seq` by value, as `len` does.
  want == have or (want == pkSeqOwn and have == pkSeqVal)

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
  l.huge = initTable[int64, Term]()
  l.globals = initTable[string, Term]()
  l.resultUsed = not (k[2].isDot or k[2].isTag("void"))
  l.seqResult = l.resultUsed and l.isSeqType(k[2])
  l.resultSort = if l.seqResult: SSeq elif k[2].isTag("bool"): SBool else: SInt
  var p = Path(ovf: NoTerm)
  var paths: seq[Path] = @[]
  var i = 0
  for prm in kids(k[1]):
    let pk = kids(prm)
    let sym = pk[0].symId
    let t = pk[2]
    p.types[sym] = t
    let base = l.g.p.baseName(sym)
    case c.kinds[i]
    of pkInt, pkOther:
      let x = l.fresh(base, SInt)
      let lt = l.layout(t)
      if lt.bits < 64: l.assume(p, l.rangeGoal(x, lt))  # exact below 64 bits
      p.setLocal(sym, Value(t: x))
      l.binding["p" & $i & ".0"] = x
    of pkSeqRef:
      # a `var`/constref seq: the object at an address the routine owns
      let a = l.fresh(base, SInt)
      l.assume(p, s[].mkLt(s[].mkInt(0), a))
      p.setLocal(sym, Value(t: a))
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
    of pkArr:
      let xs = l.fresh("xs", SSeq)
      l.assume(p, s[].mkEq(s[].mkApp("slen", @[xs], SInt), s[].mkInt(l.layout(t).count)))
      p.setLocal(sym, Value(t: xs))
      l.binding["p" & $i & ".0"] = s[].mkInt(0)
      l.binding["xs" & $i & ".0"] = xs
    of pkSeqVal, pkSeqOwn:
      let ln = l.fresh("len", SInt)
      let d = l.fresh("data", SInt)
      var v = Value(t: NoTerm)
      v.fields["len.0"] = ln
      v.fields["data.0"] = d
      p.setLocal(sym, v)
      let xs = l.fresh("xs", SSeq)
      l.seqParams.add SeqParam(idx: i, kind: c.kinds[i], sym: sym, xs: xs)
      l.binding["p" & $i & ".0"] = s[].mkInt(0)
      l.binding["xs" & $i & ".0"] = xs
      l.binding["len" & $i & ".0"] = ln
      l.binding["data" & $i & ".0"] = d
    inc i
  paths.add p
  let sps = l.seqParams
  for sp in sps:
    var next: seq[Path] = @[]
    let cap = l.fresh("cap", SInt)
    l.binding["cap" & $sp.idx & ".0"] = cap
    for q in paths:
      var v = Value(t: NoTerm)
      v.fields["len.0"] = l.binding.getOrDefault("len" & $sp.idx & ".0")
      v.fields["data.0"] = l.binding.getOrDefault("data" & $sp.idx & ".0")
      var rs = l.unfold(q, v, sp.xs, cap)
      # the empty case: `len` and `data` are 0, as constants, so that what
      # is computed from them has constant offsets
      let zero = l.g.s.mkInt(0)
      if sp.kind == pkSeqRef:
        for c in rs[0].heap.mitems:
          if c.kind == ckCell and (c.base == sp.p or c.base == l.g.s.mkAdd(sp.p, l.g.s.mkInt(8))):
            c.val = zero
      else:
        var z = Value(t: NoTerm)
        z.fields["len.0"] = zero
        z.fields["data.0"] = zero
        rs[0].env[sp.sym] = z
      for r in rs: next.add r
    paths = next
  if c.user:
    let pre = s[].subst(c.pre, l.binding)
    for q in paths.mitems: l.assume(q, pre)
  elif not c.requires.cursorIsNil:
    let pre = s[].subst(s[].parseTerm(c.requires, l.specScope), l.binding)
    for q in paths.mitems: l.assume(q, pre)
  for q in paths.mitems:
    collectTaken(k[4], q.taken)
    for prm in kids(k[1]):
      # a parameter whose address the routine takes lives in a stack slot
      let ps = kids(prm)[0].symId
      if ps in q.taken:
        let v = q.env.getOrDefault(ps)
        l.box(q, ps)
        l.storeValue(q, q.boxes.getOrDefault(ps), q.types.getOrDefault(ps), v, prm)
    q.frames.add Frame(list: k[4], idx: 0)
    l.run(q)
  l.checked.add l.routine

proc isUserRoutine(l: Lg; s: SymId): bool =
  ## One of the main module's own routines: not an instance of a generic one
  ## (`add.0.I8fahwb.`), not the module's initialization (`` `main.0. ``).
  let name = l.g.p.symName(s)
  result = name.len > 0 and name[0] != '`' and name.split('.').len == 3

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
                        of "seqown": pkSeqOwn
                        of "int": pkInt
                        of "arr": pkArr
                        else: fatal "unknown parameter kind in the seq spec: " & t)
        elif x.isTag("requires"): c.requires = kid(x, 0)
        elif x.isTag("ensures"): c.ensures = kid(x, 0)
        elif x.isTag("summary"): c.summary = true
        elif x.isTag("keeps"):
          for q in kids(x): c.keeps.add(if q.kind == Ident: q.strVal else: symText(q))
      l.contracts.add c

proc byContract(l: var Lg; p: var Path; n, dest, decl: Cursor): bool =
  ## A call of an instance of this module, or a routine of `std/system`,
  ## whose contract in the spec is a `(summary)`, with only `var seq` and
  ## `int` parameters: the contract stands for the body. The callee itself is
  ## proven against it in this run. Each `seq` is folded at the call (the precondition includes its
  ## representation), the callee may change it in any way the contract
  ## allows, and it is unfolded again; the rest of the heap stays.
  result = false
  let s = addr l.g.s
  let f = kid(n, 0)
  let m0 = moduleOfName(l.g.p.symName(f.symId))
  if m0.len > 0 and m0 != l.mainSuffix and m0 != l.sysSuffix: return
  let dk = kids(decl)
  let rname = l.g.p.baseName(f.symId)
  var kinds: seq[ParamKind] = @[]
  for prm in kids(dk[1]): kinds.add l.paramKind(kids(prm)[2])
  var ci = -1
  for i, c in l.contracts:
    if c.summary and c.name == rname and c.kinds == kinds: ci = i
  if ci < 0: return
  for k in kinds:
    if k notin {pkInt, pkSeqRef}: return
  let rt = dk[2]
  if not (rt.isDot or rt.isTag("void") or rt.isTag("bool") or rt.isTag("i")): return
  result = true
  let c = l.contracts[ci]
  if m0 == l.sysSuffix and not l.scheduled.containsOrIncl(l.g.p.symName(f.symId)):
    # proven in this run, like the module's own instances
    l.pending.add (decl, c)
  let rsort = if rt.isTag("bool"): SBool else: SInt
  let k = kids(n)
  var m = initTable[string, Term]()
  var refs: seq[(int, Term)] = @[]
  for i in 0 ..< kinds.len:
    let a = l.ev(p, k[i + 1])
    if p.done: return
    m["p" & $i & ".0"] = a
    if kinds[i] == pkSeqRef:
      var v = Value(t: NoTerm)
      v.fields["len.0"] = l.load(p, a, LType(size: 8, bits: 64), n)
      v.fields["data.0"] = l.load(p, s[].mkAdd(a, s[].mkInt(8)), LType(size: 8), n)
      if p.done: return
      var cap = NoTerm
      m["xs" & $i & ".0"] = l.fold(p, v, n, cap)
      m["len" & $i & ".0"] = v.fields.getOrDefault("len.0")
      m["data" & $i & ".0"] = v.fields.getOrDefault("data.0")
      m["cap" & $i & ".0"] = cap
      refs.add (i, a)
  let scope = specScope(c, rsort)
  if not c.requires.cursorIsNil:
    l.vc(p, s[].subst(s[].parseTerm(c.requires, scope), m), "requires",
         "the precondition of `" & rname & "` holds", n)
  var paths = @[p]
  for (i, a) in refs:
    # a length the contract keeps is the same term, so that addresses
    # computed from it before the call still find their chunks
    let keep = "len" & $i & ".0" in c.keeps
    let ln = if keep: m.getOrDefault("len" & $i & ".0") else: l.fresh("len", SInt)
    let d = l.fresh("data", SInt)
    let ys = l.fresh("ys", SSeq)
    let cap = l.fresh("cap", SInt)
    m["ys" & $i & ".0"] = ys
    m["capy" & $i & ".0"] = cap
    var next: seq[Path] = @[]
    for q0 in paths:
      var q = q0
      l.store(q, a, LType(size: 8, bits: 64), ln, n)
      l.store(q, s[].mkAdd(a, s[].mkInt(8)), LType(size: 8), d, n)
      var v = Value(t: NoTerm)
      v.fields["len.0"] = ln
      v.fields["data.0"] = d
      for r in l.unfold(q, v, ys, cap): next.add r
    paths = next
  let res = l.fresh("r", rsort)
  m["result.0"] = res
  let oom = l.fresh("oom", SBool)
  m["oom.0"] = oom
  let post = if c.ensures.cursorIsNil: s[].mkTrue()
             else: s[].subst(s[].parseTerm(c.ensures, scope), m)
  for q in paths.mitems:
    for (i, a) in refs:
      if "len" & $i & ".0" in c.keeps:
        l.vc(q, s[].mkImplies(post, s[].mkEq(s[].mkApp("slen", @[m.getOrDefault("ys" & $i & ".0")], SInt),
                                              m.getOrDefault("len" & $i & ".0"))),
             "summary", "the contract of `" & rname & "` keeps the seq's length", n)
    l.assume(q, post)
    q.oom = if q.oom == NoTerm: oom else: s[].mkOr(q.oom, oom)
    if not dest.cursorIsNil: l.assignValue(q, dest, Value(t: res))
  for i in 0 ..< paths.len - 1: l.run(paths[i])
  p = paths[^1]

proc generateLeng*(file: string; checked: var seq[string]): Gen =
  ## The obligations of every routine of Leng module `file` that has a
  ## contract in the spec, and of the module's own routines whose parameters
  ## are `int`s and `seq[int]`s: they must be memory safe and must not leak,
  ## under no contract.
  var l = Lg(g: Gen(p: Program(pool: newPool(), tags: newTagPool())))
  l.g.s.loadPrelude(l.g.th, PreludeText)
  l.dir = parentDir(file)
  if l.dir.len == 0: l.dir = "."
  var name = extractFilename(file)
  if name.endsWith(".c.nif"): name.setLen name.len - ".c.nif".len
  let root = l.g.p.loadFile(file)
  l.loaded.incl name
  l.index(root, name)
  l.loadSpec()
  # the allocator is trusted only as `std/system`'s: the main module's
  # `.s.nif`, two levels up, says which module that is
  let sfile = parentDir(parentDir(l.dir)) / (name & ".s.nif")
  if not fileExists(sfile): fatal "leng: cannot find " & sfile & " to know `std/system`"
  l.sg = initGen(sfile, @[], @[""])
  l.sysSuffix = l.sg.p.systemSuffix
  for d in kids(l.sg.p.main):
    # the Leng type of a `sink` parameter is the plain type: the declaration
    # says who owns it
    if isRoutineTag(tag(d)) and kids(d).len >= 9:
      let r = asRoutine(d)
      var flags: seq[bool] = @[]
      for prm in kids(r.params): flags.add asLocal(prm).typ.isTag("sink")
      l.sinks[l.sg.p.pool.symString(r.name)] = flags
      l.sdecls[l.sg.p.pool.symString(r.name)] = d
  l.mainSuffix = name
  if l.sysSuffix.len == 0: fatal "leng: " & sfile & " does not import `std/system`"
  var mine: seq[Cursor] = @[]
  for d in kids(root):
    if d.isTag("proc") and kids(d).len == 5 and kids(d)[4].isTag("stmts"): mine.add d
  for d in mine:
    let rname = l.g.p.baseName(kid(d, 0).symId)
    var kinds: seq[ParamKind] = @[]
    for prm in kids(kid(d, 1)): kinds.add l.paramKind(kids(prm)[2])
    let cs = l.contracts
    var found = false
    for c in cs:
      if not found and c.name == rname and c.kinds.len == kinds.len:
        var ok = true
        for j in 0 ..< kinds.len:
          if not matches(c.kinds[j], kinds[j]): ok = false
        if ok:
          l.verify(d, c)
          found = true
    if not found and l.isUserRoutine(kid(d, 0).symId):
      let sinks = l.sinks.getOrDefault(l.g.p.symName(kid(d, 0).symId))
      var ok = sinks.len == kinds.len
      for j, k in kinds.mpairs:
        if k == pkSeqVal and ok and sinks[j]: k = pkSeqOwn
        if k notin {pkInt, pkSeqVal, pkSeqRef, pkSeqOwn}: ok = false
      if ok:
        var c = Contract(name: rname, kinds: kinds)
        let sd = l.sdecls.getOrDefault(l.g.p.symName(kid(d, 0).symId))
        if not sd.cursorIsNil:
          c.user = l.sg.contractTerms(l.g.s, sd, c.pre, c.post)
          if c.user: c.loops = l.sg.loopInvariants(l.g.s, sd)
        l.verify(d, c)
  while l.pending.len > 0:
    let (d, c) = l.pending.pop()
    l.verify(d, c)
  checked = l.checked
  result = l.g
