# profnif

A proof engine for Nimony that reads and writes NIF. The plan is in
[`../profnif.md`](../profnif.md); this is milestones M0 and M1: obligations
from `requires`/`ensures`/`.invariant`, overflow and index checks, proved by
congruence closure, linear integer arithmetic and quantifier instantiation.

Two programs, so the search never has to be trusted:

- `profnif` computes the obligations of a module (`.vc.nif`), searches a
  proof of each one and writes the proofs (`.cert.nif`) and verdicts
  (`.verdict.nif`).
- `profcheck` computes the obligations again and checks every proof of the
  certificate step by step. It trusts `kernel`, `terms`, `logicio`, `cc`, `ir`
  and `vcgen` (about 2100 lines), not `engine` or `lia`.

## Building and testing

Needs a nimony checkout next to tlanif (`../../nimony`, or set `$NIMONY`
to its `bin/nimony`) with `std/leanspec`, which nimony PR #3574 adds:

```
./build.sh        # bin/profnif, bin/profcheck
tests/run.sh      # the examples, mutants and tampered certificates
```

## Using it

```
nimony c --nimcache:nc examples/isort.nim
bin/profnif nc/<module>.s.nif       # writes nc/<module>.{vc,cert,verdict}.nif
bin/profcheck nc/<module>.s.nif     # checks nc/<module>.cert.nif
```

Both exit with 1 and report `file(line, col) Error: ...` for every
obligation without an accepted proof. `profnif --trace:vc.N` prints the
search for one obligation.

## Leng: the heap (M4)

`profnif` also accepts a Leng module: the `.c.nif` file lengcgen writes
into `nc/c/<main>/`. It proves the instances of the primitives in
`src/seqspec.nif` against their abstract contracts: `seq[int]`'s `len`,
`[]`, `[]=`, `add`, `=destroy` and `@`. The proofs run over a byte-addressed
symbolic heap. On entry a `seq` is unfolded into its representation: no
buffer, or an allocation holding the initialized elements followed by raw
free capacity. On exit it is folded back by walking the buffer.

- The module's own routines whose parameters are `int`s and `seq[int]`s
  are checked under no contract: they must be memory safe and must not leak
  (`work`, `fill`, and `examples/leng/params.nim`). That covers the hooks
  nimony inlines into them. A borrowed `seq` goes back to the caller as it
  was, a `var seq` is the caller's object, a `sink seq` must be freed or
  passed on, and a `seq` result goes to the caller. Leng passes `sink` and
  borrowed seqs alike: the `.s.nif` says which is which. Each parameter's
  seq is taken to be separate from the others; a caller in the module that
  passes one seq twice has the callee inlined and checked with the alias.
- Calls are inlined from the Leng of the module that defines them, which
  lengcgen writes next to the main one (`recalcCap`, `seqFenceExit`). A
  call into a module other than `std/system` that is given only scalars,
  constants and globals is opaque (`echo` becomes syncio's `write`). Such
  a callee cannot reach the memory the caller owns. That relies on every
  routine respecting ownership, which is what these checks establish one
  routine at a time. A scalar result is arbitrary.
- A local whose address is taken (`add(a, …)` on a local `a`) lives in a
  stack slot, which is gone when its routine returns.
- A contract marked `(summary)` stands for its routine at call sites
  (`resize`, `recalcCap`, `memSizeInBytes`). The routine is proven against
  it in the same run, whether it is an instance of the module or a routine
  of `std/system`. Without summaries the forks of the helpers multiply:
  `examples/leng/hooks.nim` needed 10 GB and did not finish. It now takes
  0.2 s.
- The allocator (`alloc`, `realloc`, `dealloc`, `allocatedSize`,
  `oomHandler`) has trusted contracts. It is recognized only as
  `std/system`'s, which the module's `.s.nif` names.
- Out of memory is recoverable in nimony, and it is reported: the handler
  records it in a sticky error slot (`threadOutOfMem`). A contract's ghost
  flag `oom` says that the handler ran during the call, so `add` may leave
  its seq as it was, `@` may give an empty one and `resize` may refuse only
  after reporting the failure.
- Reading memory nothing wrote, touching memory the routine doesn't own,
  writing past a block, and leaks are all obligations that fail.
- `keepovf`/`ovf` forks into paths with a constant flag; `div` and `shr` by
  a constant are floor division.
- A `while` loop may compute locals, calls included, and write an array
  element by element: into the free memory after its elements (`@`), or
  into its elements (`=copy`, `examples/leng/copies.nim`). lengvc chooses
  its invariant and checks it like any other obligation: on entry, and
  after one run of the body from an arbitrary state that satisfies it. A
  wrong choice can only make a proof fail.
- Blocks do not overlap, and each has an address of its own. A seq's
  length may drop below the count of the elements in its buffer, as after
  `shrink` or a shorter `=copy`; the elements beyond it are free capacity.
- **User contracts (the bridge).** A routine of the module with
  `requires`/`ensures` has them proven on its Leng code. They are taken
  from the routine's `.s.nif` and translated over the spec's variables
  (`xs<i>`/`ys<i>` are a seq parameter's abstract value on entry and exit),
  so a seq is its abstract value there. The user's loop invariants are
  matched to Leng's loops by source position. Each invariant holds where
  the source evaluates the guard: before the statements at the end of the
  body that recompute what `continue C` reads (Leng hoists `s.len`), or at
  the `continue` of a loop that leaves by jumps. The first iteration runs
  from the entry state to that point. One arbitrary iteration runs from
  there: the locals the body assigns are arbitrary, the seqs the invariant
  names that the loop may change have an arbitrary representation, and
  all other memory must come back as it was. This covers everything below
  the `.s.nif`: hexer's inliner (`[]`, `[]=` and `len` are spliced into
  `isort`), and lowering. `examples/isort.nim` takes 177 obligations,
  under a second. Before nim-lang/nimony#3692, Leng copied `s` at run time
  for each `old(s)` in an invariant, in every iteration; those copies were
  checked too, and took 23K obligations and 45 s.

Arithmetic wraps around, as nimony's does: a result is `wrapN(exact)`, and
the prelude says that this is `exact` when it fits. So only a proof that
needs the exact value has to show that it fits. 64-bit values count as
fitting within 2^56, and literals beyond that are abstract. That leaves the
int64 proof arithmetic room to scale bounds by element sizes.

```
nimony c --nimcache:nc examples/leng/seqs.nim
bin/profnif nc/c/<m>/<m>.c.nif
bin/profcheck nc/c/<m>/<m>.c.nif nc/c/<m>/<m>.cert.nif
```

## Translation validation (M2, M3)

`profcheck --tv` checks runs of hexer's destroyer. nimony writes the input
and output of every hexer pass when `NIMONY_PASS_DUMP` names a directory:

```
NIMONY_PASS_DUMP=dump nimony c --nimcache:nc prog.nim
bin/profcheck --tv nc/<module>.s.nif dump/*.destroyer.nif
```

For each module, the output with the destroyer's insertions (`=destroy`
calls, the `exitExc` save/restore, lifted hooks) erased must be its input,
and every owned local must be destroyed exactly once on every path and not
used afterwards. Which types own something is decided from the types, not
taken from the destroyer. `tests/tvsuite.sh FILES` runs this over a test
suite.

When `<module>.eraiser.nif` is next to it, the run of the duplifier is checked
too, without hints from the compiler: what it added is told by the hooks'
names (`=dup…`, `=wasMoved…`, `=destroy…`, `=copy…`, `=sink…`) and by which
locals the input does not declare (its temps).

- **Erasure.** Putting every temp's value back at its use, turning hook
  calls back into the input's magics, and undoing the `newobj`/`newref`
  lowering must give the input. A magic may only disappear, or become a
  plain assignment, when the type makes it a no-op: `src/typer.nim` types
  the expression and decides whether copying the type is more than copying
  its bits (a `ref`, a closure, a hand-written `=dup`/`=copy`/`=sink`) and
  whether its destructor does anything (a `ref`, a closure, a hand-written
  `=destroy`). Lifted hooks alone do not count. Which types the cycle
  collector traces is the lifter's decision: a dropped `trace` is not
  checked. A loop may disappear when it ran at least one hook, all of them
  are no-ops, and the rest of it only counts: no calls, assignments only to
  locals that nothing outside of the loop uses, jumps only to its exit. That
  such a loop would have stopped is taken on trust (the duplifier deletes
  it so that no later pass has to prove it).
- **Moves.** A location's value put into an owning position (a `var`/`let`
  value, an assignment to an owning location, a `sink` parameter, a part of
  a constructor that is itself owned) must be fresh, a `=dup`, or emptied by
  a `=wasMoved` of that location afterwards, one per move, before control
  flow. A type whose copy is its bits, or that has no destructor, needs
  none. After an inserted `=wasMoved`, the location is not read until it
  gets a new value.

`.nodestroy` routines (hooks among them), generic routines and templates
are left alone by the duplifier and by the move check.

When `<module>.lambdalift.nif` is next to it, the run of the eraiser is
checked as well (`src/tveraiser.nim`). The eraiser does two things, and so
does the check:

- **The value half, by erasure.** A raising call (one to a `.raises`
  routine or proc type) becomes a temp of type `(tuple ErrorCode T)` with a
  check after it, and the call is `tmp[1]` where it stood. A local
  initialized by a raising call, and `result` in a `.raises` routine, hold
  the success tuple, so their uses are `x[1]`; `result[0] = Success`
  follows `result`'s declaration. A hoisted call runs before the rest of its
  statement, so nothing evaluated before it may be a call, and it may not
  come from a branch or a loop.
- **The control half, against the exception semantics.** The checker builds
  its own stack of `try` frames from the input and derives from it what
  every way out must do. An error (a written `raise` or a failing call's
  check) assigns its code to the catching `except`'s binding, runs every
  `finally` it leaves, innermost first and with the error in flight saved
  around them, and jumps to the handler or leaves the routine with the code.
  `return` and `jmp` run the `finally` bodies of the `try` regions they
  leave. Each `finally` copy is checked against the input's `finally`, with
  its locals and labels renamed, under the frames outside its `try`.

When `<module>.cps.nif` is next to it, the run of the cps pass is checked as
well (`src/tvcps.nim`). cps turns a `.passive` routine into a frame type, an
entry proc, one proc per state and an `init` wrapper, so erasure is out:
the checker **simulates** the routine and its state machine in lockstep.
Statements pair with statements, branches (`if`, `case`) with branches on
the same condition, a passive call with a suspension that continues in the
state where the input goes on, and the end of the routine with the hand-back
to the caller. A transition to another state is a silent step. Locals live
in frame fields (one local per field, of its type) or stay locals of a state
proc, which is only right while control stays in that proc. The entry proc
must copy every parameter into the frame and keep the result slot and the
caller; the `init` wrapper must allocate the right frame. Outside of
coroutines the output is the input with passive calls driven by `complete`,
passive routines used as values replaced by their `init` wrappers, and
passive and closure iterator types given the wrapper's signature. `delay`
must set up the callee's frame with nobody to resume; `delay()` must name
the state after the next suspension point, where a following `suspend`
parks. A passive iterator is a coroutine whose `yield` hands control to the
loop; a `for` loop over one is checked against what `corofor` means in
terms of `system.Join` (`attach`, then `iterSwitch` or `iterNext`, leave
when `iterFinished`, else the body).

## Specifications

`std/leanspec` declares the specification functions (`sortedRange`,
`leRanges`, `perm`, `swapped`); `src/prelude.nif` gives the lemmas the engine
may use about them, as axioms with triggers. The lemmas are proved in
nimony's `src/leanback/Nimony.lean`.

## Limits of M1

- Integers are checked `int64` arithmetic in terms, so a 64-bit variable is
  not assumed to be inside its type's range, and an overflow obligation
  demands `|x| <= 2^62`. Both are sound; a program that needs values close to
  `2^63` is left undecided.
- No learning in the search, and a fixed budget of case splits, quantifier
  instances and instantiation rounds: an obligation outside it is reported
  as undecided, with the budget that ran out.
- No heap, no calls with side effects beyond `var` parameters, no
  termination.
