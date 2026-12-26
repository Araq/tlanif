# profnif: a NIF-native proof engine for Nimony

Status: plan. Nothing here is implemented yet, except the prototype it grows
out of (nimony's `src/leanback`, PR #3574).

## Goal

`nimony verify` checks two kinds of claims:

1. **Program claims.** A program meets its contracts: `requires`/`ensures`,
   invariants, absence of overflow and index errors, and, inside `ptr`/`cast`
   islands, memory safety and the refinement obligations of `=hooks`.
2. **Compilation claims** (translation validation). Each hexer pass and the
   native backend preserved the meaning of its input *for this program*. A
   miscompilation becomes a failed build, not a shipped binary.

The second has priority. Under an AI-assisted threat model, miscompilations
that drop a check or reorder a store are what attackers search for, and
translation validation lets the compiler keep evolving without a
once-and-for-all correctness proof.

## Non-goals

- Speed. `nimony verify` is a separate command. A run may take hours, or stop
  at its budget with a diagnostic naming the routines and modules responsible
  ("program too complex: control flow in `a.foo`, `b.bar`").
- Verifying every program. Most programs never run it.
- A general-purpose proof assistant. profnif proves what Nimony programs and
  the Nimony pipeline need.
- Model checking hand-written designs. tlanif does that. profnif explores
  real Leng code.

## Principles

- **NIF in, NIF out.** Programs, hints, proof obligations, certificates and
  counterexamples are NIF. Every certificate refers to IR nodes by line info
  and symbol.
- **Written in Nimony**, so it can check itself with its own annotations.
- **Untrusted search, small trusted checker** (the LCF split). The engine
  (symbolic execution, solvers, instantiation heuristics) may be clever and
  buggy. It emits a certificate. A deliberately boring checker re-checks it.
  Only the checker and the semantics are trusted. A bug in search costs
  completeness, never soundness.
- **As small as possible.** 20K lines is a ceiling, not a target. Every
  component should justify its size.
- **Value world by default, heap as an island.** Safe Nimony code is disjoint
  by construction (owned locals, the call-site alias rule, moves), so it gets a
  value semantics. Separation logic is needed only for `ptr`/`cast`/`addr`
  code and hook bodies.
- **No tool-specific language features.** The language gains only features
  that make custom annotations more capable (see "Compiler prerequisites").
  Everything profnif-specific is a library: `std/profspec` or similar.
- **Budgets everywhere.** Each routine, loop, join and quantifier
  instantiation round draws on a budget, so running out has a location.

## Architecture

```
                 nimsem            hexer passes            lengcgen / arkham / nifasm
   .nim  ──►  .s.nif  ──►  pass₁.nif ──► … ──► passₙ.nif  ──►  .c.nif  ──►  machine code
                │              │  hints       │  hints             │
                ▼              ▼              ▼                    ▼
           ┌──────────────────────────────────────────────────────────────┐
           │ profnif engine (untrusted)                                   │
           │  frontend: value semantics (Shoggoth IR) / byte semantics    │
           │            (Leng)                                            │
           │  symbolic executor ── symbolic heap (islands only)           │
           │  solvers: EUF + E-matching, LIA, SAT/bit-blasting            │
           │  TV: lockstep simulation between pass input and output       │
           │  bounded interleavings for small concurrent primitives       │
           └───────────────────────────┬──────────────────────────────────┘
                                       │ certificate (.cert.nif)
                                       ▼
                      ┌───────────────────────────────────┐
                      │ profnif checker (trusted, small)  │
                      │ + Leng semantics, Shoggoth value  │
                      │   semantics                       │
                      └───────────────────────────────────┘
```

### Components

| Component | Trusted | Notes |
|---|---|---|
| NIF frontend: Shoggoth IR, Leng | no | reuses `nifcursors`, `nimony_model` |
| Value semantics of Shoggoth IR | **yes** | one definition, also run as an interpreter |
| Byte semantics of Leng | **yes** | flat bytes, integer pointers; see "Semantics" |
| Symbolic executor | no | grows out of `leanback.nim`: frames for `jmp`, loops as cut points, modular calls |
| Symbolic heap | no | points-to, inductive predicates, fold/unfold, frame inference. No magic wands at first |
| EUF + trigger-based instantiation | no | theories of sequences/arrays as axioms with triggers, like `grind_pattern` in the prototype |
| Linear integer arithmetic | no | simplex + branch-and-bound or cutsat. Emits Farkas certificates |
| SAT + bit-blasting | no | for `cast`, bit tricks, fixed-width arithmetic. Emits DRAT proofs |
| Theory combination | no | Nelson–Oppen over the above |
| Translation validation | no | reads pass hints, runs input and output in lockstep, checks the simulation relation |
| Bounded interleaving exploration | no | tlanif's explorer, pointed at Leng code |
| Budgets, diagnostics, CLI | no | |
| **Certificate checker** | **yes** | obligation generator, outline application, proof steps (instantiation, congruence, Farkas, splits, DRAT). A few thousand lines at most |

## Semantics

Two levels, connected by the hook obligations.

- **Shoggoth IR, value semantics.** `seq[T]` is a mathematical sequence,
  `var` parameters are in-out values, exceptions are the `eraiser`'s
  `(ErrorCode, T)` result, hooks are opaque calls whose meaning comes from
  their contracts. Integers are mathematical with overflow obligations by
  default. `BitVec` semantics is available where code asks for it.
- **Leng, byte semantics.** Flat byte-addressed memory, pointers are integers,
  no provenance. This matches the language's stance that `addr` has no rules.
  Separation logic recovers locality: you may access only bytes you own a
  points-to for. Writing this semantics down forces decisions the spec has left
  open (reads of uninitialized memory, out-of-range pointer arithmetic,
  allocator behaviour). Those decisions are recorded in nimony's `doc/internals/leng-spec.md`, not
  hidden in profnif.
- **The bridge.** A type with `=hooks` is exactly a type whose representation
  differs from its value. Such a type gets an abstraction function (`abs`) from
  its representation plus heap to its value. Each hook and each primitive
  operation (`add`, `[]=`, `setLen`) is proven once against the byte semantics
  and published as a contract over `abs`. The value semantics of client code
  is then a theorem, not an assumption.

Both semantics are executable Nimony spec code. They are tested
differentially against compiled binaries (C backend and arkham/nifasm) on the
test suite. This is the main defence against the semantics not matching
reality.

## Certificates

The checker does not replay the engine's search. It **recomputes the
obligations itself** from the IR and checks a proof for each one:

1. A small, deterministic **obligation generator** inside the checker:
   weakest preconditions over the multi-join IR, with loops cut at their
   `invariant`s and calls replaced by their contracts. It's the same algorithm
   as the engine's symbolic executor, minus all search: no path merging
   heuristics, no frame inference, no instantiation. This makes the generator
   part of the trusted base (as Boogie's is for Dafny). It is a few hundred
   lines per semantics, and it is the part of the checker the M7 soundness
   lemmas cover first.
2. Wherever the generator would need a choice it cannot make, the certificate
   supplies it as a **proof outline**: frames and fold/unfold steps at program
   points in heap islands, the simulation relation at cut points in
   translation validation, lemma instances. Outlines are untrusted. A bad one
   produces obligations that don't hold.
3. For each resulting obligation, a **proof** in a tiny refutation calculus:
   assume the negated goal, derive `false` with instantiations, congruence,
   Farkas combinations, case splits, ground evaluation and DRAT-checked
   propositional steps.

Certificates are stored next to the IR they are about, keyed by a hash of that
IR, so an unchanged module isn't re-proven and a re-check doesn't rerun the
search.

## NIF dialects

profnif reads three dialects it doesn't own, and defines five of its own.

| File | Written by | Dialect |
|---|---|---|
| `m.s.nif` | nimsem | Shoggoth IR (nimony's `doc/tags.md`) |
| `m.<pass>.nif` | shoggoth, on request | Shoggoth IR after `<pass>` |
| `m.c.nif` | lengcgen | Leng |
| `m.<pass>.hint.nif` | shoggoth, on request | **hints** (untrusted) |
| `m.vc.nif` | profnif engine, for debugging and for export | **obligations** |
| `m.cert.nif` | profnif engine | **certificates** (outline + proofs) |
| `m.verdict.nif` | profnif engine and checker | **verdicts**, counterexamples, budget reports |
| *(none)* | | the **logic**: terms, formulas, heap assertions, shared by the four files above |

All five are dialects over one tag enum `ProfTag` (in the style of
`tlanif_model.TlaTag`). Nimony programs can read and write them with
`std/nifply` and `std/writenif`.

### Conventions

- **Reuse nimony's spellings when the meaning is the same.** A term copied
  from IR into an obligation keeps its tag: `(add T X X)`, `(eq T X X)`,
  `(le T X X)`, `(lt T X X)`, `(and …)`, `(or …)`, `(not …)`, `(neg T X)`,
  `(shl …)`, `(shr …)`, `(bitand …)`, `(bitor …)`, `(bitxor …)`, `(bitnot …)`,
  `(div T X X)`, `(mod T X X)`, `(true)`, `(false)`, `(tupat X X)`,
  `(dot X Y)`, `(call X X*)`, `(kv Y X)`. The type slot `T` decides the
  theory (see "Sorts").
- **New tags only for new meanings.** None of them collide with a nimony tag
  that means something different. nimony's `doc/tags.md` is the reference:
  `at`, `bind`, `block`, `case`, `pred`, `module`, `failed`, `unknown` and
  `pure` are taken, hence `point`, `binder`, `alloc`, `branch`, `papp`,
  `about`, `refuted`, `undecided` and `fact`.
- **Names are symbols, never identifiers.** This is tlanif's rule. Bound
  variables are written `:x.0` where bound and `x.0` where used, also as in
  tlanif.
- **Locations come from NIF line info.** Every obligation, proof outline entry
  and verdict carries the line info of the IR node it is about, so
  diagnostics need no separate source map.
- **References to IR nodes** that line info can't pin down (two calls on one
  line) use `(node SYM INT)`: the routine and the node's preorder index in its
  body. Hints and outlines are untrusted, so a stale index makes checking
  fail, never succeed.

### Sorts

| Tag | Meaning |
|---|---|
| `(bool)` | reused |
| `(i N)`, `(u N)` | reused. In the **value semantics** a mathematical integer whose every write owes an `(inrange …)` obligation. In the **bit semantics** an `N`-bit vector |
| `(zint)` | an unbounded mathematical integer: ghost code, spec functions, sequence lengths |
| `(bv N)` | an explicit `N`-bit vector, for when a spec talks about bits |
| `(seqof S)` | a finite sequence, the value of `seq[T]`, `string`, `openArray[T]` |
| `(mapof S S)` | a total map, the value of an `array` and of ghost maps |
| `(tuple S*)`, `(object …)` | reused, as records |
| `(adt SYM)` | an algebraic data type from a spec module: case objects and sum types |
| `(addrs)` | an address: a `(u N)` at the target's pointer size, distinguished so `pointsto` can demand it |
| `(heap)` | flat byte memory: `(mapof (addrs) (u 8))` |

### Terms and formulas (the logic)

| Tag | Meaning |
|---|---|
| `(forall (binder :x.0 S)+ (trigger X+)* F)` | universal quantifier. Each `trigger` lists one multi-pattern; none means the engine picks |
| `(exists (binder :x.0 S)+ F)` | existential quantifier |
| `(implies F F)` | implication. `(iff F F)` is equivalence |
| `(ifx F X X)` | conditional *expression*. Not `ite`, which is a statement in nimony's IR |
| `(letx (binder :x.0 S X)+ X)` | local definition inside a term |
| `(inrange T X)` | `X` fits in the machine integer type `T`. The overflow obligation |
| `(slen X)`, `(sat X X)`, `(supd X X X)`, `(sslice X X X)`, `(scat X X)`, `(sempty S)`, `(sone X)` | sequence theory: length, element at, functional update, `[a, b)` slice, concatenation, empty, singleton |
| `(mget X X)`, `(mupd X X X)` | map theory |
| `(perm X X)` | two sequences are permutations of each other. Built in, because it needs multiset reasoning the engine shouldn't rediscover per proof |
| `(app SYM X*)` | application of a spec function or of an uninterpreted function. `(call …)` stays the *program* call it was copied from, which the generator replaces by a contract |
| `(fresh SYM INT)` | the `INT`-th fresh value of program variable `SYM`, produced by the generator (havoc at loop heads, `var` results of calls) |
| `(entry SYM)` | the value of `SYM` on routine entry. What `old(x)` translates to |
| `(cut X)` | an abstraction marker: treat `X` as opaque. Used in outlines to stop the engine from unfolding a spec function |

### Heap assertions (separation logic)

Only in islands: routines that use `ptr`, `cast`, `addr`, or that are hook
bodies.

| Tag | Meaning |
|---|---|
| `(emp)` | owns nothing |
| `(pointsto X T X)` | owns `sizeof(T)` bytes at address `X`, which encode the value `X` of type `T` |
| `(bytes X X X)` | owns `X` bytes at address `X` with contents `X` (a `(seqof (u 8))`). The untyped form `cast` reasons with |
| `(alloc X X)` | owns an allocation of size `X` at address `X`, as handed out by the allocator. Needed to free it |
| `(star A+)` | separating conjunction |
| `(fact F)` | a formula, owning nothing |
| `(papp SYM X*)` | an instance of a user-defined predicate |
| `(predef :P.0 (params …) A)` | a predicate definition. Recursive definitions are inductive and must be well-founded on a `decreases` argument |
| `(abs T X X)` | the abstraction function of hooked type `T`, applied to a representation and a heap: the value the client world sees |
| `(alive X)` | ghost ownership token for a value of a hooked type: issued by construction and `=dup`, consumed by `=destroy`, required by every use. The basis for the destroyer's linearity check |
| `(wand A A)` | magic wand. Reserved; not implemented before M4 is done |

### Hints (`.hint.nif`, written by hexer passes)

Status: the destroyer and the duplifier turned out not to need hints (see
"Translation validation without hints" below). The format stays as the
fallback for passes where the NIF alone doesn't determine the correspondence.
cps is the first candidate, through `staterec` and `stateproc`.

```
(hints (pass "destroyer")
  (input  "m.duplifier.nif" "<hash>")
  (output "m.destroyer.nif" "<hash>")
  (routine IN_SYM OUT_SYM
    (rename IN_SYM OUT_SYM)*
    (cutpoint :c.0 (node IN_SYM INT) (node OUT_SYM INT))*
    (temp OUT_SYM X)*
    (hook (node OUT_SYM INT) REASON SYM)*
    (drop (node IN_SYM INT))*))
```

| Tag | Meaning |
|---|---|
| `(hints …)` | one file per module and pass |
| `(pass STR)`, `(input STR STR)`, `(output STR STR)` | which pass, which files, their content hashes |
| `(routine SYM SYM)` | correspondence between a routine in the input and its counterpart in the output. One input routine may have several (the `requires` wrapper split, CPS state procs): then several `routine` entries name the same input |
| `(rename SYM SYM)` | a symbol renamed by the pass |
| `(cutpoint :c.0 NODE NODE)` | a point where input and output states are claimed to correspond: loop heads, labels, calls, returns |
| `(temp SYM X)` | an output temporary holding the value of input expression `X` |
| `(hook NODE REASON SYM)` | the hook call at `NODE` acts on `SYM` for `REASON`: `scopeexit`, `overwrite`, `raisepath`, `sinkparam`, `movedfrom` |
| `(drop NODE)` | input code the pass removed as dead, with the claim that it was |
| `(staterec SYM SYM)` | CPS: the coroutine frame type and the routine whose locals it holds |
| `(stateproc SYM INT)` | CPS: an output state proc and the input cut point it starts at |

### Obligations (`.vc.nif`)

Written by the engine for debugging, for export to Lean (what `leanback` does
today) and as a differential test target for the checker's generator, which
must produce the same set.

```
(vcs (about "m.nim" "<suffix>" "<hash>")
  (decl :f.0 (params …) S)*
  (axiom :ax.0 F)*
  (vc :vc.0 KIND (node SYM INT) (hyp F)* (goal F))*)
```

| Tag | Meaning |
|---|---|
| `(vcs …)`, `(about STR STR STR)` | the file, and the module it is about |
| `(decl SYM (params …) S)` | a function symbol: spec function or uninterpreted |
| `(defn SYM (params …) S X)` | a spec function with its body, from a `func` the program marked as spec |
| `(axiom SYM F)` | a background fact: library contract, sequence theory, a user lemma's statement |
| `(vc SYM KIND NODE (hyp F)* (goal F))` | one obligation. `KIND` is one of `requires`, `ensures`, `invariant`, `preserve`, `assert`, `overflow`, `index`, `deref`, `frame`, `linear`, `simulate`, `decreases`, `hookref` |

### Certificates (`.cert.nif`)

```
(cert (about "m.nim" "<suffix>" "<hash>")
  (outline SYM
    (point NODE ENTRY+)*)*
  (proof :vc.0 STEP* (qed SYM))*)
```

Outline entries, attached to program points:

| Tag | Meaning |
|---|---|
| `(outline SYM …)` | the outline for one routine |
| `(point NODE ENTRY+)` | entries that apply at `NODE` |
| `(frame A)` | the part of the current heap a call doesn't touch |
| `(fold SYM X*)`, `(unfold SYM X*)` | fold or unfold a predicate instance |
| `(relate :c.0 F)` | translation validation: the simulation relation at a cut point, over input and output variables |
| `(lemma SYM X*)` | instantiate a user lemma here: its `requires` becomes an obligation, its `ensures` a hypothesis |
| `(measure X)` | the termination measure at a loop head or recursive call, for routines without a source `decreases` |

Proof steps, a refutation calculus. Every step names its premises, and every
derived fact gets a symbol:

| Tag | Meaning |
|---|---|
| `(proof SYM STEP* (qed SYM))` | the proof of obligation `SYM`: hypotheses and the negated goal are numbered facts `h.0`, `h.1`, …; `qed` names the step that derives `(false)` |
| `(have :s.0 F JUST)` | derive `F` by justification `JUST` |
| `(inst SYM X*)` | instantiate quantified fact or axiom `SYM` with terms |
| `(cong SYM*)` | equality by congruence closure over the listed equalities |
| `(farkas (coef INT SYM)+)` | a nonnegative linear combination of the listed inequalities that yields a contradiction or the stated linear fact |
| `(split SYM (branch :s.0 STEP* (qed SYM))+)` | case split on a disjunction, a `(not F)`/`F` pair, or an integer `≤`/`>` pair (branch-and-bound) |
| `(eval)` | `F` is closed and the checker evaluates it to true. Covers spec functions on concrete data |
| `(unfold SYM X*)` | one definitional unfolding of spec function `SYM` |
| `(induct SYM X (branch …)+)` | well-founded induction on measure `X`, for lemma bodies |
| `(blast (atoms SYM*) STR)` | the listed facts are propositionally (after bit-blasting) contradictory; `STR` is a DRAT proof file next to the certificate |
| `(trust STR)` | an unproven step, allowed only with `--allowTrust`. Every use is listed in the verdict |

### Verdicts (`.verdict.nif`)

```
(verdicts (about "m.nim" "<suffix>" "<hash>")
  (proved :vc.0)*
  (refuted :vc.1 (cex (val SYM X)*) (path NODE*))*
  (undecided :vc.2 REASON)*
  (budget (blame SYM (paths INT) (joins INT) (insts INT))*))
```

| Tag | Meaning |
|---|---|
| `(proved SYM)` | the checker accepted the proof |
| `(refuted SYM (cex …) (path …))` | the engine found a counterexample: values for the variables and the path taken through the IR |
| `(undecided SYM REASON)` | out of budget, or the engine gave up. `REASON` is `budget`, `quantifiers`, `nonlinear`, `heap` or `unsupported` |
| `(rejected SYM STR)` | the engine claimed a proof and the checker refused it. This is always a profnif bug and is reported as one |
| `(trusted SYM STR)` | a proof that contains `(trust …)` |
| `(budget (blame …)*)` | where the budget went, per routine. This is what produces "program too complex due to complex control flow in modules A, B, C" |

### Concurrency scenarios

Bounded exploration (M6) needs a closed world: which threads, running which
routines, on which shared state.

```
(scenario :s.0
  (init STMTS)
  (thread SYM X*)+
  (bound (steps INT) (preemptions INT))
  (check F)*)
```

| Tag | Meaning |
|---|---|
| `(scenario SYM …)` | one exploration problem. Written by hand, or by a library macro from a Nimony test |
| `(init …)` | Leng statements establishing the shared state |
| `(thread SYM X*)` | a thread running routine `SYM` with arguments |
| `(bound …)` | exploration bounds. Running out yields `undecided`, never a pass (as in tlanif) |
| `(check F)` | a safety property over the final state. `(alive …)`/`(alloc …)` give "no leak" and "no use after free" |

### Source annotations (no new tags)

Programs never write profnif tags. They use custom pragmas and spec
functions from a library, `std/profspec`, which reach profnif as nimony's
`(pragma SYM X*)` and as ordinary calls. A `{.prof: "tag".}` pragma maps a spec
function to a logic tag, as `{.lean: "Name".}` does today:

```nim
func len*[T](s: seq[T]): int {.prof: "slen".}
func perm*[T](a, b: seq[T]): bool {.prof: "perm".}
func pointsTo*[T](p: ptr T; v: T): bool {.prof: "pointsto".}
func sep*(a, b: bool): bool {.prof: "star".}

template decreases*(e: int) {.pragma.}      # needs typed pragma parameters
template lemma*() {.pragma.}
template use*(e: bool) {.pragma.}            # statement position
template trigger*(e: untyped) {.pragma.}
template predicate*() {.pragma.}             # body becomes a (predef …)
template abstraction*(f: typed) {.pragma.}   # on a hooked type
template ghost*() {.pragma.}
```

`std/leanspec` keeps working. Its spec functions gain `{.prof: …}`
mappings, so both tools read the same specs.

## Translation validation

Every pass already writes NIF, so the checker compares files, not compiler
memory. Making this practical depends on **hints from the passes**, since
general program equivalence is undecidable:

- a correspondence between cut points in the input and output (loops,
  labels, calls);
- for introduced temporaries, which input expression they hold;
- for each injected hook call, which value and which rule caused it.

Hints are untrusted: a wrong hint makes validation fail, never succeed.

Each pass gets a property suited to it:

| Pass | Property |
|---|---|
| destroyer | linearity: on every path, each owned value is destroyed exactly once and never used after `=destroy`/`=wasMoved`; plus lockstep simulation |
| duplifier | each `=dup`/`=copy` is justified by a later use of the source; moves leave the source unused |
| eraiser | the tuple encoding simulates the input's control flow on both paths; contracts are rewritten onto the `Success` component |
| cps | the state procs simulate the original routine; frame fields are only touched by their coroutine |
| lambdalift, iterinliner, desugar | lockstep simulation with renaming hints |
| lengcgen | refinement from value semantics to byte semantics, via the `abs` functions |
| arkham / nifasm | Leng to machine code. Needs ISA semantics (Sail models for Arm/RISC-V; x86 later or never) |

### Translation validation without hints

The destroyer and the duplifier are validated from the NIF alone, with no
hint files, so the compiler stays unchanged apart from writing each pass's
output (`NIMONY_PASS_DUMP`). The correspondence that hints would have
supplied can be read off the IR:

- **Temporaries** are the output's declarations whose symbol the input
  doesn't define. Their initializers say which input expression they hold.
- **Hook calls** are identified by the basename of the callee: `=dup`,
  `=copy`, `=sink`, `=wasMoved`, `=destroy`. A wrong name doesn't help an
  attacker: a routine named like a hook is checked as that hook.
- **Cut points** are unnecessary while a pass only inserts code: the check
  is *erasure*. Removing the inserted temps, hook calls and the lowered
  forms (`newobj`, `ret` via `result`, the OOM check) must give back the
  input, up to a list of rewrites that are equivalences by the typing rules
  (a magic replaced by its hook, a plain assignment for a type with trivial
  hooks).
- **Ownership** is checked on top of erasure. The destroyer: every owned
  local is destroyed exactly once on every path, joins included. The
  duplifier: every value stored into an owning position is fresh, a `=dup`,
  or emptied by a later `=wasMoved` of its location, and a location isn't
  read after an inserted `=wasMoved` until it is assigned again.
- **Types** come from a small expression typer over the same NIF. It answers
  only "does this type own, copy, destroy", and treats an unknown type as
  owning, so gaps in it cause false alarms, not missed bugs.

On nimony's test suite (1213 programs) this validates 1212. The remaining
one is a real leak: an explicit `=copy` of `seq[T]` where `T` has a
`=destroy` but no copy hooks (nimony#3581).

Erasure stops working once a pass restructures control flow. The eraiser
does restructure it (`try` becomes labels and jumps, `finally` is copied
onto every exit), but in a way that a model of the exception semantics
determines: the checker keeps its own stack of `try` frames from the input
and derives what each `raise`, failing call, `return` and `jmp` must do.
cps needs, and gets, the simulation check: the routine and its states are
run side by side, with transitions between states as silent steps and every
suspension a cut point where both sides must continue at the same place.

The prior attempt in this direction, the `-d:verifyArc` straight-line RC
checker hooked into nimony's `src/hexer/pipeline.nim`, is a reminder of what goes wrong
without joins: it reported false positives on every branch. profnif's
executor handles joins from the start. (Its `verify_arc` module is no longer
in the tree; the `when defined(verifyArc)` block in `pipeline.nim` is dead.)

## Compiler prerequisites

Only features that make custom annotations more capable:

1. **Typed custom pragma parameters.** `template decreases(e: int) {.pragma.}`
   type-checks its argument as an expression in the scope of what it
   annotates: parameters, `result`, locals at that point. `untyped`
   parameters keep today's behaviour.
2. **Statement-level custom pragmas**, preserved as IR nodes, at loop heads
   (like `invariant`) and at arbitrary points (like `assert`).
3. **A pipeline contract for typed annotation arguments.** Every pass treats
   them as expressions and applies its renamings and substitutions (the
   `requires` wrapper split, the `eraiser`'s tuple `result`, inlining, lambda
   lifting). Code generation drops them. The builtin contracts become special
   cases of this mechanism, which removes special cases from hexer.
4. **Generalize `externalProofs`.** Its meaning becomes "undecided obligations
   are published as open in the IR instead of rejected", with no reference to
   a particular tool.
5. **New shoggoth outputs.** On request, shoggoth writes the IR after each pass
   together with its hints. The first half exists as `NIMONY_PASS_DUMP`
   (nimony#3582); hints aren't needed yet. The `.build` stage selector gets the values it
   needs (for example `"hexed"` for post-`cps` IR).

With those, `decreases`, ghost variables, trigger hints, lemmas
(`func`s with `{.lemma.}` whose bodies are proofs) and lemma uses
(`{.use: sortedPrefix(s, i).}`) are library code.

Open: **binders.** Quantifiers need bound variables. Candidates: spec
functions over closures, or a typed-template form whose parameter introduces a
symbol. Decide once a concrete proof needs it. Named predicates got the
prototype through insertion sort.

## Milestones

Each milestone ends with something that works end to end.

**M0: skeleton.** The `nimony verify` command, the `ProfTag` enum with
readers and writers for the five dialects, budget and verdict plumbing, the
checker's proof-step core (`have`, `inst`, `cong`, `farkas`, `split`, `eval`).
Reads `.s.nif` like `leanback` does. Obligations are written to `.vc.nif`
from the start, so `leanback` can consume them in place of its own generator.

**M1: insertion sort without Lean.** Port `leanback`'s symbolic executor.
EUF + E-matching + LIA with Farkas certificates. Sequence theory as triggered
axioms. Both examples (`isort.nim`, `isort_swap.nim`) and their mutants give
the same verdicts as `leanback`. `leanback` stays as an independent oracle
(diversity, not redundancy) and as an export target.

**M2: destroyer validation.** The destroyer emits `.hint.nif` with
`routine`, `rename`, `cutpoint` and `hook` entries. profnif checks
linearity and lockstep simulation on the whole test suite. This is the first
security-relevant result. Expected outcome: real bugs, or confidence where
there was none.
*Done, without hints: erasure plus linearity, the whole test suite passes.*

**M3: duplifier, eraiser, cps.** Same machinery, pass-specific properties.
Prerequisite 3 lands here, since the eraiser must rewrite contracts.
*Duplifier done (erasure plus move and ownership checks, found nimony#3581).
Eraiser done: erasure for the success tuple, and the `try` lowering checked
against the checker's own model of the exception semantics. cps done for
`.passive` procs and iterators by simulation of routine and state machine,
including `delay`, `delay()`, `suspend` and loops over passive iterators.
M3 is complete: 909 coroutines of nimony's test suite validate.*

**M4: the heap island.** Leng byte semantics, the symbolic heap, the `seq`
representation predicate. `seqimpl`'s hooks and primitives proven against
`abs`. This turns the value semantics of M1 into a theorem.

Decided: proofs are about Leng, **per instance** (`seq[int]`'s `add` as
lengcgen emits it), with byte-addressed memory and the target's layout; and
reading memory nothing wrote is an **obligation**, not an arbitrary value.
A moved `seq` is `len = 0, data = nil`, so its abstract value is `@[]`: the
language's move-resets-to-default rule answers the open question for `seq`.

What Leng lost has to come back from elsewhere. Its `requires` are runtime
checks calling `panic`, its contracts are gone. So the abstract contracts of
the primitives live in a spec file (`spec/seq.nif`), one per hooked type,
with the representation predicate:

```
seqrep(v, xs) :=  v.len = slen(xs) and 0 <= v.len and
  ( v.data = nil and v.len = 0
  | v.data != nil and alloc(v.data, c) * arr(v.data, T, v.len, xs)
                  * uarr(v.data + v.len*sizeof(T), T, c div sizeof(T) - v.len)
                  and allocatedSize(v.data) = c )
abs(seq[T], v, heap) = xs
```

`arr` owns initialized elements, `uarr` owned but never written ones. The
allocator (`alloc`, `realloc`, `dealloc`, `allocatedSize`, `oomHandler`) is
outside the island: its contracts are trusted and listed in the spec file.
A call to `panic` ends the path: the program stops and nothing after it can
be observed.

The heap is handled by the obligation generator itself, deterministically:
chunks are matched by the normal form of their addresses (base plus linear
offset), never by search, and every side condition (an index in range, a
length that fits) is an ordinary obligation for the engine. Fold and unfold
of `seqrep` happen at routine entry and exit and where the outline says.

Slices:

1. **Leng frontend and the symbolic heap.** Leng loader, layout of the
   target, cells, `arr`/`uarr`/`alloc` chunks, `pat`, `deref`, `dot`,
   `addr`; `len`, `[]` and `[]=` of `seq[int]` proven against `abs`.
2. **Allocation.** The allocator's contracts, `keepovf`/`ovf`, `add`,
   `newSeqUninit`, `=wasMoved`, `=destroy`.
3. **Loops over the heap.** Invariants with heap assertions: `=dup`,
   `=copy`, `setLen`, `shrink`, `@`.
4. **The bridge.** M1's built-in sequence theory for `seq[int]` replaced by
   the contracts proven here; then `string`, then other instances.

Status: slices 1 and 2 are done (`src/lengvc.nim`, the contracts in
`src/seqspec.nif`). `len`, `[]`, `[]=`, `add` and `=destroy` of `seq[int]`
are proven and checked, about 10K obligations in 2 seconds.
- **Fold and unfold.** For now they happen only at entry and exit.
- **The empty buffer** has the constant `snil` as its abstract value, because
  the engine has no extensionality.
- **`add`'s contract** has to admit failure: when `realloc` refuses and
  `oomHandler` returns, the seq stays as it was.
- **What moved to slice 3.** `newSeqUninit` needs a predicate for a
  partially initialized seq; it goes with `=dup`. `=wasMoved` is inlined
  wherever it is used.
- **int64 headroom.** The certificates check in int64, so lengvc keeps 64-bit
  values within 2^56, literals beyond that are abstract, and the trusted
  allocator gives out at most 2^53 bytes. That leaves room to scale bounds by
  element sizes.
- **What lifts it.** A bigint in the kernel's `farkas` check removes the need
  for this headroom.
- **Engine changes.** The engine (untrusted) gained integer-rounding cuts. It
  also gained fallback certificates for when the simplex's combination does
  not fit int64.

Slice 3 has started: loops that fill memory, with `@` as the first instance.
- **Invariants are chosen, then checked.** Leng carries no invariants, so
  lengvc picks one from the loop's shape. A counter steps by one and the body
  writes `D[i] = V` into the free memory after `D`'s elements. The pure part
  of the invariant is `slen ys = i`, `i <= E` for a guard `i < E`, and every
  element `j` is `V` with `i` replaced by `j`. The memory the body does not
  fill stays exactly as it was. The invariant is checked on entry and after
  one run of the body, so a wrong choice cannot be unsound.
- **Extensionality** applies to goals only. A `seq` equality in a positive
  position may also be shown element by element. As an axiom it would fire
  on every pair of sequences and drown the search.
- **Most hooks have no instance of their own.** nimony inlines `=dup`,
  `=copy`, `setLen`, `shrink`, `newSeq` and `newSeqOf` into their callers,
  so these can only be checked inside the routines that use them.
- **Whole routines.** The module's own routines whose parameters are
  `int`s and `seq[int]`s are checked under no contract: memory safety and
  no leaks. A borrowed `seq` goes back unchanged, a `sink` one is owned, a
  `var seq` is the caller's object, a `seq` result goes to the caller. Leng
  erases `sink`, so ownership comes from the `.s.nif`. Two things make
  that possible. A call into another module (not `std/system`) that is
  given only scalars, constants and globals is opaque, by a frame rule. A
  local whose address is taken lives in a stack slot.
- **Summaries.** Inlining every call makes the paths multiply: `setLen`,
  `=dup` and `add` together reach `resize`, `recalcCap` and
  `memSizeInBytes`, and each of these forks two to three ways per `keepovf`
  and `realloc`. Contracts marked `(summary)` stand for these routines at
  call sites, and each routine is proven against its contract in the same
  run. The spec gained `capN`/`capyN`, a seq's block size before and after,
  and `(keeps lenN)`. Merging paths where `ite` branches join was tried
  first. It moves the cost into the engine, whose case splits then explode,
  and it hides block addresses behind merged variables.
- **Arithmetic wraps.** `+` on `int` is `wrap64(exact)` and equals `exact`
  when it fits. Before this, every operation owed the obligation that it
  fits, which is false for `n + 1` in user code and true only in practice
  for the library's lengths.
- **Loops that overwrite.** `=copy` over a seq with elements (`copyImpl`)
  overwrites the elements both seqs have in place, then fills the rest.
  When the counter starts where the elements stop, a loop fills; when that
  is not the same term, the path forks on it, and elsewhere the loop
  overwrites, with the invariant that the elements from `i` on are those on
  entry. A local the loop's guard reads that the body recomputes from what
  it does not change (`min(oldLen, len)`) keeps its value, checked at
  `continue`. Loop bodies may call routines: the run of the body checks the
  call, and `continue` that memory is unchanged.
- **Truncation, disjoint blocks.** A seq's length may drop below its
  element count (`shrink`, a shorter `=copy`); the fold takes the prefix.
  Live blocks do not overlap and have addresses of their own. Without
  that, `dest.data == src.data` looked possible for two separate seqs.
- **Out of memory is reported.** nimony's failure model
  (`doc/internals/failure_modes.md`) makes `alloc` failure recoverable,
  with the report in a sticky error slot: the handler adds to
  `missingBytes`, `threadOutOfMem()` reads it. A seq keeps what it had and
  a fresh one is empty, but only *after* that report. The contracts say so
  with a ghost flag `oom` (the handler ran during the call):
  `add` gives `sadd xs e`, or `xs` and `oom`; `@` gives `xs`, or the empty
  seq and `oom`; `resize` returns true or `oom`. A summary passes its flag
  up to the caller; an opaque call does not set it, which only claims
  less. With truncation, `add` that writes the element but not the length
  is a valid seq equal to the old one; the flag is what rejects it (the
  `noinc` mutant), as it rejects an unreported failure (`silentadd`,
  `silentat`, `silentresize`).

Slice 4, the bridge, has started, at the Leng level: a user routine's
contract is proven on its Leng code, so the value semantics of client code
becomes a theorem about the code that runs, below every pass that is not
validated on its own (hexer's inliner, lowering, Leng generation).
- **Why not the value level.** Replacing M1's built-in sequence theory by
  the proven contracts would need the instances `[]`, `[]=` and `len` to
  exist in Leng, but hexer's inliner splices them into their callers
  (`isort` has none of its own), and it cannot be switched off. Proving
  the user's contract on Leng covers the inliner instead of trusting it;
  the seq contracts remain summaries where a call stays a call.
- **User contracts.** `vcgen` translates a routine's `requires`/`ensures`
  from the `.s.nif` over the seq spec's variables: a seq parameter is its
  abstract value, `xs<i>` on entry and `ys<i>` on exit. nimony splits a
  routine with a `requires` into a checking wrapper and its body; both are
  proven.
- **User loop invariants** are matched to Leng's loops by source position.
  An invariant holds where the source evaluates the guard: in Leng that is
  before the statements at the end of the body that recompute what
  `continue C` reads (`s.len` is hoisted), or at the `continue` of a loop
  that leaves by jumps (`while j > 0 and s[j-1] > s[j]`). The first
  iteration runs from the entry state to that point; one arbitrary
  iteration runs from there with arbitrary locals and arbitrary
  representations of the seqs the loop may change; what leaves the loop
  goes on after it. Any such point is sound, since the invariant is checked
  where it is assumed; this one makes the user's invariants suffice.
  Havocking once from the entry state instead of at each path of the first
  iteration keeps nested loops linear (the other way ran out of memory).
- **What Leng adds.** Until nim-lang/nimony#3692 (filed as #3687), an
  `old(s)` in an invariant made Leng copy `s` at run time, in every
  iteration, and free the copy; the copies were checked like any other
  code. Generic instances are inlined wherever they land (`len` for
  `seq[int]` in leanspec's module).
- **Status.** `examples/isort.nim` is proven on Leng (177 obligations,
  under a second; 23K and 45 s with the copies), and its mutants fail
  there too; so do the mutants of
  `examples/leng/contracts.nim`. The engine (untrusted) gained a fix: a
  `!=` split whose equal case is impossible for another reason than
  congruence no longer gives up.
- **Next.** Calls between user routines by their contracts (now they are
  inlined, so recursion is out of reach), `result` in invariants, `string`.

**M5: bits.** SAT + bit-blasting with DRAT certificates. `cast`, shifts,
masks, fixed-width overflow behaviour.

**M6: concurrency.** Ownership transfer via channels and moves into threads as
ordinary separation logic. `.sync` state with invariants. Bounded
interleaving exploration over Leng code. Demonstration: rediscover the leak in
tlanif's `atomicarc_bug.nif` directly from the destructor's code, with no
hand-written model.

**M7: bootstrap**, in stages:

1. profnif's checker proves itself memory-safe and panic-free. It reads
   untrusted NIF, so this closes an attack surface.
2. The semantics are differentially tested against both backends (ongoing
   from M4).
3. The checker's rules get soundness lemmas against the semantics, checked by
   profnif (circular) and exported once to Lean (independent).
4. The checker binary is built with the C backend and the native backend.
   Both must give identical verdicts on a certificate corpus
   (diverse double compilation), and its own compilation is translation
   validated.

Until stage 3, the documentation says plainly: the checker is not proven
sound.

## Rough size

Only a sanity check, not a target.

| Area | Lines |
|---|---|
| frontend + executor | 3K |
| symbolic heap | 4K |
| LIA | 2.5K |
| SAT + bit-blasting | 2K |
| EUF + instantiation | 2K |
| theory combination | 1K |
| translation validation | 2K |
| interleaving exploration | 1.5K |
| CLI, budgets, diagnostics | 1K |
| checker | 2–3K |

## Risks

- **The semantics doesn't match the backends.** Differential testing is
  ongoing work, not a one-off step.
- **Validation couples profnif to pass internals.** Without hints, the
  coupling is to the shape of each pass's output: a new lowering in the
  destroyer or duplifier shows up as a validation failure until profnif
  learns to erase it. That fails safe, and the test suite catches it before
  users do. Hints, where used, are untrusted, and validation failures name
  the pass and the hint.
- **Quantifier instantiation does not saturate.** Budgets and trigger hints as
  custom pragmas. Lemma calls as the escape hatch.
- **Separation-logic automation is hard.** Keep the islands small, start
  without magic wands, and let users supply fold/unfold hints.
- **Scope creep.** M2 is the result that matters most. M4–M7 are allowed to
  slip.

## Open questions

- Is "moved" part of a type's abstract value (`Option`-like) or only of its
  representation?
- Which Leng behaviours become defined, which stay obligations (uninitialized
  reads, pointer arithmetic outside an allocation)?
- In total-correctness mode, are calls to unverified stdlib routines errors,
  or allowed through an unchecked `{.terminates.}` claim?
- Coroutines across modules: the scheduler and foreign continuations need an
  environment model, probably at the bundle step.
- Which ISA first for M7-level validation of the native backend?
- Node references: `(node SYM INT)` preorder indices are unambiguous because
  each hint file names the hashes of its input and output, but a pass that
  builds its output as a token stream has to count nodes to emit them. Should
  passes instead stamp stable ids on nodes, as a NIF attribute that later
  passes preserve?
- Does the obligation generator for the byte semantics share code with the
  one for the value semantics, or are they two small separate trusted pieces?
