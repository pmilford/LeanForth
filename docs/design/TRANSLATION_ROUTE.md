# The translation route: Lean line -> LeanForth line -> kernel -> IL -> Forth (design, 2026-12-18)

Status: designed; nothing built. The owner asked the coordinating architect to review and approve the
architecture (2026-12-18); approved the same evening with the amendments below. The owner chose seed I (section 2a) the
same evening, with the process for a new Lean version to be documented (a seed page in the development documentation, written with part P2). Notes under `.claude/work/` are the
project's untracked working notes.

**Amendments of the review.**

1. Gforth's capacity is tested in slice S1, not later: P2 compiles every IR body of Init, Std and Lean
   (381,548) and reports dictionary size, compile time, the largest count of locals in one body and the
   return-stack depth of a deep call. If Gforth cannot hold it, the design changes before anything else is built.
2. Names of the runtime word set follow one rule, so that P1 and P2 are written in parallel: Lean's C name
   without `lean_` and with `-` for `_` (`lean_nat_add` is `nat-add`), and the experiment's names where they exist.
3. The owner's line-for-line LeanForth text is slice S3; S2 runs Lean's elaborator on the Forth parser's trees
   first because the text needs the elaborator to mean anything. S3 is not optional.
4. Two implementers at a time; an agent runs focused tests and commits, the coordinator runs the tier.

## 0. For the owner (plain language)

1. **What it is.** A Forth program (today's parser `src/syntax`, extended) writes one LeanForth line per Lean command.
   LeanForth runs each line: Lean's own elaborator and tactics (Lean programs compiled to Lean's 26-form intermediate
   language, the IL, then to Forth words) make a term; the kernel checks it; a definition becomes a Forth word; a
   notation line adds a LeanForth word and a grammar rule. No tactic is hand-ported.
2. **Why Mathlib needs nothing more.** You are right: once Lean's vocabulary (its runtime, elaborator, tactic framework,
   compiler) runs as Forth words, Mathlib is more words on top, as a large Forth program runs once its vocabulary
   exists. What takes long is machine time, not missing features: Mathlib is 2.3 M lines; Lean needs E 2-4 CPU hours to
   check it natively; LeanForth E 3-13 times that (10-50 CPU hours, 1-6 hours on 10 threads), once per Mathlib version.
3. **Does Lean interpret Mathlib?** Partly: Mathlib's own tactic code runs in Lean's IR interpreter, but all it calls in
   Lean (elaborator, `simp`, type classes, kernel) is native. M: "interpretation" is 192 ms of 1.38 s and 561 ms of
   4.47 s CPU on two Mathlib files (14%, 13%, an upper bound).
4. **Faster than Lean?** Not at first: LeanForth runs everything as Forth, and Lean-optimised code ran at 2.4-14 times
   native Lean (M). On the interpreted part LeanForth is 4-26 times faster than Lean's interpreter (M). To beat Lean,
   hot runtime words go to assembler or C later: each is one named word (about 670 names), replaceable without touching
   translated code.
5. **The translator mostly exists.** The Forth parser (1,718 lines) already gives Lean's exact tree for all 9,089 Init
   commands. Missing: grammar rules added mid-file, `$x` quotations, the lossless print and read of a line (about 2,200
   lines with the driver). The converter's other 990 lines resolve names, which Lean's elaborator now does itself.
6. **Seed: recommended I** (section 2a): start Lean's vocabulary once from the IL pinned Lean already stores, then let
   LeanForth's own (translated) compiler rebuild everything; nothing of Lean's compiler output is shipped.
7. **Trust does not change.** All of it is untrusted; only the kernel accepts a proof, through today's export-record path.
   **Size** E 12,450 new Forth lines in six parts of 1,250-2,700 lines, three rounds of two implementers.

## 1. The pipeline, one example through every stage

    def double (n : Nat) : Nat := n + n
    notation:65 a " ⊞ " b:66 => double a + b
    theorem box_eq (a b : Nat) : a ⊞ b = 2 * a + b := by rw [double, Nat.two_mul]

**Stage 1, Forth parser -> Lean's syntax tree** (M, `bin/leanforth parse --all` today; abridged):

    node Lean.Parser.Command.theorem
      atom "theorem" @36   node Lean.Parser.Command.declId  ident "box_eq" @44
      node Lean.Parser.Command.declSig  node Lean.Parser.Term.explicitBinder  ( [a b] [: Nat] )
        node Lean.Parser.Term.typeSpec  node «term_=_» ( node «term_⊞_» (a, " ⊞ ", b), "=", «term_+_» ... )
      node Lean.Parser.Command.declValSimple ":="  node Lean.Parser.Term.byTactic "by"
        node Lean.Parser.Tactic.rwSeq "rw" optConfig  rwRuleSeq "[" rwRule double "," rwRule Nat.two_mul "]"

Today the parser stops at the notation line (PARSE.md exit 2, "a command that declares syntax"); new, the line is
parsed, run (stage 4), and its result extends the grammar before the next line is read.

**Stage 2, tree -> one LeanForth line** (proposed lossless form, postfix as today's LeanForth):

    def double  Nat explicit: n  Nat  :=  n n +
    notation:65  a " ⊞ " b:66  =>  a double b +
    theorem box_eq  Nat explicit:[ a b ]  a b ⊞ 2 a * b + =  :=  by-rw[ ' double ' Nat.two_mul ]

Each syntax kind is one word that builds its node from the children on the stack (`+` builds `«term_+_»`, `⊞` builds
`«term_⊞_»`); atoms the grammar fixes (`(`, `:=`, `by`) are implied; groups the tree keeps (`(a b : Nat)` is one
binder of two names) get brackets; positions go into a side map.

**Stage 3, reading the line -> the same tree.** Forth's interpreter runs the line with only LeanForth's word lists in
the search order (today's `src/author/runner.fs` mechanism) and leaves a Lean `Syntax` object in the runtime's layout.
Test: tree(Lean source) = read(print(tree)) for every command.

**Stage 4, Lean's elaborator, running as Forth words.** The notation line (`Lean/Elab/Notation.lean`) adds this parser
(M, `#print «term_⊞_»`), a `macro_rules` entry (`a ⊞ b` => `double a + b`) and an unexpander:

    ParserDescr.trailingNode `«term_⊞_» 65 0 (ParserDescr.binary `andthen (ParserDescr.symbol " ⊞ ") (ParserDescr.cat `term 66))

That is already the syntax data's tree form (`["trailingNode","«term_⊞_»",65,0,["andthen",["symbolNoAntiquot"," ⊞ "],
["categoryParser","term",66]]]`): the Forth parser adds it to its trailing table and " ⊞ " to its tokens, and the word
`⊞` is defined in the same step. The theorem elaborates `a ⊞ b` by the macro and `rw` by `Lean.Elab.Tactic.Rewrite`,
which makes `double.eq_1` on demand. Result (M, `#print box_eq`):

    fun a b => Eq.mpr (id (congrArg (fun _a => _a + b = 2 * a + b) (double.eq_1 a)))
                 (Eq.mpr (id (congrArg (fun _a => a + a + b = _a + b) (Nat.two_mul a))) (Eq.refl (a + a + b)))

**Stage 5, kernel.** `double`, `double.eq_1`, `box_eq` go as export records into today's importer stage and the
unchanged kernel (the path of `bin/leanforth check FILE.lf`: `src/author/export.fs`, `src/cli/check-lf.fs`); verdict and
statement are printed from the kernel's side and, for Lean input, compared with pinned Lean's.

**Stage 6, `double` -> IL** by Lean's compiler running in LeanForth (M, pinned Lean's `trace.compiler.ir.result`):

    def double (x_1 : @& tobj) : tobj := let x_2 : tobj := Nat.add x_1 x_1; ret x_2
    def double._boxed (x_1 : tobj) : tobj := let x_2 : tobj := double x_1; dec x_1; ret x_2

**Stage 7, IL -> Forth words** (the experiment's rules R1-R17, simplified; `@&` = borrowed, no count change):

    : double         {: x_1 -- x_2 :}  x_1 x_1 nat-add ;
    : double._boxed  {: x_1 -- x_2 :}  x_1 double  x_1 dec ;

**Stage 8, run.** `bin/leanforth run Ex.lf double 21` prints `42`; the theorem is erased; the notation lives on as a
grammar rule and a word.

## 2. Problems, honestly, with mitigation and measure

**a. The seed: how Lean's vocabulary runs the first time.** Two candidates, compared on merits:

| | (B) kernel terms + attribute table, compiled by a Forth seed compiler | (I) the IR pinned Lean stores for Init+Std+Lean, used once |
| --- | --- | --- |
| Pinned-Lean output used once | elaborated terms (export) + attributes | the same terms (the kernel needs them) + stored IR (Init 19 MB, Std 27 MB, Lean 298 MB of `.ir`, study M), dumped by a development-only Lean script into LeanForth's own data file |
| Forth lines before the first Lean function runs | runtime 2,650 + IL and emitter 1,350 + seed compiler 3,400 = **7,400** | runtime 2,650 + IR reader, IL and emitter 1,950 = **4,600** |
| Speed of the first run | unspecialised: a `MetaM` bind crosses five monad layers (ReaderT, StateRefT, ReaderT, StateRefT, EIO), each a dictionary projection, closure and `apply`; E 5-20 times slower than optimised code | Lean's optimised code (55 LCNF pass runs, R: `LCNF/Passes.lean`): the experiment's 2.4-14 times native |
| Trusted | nothing (seed, compiler, runtime all untrusted) | nothing (same) |
| Self-hosting test | seed code differs from Lean's by design: only behaviour compares (outputs, re-elaborated terms) until the translated compiler takes over, then the IR comparison of column I | the translated compiler (from the seed IR) recompiles all 381,548 bodies from kernel terms; result = seed IR, then stage 2 = stage 3 |
| Lean output in the product | none after the takeover | none: the shipped image is built by LeanForth's compiler compiled by itself; the seed IR is a development input and oracle, as the export is |

Is I's comparison really exact? Lean's compiler is a deterministic function of the environment, the options and the
order of declarations; LeanForth's run is exact when it feeds the same inputs: each module's declarations in Lean's
order (from the dump), the same `set_option compiler.*`, the imported modules' LCNF data computed in module order,
bit-exact hashes (2e) and no address-dependent iteration. Any difference is a bug or a named input difference; a
comparison with auxiliary names renumbered (`_lambda_N`, `_closed_N`, `_spec_N`) is the fallback measure.
**Recommendation: I.** It removes 3,400 lines and the seed's own correctness risk (erasure, matchers, layout) from the
critical path, runs the elaborator at full speed from the start, and gives an exact acceptance test; B's seed is thrown
away after bootstrap anyway. Recursion, checked for B (M, appendix A): in `import Lean`, 1,116 structural definitions
(value uses `brecOn`) have an `_unsafe_rec` twin with direct recursion but one, 80 well-founded (`WellFounded.fix`) but
one (`WellFounded.extrinsicFix` itself, and one private `doRealize`), 1,660 partial definitions likewise; 3,039 twins
in all (the study's 1,118 undercounted). So B would compile twins and never `brecOn`; I does not need them.

**b. Macros and elaborators need Lean's exact tree.** They match `Syntax` objects. Today's text is not lossless (the
converter expands notations itself, `a == b` as `a b BEq.beq`, CONVERT.md), and Lean's macros must now do that. Rules:
(1) the line is a postfix form of the tree, one word per syntax kind, generated from the grammar; (2) reading rebuilds
the tree; (3) positions come from a side map, so messages show Lean's line and column; (4) a syntax-declaring command
(Init 749, Mathlib 2,060 in 932 files, study M) is elaborated by Lean's code and the resulting `ParserDescr` is adapted
to the Forth parser's tree and added to its tables (as `Lean/Parser/Extension.lean` does), with the new kind's word;
(5) parsers that are Lean functions, not descriptors (`leading_parser`/`ParserFn`, 9 Mathlib files, M), run as compiled
code on a Lean `ParserState` through one primitive; (6) antiquotations and interpolated strings are added generically.
Measure: the round trip on all 9,089 Init commands, then on Mathlib's files.

**c. What is C in Lean.** A Mathlib tactic session reaches 810 C names (study M): 427 lean.h (256 integer arithmetic),
144 runtime, 21 kernel, 103 library (92 LLVM, omitted), about 49 libm, 66 Lean exports. They become the runtime word set
(section 4). About 32 are algorithms Lean keeps in C++ (kernel add_decl, whnf, isDefEq; instantiate, abstract,
loose-variable tests, replace/find caches; `instantiate_mvars.cpp` 884 lines; `expr_lt.cpp` 200; levels; constructions;
eval_const): fast paths over runtime objects, each with a pinned-Lean differential test; today's `src/front` words for
them work on the term store, so they guide but do not carry over. `Task.spawn` runs at once until part P6, then on the
job pool (`lib/task.fs`) with atomic counts. IO through Forth's file words; processes and network give IO errors.
Bignums: `lib/bignum.fs`, `lib/bigint.fs` (no GMP, owner OQ-6) inside counted objects.

**d. partial, unsafe, implemented_by, extern.** With seed I they are already in the IR; the translated compiler treats
them as Lean does (twins of 2a; `implemented_by` 189 and `extern` 268, study M). Unsafe definitions never enter a
theorem (the kernel refuses them); `implemented_by` code may differ from the kernel's definition, as in Lean, and
nothing trusts it (`decide` reduces the kernel's definition; `Lean.ofReduceBool` refused). `[init]` (529) and the 743
builtin registrations (parsers, elaborators, delaborators, simprocs, M) run at module load; without them there are no
tables. Risk: the export must carry private, partial and unsafe declarations; P2 counts them.

**e. Bit-exact hashes and orderings.** `Name.hash` (computed field, Init/Prelude.lean:4887), `String.hash` (extern,
MurmurHash64A, :4829), `mixHash` (:4820), `Expr` data (Lean/Expr.lean:471), `Level` data (Lean/Level.lean:98) fix
hash-map order, `Expr.quickLt`, discrimination-tree and instance order. They are runtime words or Lean code over them,
tested against pinned Lean (`#eval hash`; `Expr.hash` of every expression of Init's export). `ptrAddrUnsafe` has 20 uses
in Lean's source and `PtrSet`/`PtrMap` 10 files (M): output differs only where a pointer-keyed table is iterated into a
result; each use is checked in P4; allocation is deterministic, so runs repeat.

**f. Memory and load time.** Lean: `.olean` 0.35 GB (toolchain) and 1.88 GB (Mathlib and packages), mapped (M); one
Mathlib file at one thread 842-958 MB (M); `import Mathlib.Tactic` 3.6 GB (study M); native code 231 MB (M); import
0.5-0.9 s (M). LeanForth E: 300-600 MB of compiled words for 6.3 M IR statements; objects about the `.olean` size; a
Gforth image for Init+Std+Lean and module files for Mathlib, E 5-30 s to load all of Mathlib. Mitigation: one long
process elaborates many files in dependency order; lazy module loading. Measure: P3 (image), P6 (memory per file).

**g. A wrong result inside about 620,000 translated lines** (Init 213,736, Std 197,131, Lean's Elab, Meta, Parser,
Compiler 209,757; M). Oracles at every stage: pinned Lean's trees, terms, IR and `#eval` values. Lean's trace options are
translated code too: `set_option trace.Meta.isDefEq true` prints in both, and the first differing line of the two traces
locates the fault. A harness calls any function in both with the same arguments; a checking variant of the runtime word
set (tags, counts, bounds, poisoned frees) runs behind the same names; Lean's IR checker (`IR/Checker.lean`) runs on all IL.

**h. Heartbeats.** `maxHeartbeats` counts small allocations (runtime/mimalloc.cpp:39-41); a tactic near its limit passes
or fails by the count. LeanForth's allocator counts the same objects, which matches when the IL is Lean's (with seed I
from the first run). Measure: `IO.getNumHeartbeats` per command against pinned Lean. **i.** Once per Lean version a
developer runs pinned Lean to dump the export, the IR and the attribute data; users never need Lean.

## 3. Algorithms chosen from the start, with Lean's own choice

| Topic | Lean 4.35.0 | LeanForth | Reason |
| --- | --- | --- | --- |
| Layout, tags, scalars | 8-byte header: rc int32, size 16 bits, field count 8, tag 8 (lean.h:162-165); tags to 243, closure 245, array 246; scalars `n*2+1` | the same bits in one cell, same tags, same boxing; object fields, then usize, then scalar fields | IR offsets (`sset`/`uset`) and heartbeats unchanged; a C word can use lean.h's layout |
| Allocation | mimalloc small heaps to 4,096 bytes per thread, a heartbeat each | per-task free lists of 8-byte size classes to 4,096, 16 MB chunks, `ALLOCATE` above | constant time, Lean's counts |
| Reference counts | `isShared` gates in-place update; negative = shared between threads (atomic); 0 = persistent; frees by worklist | the same; loaded modules persistent; atomic counts in P6 | `Array.push`/`set` stay linear; counts cost 20% (M: tree 255 vs 207 ms without) |
| Closures | fun, arity, fixed count, fixed args; `lean_apply_1..16`, `apply_n`; `_boxed` wrappers | the same with the boxed wrapper's xt; `apply-1`..`apply-16`, `apply-n` | exact-arity fast path; timed in P2 |
| Arrays, strings | size, capacity, data, doubling; strings UTF-8 + NUL, length in code points, byte positions | the same; `RESIZE`; `lib/bytes.fs` UTF-8 | `String.Pos` is a byte offset |
| Bignums | GMP | `lib/bignum.fs` (Karatsuba from 48 limbs, Knuth D, Lehmer gcd), `lib/bigint.fs` | owner OQ-6; tested against pinned Lean |
| Join points, tail calls | C labels, `goto`; self tail call -> `goto _start` (EmitC) | forward branches in one colon definition; self tail call -> `BEGIN ... AGAIN`; others real calls, large return stack | M: tree 680 -> 640 ms, collatz 440 -> 316 ms |
| Execution | native C for core; IR interpreter for Mathlib and same-file code | always compiled to Forth words by `compile,` (no source text), same-file code at once | M: 4-26 times Lean's interpreter |
| Small operations, locals | the C compiler inlines lean.h; registers | each runtime word called or compiled in place (Gforth 1.0's `set-optimizer`: `src/lib/macro.fs`, and `src/rt/words.fs`) by one table; Forth-2012 locals first, stack scheduling later in the emitter only | M: inlining halved the tree (637 -> 295 ms); fusing and hand code 1.2-2.5 times more |
| Image | `.olean` regions mapped; native code in a shared library | Gforth image of the dictionary (words and persistent objects); module files on `lib/sections.fs` | measured in P3, P6 |

## 4. The runtime word set: the replaceable boundary

One word list, `lf-rt`: about 670 names, about 225 written by hand, the rest generated from tables (fixed-width integers
256, floats 100, stubs 30); groups in appendix C (Lean's counterpart: 810 C names reached). Emitted code calls only
`lf-rt` words, compiled Lean functions, its locals and Forth's control words; a check over the emitter's output enforces
it. Each word has a reference Forth definition (kept for tests), an optional inline form and later an assembler (`code`)
or C version; a differential test runs each fast form against its reference on random values. Replacing a word changes
no IL and no translated text. The 32 fast paths of 2c are outside `lf-rt`: they implement Lean functions under Lean's
extern names.

**One compiled program a process** (decided 2026-12-19, review M4 of part P2). Compiled code is a process image, as
Lean's own native code is: the word lists `lean-code`, `lean-decls` and `lf-rt-missing`, each function's information
record, the not-yet words' counters and the constants' cells are written while the seeds load, by one task, before any
run. `run` then seals the program (`decls.fs`'s `lean-code-seal`): from then on the emitter refuses every declaration
(outcome invalid), so the program is read-only, and runs on several tasks at once may share it; only a run's own
objects, in the runtime's heap, change. A second program in the same process is a second process.

## 5. Reuse, and libraries no longer loaded

| Part (lines, M) | Fate | Notes |
| --- | --- | --- |
| `src/kernel` 16,786, `src/core` 8,206 | kept as is | the trusted checker |
| `src/import` 6,437 | kept | export reader, feed, stage 5's path |
| `src/lib` 9,831 | kept, extended | used: `bignum`, `bigint`, `bytes`, `slab`, `htab`, `memo`, `frame`, `prefix-table`, `sections`, `task`, `xt-table`, `outcome`, `context`; new general `lib/hash64.fs` (MurmurHash64A, mixHash) |
| `src/syntax` 1,718 | kept, extended | grammar extension, antiquotations, `Syntax` objects |
| `src/author` 3,215 | kept, extended | the line reader becomes the tree builder; `export.fs` (374) is the kernel path |
| `src/convert` 1,791 | mostly superseded | name resolution (`convert.fs`, `implicit.fs`, `dot.fs`, `named.fs`, about 990) is the elaborator's job; `forms.fs` (552) becomes rows generated from the grammar; `command.fs` (248) kept in part |
| `src/front` 41,166 | retired once S2 reaches today's Init measures | its tests and pinned-Lean harnesses become acceptance tests; `front/data-file.fs` (188) kept; its LeanForth-specific libraries (tactic, simp, elaborator, `num/`, `omega/`) go with it |
| `src/present` 5,006 | kept for the kernel's side | Lean-notation messages come from Lean's translated pretty printer |
| `src/program` 2,849, `src/cli` 5,168 | unchanged; extended | program track's IR 0.1 (question 9); `run`, `build`, `elab` |

Libraries the new code does not load (M, `require` graph): only `lib/runs.fs` (211, the front end's local contexts) and
`lib/intlist.fs` (290, omega) are loaded by `src/front` alone; every other library is loaded by the kernel, importer,
parser or command line, which stay. Proposal: move those two, with their tests, to a tracked `otherlibraries/` when
`src/front` retires. New folders: `src/rt/` (on `lib/` only), `src/il/` (on `rt/`), `src/env/`, `src/bridge/`.

## 6. Parts and slices, on the critical path

The translator is not needed until the vocabulary runs: Lean's elaborator first runs on trees the existing Forth parser
already makes, so the lossless text and mid-file grammar come third. Six parts of 1,250-2,700 lines (E, word groups;
basis: the experiment's `rt.fs`, 79 lines for objects, counts and small Nat; Lean's sizes; LeanForth's density), two
implementers at a time, one review per part:

| Round | Part (lines E) | Word groups |
| --- | --- | --- |
| 1 | **P1 runtime `src/rt/`** (2,650) | objects, allocation, heartbeat 450; counts 120; closures 250; arrays 350; strings 450; Nat/Int 400; fixed-width and float tables with generator 300; thunks, references, IO, panic, synchronous tasks 250; `lib/hash64.fs` 80 |
| 1 | **P2 IL `src/il/`** (1,950) | IR data-file reader 350 (and a development-only Lean dumper); IL objects 200; emitter (26 forms, locals, case, join points, tail loops, boxed wrappers, call/inline table) 1,000; module order and `[init]` 250; `run` command and printing by `Repr`/`ToString` 150 |
| 2 | **P3 environment `src/env/`** (1,700) | module files and image 700; extension entries and `[init]` at import 300; IO for elaborator and compiler 300; `evalConst` and compile-on-define 150; driver 250 |
| 2 | **P4 kernel bridge `src/bridge/`** (2,700) | export records out and results back 900; kernel externs (`lean_add_decl`, `Kernel.whnf`/`isDefEq`) 300; fast paths: instantiate family 300, `instantiateMVars` 500, `Expr.lt`/`quickLt` 200, replace/find caches 150, constructions 350 |
| 3 | **P5 translator** (2,200) | `Syntax` objects from the parser 250; antiquotations, interpolated strings 300; grammar extension from `ParserDescr` 300; generated printer 400; reader with run-time notation words 500; source map 150; `elab`/`check` driver and messages 300 |
| 3 | **P6 scale and self-hosting** (1,250) | job-pool tasks and atomic counts 400; lazy loading, memory limits 300; IO stubs 150; heartbeat parity 100; recompile-all and comparison with the seed IR 300 |

Slices (each ends in a user command and a measure against pinned Lean):

- **S1 (P1+P2) `bin/leanforth run --seed lean.ir.dat NAME ARG...`**: any computable function of Init, Std or Lean runs.
  Measures: 200 sampled calls print what pinned Lean's `#eval` prints; six programs (tree insert, collatz, closures by
  `List.map`/`foldl`, arrays by `Array.push`/`qsort`, strings by `splitOn`/`intercalate`/`Nat.repr`, a `StateT`/`ExceptT`
  loop) timed against Lean `-O3` and Lean's interpreter; heartbeats per call.
- **S2 (P3+P4) `bin/leanforth elab FILE.lean`** on files importing Init: Lean's elaborator runs on the Forth parser's
  trees; declarations to the kernel; definitions compiled by Lean's compiler in LeanForth. Measures: section 1's example
  (with the notation through Lean's parser in the vocabulary as a test, until S3); N of 9,089 Init theorems elaborated
  and accepted, terms against the export (the hand route reaches 2,049); seconds against Lean at one thread.
- **S3 (P5) `bin/leanforth convert FILE.lean -o FILE.lf` and `bin/leanforth check FILE.lf`**: the owner's line-for-line
  route with grammar growing mid-file. Measures: the round trip on all Init commands; Init's own files elaborated.
- **S4 (P6) `bin/leanforth elab` on Mathlib files, and `bin/leanforth build`**: Mathlib's tactics from Mathlib's export
  and IR. Measures: N of 8,643 files, seconds and memory against Lean at the same threads; the recompiled IR equal to the
  seed IR (2a); after that the product image contains only LeanForth-compiled code.

Total **about 12,450** hand-written lines (with seed B about 15,500). Work: three rounds, each implement, review, fix;
E 2-3 M tokens a part from the recorded 1.3-1.65 M per tactic slice, about 12-18 M in all; the debugging of 2g against
the oracles dominates and cannot be scheduled in one night.

## 7. The cheap measurement: how much of Lean's time is its interpreter

Run today, one process at a time (appendix A): `lean -j1 -Dprofiler=true` on `Mathlib/Data/Nat/Factorial/Basic.lean` and
`Mathlib/Algebra/Order/Field/Basic.lean`, `LEAN_PATH` on the checkout's build: "interpretation" 192 ms of 1.38 s and
561 ms of 4.47 s user. The oleans exist (read only): 8,643 Mathlib and 406 package files, 1.88 GB, v4.35.0, mathlib4
`56a0058`. Upper bound: the profiler reports exclusive times (library/time_task.cpp:75-80), so native code called from
an interpreted tactic counts as interpretation unless it has its own category (opened at ir_interpreter.cpp:436). Basis
of the 3-13x: per file, (user - interpretation - type checking) x 2.4-14 + interpretation x 0.5 + type checking x 21
gives 4.5-13x and 3.1-12.7x. Next (2 processes, under 10 minutes): 20 files sampled across Mathlib, every category summed.

## 8. Trust, gates and questions

**Trust.** Translator, parser, reader, runtime, seed IR and data, the translated elaborator, tactics and compiler, the
IL, emitter and fast paths are untrusted: a fault makes a proof fail or a term the kernel rejects. Only the kernel
accepts a proof. Declarations reach it as export records through today's importer (no new trusted reader); a direct path
later is an `[import]` gate. The accepted statement is printed from the kernel's store and, for Lean input, compared
with pinned Lean's. The axiom allowlist is unchanged; `Lean.ofReduceBool` and `Lean.trustCompiler` stay refused (so
`native_decide` and `bv_decide` proofs are refused); `addDeclWithoutChecking` and `debug.skipKernelTC` are refused for
theorems; compiled code is never evidence. Gates: no kernel semantics change (no ADR); the owner reverses
OWNER_DECISIONS 2026-11-12 items 6 (no `.lean` input) and 10 (no interpreter of Lean programs); compiler/FFI review when
C or assembler replaces runtime words the program track relies on.

**Questions for the owner**, each with a recommendation:

1. Seed I (pinned Lean's stored IR, once, then rebuilt by LeanForth's own compiler) rather than B? *Yes*: 3,000 fewer
   lines before the first run, full speed at once, an exact self-hosting test, and none of it shipped.
2. One IL, Lean's own IR data type (26 forms), run by one emitter? *Yes*: it compares object for object with pinned IR.
3. LeanForth text as the lossless postfix form of Lean's tree (`a == b` as `a b ==`; groups in brackets; positions in a
   side map)? *Yes*: Lean's macros and elaborators need the exact tree.
4. Memory by Lean's reference counts with in-place update, not a garbage collector? *Yes*: Lean's array and hash-map
   code is linear only with it, and heartbeats depend on the same allocations.
5. Proofs into the kernel as export records through today's importer, a direct path later behind the import gate?
   *Yes*: no new trusted code.
6. Tasks one after another until P6, in parallel afterwards? *Yes*: deterministic first, the same results.
7. Speed-ups as inline macros and assembler `code` words first, C only as a prebuilt library per platform? *Yes*:
   Gforth's C interface compiles C on the user's machine, which breaks "install only Gforth".
8. Retire `src/front` and the converter's name resolution once S2 reaches today's Init measures, keeping their tests,
   and move `lib/runs.fs` and `lib/intlist.fs` to `otherlibraries/` then? *Yes*.
9. Program track: keep IR 0.1 now; later compile verified Lean definitions to Forth words by this route, stating that
   compiled code is not verified by the source proof? *Yes*: both product paths stay visible.

---

## Appendix A. Measurements of 2026-12-18

- Profiler: `cd .tools/mathlib/mathlib4; LEAN_PATH=.lake/build/lib/lean:<each .lake/packages/*/.lake/build/lib/lean>
  lean -j1 -Dprofiler=true -Dprofiler.threshold=100000 FILE`. Factorial/Basic: wall 1.71 s, user 1.38 s, 842 MB;
  interpretation 192 ms, tactic execution 178, type checking 173, typeclass inference 145, elaboration 127, import 496,
  compilation (LCNF base, mono, impure; IR) 7.7, 2.8, 2.0, 0.5 ms. Order/Field/Basic: wall 5.19 s, user 4.47 s, 958 MB;
  interpretation 561, typeclass inference 1,290, tactic execution 487, elaboration 441, simp 315, type checking 224,
  import 875, compilation 31.7, 13.1, 7.1, 1.6 ms.
- Twins: a Lean script (`lean --run`, `importModules #[Lean]`, 6 s, 3.6 GB) over every constant: 3,039 `_unsafe_rec`;
  safe computable non-auxiliary definitions whose value uses `T.brecOn`: 1,116, without twin 1
  (`Lean.Tactic.FunInd.deriveInductionStructural.doRealize`, private); using `WellFounded.fix`: 80, without twin 1
  (`WellFounded.extrinsicFix`); opaque partial definitions with twin: 1,660; noncomputable skipped: 269.
- Example: `lean Ex.lean` (`#print double`, `#print box_eq`, `#print «term_⊞_»`), `trace.compiler.ir.result`;
  `bin/leanforth parse --all --syntax tests/convert/init.syntax.ndjson` on the def and theorem (scratch files).
- Sizes by `wc -l`: `Lean/Compiler` 26,755 (LCNF 20,699 in 83 files, IR 4,064), `Lean/Parser` 7,850, `Lean/Elab` 76,612,
  `Lean/Meta` 98,540, `Init` 213,736, `Std` 197,131; `.olean` sizes by `find -printf %s`; `libleanshared.so` 231 MB; grep
  counts of Mathlib's syntax commands, `leading_parser`/`ParserFn` (9 files), `ptrAddrUnsafe` (20), `PtrSet`/`PtrMap` (10).
- Speed experiment (il-speed-kept/results*.txt, gforth-fast, ms): tree native -O3 96-104, interpreter 2,995-3,032, m1
  (17 rules and the tail loop) 637-652, m2 (inline) 292-296, m3 250-267, without counts 207-213; collatz native 21-22,
  interpreter 8,026-8,529, m1 315-317, m3 113-114; tree3 native 163-166, interpreter 3,107-3,179, m1 732-741, m3 403-404.

## Appendix B. Lean-source notes

- `LCNF/Passes.lean` `builtinPassManager`: 23 base, 10 mono, 8 mono-after-lifting, 14 impure pass runs; counts, boxing,
  borrowing and reset/reuse are LCNF impure passes in 4.35.0 (`ExplicitRC` 704, `ExplicitBoxing` 378, `InferBorrow` 454,
  `ResetReuse` 333); `ToLCNF` 1,039, `Specialize` 568, `Simp/` 2,504, `EmitC` 1,189; IR keeps `Basic.lean` (564, the forms).
- Twins are made by `addAndCompilePartialRec` (Lean/Elab/PreDefinition/Basic.lean:280-295), called for structural
  recursion (Structural/Main.lean:197) and partial definitions (Main.lean:36); the compiler prefers them (LCNF/ToDecl.lean:27).
- Heartbeats: runtime/mimalloc.cpp:39-41. Interpreter category: ir_interpreter.cpp:431-443. Header: lean.h:162-165,
  small objects to 4,096 bytes (:33), `LeanMaxCtorTag` 243 (:101), `LeanClosure` 245 (:103).

## Appendix C. The runtime word set `lf-rt` by group (names / by hand / Lean's counterpart)

values, objects, allocation, persistent objects, heartbeat 20/20 (lean.h objects); reference counts 8/8; closures and
apply 20/6 (`lean_apply_*`); thunks, tasks, ST/IO references 18/18; arrays, byte and float arrays 45/30 (lean.h 35);
strings 55/45 (lean.h 24 + object.cpp); Nat and Int 45/35 (lean.h 31 + slow paths); fixed-width integers, Bool, Char
256/0 (one table; lean.h 256); Float, Float32 100/10 (Gforth floats; lean.h 50 + libm); IO, files, time, environment
60/40; hashes and orderings 8/8 (runtime/hash.cpp); panics, stack checks 6/6; stubs (process, network) 30/0 (libuv).
Total about 670 / 225, against 810 C names reached.

## Appendix D. Open points for the design review

- The export must carry private, partial and unsafe declarations of Lean; the IR dump must keep each module's order.
- Gforth image save and load of a 300-600 MB dictionary on gforth-fast; the return-stack depth deep elaboration needs.
- The exact LeanForth spelling of groups, optional parts and `←` rules (P5 derives it from the grammar).
- The `ParserDescr` adapter (`symbol` vs `symbolNoAntiquot`, antiquotation wrappers) against `scripts/export_syntax.lean`.
