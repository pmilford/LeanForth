# Our own build: LeanForth without anything Lean has built

Design for plan rows 9.4.9d (write module files) and 9.4.9e (build Init, Std and Lean, then Mathlib, from source). 2026-12-22; no code. Reviewed the
same day ([review and answers](../development/design-reviews/2026-12-22-own-build.md)) and corrected here. It comes after all of Mathlib runs; it is written now so that nothing built meanwhile stands in its way.
**Slices 1 and 2 are built and integrated (2026-12-28)**; what came out other than planned is said in each place.
**M** = measured by a run, **R** = read in the source, **E** = estimated. Paths and commands: [How the numbers were measured](#how-the-numbers-were-measured).

## For the owner, in plain words

**Where we are.** `bin/leanforth elab FILE.lean` is a Forth program, but it rests on two things that Lean made. The *seeds* are Lean's own parser,
elaborator and tactics, written in Lean, which the official Lean compiled once to a small intermediate language that we turn into Forth words. The
*module files* are what Lean stores after each library file; an `import` reads them. We want only Lean's *source text* as input.

**It is like metacompiling a Forth.** The old system compiles the source of the new one; the new one compiles the same source again; when the two
results are equal, the old system has left no trace that differs. Here the source is Init, Std and Lean, 2,374 files. Lean's compiler is itself part of
that source, so LeanForth already has it: when `elab` meets a `def`, Lean's compiler runs, as Forth words, and gives the intermediate code.

**What is missing is less than it sounds.**
1. One runtime word that writes a module file. All the rest of the writing is Lean code that we already have.
2. A few things in Lean's first files that our checker refused. `Init/Prelude.lean` stopped at one of them, the command that declares quotients, until 2026-12-30.
3. A run that goes through many files in order, each file using those written before it.
4. Speed: a start that is not paid 2,374 times, and imports checked once (ADR 0025, proposed, on branch `tr-lib1`).

**We can demand equality to the byte.** Pinned Lean, run again on 1103 of Lean's own 2,374 library files with the settings of Lean's own build, wrote exactly the files that Lean's makers ship, every byte (M; the other files are still to be run).
So the test is `cmp`. That is a much stronger test than any we have of `elab`: one wrong word anywhere in our runtime would very likely show.

**What a user gets at the end:** Gforth, LeanForth, the *seeds* (17 MB packed, 231 MB unpacked, M), the source of Lean's libraries and of Mathlib, and one command that builds
and checks them. The seeds stay for ever, as a metacompiled Forth always needs some first kernel image: nothing starts without them. But they are then ours: anyone can make them again from the source with
LeanForth itself and get the same SHA-256. Lean has the same need: its source tree carries 2,544 compiled C files to start from (M).

**What our kernel protects, and what it does not.** No false theorem is accepted, whatever the seeds or module files are. But the kernel does not read Lean text. A bad seed can turn the line `theorem T : A` into
a *true theorem about something else than A*. Against that stand the printed statement, and the bytes being equal to Lean's: that is what byte equality is really worth.

**Cost.** One build of Init, Std and Lean: E 2 to 5 processor hours, about an hour by the clock with four processes, 2 GB of disk and 12 GB of memory (reckoned anew 2026-12-30, section 5; the first estimate was 5 to 25 hours). Mathlib needs no second full run only if its full run already writes our files and *every* one
equals Lean's; what imports a file that differs runs again, at worst everything, E 140 to 195 hours.

**The first step is small:** `elab FILE.lean -o FILE.olean`, about 330 lines of Forth, tested by `cmp` against Lean. Five questions are [at the end](#questions-for-the-owner).

## 1. What a module's files hold

**The files (R).** `Lean.writeModule` (`Lean/Environment.lean:1902`) writes, for a file with a `module` header, `.olean` (what importers see),
`.olean.server` (more, for editors) and `.olean.private` (everything), in one run of the writer, so that a later part points into an earlier one; then
`.ir.sig` and `.ir` (`mkIRData`, `:1892`). A file without the header gets one `.olean` with everything. `lean -i` adds `.ilean`, a JSON text for editors, and `lean -c` a C file.
**No machine code is in any module file:** the writer refuses closures in this format (`module.cpp`, version 2; version 3 is only for `--incr-save`).

**The contents (R).** Each part is one `ModuleData` (`:109`): the imports, the names and `ConstantInfo`s of the constants, the names of compiled helpers
without a constant, and *entries*: for each registered *environment extension* (a table that Lean's code keeps beside the constants) what it exports.
M, all of Init, Std and Lean (131 extensions have entries):

| | Init | Std | Lean | |
|---|---|---|---|---|
| modules / constants / theorems | 653 / 66,100 / 45,622 | 494 / 51,032 / 34,442 | 1,227 / 91,017 / 9,487 | 2,374 / 208,149 / 89,551 |
| functions in intermediate code (IR) | 38,418 | 39,042 | 305,061 | 382,521 |
| MB: `.olean`, server, private, `.ir` | 96, 12, 258, 18 | 107, 8, 179, 26 | 127, 11, 856, 310 | 2,008 in all |

| What | Extensions, with entries | Where it comes from |
|---|---|---|
| Compiled code | `impureSigExt` 382,521; `monoExt` 290,472; `functionSummariesExt` 129,655; `declMapExt` 102,530; `baseExt` 80,726 | Lean's compiler, at each `def` |
| For later files | `parserExtension` 44,255; `reducibilityCore` 41,830; `simpExtension` 20,860; `grindExt` 10,498; `instanceExtension` 9,830 | attributes and commands |
| For people and editors | `declRangeExt` 101,279; `docStringExt` 20,832; lint messages | the source text |
| Bookkeeping | `exportedAxiomsExt` 153,142; `privateConstKindsExt` 85,760; `modPkgExt` 1 a module | the elaborator |

**What `elab` has when a file ends: all of it (R).** The entries are values in the final environment, which `elab` keeps (`final!`, `src/cli/elab.fs`).
`elab` calls Lean's own `Lean.Elab.runFrontend` and passes "none" for the name of the module file (`front-end`, same file). With a name,
`Lean/Elab/Frontend.lean:386-389` collects the lint messages and calls `writeModule` itself. So **we do not gather anything; we pass a name.**

**What was missing (R; written 2026-12-27, slice 1):** the runtime word `compacted-region-save` (`lean_compacted_region_save`, `module.cpp`; `compact.cpp`); the *package name*, which Lake passes
and which is stored (`modPkgExt`); and the options of a file's package, which `-D` can give already.
One trap: `runFrontend` writes *before* our verdict. So the word keeps the parts of `-o`'s file in memory (`saves-held!`, `src/rt/region-write.fs`), and `elab` writes them once every verdict is known, only when the status is 0 (or 7, with `--compare`). (Status 0 includes a constant marked NOT PROVED, which rests on `sorry` or another axiom: Lean writes such files too, and the mark is made again at each check.)
The other trap: Lean writes nothing if the file has an error (`:382`), and neither may we.

## 2. From a `def` to the seeds

**Lean's compiler runs already (R, M).** `compiler.postponeCompile` is false by default (`Lean/Compiler/Options.lean:44`), so each `def` goes
through all passes, down to the reference counts, and its IR lands in `declMapExt`. `src/il/program.fs` takes it from there when `#eval` or a macro runs it.
M: a file of 45 lines (a tree, a loop, a state monad, a structure with small fields and derived instances) with `trace.compiler.ir.result` on prints
602 lines of IR and messages in `elab` and in pinned Lean, and the two texts are the same, byte for byte. (One derived instance of the probe fails, with the same message in both.)

**From IR to seeds nothing new is needed (R).** `scripts/dump_ir.lean` makes the seeds. It reads module files only: `getModuleIREntries` (the `.ir` files), and from
`.olean` the attributes `export`, `init`, `implemented_by` and `extern`, the signatures, and the source positions, which give the order of declarations.
When our module files have the bytes of Lean's, the dump of ours is the dump of Lean's. The dumper is a Lean program, so LeanForth can run it; no user needs Lean for it.

**C and C++ without Lean source (R).** These stay hand-written in Forth for ever, and no build from source replaces them:

| Lean's C++ | Lines | Ours |
|---|---|---|
| `lean.h` (3,590 lines): what compiled code calls for every object | | `src/rt/` |
| `runtime/`: objects, big numbers, strings, tasks, IO, hashes (and `uv/`, network and timers, 3,587, not wanted: E, no library file runs it while it is built) | 10,836 | `src/rt/`; **missing: the writer half of `compact.cpp` (688), `sharecommon.cpp` (478)** |
| `kernel/`: the checker; `util/`: the driver `lean`, options | 5,753; 1,577 | `src/kernel/`, `src/bridge/`; `src/cli/elab.fs` |
| `library/`: `ir_interpreter.cpp`, `instantiate_mvars.cpp`, `module.cpp`, `mk_cases_on`, order of expressions | 6,911 | `src/il/program.fs`, `src/bridge/`, `src/rt/region.fs` |

Not needed: LLVM (82 functions); the SAT solver `cadical`, a program that `bv_decide` starts (no library file nor Mathlib uses it; a user's file that does is refused, status 2). Facts of the build (version text, git hash, limits)
are constants in `src/rt/facts.fs`. **This table is the lasting dependence on Lean's developers:** for each new version its changes are read and ported by hand (`SEED.md`, steps 2 and 5).

**What stops the libraries today.** M: `elab` on `Init/Prelude.lean` ends with status 0 since 2026-12-30 (before, it stopped with status 1 at `init_quot`, line 450). `Init/Core.lean`, `Lean/Compiler/LCNF/PullFunDecls.lean` and `Std/Sat/AIG/RefVecOperator/Zip.lean` end with status 0, and all their constants
(1,141, 53 and 59) equal Lean's. `Init/Data/Option/Attach.lean` ended with status 2 at the second gap below (status 0 since 2026-12-25). These four are the only files of the libraries that were tried, besides `Prelude`.

| Gap | Extent | Decision |
|---|---|---|
| `init_quot` (`kind-exc`, `src/bridge/add-decl.fs`) | 1 use, in the first file of all; what follows it in that file passes (M, 2026-12-30) | **closed 2026-12-30**, [ADR 0037](../adr/0037-quotient-in-the-session.md) |
| an `unsafe` constant that uses an imported `unsafe` or `partial` one | 394 constants in 127 files (12 of Init, 4 of Std, 111 of Lean) (M) | **closed 2026-12-25**, [ADR 0027](../adr/0027-unsafe-imports.md); an imported `unsafe inductive` or definition of a `mutual` group, which no file needs but slice 3b's library process does (652 definitions; M, 2026-12-30): closed 2026-12-30, Amendment 1 of ADR 0023 |
| `unsafe inductive`; two rare inductive forms (rows 9.4.9n, o, u) | the first: 4 files (`Lean/Util/FoldConsts.lean:18`, `NumApps`, `NumObjs`, `Lean/LibrarySuggestions/Basic.lean:71`) (R) | **the first closed 2026-12-30**, Amendment 1 of ADR 0023: the four files have status 0 and Lean's bytes. The two rare forms stop no file: two files have metadata in an inductive block, both pass; none has an `imax` result (M, 2026-12-30) |
| `interpreter.prefer_native=false`, and `@[export]` functions run from a module file (`looked-for?`, `?exported` in `src/il/program.fs`) | the option is stored in 20 files of the libraries (section 3); 224 `export` lines | **closed 2026-12-30** (row 9.4.9k): with the option, as Lean's build sets it, only an `extern` and a declaration with an init attribute come from the seeds, all else is compiled from the module files' IR, an `@[export]` one too. Without the option an `@[export]` function is still refused |
| numbers of 2^63 and more that are one object in Lean's memory and several in ours (`ShareCommon`, section 3) | 3 of 113 files tried (`Init/Data/UInt/Basic`, `Bitwise`, `Lemmas`) and the second half of `Init/Prelude` (M, 2026-12-30) | **closed 2026-12-30**: `lean_sharecommon_quick` ported (`src/rt/share.fs`, 105 lines with its comments); all four files have Lean's bytes |
| `native_decide` | 2 `example`s, `Lean/Data/Lsp/LanguageFeatures.lean:472, 503` (R) | nothing: no module file holds them; reported NOT PROVED |
| heartbeat counts that differ (row 9.4.9z) | files near a limit | the counts of Lean |

**What is refused on 2026-12-30 (M).** 113 files, each alone with `-o` and `--compare`: the files named above and in the table, 36 of the 127 that use an imported `unsafe` or `partial` constant, and 66 others at random. 108 end with status 0. The five others are the first row's and the third's.
Of the 108, 13 (all of `Lean/`) pass only without `-D internal.parseQuotWithCurrentStage=true`: with it Lean's own code sets `interpreter.prefer_native=false` (`Lean/Parser/Extension.lean:785`), and `elab` ended with status 5. (Closed the same day with row 9.4.9k.)
The bytes of `.olean`, `.olean.server` and `.olean.private` are Lean's for 103 of the 108; two differ by the stored option, three by sharing (the row on big numbers).
**After slice 3a, the same day (M):** all 113, with the options of Lean's own build and one version of the code, end with status 0 and have Lean's bytes. The other 2,261 files were not tried.

**The quotient, `unsafe` types (2026-12-30).** Decided in [ADR 0037](../adr/0037-quotient-in-the-session.md) and [Amendment 1 of ADR 0023](../adr/0023-relaxed-mode.md#amendment-1-unsafe-inductive-types-and-imported-mutual-groups), both built on 2026-12-30 (branch `tr-own-1`) after the trust review of their texts; the code and the answers to its reviews are reviewed; in the batch of that day. They replace what this section said on 2026-12-22 of both:
the quotient goes into the session as four steps, without a new rule of the kernel; an imported `unsafe` constant is checked in full, type and value ([ADR 0027](../adr/0027-unsafe-imports.md), built 2026-12-25), and not by its type only.

These three changes go through the review gates (Lean's rule read, comparison with Lean, independent review, owner's summary), in one round: slice 3a.

## 3. Rounds, and what "equal" means

**Equal to the byte is the right goal (M).** Pinned Lean 4.35.0 is to build all 2,374 files of Init, Std and Lean again, with the options of Lean's own build (last section). **Done so far: 1103, and all six files of each equal the shipped ones; none differs.** *(2026-12-31: one of the others does, `Lean.Elab.App`: the shipped files were compiled by a stage-0 Lean, which takes any constant for the name of a syntax. The cause is shown and both forms are reproduced: [OWN_SEEDS.md](OWN_SEEDS.md), section 3.)*
They are 1090 in a random order and the 20 files that store their options (table below; one is in both). The 47 built before without those options were equal too. At 1.6 s of processor time a file the whole takes about an hour of it; it is slice 0 until it is finished.
The 11 files of Mathlib tried are equal too, and Init's 3,265 files read and saved again.

What did change the bytes, or could:

| Cause | Seen or read | What we do |
|---|---|---|
| the package name | M: without `"package": "mathlib"` four of the six files differ; for Init, Std and Lean any name makes them differ | `--package NAME` |
| the options of the build | M: a check that documentation defers stores *all options in effect* (`Lean/DocString/DeferredCheck.lean:55`): 79 entries in 20 files (16 Init, 3 Std, 1 Lean). `Init/Control/MonadAttach` differs without the options of Lean's own build and is equal with them | the exact settings of each package (section 6) |
| the path given for the source file | R: a lint message stores it (`Lean/Linter/PersistentLintLog.lean:83`); no shipped file has one | run from the package's folder, path below it |
| `Elab.async` false | M: the three `.olean` parts differ | keep Lean's default (on) |
| addresses | R: none is stored. The base address is a hash of the module's name (`module.cpp`), so all pointers are the same on every machine | `region-base` has it |
| order of objects | R: children before parents, by an explicit stack (`compact.cpp`) | the same walk |
| sharing | R: two objects of equal content are written once, *except* big numbers (2^63 and above), references, and what holds them: those are single only when they are one object in memory (`insert_mpz` calls `save`, not `save_max_sharing`) | the same rule. It makes *memory* sharing visible, and our `sharecommon-quick` gives its argument back unchanged, though Lean calls it for every definition (`Lean/Elab/PreDefinition/Basic.lean:330`) and for metavariables (`Lean/MetavarContext.lean:675`): the likeliest difference. **Ported 2026-12-30** (`src/rt/share.fs`), with one rule that shows in the bytes: `lean_sharecommon_eq` compares sizes, and a big number of a module file has another size in its header than one of the heap, so the two stay two objects (`USize.size_le`). `ShareCommon.State.shareCommon`, which of Lean's own code only `bv_decide` calls (`Lean/Meta/Tactic/BVDecide/Prover/Basic.lean:77`), is still the identity (plan 9.4.9zm) |
| hash tables' order | R: Lean's hashes, which `src/lib/hash64.fs` computes bit for bit | nothing |
| tables keyed by address | R: 15 files of `Lean/` name `ptrAddrUnsafe`, many of them for `grind` | if a proof term ever depends on it, a named exception |
| order in which tasks run | R: could move numbers of helper names; M: not with 1 thread against many | nothing, watch |
| version text and git hash in the header | R: Lean refuses a file with another hash (`module.cpp:492`) | keep Lean's |

**So "equal" is:** the same bytes, for `.olean`, `.olean.server`, `.olean.private`, `.ir.sig`, `.ir`, and for the seeds. When bytes differ, a second tool says *what* differs (which extension, which constant, only sharing or contents). A difference is a defect until it is explained; an explained one goes on a list with its reason, and then "equal in content" is asked of that file. C files are not made: `EmitC` is for a machine without Forth.

**File by file is already round 1.** If a file, elaborated by us over *Lean's* files, gives Lean's bytes, then over our own files it gives them too, as those are the same bytes. By induction along the imports, a build from our own files gives Lean's files, once each file alone does (for the modules of the list in OWN_SEEDS.md, section 3: once each gives what pinned Lean writes *here*, and the files that import it still give Lean's bytes over that). So the files
can be tested in any order, side by side, before any build driver exists, and the Mathlib survey tests them at no cost. It holds because `elab` gives the same output for the same input, options and paths; slice 2 tests that by running files twice, in one process and in two.

**The rounds.** B(n) = the module files of round n, S(n) = the seeds; S0 = today's seeds.

| Round | Runs on | Gives | Shows |
|---|---|---|---|
| 1 | S0, each file over Lean's files, then in order over B1 only | B1, then S1 dumped from B1 by LeanForth | B1 = Lean's files; S1 = S0, by SHA-256 |
| 2 | S1, where no file of Lean's build can be opened | B2, S2 | the fixpoint, B2 = B1 and S2 = S1; the list of opened files has nothing of Lean's |
| 3, a *test of the compiler*, no proof of independence | S' = the same source compiled with `compiler.extract_closed`, `compiler.reuse` off and another `compiler.small` (`Lean/Compiler/LCNF/ConfigOptions.lean:53-83`) | B3 with normal options | B3 = B1: the result does not hang on the *form* of the code that made it |
| origin, development only | the C of stage 0 in Lean's source archive, built with a C compiler, which builds the libraries; our dumper over those | S0' | S0' = S0: today's seeds come from published source and C text, not from a downloaded program. What it needs installed is asked first |

**A seed that is not the fixpoint of the same source needs `interpreter.prefer_native=false`** (round 3, a changed compiler, the first build of a new version). Else code found *by name* in the seeds replaces the code in the module file (`image-record`, `src/il/program.fs`), and one name can then have another
number or ownership of arguments: a crash, or silently wrong code. Lean's own build sets the option for this reason (`src/CMakeLists.txt:127-130`). In rounds 1 and 2 both codes are the same. So round 3 needs row 9.4.9k, with the `@[export]` functions.

**What a bad seed can still do, and what shows it.** It cannot get a false theorem accepted: the kernel is hand-written and not in the seeds. It can (a) fail; (b) make a true theorem about another statement than the one written, or a definition that is not the text's; (c) print a wrong statement, where Lean's printer prints it. While Lean's
files are at hand, or the SHA-256 list of them, (b) shows as a file whose bytes differ (rounds 1 and 2). A fault that Lean's own published build has too shows in no round, as we would equal it; one that copies itself through the compiler (Thompson) not even in "origin", as stage 0 is its descendant. Against (c) our own printer from the kernel's
terms stays. A user's own file has no Lean file beside it: there the reader relies on the seeds being those that built the libraries equal to Lean's.

**A new version of Lean** is not built from the old one: its source is built by a *stage 0*, compiled C renewed whenever the source uses its own new features (R, `doc/dev/bootstrap.md`). For each version: one dump with the official Lean, the table of section 2 read again and ported, then rounds 1 and 2; question 4.

## 4. Trust

The rule stays: **nothing read from a file is accepted without our kernel.** A module file that LeanForth wrote is no better than a downloaded one. It was written by
the process that ran the file's own code (macros, `#eval`), which can write what it likes.

What a written file is believed for when it is read back:

| Content | Believed for |
|---|---|
| constants | nothing. The kernel checks each one, in this run, before anything rests on it |
| entries (instances, simp sets, parsers), IR | nothing about truth: they steer the elaborator, whose output is checked. No false theorem is accepted; but a wrong notation or instance can change *what a later text means* (section 3, b) |
| the imports | not alone: they must be those of the source's header (ADR 0025 D14), else a file could leave one out |
| "this file was accepted" (the record beside it) | not believed: every constant is checked again in each run (ADR 0025 D13). The record serves one purpose: Lean's code need not run again when all its inputs are the same. A run with `--trust-imports` (ADR 0026, proposed) writes no module file |

**In a build the module file is the message** ([amendment of ADR 0025](../adr/0025-library-checked-once.md#amendment-2026-12-30-a-module-file-written-in-the-run-is-the-message), proposed 2026-12-30, [reviewed for trust](../adr/0025-library-checked-once.md#amendment-2026-12-30-a-module-file-written-in-the-run-is-the-message) the same day). One *library process*, in which no code of any file runs, makes an *elaborating copy* of itself for each file.
1. The copy runs Lean's code on the file, sends the bytes of the module's parts through its pipe with its errors and refusals, and ends. It writes no file.
2. The library process keeps the bytes in memory, takes their SHA-256, and reads the module from them with our reader. (A copy that runs no file's code reads them first, so that a fault of the reader ends that copy and not the build.)
3. It compares the module's imports with the source's header and its names with those of its imports, and the kernel checks every constant of it, once, `unsafe` ones and a theorem's second proof in another module included.
4. It writes the parts to `DIR` from the same bytes, the record last, and only then begins the files that import the module. They get it from the memory they inherit; they cannot read a module from the disk at all.

So there is no second form of the declarations, no second reading, and no gap between "the file we checked" and "the module that later files imported": they are the same bytes in one memory. An `example` and what a file made and dropped are not in the module: they go through the pipe as today and a checking copy judges them.
What cannot happen, and why, is a table in the amendment: a module changed after its check, a record that claims a check nobody made, a module from outside `DIR`, two builds at once, a half-written module.

**When Lean's files are gone,** "the file's constants are Lean's" can no longer be said from the files. A list of the SHA-256 values of Lean's files (2,374 x 5 and Mathlib's 8,624 x 5 lines) still says "every byte is Lean's". It is evidence, not trust: the run works without it.

## 5. Cost

**Measured anew 2026-12-30** (M): `elab --times -o` on 73 of the 113 library files that slice 3a tried, one process at a time, everything checked, nothing kept, the checker as machine code; the machine had other work (load 11 to 17), so processor seconds are used. The table of 2026-12-22 (E 5 to 25 hours) is out of date: Lean's code and the kernel run as machine code since. `Init/Core` took 47 s then and takes 7.8 s now.

| Mean of a file, processor seconds (M) | Init, 34 files | Std, 19 | Lean, 20 | In a build |
|---|---|---|---|---|
| seeds loaded | 2.3 | 2.5 | 2.4 | once |
| imports read | 0.2 | 0.4 | 0.8 | each file |
| Lean's code (parser, elaborator, compiler, writer) | 1.9, at most 14.6 | 2.9, at most 30.5 | 2.5, at most 10.3 | each file |
| first check, imported and own constants | 0.4 | 0.7 | 0.4 | each file |
| **imported constants, second check** | 1.0 | 4.7 | **28.4** | **none: each was checked when its own module was** |
| own constants, second check | 0.3 | 0.5 | 0.1 | once in the build, by the library process |
| all, with the rest | 6.1 | 11.9 | 34.9 | |

**One build (E),** from these means, once by the number of files and once by the size of `.olean.private`, as the sample has larger files than the average; the library process gets 0.15 s a file for making copies and 0.1 s a MB for reading, hashing and writing on top (E):

| | Files | Copies: Lean's code, imports, first check | Library process | **Processor hours** | **Hours by the clock, `--jobs 4`** |
|---|---|---|---|---|---|
| Init | 653 | 0.39 to 0.47 | 0.08 to 0.09 | **0.5 to 0.6** | 0.13 to 0.17 |
| Std | 494 | 0.36 to 0.58 | 0.07 to 0.10 | **0.4 to 0.7** | |
| Lean | 1,227 | 0.9 to 1.4 | 0.12 to 0.13 | **1.0 to 1.5** | |
| all | 2,374 | 1.7 to 2.4 | 0.27 to 0.32 | **2.0 to 2.7** | **0.5 to 0.6**; with 8 jobs 0.35 to 0.39 |

- *Checking each constant once for the whole build is in these figures.* Without it, a process a file as `elab` works today, the same 2,374 files need 10 to 15 hours, 7 to 10.5 of them for imported constants checked again and again.
- *The clock* comes from a simulation of the real import graph (read from the sources: 2,374 files, no cycle, nothing imported from outside the three): four elaborating copies beside the library process, longest chain first. The longest chain alone is 0.2 to 0.3 hours, so more than 8 jobs gain nothing. The library process is busy about half of the time with 4 jobs.
- *Init is far below 3 processor hours.* What dominates is Lean's own code, about 60 per cent. No work on speed has to come before slice 4.
- *How sure:* the simulation is ideal and the list run itself was not timed for these files. For planning: 2 to 5 processor hours and 0.5 to 1.2 by the clock. The largest file, `Init/Data/BitVec/Lemmas` (15 MB of module parts), was not in the sample. Slice 3b-2 measures.
- *Disk:* 2.0 GB for the parts of the three libraries (Init 0.4), about 10 MB for the records (E). *Memory (E):* the library process 7 to 8 GB at the end, 3.3 with all of Lean's code compiled (M), 2.0 for the modules and 2 to 3 for the session's 208,149 constants; each copy up to 1 GB of its own; so 12 GB with 4 jobs.

**Pinned Lean, processor seconds a file (M):** Init 0.82, Std 1.25, Lean 0.88 (means of 15 each, spread by size; largest 10.1). E for the three libraries: 0.6 hours.
**The rounds** 1 to 3 with the extra compile: four builds, E 8 to 20 processor hours, once for a Lean version.
**Mathlib** (8,624 files of its own, 586,173 constants; 406 in the packages it needs): ADR 0025 has E 175 to 195 hours after its slice 2, 140 to 155 after slice 3. With `-o` it takes E 1 to 2 hours more for 6 GB. If every file is equal, that run *is* our own build, by the induction of section 3. Else the files behind each one that differs run again, at worst all. The longest chain is 349 files (the review).
M, from the `import` lines: Mathlib needs 653 files of Init, 494 of Std, 792 of Lean's 1,227 and 6 of Lake's 165 (`Lake.Util.Casing`, ...), so 1,945 files come before it. Not all of its input is Lean source: 22 files (20 in the package `ProofWidgets`) include JavaScript or drawing text by `include_str`.

## 6. Slices

Each has a Forth review, and tests in every class that applies. Lines are E.

| Slice | Command | Lines (tests) | Done when |
|---|---|---|---|
| **0 What native Lean does** | `T/bin/lean` on each file and `cmp` (last section) | none | all 2,374 files compared, 1103 so far, each that differs named; today's `elab` over the 45 sampled files, each stop named: slice 3 is sized after it |
| **1 Write a module file** (9.4.9d) | `bin/leanforth elab FILE.lean -o FILE.olean [--package NAME]` | 330 (450) | Init's 3,265 files read and saved again are the same bytes; pinned Lean and `elab` import a file we wrote; `cmp` with `lean -o` |
| **1b Lists** (asked by the coordinator 2026-12-27, for Mathlib's sections) | `bin/leanforth elab --all LIST -o DIR` | 90 (150): the module's path and folders 20, partials made in the copy that runs the file's code 15, taken over by the copy that checks 25, clearing up after a copy that died 10, options and report 20 | each file's parts under `DIR` by its module name, only for that file's own status 0 or 7; the bytes of a run of one file, with `--jobs 1` and `2` and `--separate`; `DIR` never searched for imports |
| **2 The same bytes** | `bin/leanforth elab FILE.lean -o OUT.olean --compare LEAN.olean` | 200 (300); came out as none in Forth, and 300 of Python for the tool and the survey | the survey's 10 files of Mathlib and 15 of Init: equal, or the first difference named by part, extension and entry. `-o` and the comparison then go into the survey script: each Mathlib trial tests the bytes |
| **3a What the kernel side refuses** | `bin/leanforth elab Init/Prelude.lean -o DIR/Init/Prelude.olean` | 390 (600) | the quotient, `unsafe` over imports, `unsafe inductive`; one review round and one summary for the owner; status 0 for the files of section 2's table. **Built 2026-12-30, in `main`** |
| **3b The build driver, and Init** (9.4.9e) | `bin/leanforth build Init -o DIR --jobs 4` | 910 (1,500) in four slices, below | 653 files accepted, nothing imported from outside `DIR`, bytes equal. **Designed 2026-12-30, reviewed for trust; 3b-1 built the same day** (50 files, 250 parts Lean's bytes, M), its Forth and trust reviews answered; in batch 6, approved by the owner on 2026-12-30 for `main` once the full tests are clean |
| **4 Std, Lean, 6 files of Lake; our seeds** | `bin/leanforth build Std Lean Lake.Util.Casing ... -o DIR`; `bin/leanforth seeds --from DIR --out SEEDS` | 250 (300) | S1 = S0 by SHA-256 when built as stage 0; without that, each difference named and made by pinned Lean too. The seeds' half is designed in [OWN_SEEDS.md](OWN_SEEDS.md), in three slices, of which 4b-1, the command `seeds`, is built |
| **5 The rounds** | `scripts/own-build.sh 2`, `3`, `origin` | 150 script | the table of section 3 filled in |
| **6 Mathlib and its packages** | `bin/leanforth build Mathlib -o DIR` | 100 (150) | the packages' settings; every file accepted, imports from our files only |

**The build driver (3b), brought up to today's code 2026-12-30.** `bin/leanforth build ROOT.. -o DIR` is `elab --all` with an order, settings and records; not a second scheduler.

*What exists and is used as it is:*

| Word or file | What it gives the build |
|---|---|
| `elab --all LIST --jobs N` (`src/cli/elab-all.fs`) | the library process: seeds loaded once, all of Lean's code compiled once (from 12 files on), the texts read once, the headers read by Lean's parser in a copy (`planned`), copies with limits of memory and time (`lib/copies.fs`), served between two steps of the kernel (`copies-served`), the report and its JSON |
| `-o` (`src/cli/elab-output.fs`, `rt/region-write.fs`) | the parts, held in the memory of the copy that made them (`saves-held-each`); `--package`; new files renamed into place (`lib/partial.fs`), folders made (`lib/folders.fs`) |
| the library's session (`bridge/library-plan.fs`, `session.fs`, `module-view.fs`) | each constant checked once; which modules a file sees; exported against private part. Since slice 3a: the quotient as steps, `unsafe` blocks and groups |
| kept regions (`rt/region.fs`, `regions-keep`, `regions-only-kept`) | a module read once is the same objects in every later copy; any other path is refused, the disk not looked at |
| SHA-256 of the bytes as read (`told-it`, `lib/span-sha256.fs`), `io-closed!` | the records' hashes; `DIR` closed to the files' own code |
| `pqueue.fs`, `memo.fs`, `json.fs`, `json-write.fs` | the order, the settings and the records |

*What does not help:* **kept proofs** (ADR 0029) save a proof's check in a second run; all own constants of the three libraries take E 0.1 to 0.2 hours, so the first version checks all again. **`warm`** (ADR 0035) is for attempts at one text. The **index** (ADR 0036, branch `tr-index`) loads a few functions instead of all; a build compiles all, once, and saves one start at most.
**Helpers beside one file** (ADR 0031) may not run while a copy with a file's code does (its D9).

*What is new:*
- *Order,* from the headers of the *sources*, from the roots down. A missing file or a cycle stops the build before any code runs. One order for all, made before the start from the headers and the lengths of the sources, the longest chain first; files are begun in it as soon as their imports are given out, and judged in it strictly, so that every run gives the same report (W5b of the amendment).
- *A module that comes in the middle of a run:* read from memory under its later name, put into the index and the views (today both are made once, before the first file), its constants asked for themselves and not only for what they need. All five parts are kept: today the elaborating copy still reads `.ir` from the disk. This is the part on the trust boundary.
- *Not built:* what imports a file that failed, directly or not. The rest goes on; the status is the worst one.
- *The record,* `NAME.json` beside the parts, versioned, with a JSON Schema: LeanForth's version, "Lean 4.35.0 format", the SHA-256 of the seeds, the source, each import's parts and the own parts, the options, the package, the counts, axioms and times. It alone says who made a file, as the header carries Lean's text.
- *A second run* leaves out Lean's code for a module whose record has the same inputs, never its check. A build that was stopped, by a kill too, so goes on where it was. `--final` elaborates all.
- *The lock:* the system's (`flock`) on `DIR/.lock`, held by the library process; a second build gets status 4. (Changed from a folder `.lock`, which a killed build would have left behind.)
- *Settings:* `packages.json`, versioned, with a JSON Schema: for each package its name, source folder, root modules and *every* option of its own build. Init, Std and Lean: no name; `interpreter.prefer_native=false`, `pp.rawOnError=true`, `internal.parseQuotWithCurrentStage=true`, `linter.coreInternal=true`
  (with these four all 113 files tried have Lean's bytes, M 2026-12-30); Mathlib: its name and all 10 of its options. Written by hand, as Lake files are programs; a test compares it with the pinned Lake files' text.

**Slices of 3b.** Lines are E; each has its Forth review, tests in every class that applies, and the planted faults named.

| Slice | Command | New | Done when |
|---|---|---|---|
| **3b-1 Fifty files** | `bin/leanforth build Init --source T/src/lean -o DIR --limit 50 --jobs 4`, with the four options as `-D`; `DIR` must not exist | 470 (750), after the review 100 more than first reckoned: `cli/build.fs` (order, states, report) 220, the message 35, `region.fs` from memory 20, index and views that grow 45, a module checked whole 85 (names in the view 20, taking back 20, second proofs exist), the `.ir` parts and flags 20, `regions-only-kept`, the closed `DIR` and what is there in the elaborating copy 45 | the first 50 files of Init in import order (`Init.Prelude` to `Init.TacticsExtra`) accepted, all 250 parts equal to Lean's by `cmp`; no path outside `DIR` opened for a module (a trace of the system's calls) |
| **3b-2 All of Init** | `bin/leanforth build Init --source T/src/lean -o DIR --jobs 4` | 130 (250): longest chain first 25, not built 25, the copy that reads first 25, `example`s to a checking copy 55 | 653 files, 3,265 parts equal; one with a planted error: what needs it "not built", the rest built; hours and memory measured |
| **3b-3 Stop and go on** | the same command again, after `kill -9` in the middle | 210 (350): record and schema 100, reuse 60, lock 20, the comparison at the end 30 | the second run elaborates only what is missing and checks everything; a changed source rebuilds what rests on it; two at once: status 4 |
| **3b-4 Settings** | `bin/leanforth build Init Std -o DIR --packages packages.json` | 100 (150): `packages.json`, schema, reader | Std's 494 files equal too |

*Planted faults, 3b-1:* the module read from the disk instead of the message; hashed after the pointers were changed; given out before its last constant is checked; one refused constant overlooked; its imports not compared with the header; a name of an import not asked for; the new module missing from the view, or in the view of a file that does not import it; `regions-only-kept` left out in the elaborating copy, or the `.ir` parts not kept.
*3b-3:* a check left out because of a record; the record written before the parts; a part's SHA-256 not compared; an import's change not seen; the lock kept by a copy.
*(Planted: 3b-1's, 75 with others that came up, in `tests/mutants/faults.d/tr-own-2.toml`; 3b-2's and 3b-3's in `tr-own-3.toml` beside it. Slices 3b-2 and 3b-3 were written together, branch `tr-own-3`, 2026-12-30.)*

*Measured, 2026-12-30, `--jobs 2`, other work on the PC:* all 653 files of Init in 16 min 35 s, 24 processor minutes, the largest process 1.9 GB; all 3,265 parts Lean's. Reckoned were 2 to 5 processor hours. Ended by `kill -9` after 329 modules and started again: 324 made, 10 min 53 s, the same report. Started a third time: none made, 7 min 53 s (4.7 processor minutes); so the checks, one after another, are now what more jobs do not shorten.
*3b-1 too, from the review:* the second proof not checked, or told with the first one's axioms; the planning hook left in; a refused module's names not taken back; regions kept as they are read; the disk asked whether a part is there.
*Attack cases* (private copies): a theorem of two modules, the second proof wrong, in a module that imports the first and in one that does not; a constant in `.ir`, and other imports there than in the header; `isModule` false in one part; a constant of a module that is not imported, the other one checked before; a refused module, then a good one with the same name;
`readModuleData` of a module while it is checked, and of a refused one; a part and a folder removed during the build; a wrong hash in a name; a file whose code sends another module than it made, with a false theorem, with an import left out, with `Eq` declared again; that writes over an earlier module in its memory and on the disk; that leaves a process behind; a forged record, with and without forged parts.

**Slice 1 in detail.** New file `src/rt/region-write.fs` beside `region.fs`.
- *Words that exist:* the format in one place, `olean-header`, `region-base`, `part-base`, `region-head`, `region-span`, `region-fields`, `mpz-to-gmp` (`src/rt/region.fs`; `MODULE_FILES.md`, "What the writer will need"); `slab.fs` (the growing output and the work stack), `memo.fs` (address to
  place, one cell to one cell), `htab.fs` with its two hooks (content to place: the entry is a place in the output, its hash made from the bytes there; the hash is never visible in the file), `hash64.fs` (`murmur64a`), `io-rename`. Constructors' unused bytes are cleared already (`alloc-ctor`, `pad-zero`), as Lean does so that equal objects have equal bytes.
- *Words to write:* `compacted-region-save` and the object that keeps a writer between the parts of one module; `place-of` (address table), `shared-place` (content table), one `put-` word a kind of object in a dispatch table (constructor, array, scalar array, string, big number, thunk, task, promise, reference; a closure and an external object are Lean's errors), the header, the errors with Lean's texts.
  In `elab.fs` and `src/cli/elab-output.fs`: `-o`, `--package` (a `ModuleSetup` for `runFrontend`), the parts held in memory under their own names (Lean makes the other names from the first, `Environment.lean:1914-1916`; the design's temporary folder is not needed), the writing, and a status for a failed write: 3 with the system's text, where today an IO error of `runFrontend` is an internal fault, status 5. `region-walk` itself walks a file, not memory; only its words for the kinds are used.
  Writing a thunk or a task *runs* it (`lean_thunk_get`, `lean_task_get`): Lean code runs inside the word, so the writer's tables live in its own record and may grow meanwhile. Lean's writer recurses in C; ours keeps its own stack, so that a list of a million elements passes. `.ilean`, for editors, is not written.
- *Tests.* Pass: re-save Init; an own fixture with every kind of object, big numbers and shared ones included. Fail: closure, folder missing, disk full, no write permission, error in the source (no file), status 2 (no file). Malformed: the file we wrote, cut at each 8 bytes, is refused by our reader. Interface: pinned Lean imports it; `elab` imports it; `--json`. Resources:
  memory refused at each growth. State: two files in one process, the second equal to one written alone; an old output stays when the run fails; a thunk whose code writes a file itself; a very long list. `--trust-imports` with `-o`: status 4. Planted faults: content sharing for big numbers, children in the wrong order, capacity not cut, second part's start, temporary file left.

**Lists (slice 1b), as built.** With `--all` two copies of the library process share a file: one runs its code, the other checks and reports. The first writes the parts as `NAME.N.partial` (`N` = 8 times the run's number + how many parts there are) under
`DIR` and closes them (`output-left`). Not the second copy but the *first process*, which runs no file's code, puts them into place or deletes them when the file's verdict is there (`output-adopt`, `output-place`, `output-drop`): so there is one
place for every ending, a copy that died, passed a limit or was checked again included. With `--separate` the file's process has `--packed` and does the same: it leaves the partials, and the first process decides. The parts' names are made in Forth
(Lean's `withExtension` and `addExtension` need the seeds, which the first process does not load with `--separate`). Partials of another run have another number: they are neither taken nor deleted. The first process places only a set that Lean writes (1, 3 or 5 parts by their names,
as many as their numbers say, none empty, none unreadable), and never reads what they hold.
Imports are read by `--lean-path` alone: a `DIR` that is one of its folders or lies in one, by whatever path, is refused, and so is each file's own folder; so are two lines for one module.

**Slices 1 and 2: what was measured** (2026-12-27, branch `tr-write`, `T/bin/lean` 4.35.0).
- *The writer:* all 11,855 parts of the 2,371 modules `Init.*`, `Std.*` and `Lean.*` in `T/lib/lean`, read and written again (`tests/rt/region-resave.fs`): every byte the same, under two minutes.
- *Whole files, elaborated and written by `elab -o`, beside the module files that Lean and Mathlib ship:* 14 of 15 files of Init drawn at random, 4 of 4 of Std, 12 of 12 of Mathlib (3 of them, `OpClass`, `Pairwise` and `Relator`, and `Function/ULift` from `Mathlib/Logic`), each with
  its five parts, and `LeanChecker` (no `module` header): the same bytes.
- *The two others are no difference of ours:* pinned Lean, run here on the same text with the options we gave, writes our bytes for both (all five parts of the first, the one of the second).
  - `Init/Data/Char/Ordinal` stores the options in effect with its documentation checks (`Lean.Doc.deferredCheckExt`). Lean's own build gives one more, `interpreter.prefer_native=false`, which LeanForth refused until 2026-12-30 (row 9.4.9k).
  - `Leanc.lean` lies in `T/src/lean` with the placeholder `@LEANC_CC@`; the module file that is shipped was made from a text where the build had put `ROOT/bin/clang` in its place.

  In `T/src/lean`, with `O` set to `-D pp.rawOnError=true -D internal.parseQuotWithCurrentStage=true -D linter.coreInternal=true`, a scratch folder `W`, and `F` first `Init/Data/Char/Ordinal`, then `Leanc`:
  ```
  bin/leanforth elab --lean-path T/lib/lean $O -o W/ours.olean F.lean
  T/bin/lean $O -o W/leans.olean F.lean
  python3 scripts/olean-diff.py W/ours.olean W/leans.olean          # the same bytes
  python3 scripts/olean-diff.py W/ours.olean T/lib/lean/F.olean     # the option; '@LEANC_CC@' against 'ROOT/bin/clang'
  ```
- *Without a `module` header:* no file of Mathlib is one. Seven files of `Mathlib/Logic`, their header words taken out, beside `lean -o` on the same copies: the same bytes, 7 of 7.
- *A whole section:* all 47 files of `Mathlib/Logic` as one list (`elab --all LIST --jobs 2 --package mathlib -o DIR`, gforth-fast): 47 of status 0, 47 module files, all 235 parts the bytes that Mathlib ships, 20 MB.
  Processor seconds (user and system) 654, 627 and 678 with `-o` in three runs, 658 without in one; by the clock 358 s, 315 s, 340 s and 356 s: writing costs less than two runs differ. All three wrote the same bytes.
  Once more after the Forth review's repairs (73b530be2): 47 of 47, 235 of 235 parts, 659 processor seconds, 462 s by the clock beside other work.
- *The three ways of a list* (`tests/elab/elab_output_all.py`): six small files with `--jobs 1`, `--jobs 2` and `--separate`: the same bytes, Lean's, for the four that were accepted, and no file for the two others.
- So Lean's code in Forth made no difference of order, number or sharing in any of these files, and `ShareCommon` needs no port on this evidence (on 2026-12-30 three files of `Init/Data/UInt` showed that it does, and it was ported: section 2). The largest source among them has 54 KB (`Mathlib/Logic/Function/Basic`); larger files and other parts of Mathlib were not run.

**What each slice decides.** 0: that every later difference is ours. 1: whether the runtime's objects are faithful at all, before any elaborator is suspected. 2: whether Lean's code in Forth does the same as native, to the byte, and so whether `ShareCommon` is ported. 3a: whether anything in Lean's
own files is still refused. 3b: whether the file can be the message (section 4), and the true hours (E 0.5 for Init: if it takes more than 3, speed comes before slice 4). 4 and 5: whether we may write "needs no Lean". 6: only cost.

**Review gates.** Slices 0, 1, 2 and 5 change nothing that is accepted. 3a needs an ADR for the quotient and amendments of ADR 0023; 3b-1 and 3b-3 the amendment of ADR 0025 for the message, reviewed before any code.

## 7. What the present work should do or avoid

*K3 (ADR 0024):* Keep the final environment to the end of the run, Lean's `Elab.async` at its default, and `--compare` an option on which no declaration's verdict depends (all so today). Module files are found by one word (`in-folder`, Lean's search path); a new reader must use it, so that "our folder first, and no other" is one change.

*ADR 0025, slice 2:*
1. D10 hashes all module files before the first file's code runs. Word it as "a module's bytes are read once, by the library process, and hashed in memory"; files made during the run then fit.
2. D7 and D15 read "the file's own built module". Make it optional, and keep "no such module" an ordinary case with its own test.
3. D14: put the message behind two words, one that sends and one that reads, so that a module file can take its place. Do not let the checking copy's code know the form.
4. The order of files comes from the headers of the *sources*, not from the import lists in module files.
5. A module gets its number in the library process when it is read, also in the middle of a run: no table sized once from a list of files that exist at the start (D6's bits, D8's "sized for the whole library" need the *source* list).
6. Carry a package name and options for each file of `--all`, even if nothing uses the first yet; and let the base be empty of `Eq` and the quotient (section 2).

*Everybody:* no new use of a fact that only the *text* seeds have; when a runtime word knowingly gives other sharing, order or numbers than Lean's, say so in `RUNTIME.md` with the word "bytes", as slice 2 will search for it.

## Risks

1. **One difference of order or sharing that shows in thousands of files and is hard to find** (the biggest). Slice 2 meets it with 25 files, and the survey with each file after them, before Init is built; its tool names the first differing entry.
2. **The build is much slower than reckoned in section 5.** Then rounds are nightly runs, still possible; Mathlib's cost does not change.
3. **Files near Lean's limits** (heartbeats, recursion depth) fail with us alone. Row 9.4.9z; how many files are near a limit is not measured.
4. **Untested forms in Lean's 1,227 files**; section 2's table comes from counting. Slice 0 tries 45 files.

**Decided here, without a question:** every byte equal is "done", and an exception must be explained *and* shown to change no file that imports it, else those run again; our files carry Lean's version text and git hash, without which Lean refuses them and no byte test works, and the record says who made them;
an `unsafe` constant of an imported module is checked as `unsafe`, whole, and proves nothing (ADR 0027 and Amendment 1 of ADR 0023); the quotient goes into the session (ADR 0037).

## Questions for the owner

1. **May we give out the seeds as a download (17 MB packed, with a SHA-256)?** They are Lean's own published program in another form (Apache licence), and nothing starts without them. *Recommendation: yes.* It changes the rule "never shipped" in `SEED.md`; users still install neither Lean nor Python.
2. **Should users build the library files themselves, or download those that we built?** Building takes E 2 to 5 processor hours for Lean's libraries and, by the estimate of 2026-12-22, 140 to 195 for Mathlib. *Recommendation: offer both.* A download is checked by the kernel on the user's own machine like any other file, so no proof is taken on trust.
3. **Is it enough that for each new Lean version we run the official Lean once, to make the first seeds?** Afterwards our own build makes the same seeds again. The larger price is that we read what changed in Lean's C and C++ and port it by hand. *Recommendation: yes.* Bringing our old seeds step by step to the new source is much more work and ends at the same bytes.
4. **May 20 small files of the package ProofWidgets use its ready-made JavaScript?** It draws pictures in an editor; no proof rests on it. It was made from another language by the tool `npm`, which we would else need. *Recommendation: yes,* and the manual says so. **Answered 2026-12-31: yes** ([OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md)); the build's report names each such file as used ready-made, not made here.
5. **May the first two slices be built before all of Mathlib runs?** You decided that our own build comes after Mathlib. These two are small, change nothing that is accepted, and then every Mathlib run also tests that we write exactly Lean's bytes. *Recommendation: yes;* the rest waits as you decided.

## How the numbers were measured

2026-12-30, section 5: `.claude/work/own/scripts/` has `times.sh` (the runs), `dag.py` (the import graph from the sources), `cost.py` and `sim.py` (the table and the clock); the runs' reports are in `.claude/work/own/times/`. All else:

2026-12-22, one process at a time under `nice`, machine load about 30, so only processor times are used. T = the pinned toolchain's folder, `leanprover--lean4---v4.35.0`.
- *Rebuilding with pinned Lean:* in `T/src/lean`, `LEAN_PATH=T/lib/lean T/bin/lean -Dinterpreter.prefer_native=false -Dpp.rawOnError=true -Dinternal.parseQuotWithCurrentStage=true -s40000 M.lean -o .. -i .. --setup S.json`,
  S = `{"name": M, "isModule": true, "options": {"linter.coreInternal": true}}`, then `cmp` of the six files with `T/lib/lean`. The first 58 had none of these options; Mathlib's 11 had the package's name, `pp.unicode.fun`, `autoImplicit` false and `maxSynthPendingDepth` 3.
- *Reading and saving again; counts:* Lean programs with `readModuleDataParts`, `saveModuleDataParts` and `importModules`. *C++ lines:* `wc -l` of the source archive. *The longest chain:* a script over the `import` lines. *Packed seeds:* `zstd -10`.
- *LeanForth:* in `T/src/lean`, `bin/leanforth elab --lean-path T/lib/lean --compare T/lib/lean/M.olean --times M.lean`, branch `tr-gaps` at 7daffa10. The times of Mathlib's files are from the survey of ADR 0025.
- *The quotient as steps:* `tests/core/check-block-cases/quot.lift-on-mk.ndjson` cut into a file a declaration, each given to `kss-add` with `tests/support/session-steps.fs` over the base `tests/cli/inductive.ndjson`: seven steps, seven times `ok`.
