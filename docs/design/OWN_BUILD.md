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

**Cost.** One build of Init, Std and Lean: E 5 to 25 processor hours with ADR 0025's slice 2 (without it, E 40 to 230). Mathlib needs no second full run only if its full run already writes our files and *every* one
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

**The quotient, `unsafe` types (2026-12-30).** Decided in [ADR 0037](../adr/0037-quotient-in-the-session.md) and [Amendment 1 of ADR 0023](../adr/0023-relaxed-mode.md#amendment-1-unsafe-inductive-types-and-imported-mutual-groups), both built on 2026-12-30 (branch `tr-own-1`) after the trust review of their texts; the code is reviewed, the re-check of the answers and the owner's yes are still to come. They replace what this section said on 2026-12-22 of both:
the quotient goes into the session as four steps, without a new rule of the kernel; an imported `unsafe` constant is checked in full, type and value ([ADR 0027](../adr/0027-unsafe-imports.md), built 2026-12-25), and not by its type only.

These three changes go through the review gates (Lean's rule read, comparison with Lean, independent review, owner's summary), in one round: slice 3a.

## 3. Rounds, and what "equal" means

**Equal to the byte is the right goal (M).** Pinned Lean 4.35.0 is to build all 2,374 files of Init, Std and Lean again, with the options of Lean's own build (last section). **Done so far: 1103, and all six files of each equal the shipped ones; none differs.**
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

**File by file is already round 1.** If a file, elaborated by us over *Lean's* files, gives Lean's bytes, then over our own files it gives them too, as those are the same bytes. By induction along the imports, a build from our own files gives Lean's files, once each file alone does. So the files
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
| "this file was accepted" (the record beside it) | not believed: checked again in each run (ADR 0025 D13). A run with `--trust-imports` (ADR 0026, proposed) writes no module file |

**With ADR 0025 ("checked once in a run").** There, one *library process*, in which no code of any file runs, checks constants; for each file it makes an *elaborating copy* and then a *checking copy*, which gets the declarations through a pipe. For our own build
the module file can be that message:
1. The elaborating copy writes the file's parts under temporary names, reports their lengths and its own errors and refusals through the pipe, and ends.
2. The library process reads the parts into memory **once**, with our reader (`mp-read`), which checks every offset, size and tag. It takes the SHA-256 of the bytes as they were read, before it moves any address.
3. The constants of the private part are checked there, once. The file's record, with the SHA-256, is made from that check; only then are the files renamed, and later files find the constants known.
4. Later files read the module from memory inherited from the library process, never again from the disk, where another file's code could have changed it. The files on the disk serve the next run, which checks them again; at the end their SHA-256 is compared with the records.

This is simpler than the ADR's way: no second form of the declarations, no second reading of Lean's built module, and no gap between "the file we checked" and "the module that later files imported": they are the same object. What must be kept from the ADR: the file's
own names against all its imports' (D3), the rule for twins (D6), the comparison of the seen with the real constant for files with a `module` header (ADR 0024), errors that can only make the status worse. What the module file does *not* hold: `example`s, and constants that
the file made and dropped. An `example` stays checked in the elaborating copy only, and the report must say so, or its declaration goes through the pipe as in D14.
**One thing gets worse:** the library process would parse a file made by hostile code, where the ADR lets a copy do it. The reader is written for hostile files, but a crash would end the run; so a throwaway copy reads the file first, or the waiting copy (D12) covers it. This needs an amendment of ADR 0025, reviewed; not now.

**When Lean's files are gone,** "the file's constants are Lean's" can no longer be said from the files. A list of the SHA-256 values of Lean's files (2,374 x 5 and Mathlib's 8,624 x 5 lines) still says "every byte is Lean's". It is evidence, not trust: the run works without it.

## 5. Cost

**Pinned Lean, processor seconds a file (M):** Init 0.82, Std 1.25, Lean 0.88 (means of 15 each, spread by size; largest 10.1). E for the three libraries: 0.6 hours; 0.9 by the 1.4 s a file of the full run so far.

**LeanForth, whole runs with today's program (M):**

| File (pinned Lean) | Seeds | Imports | Lean's code | Its own constants, first and second check | Imported constants, both checks |
|---|---|---|---|---|---|
| `Init/Prelude` (4.0 s; stops) | 7.9 | 0.04 | 29.4 | 13.1 (2,525) | 0.2 |
| `Init/Core` (2.5 s) | 8.4 | 0.3 | 23.3 | 5.7 + 4.3 (1,146) | 1.5 + 3.1 (1,004) |
| `Init/Data/Option/Attach` (1.1 s; stops) | 7.6 | 0.8 | 10.6 | 2.4 (145) | 1.2 |
| `Std/Sat/AIG/RefVecOperator/Zip` (1.6 s) | 7.6 | 1.3 | 11.9 | 7.7 + 6.8 (90) | 2.2 + 51 (3,993) |
| `Lean/Compiler/LCNF/PullFunDecls` (0.5 s) | 8.2 | 2.0 | 6.2 | 0.4 + 1.4 (57) | 5.3 + 216 (7,609) |

**One round over the 2,374 files (E), processor hours:**

| Part | Today, a process a file | After ADR 0025 slice 2 | From |
|---|---|---|---|
| seeds loaded | 5.3 | 0 | 8 s a file (M) |
| imports read | 1 to 4 | 1 to 3 | 0.04 s (Init) to 8.5 s (`import Lean`) (M) |
| Lean's code | 3 to 12 | 3 to 12 | 7 to 13 times pinned Lean's time (M, the five files), of 0.6 to 0.9 hours |
| imported constants checked | 33 to 200 | 0.7 to 3.5 for the first check (ADR 0024); 0 after ADR 0025 slice **3** | 50 to 300 s a file; M: 5 to 221 above, 3 to 1,630 for Mathlib's files |
| own constants checked, twice today | 0.6 to 5 | 0.5 to 5 | 208,149 at 4 to 40 ms; M: 7 in the first check of the five files, 23 over ADR 0025's first 100,000 |
| files written, 2.0 GB | 0.1 to 0.5 | 0.1 to 0.5 | Lean reads and writes Init's 385 MB in 7 s (M); 10 to 20 times that |
| **sum** | **43 to 227** | **5 to 24; say 5 to 25** | |

The wall time is bounded by the longest chain of imports, 180 files (M), so 4 processes at a time are used well. Rounds 1 to 3 with the extra compile: four times the sum, E 20 to 100 hours; each only once for a Lean version. Not in any measured run: collecting and sorting the entries of a file (`computeExtEntries`), as `elab` writes nothing yet.
**Mathlib** (8,624 files of its own, 586,173 constants; 406 in the packages it needs): ADR 0025 has E 175 to 195 hours after its slice 2, 140 to 155 after slice 3. With `-o` it takes E 1 to 2 hours more for 6 GB. If every file is equal, that run *is* our own build, by the induction of section 3. Else the files behind each one that differs run again, at worst all. The longest chain is 349 files (the review).
M, from the `import` lines: Mathlib needs 653 files of Init, 494 of Std, 792 of Lean's 1,227 and 6 of Lake's 165 (`Lake.Util.Casing`, ...), so 1,945 files come before it. Not all of its input is Lean source: 22 files (20 in the package `ProofWidgets`) include JavaScript or drawing text by `include_str`.

**What must become faster first, in this order:** (1) imported constants checked once and (2) one loaded process that is copied, both ADR 0025 slice 2, without which a round costs days; (3) Lean's code as Forth words (row 9.4.9q and after), which is then half of everything. Writing, dumping and comparing are small.

## 6. Slices

Each has a Forth review, and tests in every class that applies. Lines are E.

| Slice | Command | Lines (tests) | Done when |
|---|---|---|---|
| **0 What native Lean does** | `T/bin/lean` on each file and `cmp` (last section) | none | all 2,374 files compared, 1103 so far, each that differs named; today's `elab` over the 45 sampled files, each stop named: slice 3 is sized after it |
| **1 Write a module file** (9.4.9d) | `bin/leanforth elab FILE.lean -o FILE.olean [--package NAME]` | 330 (450) | Init's 3,265 files read and saved again are the same bytes; pinned Lean and `elab` import a file we wrote; `cmp` with `lean -o` |
| **1b Lists** (asked by the coordinator 2026-12-27, for Mathlib's sections) | `bin/leanforth elab --all LIST -o DIR` | 90 (150): the module's path and folders 20, partials made in the copy that runs the file's code 15, taken over by the copy that checks 25, clearing up after a copy that died 10, options and report 20 | each file's parts under `DIR` by its module name, only for that file's own status 0 or 7; the bytes of a run of one file, with `--jobs 1` and `2` and `--separate`; `DIR` never searched for imports |
| **2 The same bytes** | `bin/leanforth elab FILE.lean -o OUT.olean --compare LEAN.olean` | 200 (300); came out as none in Forth, and 300 of Python for the tool and the survey | the survey's 10 files of Mathlib and 15 of Init: equal, or the first difference named by part, extension and entry. `-o` and the comparison then go into the survey script: each Mathlib trial tests the bytes |
| **3a What the kernel side refuses** | `bin/leanforth elab Init/Prelude.lean -o DIR/Init/Prelude.olean` | 390 (600) | the quotient, `unsafe` over imports, `unsafe inductive`; one review round and one summary for the owner; status 0 for the files of section 2's table. **Built 2026-12-30, in review** |
| **3b The build driver, and Init** (9.4.9e) | `bin/leanforth build Init -o DIR --jobs 4` | 450 (700); needs ADR 0025 slice 2, row 9.4.9k | 653 files accepted, nothing imported from outside `DIR`, bytes equal |
| **4 Std, Lean, 6 files of Lake; our seeds** | `bin/leanforth build Std Lean Lake.Util.Casing ... -o DIR`; `bin/leanforth seeds --from DIR --out SEEDS` | 250 (300) | S1 = S0 by SHA-256; `elab --seeds SEEDS` works |
| **5 The rounds** | `scripts/own-build.sh 2`, `3`, `origin` | 150 script | the table of section 3 filled in |
| **6 Mathlib and its packages** | `bin/leanforth build Mathlib -o DIR` | 100 (150) | the packages' settings; every file accepted, imports from our files only |

**The build driver (3b).** It is ADR 0025's `elab --all` with an order, settings and records; not a second scheduler.
- *Settings:* `packages.json`, versioned, with a JSON Schema: for each package its name (none for Init, Std, Lean), source folder, root modules, and *every* option its Lake file sets, for Init, Std and Lean the four of Lean's own build (last section), and all 10 of Mathlib's. Written by hand, as Lake files are programs; a test compares it with the text of the pinned Lake files.
- *Order:* from the headers of the *sources*, read by Lean's header parser in a copy, from the roots down. A file that is missing or a cycle stops the build before it starts. A file is ready when all its imports have records; of the ready ones the one with the longest chain behind it goes first.
- *A module is complete* when its record exists. The elaborating copy writes the parts into `DIR/.new/MODULE/`; the library process checks (section 4), renames the parts into place, and writes `MODULE.json` *last*, itself by a rename. A module without a record, or whose parts have another SHA-256, does not exist: it is built again.
- *The record* (versioned, JSON Schema): LeanForth's version, "Lean 4.35.0 format", the seeds' SHA-256, the source's, the options, the package, each import's record, the parts' SHA-256, the counts and axioms, the times. It alone says who made a file, as the header carries Lean's text.
- *A second run* leaves out the elaboration of a module whose record has the same inputs, never its check: the kernel checks every constant again in each run (ADR 0025 D13).
- *Two builds in one folder:* the driver makes the folder `DIR/.lock` first; when it exists, status 4, with the process number written in it. It is never removed for the user.
- *A file that fails:* what imports it is "not built", the rest goes on, and the status is the worst one. Folders are made by the driver with Gforth's `mkdir-parents`; the file's own code still gets no such word.
- *Words that exist:* `mp-read`, `ks-*`, ADR 0025's copies and channels, `json.fs`, `json-write.fs`, `sha256.fs`, `pqueue.fs`, `memo.fs`. *To factor out first:* "write FILE.partial, flush, rename" of `src/lib/sections.fs` (`sec-finish`) as a library word, which slice 1, the record and `sections.fs` then share.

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
own files is still refused. 3b: whether the file can be the message (section 4), and the true hours: if Init takes more than 3 processor hours, speed comes before slice 4. 4 and 5: whether we may write "needs no Lean". 6: only cost.

**Review gates.** Slices 0, 1, 2 and 5 change nothing that is accepted. 3a needs an ADR for the quotient and amendments of ADR 0023; 3b the amendment of ADR 0025 for the message.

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
2. **Lean's code in Forth is not fast enough.** Then rounds are nightly runs, still possible; Mathlib's cost does not change.
3. **Files near Lean's limits** (heartbeats, recursion depth) fail with us alone. Row 9.4.9z; how many files are near a limit is not measured.
4. **Untested forms in Lean's 1,227 files**; section 2's table comes from counting. Slice 0 tries 45 files.

**Decided here, without a question:** every byte equal is "done", and an exception must be explained *and* shown to change no file that imports it, else those run again; our files carry Lean's version text and git hash, without which Lean refuses them and no byte test works, and the record says who made them;
only the type of an imported `unsafe` constant is checked; the quotient goes into the session.

## Questions for the owner

1. **May we give out the seeds as a download (17 MB packed, with a SHA-256)?** They are Lean's own published program in another form (Apache licence), and nothing starts without them. *Recommendation: yes.* It changes the rule "never shipped" in `SEED.md`; users still install neither Lean nor Python.
2. **Should users build the library files themselves, or download those that we built?** Building takes E 5 to 25 processor hours for Lean's libraries and 140 to 195 for Mathlib. *Recommendation: offer both.* A download is checked by the kernel on the user's own machine like any other file, so no proof is taken on trust.
3. **Is it enough that for each new Lean version we run the official Lean once, to make the first seeds?** Afterwards our own build makes the same seeds again. The larger price is that we read what changed in Lean's C and C++ and port it by hand. *Recommendation: yes.* Bringing our old seeds step by step to the new source is much more work and ends at the same bytes.
4. **May 20 small files of the package ProofWidgets use its ready-made JavaScript?** It draws pictures in an editor; no proof rests on it. It was made from another language by the tool `npm`, which we would else need. *Recommendation: yes,* and the manual says so.
5. **May the first two slices be built before all of Mathlib runs?** You decided that our own build comes after Mathlib. These two are small, change nothing that is accepted, and then every Mathlib run also tests that we write exactly Lean's bytes. *Recommendation: yes;* the rest waits as you decided.

## How the numbers were measured

2026-12-22, one process at a time under `nice`, machine load about 30, so only processor times are used. T = the pinned toolchain's folder, `leanprover--lean4---v4.35.0`.
- *Rebuilding with pinned Lean:* in `T/src/lean`, `LEAN_PATH=T/lib/lean T/bin/lean -Dinterpreter.prefer_native=false -Dpp.rawOnError=true -Dinternal.parseQuotWithCurrentStage=true -s40000 M.lean -o .. -i .. --setup S.json`,
  S = `{"name": M, "isModule": true, "options": {"linter.coreInternal": true}}`, then `cmp` of the six files with `T/lib/lean`. The first 58 had none of these options; Mathlib's 11 had the package's name, `pp.unicode.fun`, `autoImplicit` false and `maxSynthPendingDepth` 3.
- *Reading and saving again; counts:* Lean programs with `readModuleDataParts`, `saveModuleDataParts` and `importModules`. *C++ lines:* `wc -l` of the source archive. *The longest chain:* a script over the `import` lines. *Packed seeds:* `zstd -10`.
- *LeanForth:* in `T/src/lean`, `bin/leanforth elab --lean-path T/lib/lean --compare T/lib/lean/M.olean --times M.lean`, branch `tr-gaps` at 7daffa10. The times of Mathlib's files are from the survey of ADR 0025.
- *The quotient as steps:* `tests/core/check-block-cases/quot.lift-on-mk.ndjson` cut into a file a declaration, each given to `kss-add` with `tests/support/session-steps.fs` over the base `tests/cli/inductive.ndjson`: seven steps, seven times `ok`.
