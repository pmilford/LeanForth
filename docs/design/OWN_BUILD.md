# Our own build: LeanForth without anything Lean has built

Design for plan rows 9.4.9d (write module files) and 9.4.9e (build Init, Std and Lean, then Mathlib, from source). 2026-12-22; no code, not
reviewed yet. It comes after all of Mathlib runs; it is written now so that nothing built meanwhile stands in its way.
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
2. A few things in Lean's first files that our checker refuses today. `Init/Prelude.lean` stops at one of them, the command that declares quotients.
3. A run that goes through many files in order, each file using those written before it.
4. Speed: a start that is not paid 2,374 times, and imports checked once (ADR 0025, proposed, on branch `tr-lib1`).

**We can demand equality to the byte.** Pinned Lean, run again on 58 library files, wrote exactly the files that Lean's makers ship, every byte (M).
So the test is `cmp`. That is a much stronger test than any we have of `elab`: one wrong word anywhere in our runtime would very likely show.

**What a user gets at the end:** Gforth, LeanForth, the source of Lean's libraries and of Mathlib, and one command that builds and checks them.
Lean's own files are then needed only by us, for comparing; a list of their SHA-256 values does the same job.

**What it does not give.** Being equal to Lean does not show that Lean is right: our kernel is what checks theorems, before and after. And
the seeds cannot come out of nothing: Lean's own source tree carries 2,544 compiled C files to start from (M). We start from one dump, show that the
result does not depend on it, and may then say that the present seeds could be thrown away and made again.

**Cost.** One round over Init, Std and Lean: E 5 to 20 processor hours, once ADR 0025 is built (without it, E 40 to 230). Mathlib: no run of its
own, as the full check of Mathlib writes the files while it checks (E 140 to 195 hours, ADR 0025's figures).

**The first step is small:** `elab FILE.lean -o FILE.olean`, about 330 lines of Forth, tested by `cmp` against Lean. Four questions are [at the end](#questions-for-the-owner).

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

**What is missing (R):** the runtime word `compacted-region-save` (`lean_compacted_region_save`, `module.cpp`; `compact.cpp`); the *package name*, which Lake passes
and which is stored (`modPkgExt`); and the options of a file's package, which `-D` can give already.
One trap: `runFrontend` writes *before* our verdict. So the word writes to a temporary name, and `elab` renames the files only when the status is 0. (Status 0 includes a constant marked NOT PROVED, which rests on `sorry` or another axiom: Lean writes such files too, and the mark is made again at each check.)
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
| `runtime/`: objects, big numbers, strings, tasks, IO, hashes | 10,836 | `src/rt/`; **missing: the writer half of `compact.cpp` (688), `sharecommon.cpp` (478)** |
| `runtime/uv/`: network, timers, signals | 3,587 | not wanted: no library file runs it while it is built (E; slice 4 shows it) |
| `kernel/`: the checker | 5,753 | `src/kernel/`, `src/bridge/` |
| `library/`: `ir_interpreter.cpp`, `instantiate_mvars.cpp`, `module.cpp`, `mk_cases_on`, order of expressions | 6,911 | `src/il/program.fs`, `src/bridge/`, `src/rt/region.fs` |
| `util/`: the driver `lean`, options | 1,577 | `src/cli/elab.fs` |

Facts of the build are constants in `src/rt/facts.fs`: version text, git hash, limits. LLVM (82 functions) is not needed.

**What stops the libraries today.** M: `elab` on `Init/Prelude.lean` stops with status 1 at `init_quot` (line 450: "quotient declarations are not supported yet"); the other
12 messages look like consequences (`Quot` is unknown; not tested). `Init/Core.lean`, `Lean/Compiler/LCNF/PullFunDecls.lean` and `Std/Sat/AIG/RefVecOperator/Zip.lean` end with status 0, and all their constants
(1,141, 53 and 59) equal Lean's. `Init/Data/Option/Attach.lean` ends with status 2 at the second gap below. These four are the only files of the libraries that were tried, besides `Prelude`.

| Gap | Extent | Needs |
|---|---|---|
| `init_quot` (`src/bridge/add-decl.fs:378`) | 1 use, in the first file of all | the kernel has the rule (`src/kernel/quot.fs`); the bridge must call it, for a file that declares its own `Eq` |
| an `unsafe` constant that uses an imported `unsafe` or `partial` one | 382 constants in 127 files: 12 of Init, 4 of Std, 111 of Lean (M). `elab` then stops in `Init/Data/Option/Attach.lean`, and so in all that imports it | the relaxed check for imports; proves nothing, and must not |
| `unsafe inductive`, two rare inductive forms (rows 9.4.9n, o, u) | the first: 4 files (`Lean/Util/FoldConsts.lean:18`, `NumApps`, `NumObjs`, `Lean/LibrarySuggestions/Basic.lean:71`) (R) | the inductive rules in relaxed mode |
| `native_decide` | 2 uses, `Lean/Data/Lsp/LanguageFeatures.lean:472, 503` (R) | nothing: both are `example`s, which no module file holds and nothing rests on; reported as NOT PROVED |
| `sharecommon.cpp`: our `sharecommon-quick` gives its argument back, the state form is missing | the first runs before each definition (`Lean/Elab/PreDefinition/Basic.lean:330`), the second in `bv_decide` alone (R) | stops no file; can change bytes (section 3) |
| heartbeat counts that differ (row 9.4.9z) | files near a limit | the counts of Lean |

The first three change what the checker accepts, so each needs the review gates (Lean's rule read, comparison with Lean, independent review, owner's summary).

## 3. Rounds, and what "equal" means

**Equal to the byte is the right goal (M).** Pinned Lean 4.35.0 built 47 files of Init, Std and Lean again (15 of each, spread by size, and `Init/Prelude` and `Init/Core`) and 11 of Mathlib: **all six files of each
equal the shipped ones**, with one thread or many. It also read and saved again all 653 modules of Init: 3,265 files, none differs. The shipped files are no accident of a machine.

What did change the bytes, or could:

| Cause | Seen or read | What we do |
|---|---|---|
| the package name | M: without `"package": "mathlib"` four of the six files differ; for Init, Std and Lean any name makes them differ | `--package NAME` |
| `Elab.async` false | M: the three `.olean` parts differ | keep Lean's default (on) |
| addresses | R: none is stored. The base address is a hash of the module's name (`module.cpp`), so all pointers are the same on every machine | `region-base` has it |
| order of objects | R: children before parents, by an explicit stack (`compact.cpp`) | the same walk |
| sharing | R: two objects of equal content are written once, *except* big numbers (2^63 and above), references, and what holds them: those are single only when they are one object in memory (`insert_mpz` calls `save`, not `save_max_sharing`) | the same rule. It makes *memory* sharing visible, and our `sharecommon-quick` gives its argument back unchanged, so this can differ: slice 2 looks |
| hash tables' order | R: Lean's hashes, which `src/lib/hash64.fs` computes bit for bit | nothing |
| tables keyed by address | R: 15 files of `Lean/` name `ptrAddrUnsafe`, many of them for `grind` | if a proof term ever depends on it, a named exception |
| order in which tasks run | R: could move numbers of helper names; M: not with 1 thread against many | nothing, watch |
| version text and git hash in the header | R: Lean refuses a file with another hash (`module.cpp:492`) | keep Lean's; see question 2 |

**So "equal" is:** the same bytes, for `.olean`, `.olean.server`, `.olean.private`, `.ir.sig`, `.ir`, and for the seeds. When bytes differ, a second tool says *what* differs (which extension, which constant, only sharing or contents).
A difference is a defect until it is explained; an explained one goes on a list with its reason, and then "equal in content" is asked of that file.
C files are not made: `EmitC` is for a machine without Forth.

**The rounds.** B(n) = the module files of round n, S(n) = the seeds; S0 = today's seeds.

| Round | Runs on | Gives | Shows |
|---|---|---|---|
| 1 | S0, imports only from its own B1 | B1, then S1 dumped from B1 by LeanForth | with B1 = Lean's files: S1 = S0, by SHA-256 |
| 2 | S1, in a folder tree where no file of Lean's build exists | B2, S2 | B2 = B1, S2 = S1: the *fixpoint*; the list of opened files has nothing of Lean's |
| 3 | a **different** seed: S' = the same source compiled by LeanForth with `compiler.extract_closed`, `compiler.reuse` off and another `compiler.small` (`Lean/Compiler/LCNF/ConfigOptions.lean:53-83`) | B3 with normal options | B3 = B1: the result does not come from the *form* of the code that made it |

Two things to be honest about. If S1 = S0 then round 2 repeats round 1 with equal input: it adds the evidence that nothing else of Lean's was read, not a new computation.
And a fixpoint cannot show the absence of a fault that copies itself through the compiler (Thompson's compiler with a trap door). Round 3 makes that harder, not impossible, as S' has the same
ancestors. The stronger form is a compiler of another origin, which nobody has for Lean. **Neither touches theorems:** a wrong elaborator gives wrong or no proof terms, and the kernel, which is ours and not in the seeds, refuses them.

**A new version of Lean is not built from the old one.** Lean's own page says so (R, `doc/dev/bootstrap.md` of the source archive): its source is built by a *stage 0*, compiled C kept in the repository and
renewed whenever the source begins to use its own new features. So seeds of 4.35.0 may fail on the source of 4.36. The way for each version: one dump with the
official Lean (`SEED.md`, as today), then rounds 1 to 3, after which that dump is not needed by anyone. Question 4 asks if that is independent enough.

## 4. Trust

The rule stays: **nothing read from a file is accepted without our kernel.** A module file that LeanForth wrote is no better than a downloaded one. It was written by
the process that ran the file's own code (macros, `#eval`), which can write what it likes.

What a written file is believed for when it is read back:

| Content | Believed for |
|---|---|
| constants | nothing. The kernel checks each one, in this run, before anything rests on it |
| entries (instances, simp sets, parsers), IR | nothing about truth: they steer the elaborator, whose output is checked. Wrong ones cost a proof or a build, never soundness |
| the imports | not alone: they must be those of the source's header (ADR 0025 D14), else a file could leave one out |
| "this file was accepted" | not stored in it, and not believed if it were (ADR 0025 D13) |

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

**Pinned Lean, processor seconds a file (M):** Init 0.82, Std 1.25, Lean 0.88 (means of 15 each, spread by size; largest 10.1). E for the three libraries: 0.6 hours.

**LeanForth, whole runs with today's program (M):**

| File (pinned Lean) | Seeds | Imports | Lean's code | Its own constants, first and second check | Imported constants, both checks |
|---|---|---|---|---|---|
| `Init/Prelude` (4.0 s; stops) | 7.9 | 0.04 | 29.4 | 13.1 (2,525) | 0.2 |
| `Init/Core` (2.5 s) | 8.4 | 0.3 | 23.3 | 5.7 + 4.3 (1,146) | 1.5 + 3.1 (1,004) |
| `Init/Data/Option/Attach` (1.1 s; stops) | 7.6 | 0.8 | 10.6 | 2.4 (145) | 1.2 |
| `Std/Sat/AIG/RefVecOperator/Zip` (1.6 s) | 7.6 | 1.3 | 11.9 | 7.7 + 6.8 (90) | 2.2 + 51 (3,993) |
| `Lean/Compiler/LCNF/PullFunDecls` (0.5 s) | 8.2 | 2.0 | 6.2 | 0.4 + 1.4 (57) | 5.3 + 216 (7,609) |

**One round over the 2,374 files (E), processor hours:**

| Part | Today, a process a file | After ADR 0025 | From |
|---|---|---|---|
| seeds loaded | 5.3 | 0 | 8 s a file (M) |
| imports read | 1 to 4 | 1 to 3 | 0.04 s (Init) to 8.5 s (`import Lean`) (M) |
| Lean's code | 3 to 10 | 3 to 10 | 7 to 13 times pinned Lean's time (M, the five files), and 30% for the sample |
| imported constants checked | 33 to 200 | 0 | 50 to 300 s a file; M: 5 to 221 above, 3 to 1,630 for Mathlib's files |
| own constants checked, twice today | 0.6 to 5 | 0.5 to 5 | 208,149 at 4 to 40 ms; M: 4 to 115 above, 7 on the mean |
| files written, 2.0 GB | 0.1 to 0.5 | 0.1 to 0.5 | Lean reads and writes Init's 385 MB in 7 s (M); 10 to 20 times that |
| **sum** | **43 to 225** | **5 to 19; say 5 to 20** | |

The wall time is bounded by the longest chain of imports, 180 files (M), so 4 processes at a time are used well. Rounds 1 to 3 with the extra compile: four times the sum, E 20 to 80 hours; each only once for a Lean version.
**Mathlib** (8,624 files of its own, 586,173 constants; 406 in the packages it needs): ADR 0025 has E 175 to 195 hours after its slice 2, 140 to 155 after slice 3. Its own build is that run with `-o`: plus E 1 to 2 hours for writing 6 GB.
M, from the `import` lines: Mathlib needs 653 files of Init, 494 of Std, 792 of Lean's 1,227 and 6 of Lake's 165 (`Lake.Util.Casing`, ...), so 1,945 files come before it. Not all of its input is Lean source: 22 files (20 in the package `ProofWidgets`) include JavaScript or drawing text by `include_str`.

**What must become faster first, in this order:** (1) imported constants checked once and (2) one loaded process that is copied, both ADR 0025 slice 2, without which a round costs days; (3) Lean's code as Forth words (row 9.4.9q and after), which is then half of everything;
(4) nothing else: writing, dumping and comparing are small.

## 6. Slices

Each has a Forth review, and tests in every class that applies. Lines are E.

| Slice | Command | Lines (tests) | Done when |
|---|---|---|---|
| **1 Write a module file** (9.4.9d) | `bin/leanforth elab FILE.lean -o FILE.olean [--package NAME]` | 330 (450) | Init's 3,265 files read and saved again are the same bytes; a small file written by us is imported by pinned Lean and by `elab`; `cmp` with `lean -o` |
| **2 The same bytes** | `bin/leanforth elab FILE.lean -o OUT.olean --compare LEAN.olean` | 200 (300) | the survey's 10 Mathlib files and 15 of Init: every byte equal, or the first difference named by part, extension and entry |
| **3 Init from source** (9.4.9e) | `bin/leanforth elab --all Init -o DIR --jobs 4` | 450 (700), and E 150 for `unsafe` over imports; ADR 0025 slice 2 built | all 653 files accepted, no import from outside `DIR`, bytes equal |
| **4 Std and Lean, and our seeds** | the same with `Std Lean`; then `bin/leanforth seeds --from DIR --out SEEDS` | 250 (300), and E 150 for `unsafe inductive` | S1 = S0 by SHA-256; `elab --seeds SEEDS` works |
| **5 Rounds 2 and 3** | `scripts/own-build.sh 2` with Lean's files out of reach | 100 script | the table of section 3 filled in; the list of opened files |
| **6 Mathlib** | `elab --all Mathlib -o DIR` | 50 | the full run of 9.4.9 with imports from our files only; the downloads are no longer a requirement in the manual |

**Slice 1 in detail.** New file `src/rt/region-write.fs` beside `region.fs`.
- *Words that exist:* the format in one place, `olean-header`, `region-base`, `part-base`, `region-head`, `region-span`, `region-fields`, `mpz-to-gmp` (`src/rt/region.fs`; `MODULE_FILES.md`, "What the writer will need"); `slab.fs` (the growing output and the work stack), `memo.fs` (address to
  place, one cell to one cell), `htab.fs` with its two hooks (content to place: the entry is a place in the output, its hash made from the bytes there; the hash is never visible in the file), `hash64.fs` (`murmur64a`), `io-rename`. Constructors' unused bytes are cleared already (`alloc-ctor`, `pad-zero`), as Lean does so that equal objects have equal bytes.
- *Words to write:* `compacted-region-save` and the object that keeps a writer between the parts of one module; `place-of` (address table), `shared-place` (content table), one `put-` word a kind of object in a dispatch table (constructor, array, scalar array, string, big number, thunk, task, reference; a closure is Lean's error), the header, the errors with Lean's texts.
  In `elab.fs`: `-o`, `--package` (a `ModuleSetup` for `runFrontend`), the renaming. The other actions of `region-walk` are not reused as they walk a file and not memory; the kinds' words are.
- *Tests.* Pass: re-save Init; an own fixture with every kind of object, big numbers and shared ones included. Fail: closure, folder missing, disk full, no write permission, error in the source (no file), status 2 (no file). Malformed: the file we wrote, cut at each 8 bytes, is refused by our reader. Interface: pinned Lean imports it; `elab` imports it; `--json`. Resources:
  memory refused at each growth. State: two files in one process, the second equal to one written alone; an old output stays when the run fails. Planted faults: content sharing for big numbers, children in the wrong order, capacity not cut, second part's start, temporary file left.

**What each slice decides.** 1: whether the runtime's objects are faithful at all; if re-saving differs, the reader or the runtime is wrong, and that is found before any elaborator is suspected. 2: whether Lean's code in Forth *does* the same as native, to the byte; the kinds of difference found set the list of section 3 and decide if
`ShareCommon` is ported before slice 3. 3: whether the file can be the message (section 4), and the true hours: if Init takes more than 3 processor hours, speed comes before slice 4. 4: whether anything of Lean's compiler depends on its machine. 5: whether we may write "needs no Lean". 6: only cost.

**Review gates.** Slices 1, 2 and 5 change nothing that is accepted. Slice 3 needs them for `init_quot`, for `unsafe` constants over imported ones and for the message (amendment of ADR 0025); slice 4 for `unsafe inductive`.

## 7. What the present work should do or avoid

*K3 (ADR 0024):*
1. Keep the final environment to the end of the run, and Lean's `Elab.async` at its default. (Both so today.)
2. `--compare` stays an option: without it no file of Lean's for the module itself is read, and no verdict on a declaration depends on it. (So today; it only adds a condition for status 0.)
3. Module files are found by one word (`in-folder`, Lean's search path); a new reader must use it, so that "our folder first, and no other" is one change.

*ADR 0025, slice 2:*
1. D10 hashes all module files before the first file's code runs. Word it as "a module's bytes are read once, by the library process, and hashed in memory"; files made during the run then fit.
2. D7 and D15 read "the file's own built module". Make it optional, and keep "no such module" an ordinary case with its own test.
3. D14: put the message behind two words, one that sends and one that reads, so that a module file can take its place. Do not let the checking copy's code know the form.
4. The order of files comes from the headers of the *sources*, not from the import lists in module files.
5. A module gets its number in the library process when it is read, also in the middle of a run: no table sized once from a list of files that exist at the start (D6's bits, D8's "sized for the whole library" need the *source* list).
6. Carry a package name and options for each file of `--all`, even if nothing uses the first yet.

*Everybody:* no new use of a fact that only the *text* seeds have; when a runtime word knowingly gives other sharing, order or numbers than Lean's, say so in `RUNTIME.md` with the word "bytes", as slice 2 will search for it.

## Risks

1. **One difference of order or sharing that shows in thousands of files and is hard to find** (the biggest). Slice 2 meets it with 25 files, before Init is built; its tool names the first differing entry.
2. **Lean's code in Forth is not fast enough.** Then rounds are nightly runs, still possible; Mathlib's cost does not change.
3. **Files near Lean's limits** (heartbeats, recursion depth) fail with us alone. Row 9.4.9z; how many files are near a limit is not measured.
4. **Untested forms in Lean's 1,227 files**, which no one has run through `elab`; section 2's table comes from counting, not from running all of them. A trial of the 45 sampled files, one by one with today's `elab`, belongs before slice 3 is sized.

## Questions for the owner

1. **Is "every byte equal to Lean's file" the definition of done, with a written list of explained exceptions?** Recommendation: yes. Lean itself reaches it, the test is `cmp`, and nothing weaker finds small faults in our runtime.
2. **May our files carry Lean's version text and git hash in their header?** Recommendation: yes. Without them pinned Lean refuses to read our files, and the bytes cannot be equal. Who made a file is written in a separate build record.
3. **May slice 1 (the writer) be built before all of Mathlib runs?** Recommendation: yes, when a Forth agent is free. It is small, changes nothing that is accepted, and with slice 2 gives an exact test of the runtime that also helps the Mathlib work. Slices 3 to 6 wait, as you decided.
4. **For each new Lean version, is one dump by the official Lean, then thrown away after the rounds, independent enough?** Recommendation: yes. The other way, following each of Lean's own stage 0 steps between versions, is much more work for each version (not estimated) and would end at the same bytes.

## How the numbers were measured

2026-12-22, one process at a time under `nice`, machine load about 30, so only processor times are used. T = the pinned toolchain's folder, `leanprover--lean4---v4.35.0`.
- *Rebuilding with pinned Lean:* in `T/src/lean`, `LEAN_PATH=T/lib/lean T/bin/lean M.lean -o .. -i .. -c .. --setup S.json`, S = `{"name": M, "isModule": true, "options": {}}`, then `cmp` of the six files with `T/lib/lean`. For Mathlib the setup also has the package's name and its options (`pp.unicode.fun`, `autoImplicit` false, `maxSynthPendingDepth` 3).
- *Reading and saving again:* a Lean program that calls `readModuleDataParts` and `saveModuleDataParts` for each module of Init, then `cmp`.
- *Counts:* a Lean program over `importModules` with `Init`, `Std` and `Lean` as roots. C++ lines: `wc -l` of the source archive.
- *LeanForth:* in `T/src/lean`, `bin/leanforth elab --lean-path T/lib/lean --compare T/lib/lean/M.olean --times M.lean`, branch `tr-gaps` at 7daffa10. The times of Mathlib's files are from the survey of ADR 0025.
- *The longest chain:* a script over the `import` lines of the sources.
