# The circle closed, and what Mathlib needs from `build`

Design of 2026-12-31 for branch `tr-own-9` (plan 9.4.9e): slices 4b-2 and 4b-3 of [OWN_SEEDS.md](OWN_SEEDS.md) and slice 3b-4 of [OWN_BUILD.md](OWN_BUILD.md#6-slices) as one package.
What those two pages settle is not repeated here; this one says what is built, in which order, and what is measured. Reviewed on 2026-12-31 (change first, by slice: 3 high, 8 medium, 6 low); this is the text after the answers and a second look: B and C may be built, D not yet.
**M** = measured by a run, **R** = read in the source, **E** = estimated.

## For the owner, in plain words

A Forth that compiles itself closes a circle: the source goes in, the old image compiles it, and the new image is the old one again. We want that for LeanForth:

1. all 2,374 source files of Lean's library go in, and our own `build` makes the module files;
2. from *these* files our own `seeds` makes the seeds, the three files with Lean's elaborator that LeanForth starts from;
3. LeanForth starts from the new seeds and does it all again.

If the new seeds are the old ones to the byte, no program made by Lean is needed for any step *after the first set of seeds*. That first set stays Lean's: somebody has to begin.

**One thing to know about "to the byte".** Lean's makers compile a release with an *older* Lean, which is a little more lenient. One known file (`Lean/Elab/App`), and with it a few records in the seeds, comes out differently from the finished Lean than from the older one.
So the new image is the old one only when LeanForth is *told to play the older Lean* (`--as-stage0`). Without that it writes what the finished Lean writes from the same text. That is Lean's own doing, and both ways are built and compared.

| What it shows | What it does not show |
|---|---|
| On these 2,374 files our Forth writes what the Lean that made the release wrote, to the byte; and without the option what the finished Lean writes (it was run over all of them: one module differs) | That Lean's compiler is honest or right: a fault that Lean has, we have too. Nor anything about code that these files do not run: tactics that only Mathlib uses are compared as text here, not by use |
| The library and the seeds can be made again from the source text, a set of seeds, Gforth, and LeanForth's own Forth (kernel and runtime, written by hand) | A fault of that Forth which repeats itself in each round: only the comparison with Lean's files finds it |
| No change sits in the first seeds that *fails* to copy itself: it would be gone from the new ones | That the *first* seeds follow from the text: a change that copies itself into each new set would go round with it (row "origin" of OWN_BUILD.md) |
| Every constant of the library was accepted by our kernel, which is not in the seeds | That a statement says what its text means: this rests on the seeds, as before |

**Nothing changes in what LeanForth starts from.** The known seeds stay the known ones, also for `--final`; that question is yours and stays open (OWN_SEEDS.md, last section).

**Mathlib** is four and a half times as many files, from eight packages with settings of their own. `build` needs a list of the packages for it. The work is E 90 processor hours or more: by the clock E 19 to 24 hours with four jobs, a day with nothing else on this PC and not a night. So it must be able to *stop and go on*. Two things stand in the way today, and section 3 has the way out of both: some of Mathlib's own checks open files by names that our records cannot follow, and a build that goes on checks all proofs anew, one after another, E 10 hours. Neither needs you to trust a stored verdict.

## 1. The whole library with one command

`bin/leanforth build Init Std Lean --source T/src/lean -o DIR --as-stage0 -D ...`

| New | How |
|---|---|
| **Several modules** | `bd-library` becomes an Array; the walk over the headers starts from each in turn, in the order given; a module met before is not met again. The report's `asked for:` and the JSON's `library` name them with a blank between (no module's name has one). `--limit` counts over all. The same name twice is no error |
| **`--as-stage0`** | as OWN_SEEDS.md, section 4, has it: `internal-is-stage0` answers what the command line said, from a context record of `src/rt/externs.fs`; set while the line is read, so before the seeds are loaded and Lean's closed term is computed. *Each module met* must be `Init`, `Std` or `Lean` or lie below one, else status 4, as a source could import another library's. It stands in the report, in the JSON and in the beginning of each record, there only when it is on: records made without it stay as they are. `seeds` counts the modules made so, in its report and as `asStage0` |

Going on from an earlier build is there since 3b-3 and stays. **Only the option can make a module differ from Lean's shipped one, by the rule in OWN_SEEDS.md, section 3:** a difference is ours until pinned Lean, here, writes the same bytes as we do.
So the list of such modules is made by *pinned Lean alone*. It has run over all 2,374 files (M, 2026-12-31, one file at a time, each with `linter.coreInternal`): 2,373 come out as shipped, and one does not, `Lean.Elab.App`. The list is made over the *shipped* imports: a module that is not on it but imports one that is, and differs in b2, is run by pinned Lean once more over `OUT/b2` before it is called a fault.

**Why the build without the option may not be left out:** the option takes any constant for the name of a syntax. A syntax that LeanForth lost by a fault of its own would pass unseen with it; b2 finds it.

**Lake** is compiled by the older Lean too (R, `stdlib.make.in`, `PREV_STAGE`). The option is not for it: nothing of the circle needs Lake. Its 6 files that Mathlib imports go onto pinned Lean's list before the trial compares them.

**Memory (E):** the library process 7 to 8 GB at the end, a copy at most 1 GB of its own; 12 GB free are asked before a start, and each process has a limit. **Time (E):** 1.3 to 1.6 hours with two jobs, 2 processor hours.

*Why the trial of 30 December is not simply gone on with:* its LeanForth (03908550c) is 425 commits old, and a record fits only the LeanForth that made it. The 1,045 modules of `Lean` that it accepted would be made again by any newer one; the old program for the last 182 would tell of a program that nobody has.

## 2. The circle

One script, `scripts/own-circle.py OUT`, whose steps are the rounds of OWN_SEEDS.md, section 5. It goes on where it was stopped, and writes one line of JSON a step. It is run from a detached checkout, as an edit in a worktree makes every record invalid.

**Its own lines are not believed.** Each holds one sum over LeanForth's files, all of `src`, `bin` and `scripts` (not the commit: a file can be edited), one over Gforth's program, images and library, one over the source texts, the seeds' sums, the options, for b2 and s2 one over pinned Lean's list, one over all files that the step wrote, and one over what it said. Before a step is passed over, all of these are made again from the disk; when one differs, the step is run. And what must come out is judged again in every case.

Of the checkout the steps see `src`, `bin` and `scripts`, the three that are summed, and nothing else. The script runs nothing (NOT RUN) from a checkout that holds `.tools`, nor when Lean's shipped files lie in, or around, any folder that a step is shown.

| Step | Command (under `bwrap`: Gforth, LeanForth, the source texts, the seeds of the round, `OUT`; nothing else of the toolchain) | Wanted |
|---|---|---|
| b1 | `build Init Std Lean --as-stage0` on S0 | all 11,870 parts are the shipped ones |
| s1 | `seeds --from OUT/b1` | its report says 2,374 modules, all built here, all as by a stage 0, none with own seeds; S1 = S0, index too. *(The bytes alone could not tell our files from Lean's.)* s2 and s3 are asked the same: none as by a stage 0, and for s3 all with own seeds |
| b2 | `build Init Std Lean` on **S1** | differs from b1 in exactly the modules of pinned Lean's list, and has pinned Lean's bytes there |
| c2 | `check --olean Lean --session` on `OUT/b2`, another process, from nothing | every constant accepted once more; the three axioms, and one constant NOT PROVED, `sorryAx` itself, as Lean's `Init.Prelude` declares it. Unsafe and partial constants, its eight `unsafe` axioms (`lcProof`, `lcErased`, ...) among them, are left out here and counted; `build` had them in its relaxed check. E 0.5 to 1 processor hour |
| s2 | `seeds --from OUT/b2` on S1 | differs from S1 only in the records of those modules, each named by `scripts/seed_compare.py` |
| b3, s3 | the same on **S2**, by `--own-seeds` | b3 = b2, s3 = s2 |

- *The comparison with the shipped files is outside the shut-in part.* The script holds a list of their SHA-256, made before the first step, and compares the sums; the steps never see the files.
- *b1 to s1 is the claim* "seeds from our own files"; b2 and c2 are "a build and a check that start from them"; b3 says that the result makes itself again. If S1 is not S0 the script stops: that is a defect.
- *One frozen commit.* Any change of a source of ours makes every record invalid. So: b1 and s1 once early, as soon as the option is there, to find differences; all steps once more on the reviewed head.
- *Disk (E):* 7 GB for three rounds and their seeds; 189 GB are free (M).
- *The sample on S2,* the other engine, and the fault tests are those of OWN_SEEDS.md, section 5.

## 3. Mathlib

### What it needs (M, from the import lines and the Lake files)

| Package | Modules | Options of its own build | Others |
|---|---|---|---|
| Init, Std, Lean | 653, 494, 792 | the four of section 1 | no package name |
| Lake | 6 | the same (R, to be tried) | sources in `src/lean/lake`; no package name |
| batteries | 195 | `linter.missingDocs=true` | |
| Qq, aesop, plausible, LeanSearchClient | 14, 132, 13, 4 | none | |
| importGraph | 35 | none | |
| proofwidgets | 13 | none | `include_str` of ready-made JavaScript (question 4 of OWN_BUILD.md) |
| mathlib | 8,625 | ten: `pp.unicode.fun`, `autoImplicit`, `maxSynthPendingDepth` and seven `weak.linter...` | |

10,976 modules, all with a `module` header.

### The list of packages

`bin/leanforth build MODULE.. --packages FILE.json -o DIR`, in place of `--source`:

```json
{"format": "leanforth-packages", "version": "0.1", "workspace": ".", "packages": [
  {"roots": ["Init", "Std", "Lean"], "folder": "../lean/src/lean", "options": ["linter.coreInternal=true", "..."]},
  {"name": "mathlib", "roots": ["Mathlib"], "folder": ".", "options": ["autoImplicit=false", "..."]}]}
```

- A module belongs to the package that has the first part of its name among its `roots`; a root stands in one package only, and a module without one is an error before any code runs (status 4).
- `folder` is meant from the place of the file, not from where the build was started. `options` are texts as after `-D`; `-D` beside `--packages` is a usage error: it would change Init, Std and Lean too, and so make 1,945 modules again.
- **`workspace`** is the folder in which Lake would be started (default: the list's own). *Each file's copy makes it its current folder.* Mathlib's options switch on a linter that opens `Mathlib.lean`, `scripts/forbiddenDirs.json` and `Mathlib/Init.lean` by relative names (R, `Mathlib/Tactic/Linter/Header.lean:187`, `DirectoryDependency.lean:290`).
  Started elsewhere it is silent or fails (M, the review, pinned Lean); and our record cannot follow a relative name, calls the file `gone`, and fits no later run. So a relative name is meant from the workspace, and the record keeps it as its place there, with a mark of its own, `@/`, *set where the file is opened, by how the name was given*, not by where the file lies (Mathlib's own folder is both). `./` means the folder of the sources (`lasting-name`, `file-found`). `Mathlib.lean` is then an input of nearly every module of Mathlib: whoever adds a file to a library and to that list has all of it made again, which the manual says. Folders of packages are made absolute first. An *existence test* is in the record too, with its answer, and is asked again (`asked`, ADR 0025, W9; since the second look, N1).
- `name` is what Lake calls the package. It goes into the names of private constants, so into the bytes. The word that hands it to Lean is there (`elab --package`).
- Written by hand, as Lake files are programs. A test holds the one for Mathlib against the pinned Lake files, with the readers that `scripts/mathlib-survey.py` has (`table_options`, `mathlib_options`). JSON Schema, strict reading, at most 1 MB.
- *In the code:* a package becomes a record `/pack` (name, folder, its real path, options); `--source` and `-D` make one package that takes every root, so there is one way through the build and not two. `source-of`, `this-module`, `record-sources` and `head-said` ask the module's package. The record gets `package`, only when there is a name. Reader and `/pack` are a file of their own, `src/cli/packages.fs`, so that `elab --all` can take the same list later.
- **The report** names the list's SHA-256 and, for each package used, its name, folder and options, as text and in the JSON (`packages`); the member `options` at the top stays for a build by `--source`.
- **`-o` is asked against every package's folder** (`?no-sources`, `?not-source`), as today against the one of `--source`. So DIR cannot lie in Mathlib's own folder, and the manual says it.
- **The environment.** Mathlib's code asks for `CI` and `TRY_AT_EACH_STEP_TACTIC`, which no record knows. The command in the manual starts with a fixed one (`env -i` and what LeanForth needs).

### Several processors

| Work | Who | Mathlib with all below it, E (from the 85 processor hours of [LEANFORTH_TEXT.md](LEANFORTH_TEXT.md), "Time", and ADR 0025) |
|---|---|---|
| Lean's code on a file, first check | a copy a file, `--jobs N` side by side | 75 processor hours |
| reading, checking, writing | the library process, one after another | 10 to 11 |

*The numbers of the table are too low.* The 85 hours are from surveys *without* Mathlib's linter options, seven of which a build sets; nobody has measured them with us. And for each file a copy reads the bytes first while the library process waits, and a copy of a process of 14 GB takes time to make: E 1 s a file, so 2 to 3 hours more for the library process.

By the clock on this PC: **4 jobs, E 19 to 24 hours**. Memory is the nearer limit: the library process at the end E 14 to 20 GB (ADR 0025), a copy 1.5 to 2.5: of 39 GB, 4 jobs, 6 at most, and nothing else running. The library process itself would be the limit from about 6 jobs on.
The headers' message holds all sources: E 130 MB of the 256 MB allowed. Mathlib may double, not more.

### Going on, for Mathlib

Today a second run believes no check, and that stays. For Init it costs 5 processor minutes; for Mathlib E 10 hours, one after another, before the first new file. **No stored verdict is the answer, but helpers:**

- A build that goes on *begins* with the modules whose records fit. They are only read and checked; no code of any file runs.
- So that part can use the helpers of [ADR 0031](../adr/0031-import-checks-in-parallel.md) (`src/bridge/ahead.fs`): the library process writes the constants ahead, copies of it check them, and it publishes what they found, in order. Its rules D9 and D10 are kept by the order of work: **the old modules are judged first, the last helper has ended, and only then is the first copy with a file's code begun.**
- *A helper that is lost, late or broken* means that this process checks those steps itself, and the build goes on, with status 0 when all is well; a refusal means the walk again without helpers. Neither can become "accepted".
- *What is trusted* is what ADR 0031 already trusts for one file: that a copy's word counts as this process's own check. Every constant is checked in every run, as today.

**Slice D is not ready to be built.** Its amendment of ADR 0031 (and of ADR 0025, W5b) is written *after the trial*, from the trial's numbers, and gets a trust review before any code. It has to settle (second look of the review, S3 to S5):

| Point | What the amendment says |
|---|---|
| Gain | Called for each module, helpers win almost nothing: 95 constants a module on average, 400 steps a helper, and unsafe or partial constants (in 561 of 1,045 modules of `Lean`) wait for all helpers. So constants are written ahead *across* modules. First measured: the checking time of the old modules |
| When a module counts | A module is *settled* (verdict of each constant, its names by its own view (W4), second proofs, counts, given out) only after its last slot is published, in order, and no later module before it: an open slot cannot tell what its step used. At the first thing that is not plain, all after the last settled module is closed and forgotten, and the build goes on without helpers |
| The order | Old modules first, in their order, then the rest: the same for every number of helpers. After a changed source it is not the order of a build in one go, so which of two twin theorems is the first can differ, and BUILD.md says which lines of the report |
| What fits | That a part on the disk is still the recorded one is known only when it is read. A module whose part does not fit goes, with all that rests on it, to the second part; so does one whose import was made again to the same bytes |
| Copies | The copy that reads a module's bytes first is of another `/copies` record and runs beside helpers. It runs no file's code, which D9 allows; `ahead.fs` asks for one record in its header. And which option gives the number of helpers |

If the measurement then asks for more: judge the old modules *beside* the new files, as a third state "taken, not judged yet", with changes to rules W1 and W7 of ADR 0025. `build --kept`, which would believe a file on the disk, comes last, and is no question to the owner now.
In every case the finished library gets one `check --olean Mathlib --lean-path DIR --session` from nothing (M 2026-12-24: 383,293 constants in 5.1 hours).

### The trial

`Mathlib.Order.Lattice` with all that it imports: 146 files of Mathlib, 228 of its packages, 5 of Lake. It reaches no file of ProofWidgets, Plausible or LeanSearchClient, so one module of each is asked for beside it, E 30 files more, the ready-made JavaScript among them. (That JavaScript may stay: the owner's yes of 2026-12-31. The report names every file that was read besides the sources, as used as it is and not made here; the JSON has them as `readBesides`.)

- **Into a folder of its own, over a library built without `--as-stage0`.** A record of b1 begins with that word and fits no build of Mathlib, so in b1's folder its files would be made again, *over* the evidence for S1 = S0. The library modules it needs, 1,332, are made by the same LeanForth in the trial's own run: E 1 to 1.5 processor hours. The four options stand in the list in the order of section 1, as a record compares them as text.
- **Wanted:** every part Mathlib's own, by the shipped files; and *a difference is ours until pinned Lean, here, writes our bytes* (ten files of the published build differ from a fresh run of pinned Lean, PROJECT_PROGRESS.md, 2026-12-26).
- **Measured:** the processor time of the copies; of the library process in three parts, reading, checking and making copies; its memory by constants and by MB of module files; the order's search (`ready-first` begins at the first module each time, E minutes over 10,976); all with 2 and with 4 jobs. And ten files with and without the seven linter options. From that the table is reckoned anew.
- **The command** has `--max-seconds`, `--max-memory` and `--free`: without the first, one file that never ends holds a run of a day.

## 4. Slices

New lines of source, and of tests in brackets, are E.

| Slice | Has | Lines | There already | Tests beside the usual classes |
|---|---|---|---|---|
| **A** | several modules; `--as-stage0`; `seeds` tells of it | 60 (130) | `held-more`, `walk`, `dotted-gap?`, `j-flag` | a private `Init` whose `@[macro NAME]` names a constant that is no syntax: accepted with the option, refused without; a record of the other kind is not taken over; the option after the modules; another library's module, asked for or imported: status 4. Faults: set after the seeds are loaded; missing in the record; the second module not walked; not counted by `seeds` |
| **B** | `scripts/own-circle.py`, `scripts/seed_compare.py`; first run of b1 and s1, *told to the owner then* | Python 200 and 60 (150) | `scripts/olean-diff.py` | small doubles: a part that differs on the list, one off the list, one on it that does not differ; a step that failed; going on after a kill; a line of another LeanForth; a part changed after its step |
| **C** | `--packages` with `workspace`, its schema, Mathlib's list; the trial | 190 (300) | `elab --package`, `json.fs`, the strict reader of `build-record.fs`, the readers of `mathlib-survey.py` | malformed lists (a root twice, no folder, an unknown member, a number for a name); a file of one package importing another's; options of one not in the other; a changed option remakes that package and what rests on it, nothing else; DIR in the folder of the second package. A file whose code opens a relative name is taken over, and made again when that file changes; two starting folders give the same records, with DIR, the list and the seeds all named relatively. Fault: the current folder not set |
| **D** | helpers in the first part of a build that goes on; *after C's trial: the amendment, its trust review, then the code* | 200 (300) | `ahead-for`, `ahead-over`, `al-helpers` | the same report and records with 1, 2 and 4 helpers, a refused old module and a lost helper among them; a file's copy holds no helper's pipe. Faults: a file begun before the last helper has ended; W4 asked while a slot is open; W4 asked with the next module's view; a module settled before one that it imports |

After C: Forth review and trust review of A to C together, answers, then all steps of section 2 on that head. They do not wait for D, which matters for Mathlib alone.

**Trust.** Nothing changes in what the kernel accepts. `--as-stage0` and an option of a package change what a text *means* to Lean's elaborator, never a check; both are told and recorded. Slice D lets `build` rest on ADR 0031's helpers, by the rules that stand there; no verdict is stored. A list of packages comes from the user, like a command line; it is read before any file's code runs, and never again.

**Risks.** A difference among the last 182 files of `Lean`, or in the option's effect on other modules than `Lean.Elab.App`. The library process may pass 12 GB with all of `Lean` in it. Machine code or a kept term could answer for `internal-is-stage0` with an older answer: slice A's test asks the running system, not the word alone.
