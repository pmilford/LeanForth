# Review of tr-own-9, slices A to C

Range `9816b0ec9..2dfe84de2`. Findings: 1 high, 4 medium, 7 low. **FIX FIRST** (H1; M1 to M4 are small and belong in the same round).
No way was found by which an unchecked constant is accepted. H1 is about a module that is *taken over* although this build would refuse its file.

## High

**H1. A record made in one workspace is believed in another, and by `--source`** (`src/cli/build-record.fs:218` `lasting-name`, `src/cli/build.fs` `opened-here`).
A name that the file's code gave relatively is made whole, and then `lasting-name` asks the package's folder *before* the workspace. When the file lies in both
(Mathlib's own list: both are `.`), the record says `./rel`, not `@/rel`. A later run whose workspace is elsewhere looks below the package's folder, finds the old file unchanged and takes the module over, though its code would now open another file. The head of the record does not name the workspace. The design (section 3) says the opposite: "a relative name is meant from the workspace, and the record keeps it as its place there, `@/`".
Shown with the known seeds and real Lean files (`review-slices/e2e.py`, `e2e2.py`; the theorem of `My.lean` is true only if `rel.txt` can be opened):

| Run | Result |
|---|---|
| `--packages`, workspace = the package's folder, which has `rel.txt` | status 0, `My` made; `"opened":[{"name":"./rel.txt"...` |
| same DIR, workspace `work`, without `rel.txt` | **status 0, `My` taken over** |
| the same with `--final` | status 1, `My` refused |
| a list with one package without a name, then `--source` with the same `-D`, started elsewhere | **status 0, taken over**; with `--final` status 1 |

The second case is new with this branch: before it a relative name under `--source` had no sum and never fitted.
*Repair:* decide by how the name was *given*, where that is still known: `opened-here` notes a relative name as `@/NAME` (sum and mark taken of the whole name), `lasting-name` keeps `@/` as it is, `opened-one` asks `file-mark` of `file-found`'s name. Whole names go on as before: `./` or whole; the `rc-space` line of `lasting-name` can then go.
*Tests:* in `tests/cli/build.fs`, workspace `a` (the package's folder) and then `w`, each with its own `rel`: `One` must run again; a list's DIR gone on with by `--source`. A planted fault that asks the folder first. Today's tests keep the workspace apart from both packages, so they cannot see it.
> **Answer (1cd7ad3b2):** taken as proposed. `opened-here` notes a relative name as `@/NAME`, with mark and sum of the file itself (`file-noted-as`, units.fs); `lasting-name` keeps it; `opened-one` asks the mark of `file-found`'s name; the `rc-space` line is gone. Tests in build.fs: workspace `a`, which is the package's folder, then `w`, each with its own `rel`, and then `--source`: `One` runs again each time. Fault `opened-by-place`. Left open and now in BUILD.md: what code learns by asking for its *current folder* is in no record, as with the environment.

## Medium

**M1. `own-circle.py` passes over steps after LeanForth's launcher changed** (`scripts/own-circle.py`, `key`). The sum has `src`, `bin` and `scripts/dump_ir.lean`. But `bin/leanforth` sources `scripts/start-limit.sh` and `scripts/leanforth-run.sh`, which choose the engine, the entry, machine code and stack sizes, and `check` (c2) reads `scripts/gforth-options`. Shown: a line added to `leanforth-run.sh`, then "b1: made before, as wanted", 0 runs. (`build`'s own records do hold the start scripts.)
*Repair:* one list for both uses: what is summed is what is shown. `shut_in` binds `src`, `bin` and `scripts` instead of all of `ROOT`, and `key` sums those three. Then nothing that a step can read in the checkout is outside its key.
> **Answer (1cd7ad3b2):** taken as proposed: `src`, `bin` and `scripts` are what is shown and what is summed (`OURS`). Fault `circle-key-ours`.

**M2. Only a folder called `.tools` in the checkout is refused** (`go`). The claim is "no file of a Lean program is in reach". With the toolchain elsewhere below the checkout, or below Gforth's prefix, the script goes on and the steps see `lib/lean`. Shown: `--lean ROOT/tool/bin/lean`: b1 was begun, and `shipped_in` lies below a folder that is shown.
*Repair:* NOT RUN when `shipped_in` lies in, or holds, any path that a step is shown; keep the `.tools` question. M1's repair removes most of it. The refusal of `.tools` itself works.
> **Answer (1cd7ad3b2):** taken: NOT RUN when the shipped files lie in, are, or hold any folder that a step is shown, OUT, the seeds, Gforth's prefix and the system's among them; `.tools` is still asked. Fault `circle-in-reach`.

**M3. s1 does not ask what the design wants of it** (`wrong`, "s1"). OWN_CIRCLE.md, section 2: "2,374 built here". The script compares the seeds' sums alone and never reads `s1.txt`, where `builtHere`, `modules`, `asStage0` and `firstNotBuiltHere` stand. That count is the evidence for "seeds from *our* files": b1's bytes equal Lean's, so sums cannot tell them apart. When `build` writes no records (`noRecords`), s1 passes.
*Repair:* for s1, s2, s3 read the JSON and want `builtHere == modules`, `asStage0 == modules` for s1 and 0 for s2 and s3, `withOwnSeeds` all for s3 and 0 before; and b1's `noRecords` absent. The double in the tests must print that JSON.
> **Answer (1cd7ad3b2):** taken: s1, s2 and s3 want `modules` and `builtHere` equal to the number of modules in the build's folder, `asStage0` all for s1 and else 0, `withOwnSeeds` all for s3 and else 0; b1 to b3 want a whole report without `noRecords`. What a step said counts in its line as what it wrote does. Faults `circle-whose-files`, `circle-stage0-uncounted`, `circle-no-records`, `circle-said-unasked`.

**M4. Nine of ten faults of mine were not found by the changed tests** (private copy; the tenth, a wrong package name given to Lean, was found, and so was a control).

| Fault | Test |
|---|---|
| `key`: `shutIn` always false (a step made with `--open` counts as shut in) | test_own_circle.py: OK |
| `key`: Gforth's sum replaced by a count | OK |
| `key`: `seeds` empty | OK |
| `made`: "what the step rests on changed while it ran" never asked | OK |
| `check_told`: lines `refused` and `PARTIAL` passed over | OK |
| `check_told`: "no whole session" never said | OK |
| `j-package`: `name` left out | build.fs passes (`elab_build.py` asks it) |
| `.packages`: the workspace left out of the text | build.fs passes |
| `.packages`: names packages that no module is of | build.fs passes (only the JSON is asked) |

The first six are the guards against an old judgement, the point of slice B. And `faults.d/tr-own-9.toml` has no fault for `own-circle.py` or `seed_compare.py`.
*Repair:* a test for each, and planted faults for `key`, `fits` and `check_told`.
> **Answer (1cd7ad3b2):** a test and a planted fault for each of the nine (`circle-key-open`, `-gforth`, `-seeds`, `circle-changed-meanwhile`, `circle-check-refused`, `circle-check-unended`, `build-package-name-unsaid`, `build-workspace-unsaid`, `build-packages-all-told`), and `circle-key-sources`, `circle-key-list`, `circle-judged-once` besides. Three of the author's own had survived too (`build-in-second-package`, `build-made-in-package`, `build-workspace-passed`): tests added; five of older branches were stale: renewed.

## Low

- **L1. A run that was cut can stay stuck.** `steps.jsonl` with half a last line, or an empty `shipped.json`, ends every later run with a Python traceback (shown for both). It fails closed. Drop an unfinished last line; write `shipped.json` under another name and rename it. Say in b1's line the sum of the list that it was judged by: the list is taken once and never compared with the disk again.
  > **Answer (1cd7ad3b2):** taken: half a last line is taken away and its step run again; `shipped.json` is written under another name and renamed; b1's line has the sum of that list (`shipped`).
- **L2. `--as-stage0` is not in the JSON line of a module** (`j-module`), only in the last one; `seeds` is in both. A build that is killed leaves lines that do not say it. Add `j-stage0` there, and to the schema.
  > **Answer (1cd7ad3b2):** taken, with the schema.
- **L3. The branch "cannot go to the workspace" (`run-there`) is run by no test.** Test it (a workspace removed after the list was read) or give the reason.
  > **Answer (1cd7ad3b2):** taken: `gone-there` in build.fs; fault `run-there-goes-on`.
- **L4. The list's bytes are never freed** (`list-bytes`, `list-taken`), and the whole file is read before the limit of 1 MB is asked. Free them with `finally` round `list-parsed`; ask the size first.
  > **Answer (1cd7ad3b2):** taken: the size is asked first, and the bytes are freed by `finally`.
- **L5. JSON `stoppedByLimit`** says only that some module was left out; the text names it. With several modules the JSON should too. The schema's text still says "the module named".
  > **Answer (1cd7ad3b2):** taken: `stoppedBefore` names it; the schema's text is corrected.
- **L6 and L7:** see Reuse.

## Trust: the questions asked

| Question | Answer |
|---|---|
| Does each package keep "no file's own code in the process that accepts"? | Yes (read): the list is read before the first copy; options, name and the current folder are set in the file's copy alone (`this-module`, `run-there`); judging and writing are unchanged |
| Can one package make another's module count as built or checked? | None found. A root is a whole first part and stands once; the only search path is DIR; the sums of the imports are in each record. Tried: a file whose workspace holds DIR writes `out/Init/Prelude.olean` by its relative name: refused, the file is Lean's still |
| Records of other options, seeds, `--as-stage0`, another LeanForth | Not believed: all in the head; the seeds' bytes and start scripts are in LeanForth's sum (read). **Another workspace: believed, H1** |
| Names in the list that leave the folder, are links, or name a folder twice | *Not* refused, by design: folders are the user's, like `--source`; `cd -P` gives the real path, asked against DIR for every package. Two packages in one folder do no harm, as their roots differ. A root twice is refused |
| Can `--as-stage0` hide a difference? | The report's head, its last JSON line and the record say it; see L2. Any module outside the three libraries is refused, imported ones too |
| Does own-circle.py pass on an old judgement? | It judges the outcome again each time (my control fault was found), but M1, M3 |
| A checkout with `.tools` | Refused; M2 for other places |

c2 is whole: `Lean` reaches all 2,374 modules (counted from the import lines).

## Reuse

Searched: the word index and `src/` for `slab-claim-one ?room`, `mk-empty-array over !`, `any?`, `find-index`, `current-dir`, tables with `Init Std Lean`; `check-duplicates.py`: 192 known groups, none new; `check-lib-callers.py`: clean. `held-more`, `unit-zeroed`, `cannot`, `real-folder` are used well. To be repaired, or a plan row, before the merge:

- **L6. Loops and tables that exist.** `pack-used?` is `any?` by hand:
  ```forth
  : of-pack? ( pack k -- pack flag ) mod mod-pack over = ;
  : pack-used? ( pack -- flag ) bd bd-mods slab-count ['] of-pack? any? nip ;
  ```
  `stage0-built?` writes out `Init Std Lean`, which `seeds.fs:119` has as the table `seed-roots`: put that table into `build.fs` and ask it by `texts-find`, as `?member` does.
  > **Answer (1cd7ad3b2):** both taken; `seed-roots` stands in build.fs now.
- **L7. Copies left.** "claim, `?room`, erase" is still in `src/text/open.fs:46` and `src/text/piece.fs:161`, which cannot load `bridge/words.fs`: the general word belongs into `lib/slab.fs`. `src/bridge/session.fs:343` has the first half of `held-more`.

New state: `packs` (packages.fs) and `stage0-told` (externs.fs), both context records, written while the line and the list are read, before any copy. No new global.
> **Answer (1cd7ad3b2):** taken: `slab-claim-zeroed` in lib/slab.fs, used in all eight places, and `unit-zeroed` is gone; `held-array` (rt/array.fs) is the first half of `held-more`, and session.fs uses it.

## Forth style

Metrics (7 files): 624 words, 60 % of 1-2 lines, 39 % of 3-5, none longer; no line over 90; no word without a stack comment. Stack comments agree with the code where traced (packages.fs whole; the changed words of build.fs, build-record.fs, seeds.fs). `sources-wrong?` is hard to follow; clearer:
```forth
: one-source? ( -- flag ) bd bd-source absent-arg? bd bd-packages absent-arg? <> ;
: options-beside? ( -- flag ) bd bd-packages absent-arg? 0= el el-defines @ 0<> and ;
: sources-wrong? ( -- flag ) one-source? 0= options-beside? or ;
```
> **Answer (1cd7ad3b2):** taken word for word; BUILD.md has the sentence on a changed workspace.

Help, BUILD.md, COMMAND_LINE.md and the schemas agree with the command. BUILD.md needs a sentence on a changed workspace once H1 is repaired.

## Run, and not run

Gforth 1.0.2, private copies in `.claude/work/own/review-slices/`: `tests/cli/packages.fs`, `tests/cli/build.fs`, `test_own_circle.py` once each (pass); the ten faults and a control (`mutate.py`); `circle-probe.py`; seven builds of up to 6 small modules on the known seeds.
Not checked: own-circle.py under real `bwrap` and on the real library; `--as-stage0` on real files; Mathlib's list against its Lake files; `elab_build.py`; the author's faults; gforth 0.7.3; coverage. My reading of the seeds' part in LeanForth's sum was not tried with a second set of seeds.

# Second look

Range `2dfe84de2..c1fe01f1f`. **GO**, with N1's and N2's sentences put right before the merge (documents only; no third look needed). New findings: 1 medium, 2 low.

## 1. Are the findings repaired?

All 12: yes, read in the source; those below were also tried.

**H1**, with real Lean files and a private copy of the seeds (`review-slices/e2e3.py`). A list made in the package's own folder, then the same DIR with workspace `work`, which has no `rel.txt` but has an `absent.txt`; beside it a build from nothing in `work`:

| What the file's code does | Record | Same workspace again | Workspace `work` | From nothing in `work` |
|---|---|---|---|---|
| opens `rel.txt` | `@/rel.txt` | taken over | run again, refused | refused |
| opens `./sub/../rel.txt` | `@/./sub/../rel.txt` | taken over | run again, refused | refused |
| opens `absent.txt`, wants it not to be there | `@/absent.txt`, `gone` | run again | run again, refused | refused |

**M2** under real `bwrap` (`bw.py`, which the first look had not run): a step sees `bin`, `scripts`, `src` of the checkout and `src` of the toolchain; `/proc/PID/root` of a process outside is refused by the system. `build Init.Coe --as-stage0` and `check --olean --session` work with only the three folders shown.

**Ten new faults of mine:** nine found (mark taken of the noted name; mark taken of the other name; relative name noted whole; one cell zeroed; a failed claim that says ok; `asStage0` left out of a module's line; `stoppedBefore` left out; "lies among Lean's files" not asked; OUT and the seeds not asked). Not found: the list's bytes not freed (`list-let-go`), at most 1 MB, once: no action needed.

## 2. `slab-claim-zeroed`

Eight places use it, the six new ones of the diff among them. In each the slab is opened with the very structure that was erased before:

| Place | Unit | Opened in |
|---|---|---|
| `ahead.fs` `chunk-new` | `/ahead-chunk` | ahead.fs:245 |
| `units.fs` `unit-read` | `/handed` | units.fs:382 |
| `elab-all.fs` `item+` | `/item` | elab-all.fs:211, final-run.fs:64, build.fs:303, warm.fs:361 |
| `elab-output.fs` `part-new` | `/part` | elab-output.fs:166 |
| `packages.fs` `pack-new` | `/pack` | packages.fs:79 |
| `build.fs` `mod-new` | `/mod` | build.fs:303 |
| `text/open.fs` `opened+` | `/opened` | read.fs:604 |
| `text/piece.fs` `piece-new` | `/piece` | piece.fs:165 |

So size and zeroing are as before. Address, alignment, growth and ownership are `slab-claim-one`'s, unchanged. Without memory the outcome is the same, nothing is erased or claimed, and each layer's own `?room` throws as before (`text-full` in `src/text`). Tests in `tests/lib/slab.fs`: used memory, the unit before it, full, a slab that is not live; fault `claim-zeroed-not`. It is in the generated word index.

- **N2 (low).** `docs/development/FORTH_LIBRARY.md`, the page with each library word's profile, does not name it. Add a sentence to the slab's part: algorithm, cost (one claim and one erase), callers.

## 3. The limit stated in BUILD.md: can it make a record count for a wrong result?

**As it is written, no. For its neighbour, the question whether a file exists, yes.**

- *Current folder: no.* This runtime does not have `IO.currentDir`, `IO.Process.getCurrentDir` and `IO.FS.realPath`. The refusal is noted even when the code catches the error; the module ends with status 2 and gets no record. Tried with `getCurrentDir`: status 2 in all four builds.
- *Existence: yes.* `System.FilePath.metadata` (so `pathExists`, `isDir`) with a relative name is in no record. In the same four builds a theorem that is true only when `rel.txt` is there, and one that is true only when `absent.txt` is not, were both **taken over with status 0 in workspace `work`; the build from nothing there refuses both**.
- *A whole name that means the current folder: yes.* `/proc/self/cwd/rel.txt` is recorded as it stands. The first process, which judges the record, asks it in the folder where the build was *started*. Same result: taken over, refused from nothing. Contrived.

In every case the constants were accepted by the kernel again; what is wrong is that the module counts as what this build would make.

**N1 (medium): the manual names the harmless case and only half of the real one.** It says "that a file was *looked for* and was not there is in no record". That it *was* there is in none either, and another workspace changes both. Mathlib does ask (`Linter/Header.lean:189`, `Linter/DirectoryDependency.lean:400`, `Linter/DocPrime.lean:74`, `Tactic/Core.lean:270`). The three linters go on to open a file that is there, so it is then in the record; one that appears later is not noticed.
*Repair now:* in BUILD.md, in place of the words on the current folder: "Whether a file is there, when the code only asks, is in no record. After a change of `workspace`, or of which files are there, use `--final` or a new DIR."
*Repair later, a plan row:* `io-metadata` and `io-symlink-metadata` tell their name as an opening does, with "there" or "not there" as the sum; the record asks it again.

- **N3 (low).** With that row: a name below `/proc/` gets no sum (`gone`), so its module is made again.

## Reuse and style

`check-duplicates.py`: 192 known groups, none new. `check-lib-callers.py`: clean; the word index is current. `placed-below`, `held-array`, `file-noted-as` replace copies or halves of copies and have callers. No new global. Metrics of the 14 files changed under `src`: 1,696 words, 61 % of 1-2 lines, 37 % of 3-5, one of 6-10; no word without a stack comment.

## Run, and not run

`tests/text/piece.fs` once; the ten faults (`mutate2.py`), each with its test file; four builds of 12 small modules; one small build and check under `bwrap`. Not run: the whole circle, `elab_build.py`, coverage, gforth 0.7.3, the author's faults, Mathlib. `seeds` under `bwrap` was not tried.

*Answered 2026-12-31 (tr-own-9, the commit "Record what a file's code asks about …"):*
- **N1:** built, not a plan row. The runtime tells each name that code asks about, removes, renames or changes the rights of (`io-asks!`); the record has them under `asked` with the answer (`none`, `folder`, `link`, `other`, `file-N` with the length, `error-N`; `itself-` when a link was asked), relative names as in H1; `record-fits?` asks each again. A record without `asked` fits no build. Below DIR nothing is noted: there a file's code now sees its own imports (direct or not) and nothing else, where before the answer hung on `--jobs`. Left out on purpose, and in the manual: a file's times (each `readFile` asks for them, a copied folder has others), the environment. Your two modules are in `tests/elab/elab_build.py --packages-only`, both ways, from nothing and going on.
- **N2:** the sentence stands in FORTH_LIBRARY.md. The list's bytes were freed already; what was missing is a test that sees it: twenty readings of a long list, fault `packages-list-kept`.
- **N3:** a name whose way leads through `/proc`, by a link too (`/dev/stdin`), is `gone` in the record, opened or asked about.

# Third look

Range `cd6fcc07e..8764f87a9`. **FIX FIRST**: T1, one place and one test. New findings: 1 high, 4 low. The repair of N1, N2 and N3 itself holds. No unchecked constant is accepted anywhere; T1 is again about a module that is taken over although a build from nothing refuses it.

## T1 (high). Code can still read a module that it does not import, and the record does not know it

`src/rt/region.fs` `compacted-region-read`; `src/cli/build.fs` `dir-answer`. The *questions* below DIR are now answered from the imports. But a module file read by its path (`readModuleData`, `CompactedRegion.read`) is taken from the kept regions without asking `io-answer`, and every module accepted so far has one. It depends on the order and on what else was asked for, and it is in no record. The new sentence in ADR 0025 (W7), and BUILD.md's "and no other", are untrue there.
Shown with real files and a private copy of the seeds (`review-slices/e2e9.py`). `My.ReadA` does not import `My.A`; its theorem is true only if `DIR/My/A.olean` can be read:

| Run | Result |
|---|---|
| `build My.A My.ReadA` | status 0, both made |
| same DIR, `build My.ReadA` | **status 0, `My.ReadA` taken over** |
| empty DIR, `build My.ReadA` | status 1, refused |

Lean's own ways by a module's *name* (`importModules`, `findOLean`) ask first whether the file is there, so they are right already (read, not tried). Only reading by path goes past it.
*Repair*, tried in a private copy (`e2e10.py`): all three runs then refuse `My.ReadA`, and imports work as before.
```forth
: there-for-code? ( fname -- flag )
  string-text io-answer  dup answer-none <> swap answer-refused <> and ;
\ in compacted-region-read, in place of  over region-kept ?dup if
  over there-for-code? if over region-kept else 0 then ?dup if
```
To be looked at with it: the copy that checks `example`s (`beside-checked`) does not call `imports-marked`; if it reads regions by path it needs that too. I did not run the suite on this change.
*Test:* the three runs above in `elab_build.py --packages-only`, and a planted fault that leaves the question out.

## 1. The questions about names

Tried with real files (`e2e4.py`, `e2e7.py`) or with the doubles of `tests/cli/build.fs` (`probe-asks.fs`):

| Case | Result |
|---|---|
| through a link; the link then leads nowhere | `@/lnk`, `file-3`; run again and refused: right |
| one file asked for relatively and by its whole name | two entries: right |
| folder listing (`readDir`) | the runtime does not have it: status 2, no record |
| none, then the code writes the file, then asks again | `none`, and the writing as an opening, `gone`: run again each time, right |
| renamed, asked, renamed back | three entries; taken over only when all is as at the beginning: right |
| the same question with two answers | the first is kept. For the code's own changes that is enough, as removing, renaming and writing are noted themselves |
| list cut (half the JSON); a second, empty `asked` at the end | module made again |
| list emptied by hand, and the file removed | taken over. BUILD.md says so in general: who can write to DIR can put another right module there. No proof rests on it |
| 30,000 questions | record of 1.07 MB; taken over; one changed answer at the very end is seen |
| names with a blank, a line end, quotes, `!x`, `?!y`, `@/z` | right, each taken over |

**Changed by another program during the build:** a file that comes and goes again *between two questions of one file* is not noticed. Neither is one that changes in the moment between the note and the code's own question. After the build the first answer is the one compared. Not worth a repair: one word in the manual (T2).

Four faults of mine: found were "second name of a rename told by nobody" and "`itself-` left out". Not found: `1 folder bd-near path!` left out (T4), and a relative question without a list keeps its answer in place of `gone` (T4).

## 2. Below DIR only the imports: is that right?

**Yes, with T1 repaired.** By case:

| Code that | Before | Now | Under Lake with Lean |
|---|---|---|---|
| uses its imports, direct or not, `import all` and private ones too | there | there, all parts that the module has | there |
| asks for `.olean.server`, `.olean.private`, `.ir.sig`, `.ir` of an import | there | there | there |
| asks for `.ilean`, `.c`, `.trace` | never there: `build` does not make them | the same | there |
| loads a plugin or a shared library | not supported | the same | possible |
| loads *another* module by its name while it is compiled | there or not, by `--jobs` and older runs | never there | there only if it was built before; Lake does not know of the need |

- *Accepted by Lean, refused here:* possible for a file that loads by name a module which it does not import, when somebody built that one before. Under Lake it is then an accident too: a clean build in another order fails.
- *Refused by Lean, accepted here:* only for code that wants the module *not* to be there.
- In Lean's own library and in Mathlib I found no file that does either while it is compiled (search for `importModules`, `withImportModules`, `findOLean`, `readModuleData`): they are definitions, commands for a user, and programs of their own (`runLinter`, `importGraph`). A search of the text, not a run.

**The owner need not be asked.** Which constants the kernel accepts does not change, no known file is touched, and an answer that hung on chance is now always the same. He should be *told*, in one sentence of the batch's report, as it is a lasting difference: "While a file is compiled its code sees only the modules that it imports; Lean would also show it others that happen to be built already."

## 3. The limits in BUILD.md

True, not complete.

- **T2 (low).** To "the environment and the time" belong: random numbers (`IO.getRandomBytes`), the number of the process and of the thread, and of a file asked about the number of its links; also the length of what is no plain file (a folder). All can be had by code and are in no record. Proposed: "No record knows the environment, the clock, random numbers, the process's number, a file's times or number of links, nor what another program changes while the file is being compiled; after a change of that kind use `--final`."
- **T3 (low).** "is recorded and asked again" is not so for a relative name without a list, and for one that leads through `/proc`: such a module is made again each time. The sentence before it says that for opened files only.
- **T4 (low).** Tests are missing for a relative *question* under `--source` (`gone`), and for a module without imports that asks whether DIR is there.
- **T5 (low).** A question with the empty name is `none` to the code, but the record asks the workspace itself (`@/`), which is a folder: made again each time. Harmless; `gone` would say it plainly.

## Reuse, style, runs

`check-duplicates.py`: 192 known groups, none new. `pair-placed`, `pairs-said`, `name-held` join two lists' words well. New state: `mod-mine`, `bd-near`, `io-asks`, all fields of context records, the first two written in a file's copy alone. `line-held` and `opened-one` take six and more items; they have locals and follow `units-files`' own form, so no finding.
Run: the probes above, about twenty small builds, four faults. Not run: `elab_build.py`, coverage, gforth 0.7.3, the author's faults, Mathlib. The first runs of `e2e4.py` to `e2e8.py` had faults of my own in the test files; only the results named here count.

*Answered 2026-12-31 (tr-own-9, the commit "Ask what a file's code may see before a module is read by its path"):*

**T1.** Your repair, with one difference: a region is given only when the answer is "the disk's" or "a file" (`code-has?` in `region.fs`), so a folder gives none either. The runtime has two ways to a file's contents, a handle (`file-opened`) and a module region (`compacted-region-read`); both now ask `io-answer`, and `dir-answer` is the one place that says what lies below DIR. The copy that checks examples has no `io-answers!` and runs no file's code, so it needs no `imports-marked`.

| Way of a file's code to a file below DIR | Now | Test | Fault |
|---|---|---|---|
| `import`, `importModules`, `findOLean`: a module's name | the question first: only imports are there | build.fs `two-unseen?`, `saw-base` | `dir-other-modules-seen`, `dir-direct-imports-alone` |
| a module read by its path (`readModuleData`) | only imports | build.fs `ways-shut?`; region.fs; elab_build.py `ReadA`, `NotA`, `ReadMid`, three runs | `region-read-unasked`, `region-read-refused-too` |
| a file opened by its place (handle, `readFile`), imports too | refused | build.fs `ways-shut?`, `import-read?`, `looks` | `opened-below-dir`, `io-answers-not-asked` |
| the same by `..`, from the workspace, by `/proc/self/cwd`, by a link into DIR | refused, for a region and a handle | build.fs `ways-shut?`, `roundabout`, `looks-out` | `build-folder-by-text` |
| `.olean.server`, `.olean.private`, `.ir.sig`, `.ir`, `.ilean`, `.json` of a module not imported | as its `.olean` | build.fs `two-unseen?`, each part by all four names | those above |
| the folder's list (`readDir`) | the runtime does not have it: status 2, no record | elab_build.py `List` | none: there is no code |
| writing, removing, renaming, rights | refused | build.fs `looks-write`, rt/io.fs | the faults of slice 3b-1 |
| `realPath`, a child process, a plugin | the runtime does not have them: status 2 | the runtime's tests of refused operations | none: there is no code |

**T2, T3.** BUILD.md, "Going on", with your text; the sentence for the owner stands there too.
**T4.** build.fs: `asks-rel` under `--source`; Base asks for DIR and imports nothing. Faults `asked-relative-answered`, `dir-itself-unseen`.
**T5.** The empty name is `gone`. Fault `asked-empty-name`.

# Fourth look

Range `8764f87a9..e72ed52eb`. **FIX FIRST**: U1, two lines outside this range's diff, with two tests. New findings: 0 high, 1 medium, 1 low. **The repair of T1 to T5 itself holds; nothing in the diff is to be changed.** No unchecked constant is accepted anywhere.

## 1. Is everything below DIR behind the one place?

Yes, for every way I found. Read: all of `io.fs`'s words for files and processes, `region.fs`, `region-ahead.fs`, `region-write.fs`, `module-parts.fs`, `copies.fs`, `ways.fs`.

- **Real modules** (`e2e11.py`; A made before, Mid between, `--jobs 1`; then again in the same DIR without asking for A). A file that does not import A tried 19 names: `.olean`, `.server`, `.private`, `.ir.sig`, `.ir`, `.ilean`, `.json`; a slash, two slashes or `/.` at the end; `//`, `/./`, `/../My/` inside; `../out/`, `/proc/self/cwd/..`, `/proc/self/root/...`; a link to DIR and one to the file. By region: none read. Asked about: none there. By a handle: none opened (status 2, as before).
- The same odd spellings of a module that *is* imported, and DIR and `My` themselves, give no region either.
- **A handle from before the rule:** a file's process has `/dev/null` as standard input and only its own pipe (`copies.fs`, `input-none`, `others-shut`); `/proc/self/fd/N` is followed as a link (`ways.fs`). By reading, not run.
- `module-parts.fs:197` `there?` asks the disk itself, but only the library's and the checker's own reading calls it, no Lean code. `region-ahead.fs` is asked after `code-has?`.
- Processes, folders, `realPath`, `hardLink`, temporary files are only in `missing-ops`; there is no word for a shared library. A hard link made before the run stays the limit that `folder-closed.fs` states.

## 2. Does the rule refuse what a correct file needs?

I found nothing. Run: regions of a direct import, of indirect ones (`Io`, `Init.Prelude` with `.server` and `.private`), of all three parts of a `module` file, and `import all` using a private definition: all accepted. By a text search of Lean's sources and Mathlib no file reads a module by its path while it is compiled (`Lean/Elab/Idbg.lean:214` does it in the program that `idbg` starts). Mathlib was not built.

## Findings

- **U1 (medium). Two ways to learn something about a folder *outside* DIR are in no record that could notice a change: a module saved by its path, and a refused rename.** The code was there before this range, and **my third look was wrong to call renames all right**: I had not tried a target whose folder is missing.
  - `src/rt/region-write.fs:308` (`part-filled`) tells neither `bytes-wanted` nor `io-asked`: the record of such a module has `opened` and `asked` empty.
  - `src/rt/io.fs:339` (`renamed`) notes the target as `itself-none`, which is the same whether only the file or its whole folder is missing.
  - *Seen* (`e2e12.py`, `e2e13.py`; `Save` proves "saving to `sub/x.olean` fails", `Move` "renaming `rel.txt` to `sub/y` fails"): without `ws/sub` both status 0. After `mkdir ws/sub` both **taken over, status 0**; from an empty DIR both are refused, status 1.
  - The result is that of T1, but it needs a file that rests on a *failed* write, so medium. ADR 0025 W9 and BUILD.md ("What Lean code asks about a file without opening it is recorded and asked again") are not true for it.
  - *Repair, tried in a private copy:* note the target like a file opened to be written, whose record is `gone` when it was not there. In `part-filled` after the `io-closed?` line: `own string-text bytes-wanted`. In `renamed`: `if ior-closed else b v bytes-wanted  a u b v rename-file then ;`. Then both are made again and refused, and `tests/rt/io.fs`, `region-write.fs`, `region.fs`, `tests/cli/build.fs` still pass. They pass with and without it, so a test and a fault for each are needed.
  - *To look at with it:* `elab` with kept results and `seeds` set `bytes-wanted!` too (`kept-run.fs:108`, `seeds.fs:135`). By reading, only while modules are read; not run.
- **U2 (low).** `src/rt/io.fs:181-187`, the text of `io-answers!`, speaks only of asking and opening. One clause that `compacted-region-read` asks it too, and gives a region for "a file", would show the reader of `io.fs` the second way.

## Tests, reuse, style, re-entrancy

- **Own faults** (clean controls pass): the disk's answer gives no region; a kept region given before the question; a file's name with a slash behind it is the file. 3 of 3 caught. The author's six faults stand in `tr-own-9.toml`; I read them and did not run them.
- **Classes:** the changed words `code-has?`, `compacted-region-read`, `says-nothing?` have pass, refusal, malformed names, the real interface and a planted fault. Missing: only U1's.
- **Reuse:** looked for `io-answer`, `file-status`, `open-file` and `way-any?` in `src/`, and by shape for a second "may this be read" word: none. `check-duplicates.py`: 192 known groups, none new.
- **Style:** `forth-metrics.py` on `region.fs` and `build.fs`: 455 words, none over five lines, none without a stack comment. No finding. **State:** no new module-level state.
- **Not run:** `elab_build.py`, the author's faults, coverage, Gforth 0.7.3, gforth-fast's unit tests, `--jobs` above 1 for these probes, Mathlib. `UseAll` and the first `Save` failed at first by faults of my own in the test files; only the corrected runs count.

*Answered 2026-12-31 (tr-own-9, the commit "Never believe from a record what a file's code did to the disk"):*

**The table.** `docs/development/FILE_WORDS.md`: 74 words, each with what is recorded when it succeeds and when it fails, the test and the fault. The words come from `scripts/check-file-words.py`, which follows the calls from each public word of the runtime down to the host's words for files, processes, clock and environment, and adds the refused operations. It fails on a word without a row, on a row too many, on a test or a fault that is not there; it runs in `make check-forth-quality` and in pre-tier.
**U1.** What the table showed is wider than the two: how *any* act ends (write, save, remove, rename, rights) hangs on the folder, the rights and the room, not on the name alone. In place of your two lines one rule: an act is told as one (`io-acted`: in `file-opened` for the four writing modes, `part-filled`, `removed`, `renamed` for both names, `rights-put`) and stands in the record as `gone`, whether it succeeded or failed. So the module is made again and the act done again, as from nothing. Real modules `Write`, `Save`, `Move` in `elab_build.py`; faults `region-save-untold`, `asks-act-believed`, `io-open-act-untold`, `io-remove-untold`, `io-rename-one-told`, `io-rights-untold`. `elab` with kept results and `seeds` set no `io-asks!`: nothing changes there.
**Found beside it, by the table:** each kind of question now has a mark of its own (`?=`, `?!`, `?*`); before, a relative name beginning with `!` could be read as a question of a link, harmless, as such a name without a list is `gone` anyway. And one more known limit, in BUILD.md: code with `DIR`'s whole name written in it, when `DIR` is moved.
**U2.** The text of `io-answers!` names `compacted-region-read`.
