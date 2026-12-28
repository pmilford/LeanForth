# Review: `elab` writes module files (`-o FILE.olean`, `--all LIST -o DIR`), plan 9.4.9d

Range reviewed: `305c9456d..73e3bd86b` (branch tr-write, 25 commits).
Reviewer: independent Forth reviewer, Opus 5.6, effort high.
Findings: 1 high, 5 medium, 7 low. **GO WITH CHANGES**: 1 to 6 before the merge (5 and 6 may be settled by a sentence and a plan row).

The writer itself is good: no difference from C++'s order, sharing or sizes was found by reading `compact.cpp` beside it, and nothing leaks.
What is weak is the last step, where files are put into place, and what the page promises of it.

"Tried repair" below means: made in a private copy and run. All of them are in `.claude/work/write/review/proposed-repairs.diff`.

## Findings

**1. High. A list puts an incomplete module file into place and says `written`, status 0.** `src/cli/elab-output.fs:179`, `part-adopted`: the `ior` of
`partial-adopt` is dropped, so a partial that is there but cannot be opened (no permission, no descriptor or memory left) counts as "this file has no such part".
`output-place` never asks whether the parts are a set that Lean writes. Run in the double of `tests/cli/elab-all.fs`, five partials left, status 0 handed in:

| What is wrong with the partials | Told | In place |
|---|---|---|
| `B.olean.private.partial` cannot be opened | status 0, `written (4 parts)` | `B.olean` without its `.private` |
| `B.olean.partial` cannot be opened, or is gone | status 0, `written: B.olean (4 parts)` | no `B.olean` at all |
| `B.olean.partial` is a folder | status 0, `written` | a folder named `B.olean` |

Partials can also go missing without any fault: a second run into the same `DIR` deletes them when it starts (finding 5).
Repair (tried: all four cases end with status 5, nothing in place; files of 1, 3 and 5 parts are still written):
```forth
\ Lean writes FILE.olean alone, the first three (compiler.postponeCompile) or all five.
: part-named? ( k -- flag )   \ part k is the one that Lean makes k-th
  dup output out-parts slab-at part-fname @ string-text
  rot output out-names @ swap array-get-core string-text compare 0= ;
: all-parts? ( -- flag )
  parts# dup 1 = over 3 = or swap 5 = or 0= if false exit then
  parts# 0 ?do i part-named? 0= if false unloop exit then loop true ;
```
asked first in `output-place`: not so, then `partials-dropped`, a reason and `exit-fault`. Two lost parts can still look like three; so `part-adopted` must also take
only errno 2 (no such file) as "none" and call `part-failed` for any other. The tests of `elab-all.fs` leave `.olean` and `.ir` alone, a set that Lean never writes: use five.

**2. Medium. An `F.olean` does stand beside parts of another run.** `src/cli/elab-output.fs:27-29` ("at every moment a FILE.olean that is there has its own parts beside it") and
ELAB.md ("so there is never an `F.olean` beside parts of another run"). Run with the real seeds: `M.lean` with a `module` header, `-o M.olean`, five files; the header taken out and the
theorem changed, `-o M.olean` again, status 0. Now the new `M.olean` stands beside the old `.server`, `.private`, `.ir.sig` and `.ir`. The same with
`-D compiler.postponeCompile=true`, which writes three parts. Pinned Lean leaves them too, and its import opens every part that is there (`findOLeanParts`); in my case both programs read the new file rightly.
Repair: keep Lean's behaviour, correct both sentences, and name the parts left over in the report as `olderThere` does for `F.olean`. (Deleting them is the other way; then only those that begin with `olean`.)

**3. Medium. A file's own code can put a theorem that no kernel accepted into the file that `elab` calls written, status 0.** ELAB.md admits "a save of its own under the same name". It does not say what
that means for a user of Lean. Case `p5/F.lean`: a thunk kept as a doc string starts a task while Lean's writer runs, and the task saves the module once more with `theorem bad : 1 = 2` added.
`elab -o`: `fine: accepted`, `module file written: F.olean`, status 0. **Pinned Lean** then takes `theorem one_two : 1 = 2 := bad` and says "does not depend on any axioms". `elab` refuses it: "uses the imported
'bad', which LeanForth's kernel rejected". Pinned Lean's own `lean -o` makes such a file as well, so this is no new hole; but here it stands under a report of ours.
Repair, two parts. (a) Lean's writer saves each name once, so a second save is the file's own doing: `held-record` notes it (`saves-held-twice?`), and nothing is written, "the file's code saved a module file of this name itself".
Tried: that file is then refused. It is a cheap lock, not a proof: code that changes the data before Lean saves it is not seen. (b) ELAB.md should say plainly: "Lean believes such a file without a check. If you did not write the source, check what it holds with `elab`
before giving the file to Lean."

**4. Medium. A `Compactor` used again after a refusal writes other bytes than Lean's, and accepts what Lean refuses.** `src/rt/region-write.fs:309`, `save-part`. After "Closures cannot be compacted" the work stack `cp-todo` still holds what was begun, and
the places still have the mark `being-written`; the next part writes the left-over objects too. Same program in both (`p4/C.lean`):
`c.r` has 248 bytes for Lean's 160, `g.r` 224 for 200, and the third message is "an object that holds itself" where Lean says "Closures". Worse, in the unit double: a pair with a function is refused, something else is
saved, and the same pair is then saved with `ok`, a pointer to nothing in the file. Only a file's own code can do this (Lean's `writeModule` ends at the first error).
Repair (tried: all files equal Lean's, messages too, `tests/rt/region-write.fs` passes):
```forth
\ After a refusal: what was opened and not written has no place, as in C++'s table.
: begun-forgotten ( cp -- )
  {: cp :}  begin cp cp-todo slab-count while
    cp cp-todo slab-pop dup 1 and if 0 swap 1- cp placed! else drop then repeat ;
```
called in `save-part` when `part` was caught; and `opened` sets the mark itself, after `made-ready`: `o made-ready  being-written o cp placed!  o 1 or cp todo+  o cp children+`.

**5. Medium. Two runs that write to one place mix their files.** `src/lib/partial.fs`: the name `NAME.partial` is the same for every process, where Lean's has its process number. Run with two records: the first fills and closes, the second opens the same name
and begins to write, the first renames. The first has said "written", and `F` holds what the second has written so far (nothing at that moment); it stays so if the second is killed. For a list the time between writing and renaming is
the whole check of a file, minutes, and a second list deletes the first one's partials when it starts.
Repair: put the run's number into the partial's name (`al-run` is already sent to both processes in the mark), or make a folder `DIR/.lock` as the design does for the build driver. At least a sentence in ELAB.md and a plan row.

**6. Medium. "No file of the run imports what the run writes" does not hold.** `src/cli/elab-all.fs:258`, `import-folder?` compares `DIR` itself with the folders of `--lean-path`, not the folders that files are written into. Run with the real seeds:
`--lean-path .../out/lib --all list -o out --separate`, the list `lib/B.lean` and `U.lean` (`import B`): the module file `out/lib/B.olean` that was imported is written over, `U` is checked over the new one, status 0, no word of it. The same for a link below `DIR` into the imports' folder.
Repair: ask it of each file's own folder too, once `folder-made` has made it, and take a folder *inside* an import folder as one (`real-folder` of both, the first with `/` after it as a prefix).

**7. Low. A link planted at `NAME.partial` is written through.** `partial-made` opens it: the file behind the link loses its text, and `NAME` then *is* that link (run). `elab --all` deletes old partials first, a single `-o` and the snapshots do not. It matters in a folder that others can write to, such as `/tmp`.
Repair, one line in `partial-made`: `dup partial-name delete-file drop` before `create-file`. (The tests that use a link to `/dev/full` need another way to fill the disk.)

**8. Low, but the reuse rule asks for it before the merge.** (a) `?room` moved to `src/rt/object.fs` and the copy in `bridge/words.fs` went; the copy in `src/il/program.fs:89` stayed: `[rt] ?room` in its uses, or the word dropped.
(b) `marker?` and `header-texts!` write the text `olean` again, which `olean?` (`src/rt/region.fs:87`) has: one `olean-marker ( -- c-addr u )` in region.fs for all three.

**9. Low. A limit on the size of a file (`ulimit -f`) crashes the run**: signal 25, "Unknown signal 153", Gforth ends with 139, status 5. `errno-too-large` and its status 3 are never reached that way. Nothing false is left, only `big.olean.partial`. A sentence in the page, or SIGXFSZ ignored at the start.

**10. Low. A THROW while the parts are filled or placed leaves the partials** (a user interrupt; case 9). `partial.fs` asks its callers to drop them, `output-placed` does not. ELAB.md speaks of a killed run only. Repair: `['] output-place catch` with `partials-dropped`, or the sentence.

**11. Low. Tests that are missing** (faults of mine that no unit test caught): memory that is not given back (five faults: the old holder of a name, the Compactor's buffer, the object of a refused save, `prev` with `allowClosures`, the teardown), and a task that is still to be
waited for (the unit test has only finished ones; `Kinds.lean` has one, but needs the seeds). The leak test is short: count `ALLOCATE` less `FREE` over 50 and 200 saves of each kind (`probe-leak.fs` in my copy).

**12. Low. Only `F.olean` itself is protected from being written over.** `-o F.olean` replaces any `F.ir`, `F.ir.sig`, `F.olean.server` and `F.olean.private`, whatever they are. The header says that "-o with the name of a source by mistake destroys nothing". Ask `other-file?` of all five names, or say it.

**13. Low. Texts.** SEED.md now says "not shipped today" where the rule was "never shipped"; the download is question 1 of OWN_BUILD.md, still open, so the old rule should stay until the owner has answered. ELAB.md does not say that a file's code can also replace the parts of *another*
file of the list before they are put into place, nor that the bytes may not be on the disk yet after a power failure (`partial.fs` says it).

## The questions

1. **Half-written files.** A single run is sound by reading and by the cases run: full disk, folder in the way, no permission (told after the run, status 4), a link as `F.olean` (replaced, as by Lean), a kill between two renames (no `F.olean`). A copy that dies while it leaves its parts
   hands nothing over, so its file is lost, not accepted. An older file is named. The exceptions are findings 1, 2, 5. Names: `..`, `//` and two spellings of one module are refused; `A.lean` beside `A.olean/B.lean` should end with a folder in the way, told (by reading).
2. **Changes after the verdict.** The bytes are fixed inside `runFrontend` and nothing of the file runs after the verdict in the process that writes. What they hold is another matter: finding 3. Compared with the final run: there the report is shown to others, here the file is; both rest on the same rule, that the file's process is not believed.
3. **region-write.fs.** Sizes, alignment and bounds agree with C++. Offsets are entry numbers in a table of 32-bit slots, so 32 GiB, then "out of memory" (by reading). A refused allocation ends in Lean's panic (the author's sweep). No leak in 250 saves of each of eight kinds, no descriptor left. New state: the context records `saves` and `output`; no global.
4. **The shared libraries.** `sections.fs` behaves as before: the limit of 500 characters, "full" without memory, the partial dropped on each failure and on a THROW. The four "Verdict version kept" reasons are right. The two excuses in `small-copies-allowed.txt` are fair; `nip 0<>` stands in six words by now, so a `given? ( c-addr u -- flag )` would remove both.
5. **Reuse**: below.
6. **Tests**: below, and finding 11.
7. **Gates.** No ADR is missing for the writer: it accepts nothing, its format is Lean's (owner, 2026-12-19: "will write the same format"), and the owner put slices 1 and 2 before the first section on 2026-12-27 (OWNER_DECISIONS.md on tr-batch only: the join must bring it). Two things are open: ADR 0025 should get a
   short amendment, as the first process now takes over files that hostile code may have touched; and the plain summary for the owner should tell finding 3, that Lean believes the files we write.

## Reuse

Searched: LIBRARY_WORDS.md, FORTH_LIBRARY.md, and `src/` by name and shape for `file-status`, `open-dir`, `rename-file`, `flush-file`, `create-file`, `mkdir`, `realpath`, `open-pipe`, `strerror`, `[char] /`, `olean`, `?room`, `held!`, `2@ nip 0<>`; the same on tr-batch, tr-convert and tr-kept.
`check-duplicates.py`: none new or grown. `check-lib-callers.py`: clean. `partial.fs` and `before-last-char` have two callers or more and replace what was there. Findings: 8.

- **Making folders.** tr-write does not have the danger of Gforth's `mkdir-parents`: it calls `mkdir -p`, which refuses when a file is in the way (tested). tr-convert has `folder-made` and `folders-made` by `=mkdir`, without a process. One word should serve both, in a new `src/lib/folders.fs`: `folders-made ( c-addr u -- ior )`, tr-convert's loop with the last error
  kept, except "exists". It replaces `folder-made` of elab-all.fs (and one shell a folder) and both words of text-out.fs. Whoever joins second does it.
- **Writing whole files.** tr-convert's `into-file` (text-out.fs) creates `F.lf` in place, so a full disk leaves half a text: use `partial-filled` and `partial-place`.
- `before-last-char` is the same word on tr-batch; with its `after-last-char`, `file-start` and `folder-of` get shorter in the join.

## Forth style

`forth-metrics.py --words 10`: region-write.fs 72 words, elab-output.fs 57, partial.fs 18, elab-all.fs 175, elab.fs 339, sections.fs 91, bytes.fs 96. No new word over five lines (the one of six in sections.fs is old), none without a stack comment, no global added, no line over 90 characters.
The words are small and well named; the only remark is `part-adopted`, which hides an `ior` in the middle of a line (finding 1).

## Tests and faults

Changed unit tests run on Gforth 1.0: `tests/lib/{partial,sections}.fs`, `tests/rt/region-write.fs`, `tests/cli/{elab,elab-all}.fs`: pass. The classes of TEST_COVERAGE_REVIEW.md are covered but for findings 1, 4, 6 and 11.
Of 30 faults of mine 19 were caught. Not caught: the six of finding 11; three that change nothing that can be seen (a hash over the unaligned size, `u<` at a region's end, the size field of small objects); `0 0 output!` after a file of a list (the next file sets it); and the table of a written `sections` record not forgotten (`sec-keep`, untested before as well).

## Run and not run

Run, one process at a time: the probes above in private copies, with the real seeds (read-only) and pinned Lean 4.35.0; the static checks (duplicates, library callers, layers, portable Forth, outcome steps, document links, library index); `check-forth-quality.py --strict` with the row of LOG-row.md: no commit of this range is left; the three it still names
(`4780bd9d8`, `32af83251`, `86bce512a`) are older, on main, and have their row in the log of tr-batch.
Not run: `make test-elab-output`, `test-elab-output-all`, `region-resave.fs`, `cover-changed`, the tier (the author's records stand); Gforth 0.7.3 and gforth-fast on the unit tests; a disk that is really full; a real kill between two renames; two real runs at once (finding 5 is shown with two records in one process); the author's own planted faults;
`mathlib-survey.py --write-modules` and `olean-diff.py` (`survey_modules.py` was read, `olean-diff.py` was not). The repairs were tried, not reviewed; with them `tests/cli/elab-all.fs` stops at its first case of two parts.
An AI review does not replace the owner's approval where a gate asks for it.

## Answers (2026-12-27, the author, on this branch)

Every finding was right; all are repaired. New planted faults are named in brackets.

- **1 done**, as proposed and one step further: a set also needs bytes in every part. Not so: nothing is placed, "its parts are not those that Lean writes", status 5. Only errno 2 counts as "no such part"; any other is "cannot write …",
  status 3 or 4. A folder under a partial's name is an error too, since one byte is read. The tests leave real sets of five, and the table's cases are among them. Two lost parts of five that leave the first three still pass for three, as you say. (`write-any-set`, `write-set-names-unasked`,
  `write-unread-is-none`, `partial-folder-none`)
- **2 done the other way**: an old part that the new set lacks is renamed to `NAME.T.old`, never deleted, after the old `F.olean` is gone and before the new one is placed; the report names it (`putAside`). So the sentence holds now. Pinned Lean,
  tried: after such a second build its import still reads the old `.ir` and `.ir.sig` (rubbish in either stops it), not `.server` and `.private`. BEYOND_LEAN BI-35. (`write-olds-beside`, `write-olds-before-olean`, `write-olds-silent`)
- **3 done**, both parts; status 2. In a list the file's process leaves nothing, so its status is 3. ELAB.md has the plain sentence for the user, and says that the lock is no proof. (`write-again-silent`, `write-again-for-ever`, `write-again-accepted`, `write-left-again`)
- **4 done** as proposed. (`write-begun-kept`; `write-cycle-loops` still caught)
- **5 done**: `NAME.N.partial`, `N` the process number of a single run, the run's number of a list, which the file's process has from the mark. `partial-run!` in the library; snapshots keep `NAME.partial`. A killed run's partials now stay until the
  user deletes them (ELAB.md). (`partial-run-forgotten`, `partial-run-not-named`, `elab-run-of-mark-lost`, `elab-run-not-own`, `list-run-not-named`)
- **6 done**: refused, status 4, for `DIR` and for each file's own folder, once made, when it is an import folder or lies in one. Found on the way by the new test: `pwd`'s newline was in the path, so only equal folders were known.
  (`list-into-imports`, `list-dir-in-imports`, `list-below-imports`, `list-imports-prefix`, `list-first-folder-only`)
- **7 done** as proposed; the tests count flushes and renames and refuse the n-th. (`partial-through-link`)
- **8 done**: `[rt] ?room`; `olean-marker` in region.fs, three uses; `src/lib/folders.fs` with `folder?` and `folders-made`, which tr-convert takes at the join. (`folders-refusal-ignored`, `folders-file-in-way`, `list-folder-not-made`)
- **9**: a sentence in ELAB.md.
- **10 done**: a THROW while parts are written or placed drops the partials. (`write-throw-leaves-partials`, `write-throw-while-placed`)
- **11 done**: blocks counted over 50 and 200 saves of six kinds, and a task that has not begun. (`write-refusal-leaks`, `write-again-leaks`, `write-compactor-leaks`, `write-task-not-waited`)
- **12 done**: all five names are asked, and the one in the way is named. (`write-other-part-overwritten`)
- **13 done**: SEED.md is main's again, whole, until the owner has answered; ELAB.md says both things.
- **ADR 0025** has the amendment. `given?` for `nip 0<>` is left out: six words of one line, no defect.

## Second look: `73e3bd86b..f5c5a0dbc` (2026-12-27)

Same reviewer, private copies. The 13 findings are closed but for what follows. **GO after R1**; R2 fits into the same few lines. R3 to R6 are low.

**R1. Medium. The lock counts a second save of one name, not a save that Lean never makes.** `q/A7.lean` has no `module` header; its task saves `A7.olean.server`, `.private`, `.ir.sig` and `.ir` once each, after Lean's one part. All five are placed: status 0, `module file written`, five parts.
Pinned Lean opens the forged `.ir` when it imports the file (here it fails there: "own region overlaps a dep region's base_addr range"). The header was read from the text before any code ran, so the writer knows better: without it there is one part. Tried, A7 is then refused:
```forth
: output-begin ( module? -- )  output out-several !  part-names  ['] output-name? saves-held! ;
: own-saves? ( -- flag )   \ (a file without a `module` header has one part)
  saves-held-twice?  saves-held# 1 > output out-several @ 0= and  or ;
```
`own-saves?` in the two places of `saves-held-twice?`; elab.fs: `el el-module @ output-begin`.

**R2. Yes, the writer can tell the placer how many parts it made**, in the partials' names, without another message: `N` becomes `run * 8 + count`, the count being `saves-held#` when the parts are filled. The placer looks for a set of 5, then 3, then 1, and `whole-set?` asks also that as many are there as the names say. Five that lose both
`.ir` parts then end with status 5 (tried; five whole ones, three, and one over old ones are placed as before). About ten lines, `second-look-repairs.diff`; the tests' partials need their number.

**R3. Low.** A partial that is a pipe (FIFO) stops the first process for ever: `file-bytes#` opens it (run, ended by `timeout`). No Lean call makes one and `IO.Process.spawn` is refused, so another program must. `file-stat` and `stat-plain?` (src/lib/process.fs) answer without opening: ask them in `part-adopted`.

**R4. Low.** The other direction of links: when the import folder holds a link to `DIR/M`, the list is taken (run, status 0), and an import of `M.B` reads what the run writes. "By any path or link" in ELAB.md is too much: say it, or compare the real path of IMPORT/M too.

**R5. Low.** `?placed-gone` deletes by name, so when putting aside fails with three or five new parts, old `.server`, `.private` go too, though none of the new was placed (run: nothing is left at all). ELAB.md says that only `F.olean` is gone then. One sentence, or delete only what was placed.

**R6. Low.** No test sees that Lean code's own saves carry the process number: `process-id saves save-file partial-run!` taken out of `part-written` survives.

### The points asked

- **Old parts.** Right in every order tried: 1, 3 and 5 new parts over five old, the 1st, 2nd, 3rd and 5th rename refused, a folder under `NAME.T.old`: never an `F.olean` beside others' parts, and what was put aside is named also when the run then fails. A *file* named `NAME.T.old` is written over; it needs the same millisecond.
- **The lock.** My forged theorem file: refused, status 2. Another module name under the same file name, and a task that waits three seconds: refused. `./F.olean` and `./F.ir` (another path): go to the disk at once, are replaced or put aside, and what is placed is Lean's. A process that outlives the run: LeanForth has no `spawn`. Not refused: R1.
- **DIR.** Below an import folder and through a link into one: refused, before anything is checked. A name that only begins alike (`MM` and `M`) is taken, rightly. Left: R4.
- **src/lib.** `folders.fs` (`folder?`, `folders-made`) and `partial-run!` are general, documented, tested; no double in src or in the duplicate report. A record that is not zero needs `partial-init` now, as documented; `sections-init` does it, so snapshots keep `NAME.partial`.
- 11 faults of mine in the new code: 9 caught; R6; and one that changes nothing (`failed?` asked a second time in `parts-placed`).

Run: the six changed unit tests on Gforth 1.0, the static checks, the cases above with the real seeds. Not run: `make test-elab-output` and `-all`, cover-changed, the tier, gforth-fast on the unit tests, 0.7.3, the author's faults, a whole `--all` run at this head.

### Answers to the second look (2026-12-27, the author, on this branch)

All six repaired; new planted faults in brackets.

- **R1 done** as proposed: without a `module` header more than one part is the file's own doing, status 2. What is left, and in ELAB.md: a file *with* the header whose text sets `compiler.postponeCompile` has three parts of Lean's, and its code can add two `.ir`
  files; the option is known only when the file's code has run. (`write-forged-without-header`, `write-header-not-told`)
- **R2 done** as proposed: the count is in the partials' names. Five that lose both `.ir` files end with status 5. (`write-count-unasked`, `write-three-not-sought`)
- **R3 done**: `file-stat` is asked first; what is neither a file nor a folder is "Invalid argument", status 4, and never opened. (`write-pipe-opened`)
- **R4 done** for the case shown: for each folder the list writes into, the folder of the same modules in every import folder is asked whether it is the same one (`stat-same?`, new in process.fs), status 4. A link under *another* module's name is not
  seen; ELAB.md says so. (`list-link-to-dir`, `process-any-file-same`)
- **R5 done**: only what this run placed is deleted; an old part not yet replaced stays. (`write-untouched-old-deleted`)
- **R6 done**: the test sees the name that is renamed. (`write-own-saves-unnumbered`)
