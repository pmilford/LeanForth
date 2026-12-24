# Forth and trust review: many files in one run (ADR 0025, stage A, branch tr-lib2-join), 2026-12-23

Range `51192874d..a30161455`. **Findings: high 1, medium 4, low 5.** AI review; it does not stand in for the owner's approval of the interfaces.

**Verdict: do not merge yet.** Before the merge: M2 (a file gets status 0 with `--all` and 2 or 4 with `elab FILE`), M3's three avoidable buffers (step 4a blocks on them) and
M4's missing tests. H1 is older than this branch for plain `elab`: fix it here or give it a plan row that comes next, with the seeds made read-only now. M1 is wording and goes with M2.

**The trust claim, in two halves.**
- "Nothing is `accepted` that the kernel did not accept over the real imports": **held** in everything run here.
- "It can make a status worse, never better": **did not hold.** Four of six cases of M2 have a better status with `--all`.

## High
**H1. The seeds stay open while a file's code runs, and that code can truncate them through `/proc/self/fd/N`** (src/cli/elab.fs `seeds-loaded`; src/il/load.fs `ld-sources`; src/cli/elab-all.fs:276 `set-up`).
Shown by my accident (last section) with ordinary Lean code, no `unsafe`. Open at that moment, listed by a file's own code in a whole `--all` run with private seeds:
- 0 `/dev/null`; 1 and 2 output pipes; 3 and 4 one pipe, both ends;
- 5, 6, 7 lean, std and init.seed from the library process, 8, 9, 11 the same three opened again by `elab-files-again`. All read-only, which does not protect the file: it can be opened anew for writing;
- 10 the writing end of the hand-over's pipe. The results file and the other copies' pipes are not among them.
Plain `elab` holds the three seeds once (listed with the test's double). That part is in the base already (`git show 51192874d:src/cli/elab.fs`, `seeds-loaded`); the second set and the reach over the other files of a list are new here.
One file spoils the seeds for the files after it and for every later run; ELAB.md says that a file "costs only itself". By reading it fails closed: `load.fs:221 same-text?` hashes a body read late.
Fix: have the bodies in memory, or all compiled, and close the seeds before any code of a file runs; close the old three in `set-up`; make the seeds read-only when they are made; say it in ELAB.md; a test with private seeds.

## Medium
**M1. The texts promise more than the hand-over gives.** src/bridge/units.fs:5, docs BRIDGE.md, NOTES-join ("worse, never better"). True of a declaration's verdict, not of the file's status: a hand-over that leaves out a refusal, an `a` or a `p` line, with its count `c` changed too, gives a better status (by reading).
ADR 0025's table of attacks says that without a built module the report says "as the file's code handed them over"; those words are nowhere in src, schemas or docs/user. Fix: say it in the text report, the JSON and ELAB.md; correct the three texts.

**M2. A replaced import is not noticed when only another import's constant reaches it: a better status than `elab FILE`.** src/bridge/units-check.fs:228 `handed-slot-state`; `units.fs` `meant-lines`. Shown with whole runs. `Claim2 := Claim` is imported, and the file's code changes `Claim` in its own environment (`revalue`):

| case (review-a/w) | `--all` | `--separate` | `elab FILE` |
|---|---|---|---|
| IndLate: `theorem c : Claim2 := True.intro`, then `revalue Claim by Other` | **0**, c accepted | 2, "uses 'Claim', which was another constant when it was elaborated" | 2 |
| IndLateFalse: the same, `by Falsy` | **0**, c accepted | 2, the same | 2 |
| IndLateM: the same in a `module` file | **0**, c accepted | 4, "the exported and the private part of 'Claim' (module HM) differ" | 4 |
| IndEarlyM: replaced before the theorem, `module` | **0**, c' accepted | 4, the same | 4 |
| IndEarlyUse: replaced before, no header | 1, c rejected, c' accepted | 2, both refused | 2 |
| IndEarly: a replaced import used directly | 2 | 2 | 2 |

Each `accepted` is right over the real imports, so no false theorem passes. But ELAB.md:294 promises the "verdicts, axioms and status that `elab FILE.lean` gives", and c was elaborated against another `Claim`.
Cause: the hand-over tells the meaning only of names that the file's declarations use; other library slots are asked only through `import-hidden?`. Plain `elab` asks every slot reached (`settled.fs own-state`, `foreign?`).
Fix: the elaborating copy settles the library slots of its first check and hands over each changed or foreign name as an `i` line; the checking copy marks its slots of those names. Add the six cases to modules.txt and elab_all.py with one status for all ways.
This compares honest hand-overs. A hostile one can leave the lines out (M1), so M1's sentence in the report is needed all the same.

**M3. Four buffers written after loading** (step 4a): `piece` copies.fs:190 (65,536 bytes), `ml-line` message.fs:41, `escape` fields.fs:79, `scratch` process.fs:75. Avoidable: `piece` into the `/copies` record; `ml-line`, as `message-into` can append its numbers to the slab; `escape`, by PAD as in shell-word.fs.
`scratch` needs a fixed place for the system's calls: keep it with that reason. The other globals counted by check-forth-quality are tables fixed at load (`env-source`, `handed-source`, `line-words`) or an `import:`: accept them in the baseline.

**M4. Rules on the trust boundary that no unit test holds.** Shown by planted faults; the unit tests stay green:
- `theorem-beside?` (units-check.fs:204) true for any theorem of the name, whatever its type. It decides `twin-stands`. Case: same name, other type, must be refused with status 2.
- elab-all.fs:280 `this-item` without `it-text @ el el-text !`: the checking copy then reads the source from the disk, after the file's code may have rewritten it. elab_all.py's ATTACKS write module files only, never a source. Cases: a file that rewrites its own source, and one that rewrites a later file of the list.
- elab.fs `handed-checked` passing 0 for `el-module`; `handed-over` without `?broken`; without `?paired`; `begin-pass` without `named-pass`. No unit case drives the first half with a broken session, with unpaired imports, or the second half with a header. The module cases of elab_modules.py may catch the first and the last; I did not run them.
Fix: a unit case and a fault in tests/mutants/faults.d/tr-lib2.toml for each.

## Low
- L1 Reuse: `lines-each` (elab-all.fs:122) and `all-read` (units.fs:256) are one walk over lines. Put `lines-each` into src/lib/bytes.fs; then `: all-read ( c-addr u -- ) ['] one-read lines-each ;`.
- L2 Plan row 9.4.9zp misses three hand-written copies of `slab-append`: src/present/name-text.fs:101, src/syntax/module.fs:159, src/front/elab-pending.fs:210.
- L3 `--results F` shows the run's number to later files' code. My Forge.lean could read it there and use it in a frame. The frame claims to be no signature and the forgery failed (below); a number of its own costs nothing.
- L4 A file name in LIST that is not UTF-8 is written raw into F and `--json`: no valid JSON (shown with the double).
- L5 `exported-row` walks a module's constants for each constant reached; the notes say that it is unmeasured on Mathlib. Measure before the 100 files.

## The questions of the brief
1. **Trust.** 13 forged hand-overs given straight to `units-check` and `units-settle` (review-a/tree/tests/bridge/probe.fs): a meaning given twice, two numbers for one name, a mutual mark over a good and a wrong theorem, old and final units of one name, both used at once, an `a` line for a unit's name, an own axiom, an example, lines after a unit, a use named twice. Nothing accepted that the kernel had refused.
   In whole runs, file code wrote into the hand-over's pipe (one descriptor, checked first to be that pipe, private seeds): a stray line; a complete forged message; a forged message followed by `IO.Process.exit 0`, the last two before `theorem wrong : 1 = 2 := rfl`. Each: "written", then status 5, "the process of this file ended without its whole message", nothing accepted. The numbers in my frames were guesses, so this shows that extra text fails closed, not that a perfect frame does; that rests on reading (the count of line feeds of two messages never fits one).
   Seven ordinary files (94 accepted declarations in Mixed.lean, a skipped kernel check over a false theorem, `prelude`, an odd module name, an empty file) say the same with `--all` and `--separate`.
2. **The two changes outside `--all`.** By reading, both only refuse more: the public part asked without a session, and `module-agrees` in `check --olean --session`.
3. **second-environment-in-module (0 against 2).** The argument in the notes holds, by reading: both environments have the very object that the module file gave, and the kernel checks over that. I did not attack the other five with cases of my own. M2's `module` cases are a further difference, not listed.
4. **State between files.** A file that overwrote an imported module's file left the next file as it was with `--all` (OwnMod, AfterX: 0 and 0; `modules-kept` had read it before). With `--separate` AfterX has status 1, as it reads the changed module from the disk: each way as designed. A stopped copy or a lost message did not touch the files after it. The exceptions: the seeds (H1), and a source rewritten (M4, right by reading, untested).
5. **Forth.** forth-metrics.py on 34 files: 3,269 words, 68% of 1-2 lines, 31% of 3-5; the longer ones are older words in leanforth.fs and environment.fs. No other style finding beyond M3 and L1.
   **Reuse section.** Searched: slab-append's shape, line walks, line-feed counts, pipes, /proc readers, hex escapes, in src/ and LIBRARY_WORDS.md; result L1 and L2. check-duplicates' three groups (staged-new, handed-stop, noted?) are equal shapes of unrelated words: accept with the groups' reasons. check-lib-callers, check-layers, check-portable-forth pass; check-forth-quality fails for the globals of M3 and for commits without a logged review.
   **Planted faults of my own:** 34, all run, on unit tests only. Caught 23. Survived 11: the six of M4 (theorem type, source text, header, broken, paired, named pass); `object-of`'s second module never tried; `rv-rest` not set (probably equivalent: all is read already); `regions-only-kept` not called (elab_all.py's Late.lean aims at it, not run by me); the results file left open in a copy; `?at-rest` not asked by `copy-made`. The last two want a unit case. `limits-uncalled` and `cpu-unset` count as caught by my limit of 150 s, not by a failed line.
6. **Stage B's plan.**
   - Missing: loops over **all** slots, 800,000 then: `settle-by`, `library#`, `reached#`, `marks-new` (once a declaration), `reach-now`/`user-set`, `ks-accepted#`. Slow, and `importedChecked` would count the whole library. The report must go by D4's list.
   - Missing: `lib-run` ends the run at the first two different constants of one name, and at a module that `module-agrees` refuses. D6 wants "not in the library" and to go on.
   - Missing: `recheck-over` closes the session (`session-opened`, `reopened`); the library's must survive it.
   - Wrong: `mp-find-in` as D3's words that "exist": it walks one module's constants. D3 asks every module of the imports for each slot: an index from a name to all its modules is needed.
   - Rule (iv) is right that it catches a short walk and not a wrong D3. M2 must be fixed first: stage B shares slots between files and would carry it on.

## What I broke
My case Garbage.lean wrote to `/proc/self/fd/3` .. `59`. Run against the shared seeds (`elab --all list1`, started 13:43:17), it truncated `.claude/work/seed-format2/{init,std,lean}.seed` to 30 bytes each at 13:44:50. My error: shared seeds, and a range of descriptors in place of one. I stopped that run at 13:51:24.
The coordinator restored the seeds by their documented SHA-256 and found no change in Lean's toolchain. The case is deleted. Every run cited here came later, with private copies of the seeds and of Lean's library; the private seeds were unchanged after the pipe cases. Other people's elab runs that read the seeds between 13:44:50 and 13:53 are suspect.

## Run and not run
Run: the runs above with gforth-fast from a copy of a30161455 (review-a/go.sh, own.sh; logs review-a/log); tests/bridge/units.fs, tests/cli/elab.fs, tests/lib/copies.fs; the check scripts named.
Not run: `elab FILE` by itself on anything but the six cases of M2 (`--separate` stands for it elsewhere); `--separate` on the three pipe cases (it has no hand-over; I stopped that half); a comparison with pinned Lean; test-elab-all, test-elab-modules, cover-changed, the tier; Mathlib; a seed spoilt during a run, to see it fail closed; Gforth 0.7.3. The kernel's part (tr-lib1) was not looked at again.
Left in review-a: `priv/` (private seeds and library, about 3 GB), `tree/`, `mut/`; none of it is needed after this review.

## Answers (another writer, 2026-12-23, branch tr-lib2-join)

- **H1** fixed, for plain `elab` and `run` too. Each seed's text is read into memory (`reader-whole` in `src/lib/bytes.fs`, `seed-open-whole` in `src/il/seed-read.fs`, about 14 lines; `file-again`, `file-fd`,
  `reader-again` and the second opening of the seeds are gone) and no seed file stays open. The results file is closed in every copy before a file's code runs, as before; the list and the sources are closed when they are
  read. What stays open for a file's code: 0, 1 and 2, and with `--all` the writing end of its own hand-over's pipe. No mapping of the file: Gforth 1.0 and 0.7.3 have no word for a private one, `mmap` takes six arguments
  (`system-call` takes five), later writes to the file can show in pages not yet read, and a file cut short ends the process by SIGBUS. In memory, what becomes of the file has no effect.
  Cost for `elab` of a file that imports Init: 10.2-10.5 s against 10.3-10.6 s, peak memory 1,174 MB against 949 MB. The copies of `--all` share the text (fork).
  `dump_ir.lean` writes a seed beside its place, read-only (444), and renames it. ELAB.md, "Files", says what code can still do by path. Tests: `no-file-of-leanforth-open` in `tests/elab/modules.txt` (the file's own code
  lists what is open), `files-gone` in `tests/cli/elab-runs.fs`, two runs of `tests/elab/elab_all.py` that write over a private `lean.seed`; fault `trlib2r-seed-stays-open`.
- **M1** fixed: units.fs, BRIDGE.md and ADR 0025 say that nothing is accepted that the kernel refused, and that a status can be better than deserved when lines are left out. The text report's end, `declarations` in the
  JSON and in the schema, and ELAB.md say "as the file's code handed them over", or "compared with Lean's module file".
- **M2** fixed by the hand-over, not by a special case: `src/bridge/replaced.fs` asks in the elaborating copy what `elab FILE` asks at its end (`own-state` of each library slot; in a file with the header `agrees?`, the
  question of `ks-need`), and the text has a line `v STATE NAME` for each import found otherwise. The checking copy refuses what reaches one, in the words of `elab FILE`. All six cases have one status in the three ways; with three
  neighbours they are cases of `tests/elab/modules.txt` and of `tests/cli/elab-halves.fs`. Nine faults. In a file with the header all constants of the imports are asked, but only when the file's code made another map
  of them, or has a constant of an import's name; Lean's own map is one object from the import on. Time: a file with the header over 2,376 modules (it imports `Lean`): 0.62 s when it
  replaced an import, 4 microseconds when it did not; without the header 4 ms for 18 slots.
- **M3** fixed: `message.fs` writes a line by parts, `fields.fs` its escape in PAD, `copies.fs` its piece in the `/copies` record. `scratch` of `process.fs` stays, its reason beside it.
- **M4** fixed: a case and a fault for each. The type in `theorem-beside?` (`trlib2r-theorem-type`); the source text (`-text-from-disk`; `Own.lean` and `Over.lean` in `elab_all.py`); the header, `?broken`, `?paired`,
  `named-pass` (`-header-untold`, `-broken-handed`, `-unpaired-handed`, `-names-unmet`); `object-of`'s second module (`-object-one-module`); `regions-only-kept` (`-modules-not-only-kept`); the results file
  (`-results-left-open`); `?at-rest` (`-rest-unasked`). The eleventh, `rv-rest` not set, is equivalent: the flag says that the modules Lean left out were read, and `units-check` reads all modules itself, so
  asking again finds nothing more. `elab_all.py`'s attack on a spoilt module had lost its import when a file was added to the list (it took the last file's text); it is asked by name now.
- **L1** fixed (`lines-each` in `src/lib/bytes.fs`). **L2** fixed (plan row 9.4.9zp). **L3** fixed: the frames have a number of their own.
- **L4** not found: a path of the list is a Lean String from `item+` on, so bytes that are no UTF-8 are U+FFFD before anything is written, and `jw-string` refuses others. A test now says so. What follows from it: such a file is
  not found, status 4.
- **L5** measured: a file with the header that imports `Lean`, four theorems by omega, grind and simp: 1,553 walks, 0.57 s of the file's 40 s. Not measured on Mathlib.
- The gaps in the plan of stage B are in the notes of the branch, for the design of stage B.
- Found on the way: `row-of` compared the object of a name in a way that took a replaced constant for one of no import; `replaced-later-in-module` had status 4 against 2.
- The raised baselines were looked at again: the three duplicate groups and the count of bytes.fs are taken back by small refactorings; what stays is one global each in recheck.fs and units-check.fs (the table of a source), units.fs (the
  table of its lines, by `xt-table:` now), elab.fs (one more `import:`) and process.fs (`scratch`), all but the last written only at load.
- Changed for a legitimate file in plain `elab`: nothing found; the wording of a reason that begins "it uses '" stands without a second "it uses the imported".
- One reason became more exact: in the case `forged-header` (refused in this run before and after) 'bad' "is not in the finished file".
- Checks on the branch: pre-tier's unit tests, 300 files on three Gforths, 0 failed (its one failing check, a missing `require` in message.fs, was fixed and rerun alone); cover-changed found 8 blocks never run, 5 now have cases or are
  gone, 3 are the baseline's "unreachable" rows; 86 planted faults, 85 caught, the last one by a new case; `make test-elab-all`: `elab_all.py` 0 failures, 78 module cases with 1 failure, the wording above, since
  corrected and rerun alone. Not run: `make tier`, plain `make test-elab-modules` as a whole (`--separate` stands for it), Mathlib.
- These answers were re-checked by the first reviewer (a30161455..317a4c268), next section.

## Re-check of 317a4c268 (the first reviewer, 2026-12-23), and the answers

Verdict: H1, M1, M3, M4 and the low ones closed; the raised baselines accepted; nothing false was accepted, also when a `module` file replaced an import and hid that. Two medium findings and a note.

- **R1** (a `module` file whose code takes a replaced import out of `const2ModIdx`, or gives it another module's number, had status 0 with `--all` and 2 or 4 with `elab FILE`). Fixed in `replaced.fs`: the constants come from
  the modules, and the map of numbers is asked about, never relied on (`import-state`); a file whose code changed only that map is noticed (`maps-touched?`). A number of no module counts as none in both ways (`module-number`,
  recheck.fs): plain `elab` ended such a file with an internal fault, status 5, and has status 2 now. No honest file has one. N1M, N2M, N3M and that fourth are cases of `tests/elab/modules.txt`, one status in the three
  ways; the reason of N2M names another module's part in `--all`. Unit cases in `tests/bridge/units.fs`; faults `trlib2r-numbers-map-unasked`, `-numbers-believed`, `-number-of-none-read`, `-smuggled-later`.
- **R2** (a copy shared Gforth's event pipe). It could be reached: the library process called `ms`, which executes what is in the pipe, when the system refused to make a process (`copy-made`, elab-all.fs). Found by reading; no
  attack on the whole command was made. Fixed twice: `process-fork` gives the copy a new pipe under the same numbers before anything else, and that wait is `poll`'s now. The list of what the two processes still share, with the
  reasons, is in ADR 0025, D9. Tests in `tests/lib/copies.fs`: what a copy puts into its pipe is not in its maker's, nor the other way round; faults `trlib2r-events-shared`, `-events-half-shared`. The answer to H1 above was
  wrong in one point: it said that 0, 1, 2 and the hand-over's pipe are all that is open; Gforth's 3 and 4 are too.
- **R3** noted; nothing to do.
- **The same in plain `elab`**, where the file's code and the kernel share one process. ELAB.md says in its opening that code that sets out to do so can write into this process's memory, the kernel included, that then the output
  means nothing, and that `elab` guards against mistakes, not against a file written to deceive; ADR 0025 (facts 10, "What an attacker can try") adds that `/proc` serves for it without `unsafe`. An ordinary write to the process's
  own event pipe has the same effect and no greater one, so the promise is not broken. But it is an easier way than the documents name, and pinned Lean, of which ELAB.md says that it has the same weakness, has no such pipe.
  So: plan row 9.4.9zv, with a recommendation; nothing is changed for it on this branch.
- These answers were re-checked too: next section, as the reviewer wrote it. Its low observation is a sentence in ELAB.md. The AI review does not stand for the owner's gates of AGENTS.md.

## Re-check of 3a1c95cf9 (2026-12-24, same reviewer)

**Verdict: R1 and R2 are closed; the plain-elab status change is correct; the taken-back baselines and the new words are clean. No open finding; trust holds in every case. Mergeable, pending the project's standing human review of the trusted semantics.** Range 317a4c268..3a1c95cf9 less int-axioms via merge c0a4d1860 (that merge's own resolutions are in LOG.md and ask.fs, int-axioms territory, reviewed elsewhere). All runs from a private `git archive 3a1c95cf9` (review-a/tree3) with the private seeds and library; shared seeds untouched and full-size. Findings: 0 blocking, 0 medium; 1 low observation.

**R1 (closed).** replaced.fs now takes the imports from the modules themselves and asks `const2ModIdx` without trusting it (recheck.fs `module-number` rejects a number no module has; replaced.fs `import-state`/`elsewhere-state` use `mp-find-in`). The three cases that diverged last round now give one status in all three ways: N1M 2/2, N2M 4/4, N3M 2/2 (were 0 with --all). I added three new ways a `module` file can hide a replaced import, in review-a/w: H4M `misindex` (writes a bogus module number via `const2ModIdx.insert Claim (999999:Nat)`) → 2/2; H2M `reindex` (points Claim at another module's number) → 1/1; H1M `misindex` with a sound theorem → 1/1 (the bogus index makes Lean's own `getModuleIdx` error, caught as status 1 in both ways). The unsound variant H3M (`misindex` + `And.intro`, ill-typed over the real import) is refused both ways (--all 2, --separate 1), nothing accepted. A right `module` file is neither refused nor slowed: Clean.lean (imports its module, no map trickery) is accepted 0/0 and runs in 2.7 s against ~7 s for the files that touch the maps, because `maps-touched?` runs the per-module scan only when the file's code actually changed `map1` or `const2ModIdx`; honest files (and files that only add their own constants) skip it. Two new planted faults (`trlib2r-numbers-map-unasked`, `trlib2r-number-of-none-read` class) are caught.

**R2 (closed).** `process-fork` now runs `events-anew` in the child as its first act, before any file code: it opens a fresh pipe and moves its ends onto Gforth's `epiper`/`epipew` numbers (`fd-moved` = `fd-onto` then close), so the copy's event pipe is private and a copy that cannot make one exits 99 (fails closed). I repeated the stage-A injection against the new code (review-a/events3.fs, real copies.fs): a copy writes an xt to `/proc/self/fd/4` and the maker calls `ms` — the maker no longer executes it (under stage-A code it printed "executed in the process that made the copy"; now nothing). Independently, `copy-made` no longer calls `ms` (it waits with `polls-wait` on no descriptor), and a grep of the whole elab path (parent and checking copy) finds no `ms`/`stop`/`key`/`key?`/`accept`/`pause`, so nothing reads the event pipe there; the checking copy also gets a private pipe and runs no file code. ADR 0025 D9's shared-descriptor table matches the code (fd 0 caveat, 1/2 replaced, 3/4 remade, message pipe write end only, the rest closed). The fault `trlib2r-events-shared` is caught.

**Plain-elab status 2 (was 5), right as told.** A file whose code writes a bogus module number into `const2ModIdx` and replaces the import now ends with status 2, "it uses 'Claim', which was another constant when it was elaborated" (plain `elab H4M.lean`), a clear fail-closed refusal, instead of status 5 (internal fault), which wrongly implied a LeanForth bug. Correct.

**Baselines and new words.** `check-duplicates`, `check-forth-quality`, `check-lib-callers`, `check-layers`, `check-portable-forth` all pass on tree3; the five raised baselines were taken back and the ratchet holds. `events-anew` and `fd-moved` are small private words of process.fs (no library duplicate; `fd-moved` wraps the existing `fd-onto`/`fd-close`); no word over five lines in the changed files, replaced.fs has no globals. No style finding.

**Low observation (not blocking).** For the hostile file H3M (both value and index corrupted, theorem ill-typed) `--all` ends 2 and `--separate` ends 1 — two different refusals of the same bad file. Trust and "never a better status" both hold (neither is 0); the two ways refuse by different paths. Worth a line in ELAB.md if exact status parity for hostile files is wanted, but it is cosmetic.

**Trust: HELD.** No false theorem accepted in any case; every hiding attempt whose theorem is unsound over the real imports is refused in both ways, because the checking copy's recheck over the real imported constants remains the gate and does not trust `const2ModIdx` or the hand-over.

Run (tree3, private seeds/library): `--all`, `--separate` and plain `elab` on N1M..N4M, H1M..H4M, Clean; events3.fs; two new planted faults; the five static checks; forth-metrics. Not run: the recorded suites (pre-tier, cover-changed, test-elab-all/modules, tier), pinned-Lean comparison, Mathlib, the int-axioms content of the merge.

## The last additions, `3a1c95cf9..01490319c` (another Forth reviewer (AI), 2026-12-23), and the answers

Read: `3aa60f0d3` (`?set` in process.fs, a copy that can have no event pipe), `01490319c` (`JOBS` in pre-tier.sh) and the resolutions of the merge `066aa00a4`; not what the merge took from int-axioms.
**Verdict: mergeable; 0 blocking, 0 medium, 5 low.** `process-fork` fails closed; `?set` behaves as before; no general word is new; three unit test files on three Gforths pass; of 10 different planted faults 2 survived (L2, L4).
Not run by the reviewer: the recorded suites, `elab --all` on real files, pinned Lean, Mathlib. All five are answered, in tests and texts alone; these answers were not reviewed again:

- **L1** (the rule that such a copy ends had no fault of its own): `trlib2r-events-failure-ignored`; the test asks for a flag, so that a fault gives a plain mismatch.
- **L2** (a descriptor left open in the copy went unnoticed): the reviewer's test is in `tests/lib/process.fs`, with fault `trlib2r-events-left-open`.
- **L3** (the sign in `without-pipe`): the word now gives what its comment says.
- **L4** (the case of a number that is no scalar held nothing): it uses a real big Nat, and the comment says that the bound alone would refuse it too. The guard stays, as its removal would change the source for nothing.
- **L5** (`system-call` takes five arguments, not three): corrected here and in plan row 9.4.9zu.
