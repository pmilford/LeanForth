# Forth review of the joins of batch 7

Range: `a128e2328..f17301576` (branch tr-batch-7), only what the joins made: `git show --remerge-diff` of 21e39ce69, ab4f834e8, 3bb98dc12, 9a7a0671f;
2eab9ec49, 3c560d7f1, 1df3e6312, cecf621b2, 6a02a5ec8, f17301576; e793b862e. Not the parts (cleared at 15fcc9650 and 66577586c).
Reviewer: independent AI review (Opus 5.6), 2026-12-31.

**Verdict: FIX FIRST, and it is small.** Findings: 0 high, 2 medium, 4 low. No wrong answer found; both mediums are at the seam of tr-own-4 with batch 6.

## Medium

**M1. `build --final` is in neither the usage line nor the help, and both still ask for a NEW-DIR.** (run)
`src/cli/elab.fs:308-312` (`build-usage`), `src/cli/leanforth.fs:1860-1865` (`cli-build-form.`). tr-own-4 brought `--final` and going on in a folder that is
there; the usage texts are batch 6's. BUILD.md:48-56 and COMMAND_LINE.md:441 are right (`[--final]`, `-o DIR`). A refused module even says "--final makes it again".
`tests/cli/test_leanforth.py:1252` holds the old text in place, and the test compares the usage with the help only, never with what `build` takes.
*Repair:* `[--final]` and `-o DIR` in both texts and in the test; and let the test read build's options from `src/cli/build.fs`
(`s" --x" option-is` in `build-path`, `build-flag`, `build-number`, and `all-number`'s) and want each in the usage line.
*Answer (tr-batch-7):* done as proposed; the test reads build's options from the words of src/cli/build.fs and those they call. Fault `build-final-unsaid`.

**M2. No test and no planted fault for: a module made with one set of seeds is not taken over by a build with another.** (run)
The code is right. I ran, into one folder: known seeds, own seeds (one bit of init.seed changed), own again, known again. Every change of seeds elaborated all
again; the same seeds took all over; with and without the index the key is the same. But nothing holds this. My fault in `src/cli/build.fs`, `build-lib`:
```forth
  run-ready  ['] seeds-loaded part-seeds during  ?build-seeds  keeping-begun   \ was: keeping-begun before seeds-loaded
```
passes `tests/cli/build.fs` (it replaces `seeds-loaded`), and by reading `elab_seeds.py` too, since that uses a folder `built-WORD` for each kind of seeds. With the
fault, modules made with OWN SEEDS are then reported by `--seeds KNOWN` as bare `accepted ... its parts are of an earlier run`: just what ADR 0040 is to prevent. (Shown end to end.)
*Repair:* in `tests/elab/elab_seeds.py`, `commands`: after the loop build once more with the known seeds into `built-own`: status 0, `"seeds":"known"`, no line with
`"taken":true`; then again, now `"taken":true`. And that fault in `tr-batch-7.toml`. (Wait 3 s after planting: a source changed within 2 s of the start writes no records.)
*Answer:* the case is in `tests/elab/elab_seeds.py` (own again, known, known again, own) and in `tests/cli/build.fs`, whose stand-in now tells the seeds' bytes; your fault is `build-kept-before-seeds`, on the second.

## Low

- **L1. Who has only the old Gforth is told "no Gforth found".** `scripts/leanforth-run.sh:90-92`; `test_only_the_old` pins it. It is the commonest case of a
  user from before 29 December without a Gforth on the PATH, and the comment at :93-96 says he "is told so". The way out is named, so only the reason is wrong.
  The other way round, :104 calls whatever lies in `.tools/gforth` 1.0.0 without asking it. *Repair:* one function for both places:
  `old_one() { case $("$root/.tools/gforth/bin/gforth" --version 2>&1 </dev/null) in 'gforth 1.0.0'*) ;; *) return 1 ;; esac; }`, and in the `else`:
  `if old_one; then no_engine 'the Gforth in .tools/gforth is 1.0.0, which is no longer supported'; fi; no_engine 'no Gforth found'`.
  Also `bin/leanforth:18`: "A set GFORTH ... is used as it is" stands right after "1.0.0 is refused"; say "but for 1.0.0".
  *Answer:* done as proposed (`old_one`, for both places), `bin/leanforth` too; tests in `tests/scripts/test_gforth_pin.py`.
- **L2. Gforth 0.7.3 and `elab`** (older: a128e2328 does the same). After most of a minute here: `error: unsupported operation (error code: 0, not supported by
  the LeanForth runtime)`, status 4. `build` says "this system makes no copies of a process", status 2. 0.7.3 is what a distribution may install, and now that one version is
  needed the launcher can say it at once. *Repair:* remember `'gforth 0.'*` in the version `case`, and where `lf_route` is elab: `no_engine "$GFORTH is Gforth 0.7.3, which cannot run $lf_command"`;
  or a plan row. `version` works on 0.7.3 (run).
  *Answer:* done in the launcher, for `elab`, `warm`, `build` and `convert`, status 5; a test, fault `gforth-pin-073-elab`.
- **L3. `tests/cli/machine-code.fs:121`:** the bound of words without machine code was raised from 160 to 175 for the first join, whose count of 166 had the words for mapped
  files. The second join took them out: it is 154 now (counted). Set 160 again, and "(154 on 2026-12-31: floating point, processes, a file lock)".
  *Answer:* 160 again, with the count of 154.
- **L4. Two meanings of `--final`.** ADR 0040, point 6 and its table, and ADR 0036, point 6: `--final` takes the known seeds only, whole, without the index, and never `--own-seeds`.
  `build --final` only believes no record: it takes `--own-seeds` (run, status 0, labelled as own) and reads by the index. BUILD.md says what it does; the ADRs do not say that
  they mean `elab`. One sentence in ADR 0040. If the owner wants one meaning, that is a question for him, not for this join.
  *Answer:* said in ADR 0040, point 6. One meaning for both is not proposed here.

## 1. The merges
Each file that both sides changed was compared line by line with both parents and the base (`review-joins/lost.py`), and every conflict read.
- Nothing of either side is lost or doubled: words, options, tests, planted faults (no id twice), ratchet rows, schema members. Each line that is missing has its joined form in place.
- `src/lib/process.fs`: `fd-stat`, `file-locked`, `lock-stands?`, `errno-busy` kept; the mapping words, leases and `fid-system` gone, with no caller left. All calls fit the
  `system-call` of five arguments; `renameat2`, the only one with five, too.
- `src/cli/build.fs`: `dir-made` now stands after `?build-seeds`, so the lock is taken after the seeds are loaded and before anything of the folder is read. Right.
- 2eab9ec49 splits `t-end` without a change of its text. `key-summed` for `key-made`: the name alone.

## 2. Forth by hand, and e793b862e
- `known-engine.fs`: `known-build?` is right on the stack; version and sum are both asked; `rules.fs:141` refuses 1.0.0 with the right sum. The sum stays, rightly.
- **e793b862e: right.** `type-put` ( kenv c k -- kenv' c' ) and `nested-put` give types, their constructors, their recursor, then the nested recursors; `ks-keep` comes before every
  `ks-puts`; `ks-insert` is the same loop over all. My own fault (each type given the first one's recursor) is caught by `tests/bridge/inductive.fs`.

## 3. The parts together (run, small modules of my own, gforth-fast 1.0.2 with machine code)
- `build` starts no threads: it skips the loaders (`elab.fs:607`), does not look at `LEANFORTH_LOADERS=many`, and refuses `--loaders`, as the page says. Its three modules were then
  read by `elab --loaders 2`, by `--all --jobs 2 --loaders 2` (copies after threads), `--final --all --loaders 3`, `--final --rested-on` (all three module files in the list),
  `--separate --loaders 0`, `convert` and `warm`: all as wanted.
- `--loaders N --lean-path DIR` works. The launcher's list has every option with a value that `elab`, `elab --all`, `warm` and `build` take (compared by hand).
- `build --json` with known, own, other seeds, `--limit`, a wrong line and a missing source: every line fits `build-0.1.schema.json`.

## 4. Gforth 1.0.0
- Out of all that is current: Makefile, launchers, scripts, README, user pages. What still names it is measurements, ADRs, reviews, receipts, old snapshots, the report to
  Gforth's authors, and the engine notes that hold for both. VERSIONS.md and OWNER_DECISIONS.md keep the history. `.tools/gforth` is only looked for, never run.
- No check is lost: what went are the cases that took 1.0.0 as a fallback; nothing of 1.0.2 or 0.7.3 hung on them.
- The real 1.0.0 by GFORTH, `gforth` and `gforth-fast`, `bin/leanforth` and `leanforth-checker`: refused, status 5, with the command to install 1.0.2.

## Reuse
Searched: `check-duplicates.py` (192 groups, none new), `check-lib-callers.py` (holds), `grep` over `src/` for a second way to hold Ctrl-C, hash a file, ask `fstat`, or lock.
Nothing is written twice by the join. No new module-level state.

## Forth style
`forth-metrics.py` on process, build, known-engine, add-decl, session: 827 words, 62 % of 1-2 lines, 37 % of 3-5, none longer; none without a stack comment;
one line over 90 characters (session.fs). No finding.

## Run, and not run
Run, one job at nice 15, on a private `git archive` in `.claude/work/batch7/review-joins/`: `tests/lib/process.fs` (gforth, gforth-fast, 0.7.3), `tests/cli/build.fs`,
`tests/bridge/inductive.fs`, `tests/scripts/test_gforth_pin.py`, the count of `tests/cli/machine-code.fs`; two faults of mine (one survived: M2); about 30 small runs of the commands.
Not run: `elab_seeds.py` with the fault of M2 (by reading), `elab_build.py`, `elab_loaders.py`, coverage, the tier, builds of `Init`, `import Mathlib`, pinned Lean, Ctrl-C in a build or
after threads, seconds. The recorded runs in `focus-1df3e6312/` were not repeated, and its faults were still running when I looked. ADR 0041 still needs the owner's yes, as it says.
This review does not replace the owner's.

## Last look (2026-12-31)

Head 27a2e8388. Read: 0f941ed63; 41c67b792 and 27a2e8388 (tr-round-trip a24b99b06, cleared by its own reviewers, not reviewed again); b69799fdf; the Makefile; both sides' changes to
src/bridge/expr.fs, src/cli/{statement,text-out}.fs, src/lib/bytes.fs. **Verdict: GO.** No new finding; all six are closed.
- **M1 closed.** Usage, help and test say `--final` and `-o DIR`, and the test now reads the options from build's own words: with `--final` taken out of both texts it fails (my fault).
- **M2 closed.** `tests/cli/build.fs` passes, and fails with the fault that it let through before (both run by me); it is planted as `build-kept-before-seeds`.
  `elab_seeds.py` builds over a folder of other seeds in both directions (read; its recorded run at 0f941ed63 passed). By hand at this head: own seeds, then the known ones: all made again.
- **L1, L2 closed.** `test_gforth_pin.py` passes, with the case of 1.0.0 alone in `.tools/gforth`, whose version is now asked. The real 0.7.3: `elab` is refused at once, status 5, with the command for 1.0.2; `version` and the usage of `run` still come.
- **L3, L4 closed.** The bound is 160 again (read, not counted again); ADR 0040 says that build's `--final` is another.
- **Lost or doubled: nothing.** Every file that both sides changed (21) was compared line by line with both parents and the base; only the Makefile's two lists and the
  progress page differ from the plain sum, and there each side's part is in. No file and no word new on one side is missing, no word is new on both. Three planted faults of the text side are gone, all
  taken out on purpose with their code (dd3a1552d, 3c560d7f1); no id twice. `test-elab-text` stands in `test-differential` as its four parts, which are all of it. Ratchet rows of both sides are there.
- **The four Forth files that git merged by itself:** the two sides touch different words, and none uses one that the other changed in meaning. Together, run: `convert --loaders 2` over modules
  just built, its text read back by `elab`, and with own seeds it says `accepted with own seeds` and `states:`, not `proved:`.
- **Reuse and style:** duplicates (192 groups, none new), library callers, the index of words and the style ratchet hold; the text side's 33 files: 2,179 words, none over 5 lines.
Run at nice 15, at most two at a time, on a private copy (`review-joins/t2`): the tests named, `tests/lib/bytes.fs`, two faults, ten small runs. Not run: `test-text` and `elab_text.py`, coverage,
the tier, pinned Lean, Mathlib. The recorded runs at this head (`focus-27a2e8388`) were not through when I finished. The owner's yes for ADR 0041 is still needed, and this review does not replace it.

**`27a2e8388..d2f6a7937`, src/text/words.fs (2026-12-31, by reading alone, nothing run): GO.** `lean-again` (`2r> 2drop` for `2rdrop`) and `notation-word` (the kind in locals, no `2nip`) leave the same results on both branches, call the same words with the same arguments in the same order, and so THROW the same; CATCH puts the new locals frame back.

## Tests added during the run (2026-12-31)

`d48b28898..be6292f99`. Findings: 0 high, 1 medium, 3 low. **Verdict: GO; T1 changes one test and no source.** Nothing in `src/` differs.

**T1 (medium), tests/bridge/load-ahead.fs:60-63: the test of "a file whose root is no module" runs the guards and does not check them.** Three faults of mine pass: `root-imports` without
`md-shaped?` (load-ahead.fs:165), `data-read` without it (:103), and `data-read` that takes every such file to have parts. The root is a String, whose first field is no array, so `imports-met` passes over it
anyway; and no `S.olean.server` exists, so "no other part" is true whatever the code does. With a root that is a module's data in all but its tag, and a second part on disk, the
same expectations `1 1` hold and all three faults are caught (run):

    : no-data ( -- root )   \ a module's data in all but its tag: imports D, says it has a header
      s" D" plainly 1 exprs  mk-empty-array mk-empty-array mk-empty-array mk-empty-array  1 5 1 alloc-ctor
      4 field! 3 field! 2 field! 1 field! 0 field!  5 cells true flag-at ;
    no-data 0 box s" S" s" .olean" saved  s" text" mk-string swap s" S" s" .olean.server" saved drop

These guards stand before unchecked reads of a file's bytes, so one of the faults belongs in `tests/mutants/faults.d/tr-load.toml` (none is there; the diff plants none at all).

**T2 (low), the same file, :243.** The comment says "or on one processor"; only the unsafe threads are tested. `loaders-most` without `task-cores 1 >` passes. Drop the words, or test it.

**T3 (low, reuse), tests/text/round.fs.** `command-round` repeats the body of `round`. Move it above `round`, which becomes `2>r example-text 2r> example-tree command-round ;` (run: all pass).

**T4 (low, reuse), tests/text/lean.fs.** `of-kind-too` (:1101) is `kind-set` (:412) again, and `of-kind`, `eoi`, `split-at`, `sign-kind`, `doc-noted`, `end-noted` have its phrase inline.
Older than this diff, which itself replaced one such copy; for the next change of the file.

**The other tests check the answer.** 22 faults planted one at a time, 18 caught, the 4 others are T1 and T2. Caught: the wait inside a job (two), unsafe threads, a variable that hides a name,
the two messages of an unmet word, sepBy1, unary, `node-inside?` going on after a find, the three dots (two), the last way of reading, "the run ended before it", `token-back`,
Lean text again as a step and as a value, a kind that ends in a number, and a made-up name's statement (fails at the new line of tests/cli/elab.fs). Some of these an older test catches first.

**"Unreachable" is true (met.fs:86).** `form-leaf-noted` is the only caller of `tells-of-itself?`. That is false in two cases. `hidden-sign?` needs the leaf's text equal to `own-word` and `one-name?`
of it, and `one-name?` of an empty text is false (read.fs:192). The other needs `own-word` to begin with `by-`. `own-word` is empty whenever `own-place` is false, so behind both `own-place` is true.
With a THROW in that exit `tests/text/lean.fs` passes. The counts 99 and 1 were not measured again.

**The pages are right.** A Lean file with `| some dbl => dbl 5` beside a function `dbl`: `convert` writes `| ' dbl some => 5 dbl` ("translated in full"); `elab` of that text gives status "accepted", and proves
`f (some fun x => x + 1) = 6` and that it is not `dbl 5`, so the name is the variable; no line of the report warns. "These four" are four, and the anchor `#by-cases` exists.

**Reuse.** Searched: `check-duplicates.py` (192 groups, none new; it does not look at tests), `check-lib-callers.py` (holds), `grep` over `tests/` for the new helpers' names and shapes: T3 and T4, nothing else.
**Style.** `forth-metrics.py` on the six test files: 1,091 words, 83 % of 1-2 lines, 15 % of 3-5; no new word is longer than three lines. New globals are in tests only.
**Run:** the six changed test files, all pass; faults against all but `tests/text/read.fs`; on `gforth` 1.0.2, one process at nice 15, in `review-tests/t`; one `convert` and two `elab` (of its text, and of one I wrote by hand, refused for my own spelling mistakes). **Not run:** coverage (so "34 branches" is
the author's figure), gforth-fast, 0.7.3, the tier, pinned Lean itself. This review does not replace the owner's.

**What became of the findings (`0896cc020`).** T1: the test has the reviewer's file, a module in all but its tag; the faults `load-imports-of-no-module` and `load-parts-of-no-module` are planted and caught.
T2: the words "or on one processor" are gone from the comment; `task-cores` is a constant, which this test cannot change. T3: `round` uses `command-round`. T4: plan row 9.4.10n.
