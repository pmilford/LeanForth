# Review of the joins of batch 9

**FIX FIRST: J1 and J2** (a renamed word, four more copies; both tried, a few lines). Nothing high. No module was accepted, kept or taken over that should not have been.

- Range: `c8856ec5a..9d93fde67`, and `004f92ec7..2d06e2f76` (joined as `6b0c88ee1`). Findings: **0 high, 2 medium, 6 low**.
- Reviewer: Opus 5.6, 2026-12-31, independent AI review; it replaces no human review. Read by commit; the worktree was only read.
- All repairs in one patch against 6b0c88ee1: `.claude/work/batch9/review-joins/repairs.diff`. With it `tests/cli/{build,seeds,final-run,warm-request}.fs`, `tests/bridge/kept.fs` and the layer check pass (Gforth 1.0.2). The patch was not tried on 0.7.3 or gforth-fast.

## Verdicts for the log

| Commit | What | Verdict |
|---|---|---|
| b92ff7344 | every act on the disk is recorded as `gone`; FILE_WORDS.md | **GO**. J4 and J5 (low) are about the table and its check, not about what is recorded |
| b7ebc4144 | `slab-line+`, `list-taken`, `settings-held` | **GO WITH CHANGES**: the words are right; J2 (four copies left), J7 (low) |
| 2d06e2f76 | `below-folder?` removed, tests, one row for 0.7.3 | **GO**, no finding |

Also read: tr-style-locals `9ade98c76..6863e66a9` (GO, R1 and R2 are repaired), 954e085a6 (GO), e814a8237 (GO), `session.fs`, `elab.fs`, `elab-all.fs` (GO).

## Medium

**J1. Every command that loads `src/load/elab.fs` prints a compiler warning, and `test-elab-build` fails.** `src/cli/build.fs:754` and `src/cli/warm-learn.fs:121` both define `asked-for` in one word list. Neither branch alone does it.
- Seen on standard error of `bin/leanforth elab` and `build`, at every start: `src/cli/build.fs:755:60: warning: redefined asked-for`, and the line with the original location. Each file still uses its own word, so no answer changes.
- Run: `tests/elab/elab_build.py --packages-only` ends with 1. The test takes standard error for JSON lines, and the warning has no line end, so the first JSON line is lost as well. The one full run would have failed there.
- Repair, tried: call the one in warm-learn.fs `slots-asked` (line 121, and its use in line 125). The same test then ends with 0: 38 ok, 0 failed. (`names-needed` is taken too, by units-check.fs.)
- **Why no check saw it:** `scripts/check-layers.py --gforth` loads the 14 entries of `ENTRIES` and asks that each is silent; `src/load/elab.fs` is not among them. Repair, tried: load each `src/load/*.fs` that is no native entry. On 6b0c88ee1 the check then fails with this warning, and passes after the rename. It wants a planted fault.

**J2 (reuse, blocks by the rule). `slab-line+` stands in place of five copies; four more are left.** All put a text and a line feed into a slab with two claims:
- `src/cli/rested-on.fs` `list-name+`: `hash+ s\" \n" hash+` becomes `rs rs-hashes slab-line+ ?dup if rested-fault then`
- `src/cli/build-record.fs` `line+`: becomes `string-text al al-bytes slab-line+ ?room`
- `src/bridge/kept.fs` `part-sums+` and `name-key+`: one word `: key-line+ ( c-addr u -- ) kp kp-text slab-line+ ?room ;`

Then correct "in place of five copies" in FORTH_LIBRARY.md.

## Low

**J3. `build -o DIR` refuses good files when the real path of DIR has a folder that begins with a dot** (`~/.cache/out`). Older than this batch. `odd-spelling?` (build.fs, `none-answer`) searches the whole name for `/.`, DIR included, so "is this file there?" below DIR gets "permission denied" in place of "no", and the module status 2. It fails closed.
- Case: `tests/cli/build.fs` with `TMPDIR` below `.claude/` fails at `looks`; with TMPDIR below /tmp it passes.
- Repair, tried in both places: `folder nip /string odd-spelling?`. It needs a test with such a DIR, and a fault.

**J4. The check behind FILE_WORDS.md does not follow `' x is y`.** With those edges added (`review-joins/reach.py`) three more public words reach the clock or the system: `dbg-sleep`, `io-basemutex-unlock`, `io-baserecmutex-unlock`. All three only wait, so nothing is missing from a record today; but a word that reached a file through a DEFER would not be found. Repair: these edges in `definitions`, and the three names in the row of the waits.

**J5. Some rows name a test file that does not test the word.** `add-decl-without-checking`, `elab-add-decl`, `elab-add-decl-without-checking`, `kernel-check`, `kernel-whnf`, `kernel-is-def-eq`: the tests are in `tests/bridge/add-decl.fs` and `ask.fs`, not in `session.fs`. `io-force-exit`: `tests/rt/io.fs`. `option-get-or-block`: `tests/rt/sync.fs`. The check only asks whether the file exists.

**J6. A file that a module's code wrote is reported as "read besides the sources, used as they are".** Seen with a macro that writes over a file. `opened-here` notes an opening to write as well. Nothing is believed from it. Repair: leave out the names that the record has as an act, or say "opened".

**J7. `printed+` (warm.fs) was changed and keeps a local without a reason.** Without it, in the patch: `2dup msg-new >r  lean-message? 0= if r@ string-text 2 pick slab-line+ ?room then  r> dec`. This puts three return-stack words more into the file. If it is taken:

Ratchet, accepted: `src/cli/warm.fs`: `printed+`: one counted text is kept over one call and let go at the end, in place of a local

**J8. Words that grew, or are new, with more than 25 tokens,** of 352 new or changed ones: `record-fits?` 37 (was 29), `kind+` 27 (new), `j-modules` 29 (was 24), `record-free` 26 (was 23). The first two are split in the patch (`same-beginning?`, `still-as-told?`, `size-kind+`, `mode-kind`). Three planted faults then need their new text: `record-opened-unasked`, `record-import-unasked`, `asked-size-unsaid`.

## The pairs that had never run together (real seeds, 1 job)

**`build` with a low `maxHeartbeats`.** A package with its own limit, over `Init.Tactics` built from source; four theorems (`rfl`, `decide`, `decide +kernel`, `constructor`).

| Limit | 1, 2, 3 | 5, 8, 12 | 20, 22, 24, 26 | 28, 30, 50 |
|---|---|---|---|---|
| pinned Lean | refused | refused | refused | accepted |
| `build` | refused | refused | refused | accepted |
| `elab` (tried at 8, 26, 28) | | as Lean at 8 | as Lean at 26 | as Lean at 28 |

- From 5 on, the messages also stand at the same lines and columns as Lean's; at 1 to 3 some name another step or column.
- After a run that accepted the module, a run with a lower limit refuses it and does not take it from the record.
- **Not shown:** that the checks of imports are out of the count here. With `unmetered` taken out the module still passes at 28, 30 and 50: these imports are too small to move the limit. That rests on the unit tests of tr-speed-10.

**`build --final` with the seeds read by their index.**
- All parts and records are byte for byte those of a `build` without `--final`, and the next `build` takes all five modules over.
- No index, or a damaged one: the seeds are read whole, same bytes (`Init.Prelude`). With no index it says so; for the damaged one I did not keep that message.
- One byte changed in `lean.seed` beside the right index: status 4, no folder made, with `--final` and without.
- A module whose code writes over `init.seed` during the run: the module after it is made from what is in memory, and accepted rightly. The next run stops with status 4.

**The record of opened files.** `elab --final --rested-on` on a file that opens a file named `?=x`, opens another, asks for a third, writes and removes a fourth: `?=x` is listed as a file with its sum, and no `?` line comes in.

## b92ff7344 and FILE_WORDS.md

Each file-system word of `src/rt/io.fs` and `region-write.fs` has its row: opening (five modes), removing, renaming, rights, metadata, saving, reading a module. What the rows say of these is what the code does. In the packages test on real seeds the acts stand as `gone`, and their modules are made again in the next run.
Seven faults of my own, all caught: a rename told by one name, an append that is no act, the act's mark as a question's, an act with the disk's answer, a lone `?` as a question, a save not told, the test of the folder turned round.

## 2d06e2f76: `below-folder?`

Right to remove. `below-folder$` is called with `rc-folder` and `rc-real` only, and `record-opened` only by `build`, after `sources-placed` has set both from the package. `pk-folder` is never empty: an empty `--source` is a usage error (tried), an empty `folder` in a list is refused by `text-at`, a relative one stands behind the list's folder. `pk-real` is set, or the command stops. `rc-space`, which can be 0, goes through `found-below`, which asks.
The row for `tests/cli/packages.fs` on 0.7.3 is right: it ends there at line 34 with -4444, and my run then did not end by itself; I stopped it by its number.

## The other parts

- **Ratchet:** compared as JSON with 7c8ef8fbb and tr-style-locals: no number and no name went up; three files that no longer exist are gone. The check with `--base tr-style-locals` holds on 6b0c88ee1, so tr-own-9's extra return-stack words need no line.
- **Makefile, e814a8237:** both commands have their own time limit, and the first one's failure stops the second.
- **`slab-line+`:** stack right on all three ways out; a negative length, no room for the line feed and a slab not live are tested. `settings-held` and `list-taken` do what they did.

## Reuse

Searched: LIBRARY_WORDS.md, FORTH_LIBRARY.md; `src/` for a text followed by a line feed, `: NAME+` words over `slab-append`, `asked-for`, `below-folder`. `check-duplicates.py`: 217 groups, none new or grown. `check-lib-callers.py`: clean. Finding: J2.

## Forth style

`forth-metrics.py` over the 13 files read: 2,098 words; 60 % of 1 to 2 lines, 39 % of 3 to 5, one of 6; 154 over 25 tokens; 239 with locals. New words with locals in the batch: `name-answer` and `list-long?`, both with a right reason (room for a system call). Globals: none new that a run writes. New context cell `others-met` (session.fs); `body-met` is a DEFER set while loading.

## Not run

The suites and their recorded runs; the rest of `elab_build.py` (the fifty files of Init); `make mutants`; builds with more than one job; `warm`; the repairs under 0.7.3 and gforth-fast.

## Answers (the integrator, 2026-12-31)

| Finding | Answer |
|---|---|
| J1 | as proposed: `slots-asked`; `check-layers.py --gforth` also loads each other file of src/load but the native ones, with a test and the fault `load-files-unasked` |
| J2 | as proposed, `key-line+` included; FORTH_LIBRARY.md says nine copies |
| J3 | as proposed; tests/cli/build.fs runs `looks` a second time with DIR below a folder `.dot`; fault `dot-folder-odd` |
| J4 | the check follows IS (`' x is y` and `:noname ... ; is y`), with a test and the fault `file-words-defer-unfollowed`; the three names stand in the row of the waits |
| J5 | the rows name the files that test the words |
| J6 | plan row 9.4.9zzzzc |
| J7 | the patch's `printed+`, by the line above |
| J8 | the patch's splits, but without `still-as-told?`, the tenth copy of a shape that check-duplicates.py knows: its line stands in `record-fits?` as before, which has 24 tokens; the three faults have their new text. `j-modules` and `record-free` stay as they are: the ratchet holds |

## Third look: f45db1347 (aab92a3ac..f45db1347), `copy-made` and `?dumped`

**GO** for the log row of f45db1347: 0 high, 0 medium, 2 low.

- **`copy-made`, in the copy:** `?dup 0= if` leaves `w1 w2 xt copy`, `r>` takes the old signal set, `2swap` gives `in-copy` its four, as before. `in-copy` ends in `process-end` (the system's exit call), so `exit` is never reached; if it were, it would return with an even return stack, where the old text
  ran on and took the caller's return address for the signal set. **In the parent** not a word changed. A THROW behaves as before in both: `in-copy` catches what the copy's work throws, and CATCH puts the return stack back elsewhere. The four signals are held and given back inside `process-fork`, which did not change.
- **`made-summed`:** `file-slurped` gives `c-addr u true` or `false`; `r@ swap ?dumped` takes the path and the flag and leaves `c-addr u`, or ends the run by the same `cannot` with the same text and status 5. `cannot` THROWs, so the path stays on neither stack (its String is not let go, as before: the run ends).
- **Run** (1.0.2): `tests/lib/copies.fs`, `tests/cli/seeds.fs`, and `tests/cli/machine-code.fs` on gforth-fast pass. Own faults, all caught: without the `exit` (by machine-code.fs), `?dumped` that always ends the run, and one that is not asked (both by seeds.fs).
- **Low, K1:** the limit in machine-code.fs is `160 <` and the count is 159: the next word without machine code fails the test, whatever the reason. Raise it with a reason, or name the words that make the number.
- **Low, K2:** the rule is written nowhere. FORTH_STYLE.md, section 2, says "every `>R` has its `R>` in the same word on every path", which an author can take as kept here. Proposed, after that sentence:

  > This holds also for a branch that never comes back (it ends the process, or THROWs): either it leaves the return stack alone (`R@`, not `R>`), or it ends with `EXIT` after its `R>`. Otherwise the text after `THEN` takes a cell too many, and the machine-code generator refuses the word as one that uses its caller's return address.

Answers (the integrator): K1: the limit stays; the 159 words are named below and in plan row 9.4.12, so that the next one is repaired and not allowed. K2: the sentence stands in FORTH_STYLE.md, section 2.

## The 159 words without machine code at f45db1347

Of the class `translated-word` with all of `elab` loaded, gforth-fast 1.0.2, as tests/cli/machine-code.fs counts them (`why-threaded` gives the reason). No mark: refused after it was read to its end (-4146). `*`: a body that the generator cannot read (-4144). `!`: it uses its caller's return address (-4143). `?` alone: a word without a name.

| File | Words | Names |
|---|---:|---|
| src/bridge/kept-store.fs | 7 | `all-out` `mine-alone?` `modules-found` `put-mine` `rows-joined` `stored-each`* `whole-rows?` |
| src/bridge/session.fs | 1 | `base-staged` |
| src/bridge/staged.fs | 1 | `staged-put` |
| src/cli/build-lock.fs | 1 | `lock-shut` |
| src/cli/build.fs | 3 | `?summed` `parts-summed`* `run-there`* |
| src/cli/check-run.fs | 1 | `ck-producing` |
| src/cli/packages.fs | 2 | `?member`* `?members` |
| src/cli/warm-attempt.fs | 2 | `served` `text-kept` |
| src/cli/warm-learn.fs | 2 | `?session-whole` `lines-learned` |
| src/cli/warm.fs | 1 | `ways-apart` |
| src/import/snapshot-tier.fs | 2 | `tf-loading` `tier-read`! |
| src/import/stage-session.fs | 2 | `stage-step` `step-staged`! |
| src/import/stage.fs | 4 | `stage-produce` `stage-read` `stage-read-unchecked` `stage-reading`! |
| src/kernel/env-snapshot.fs | 1 | `snap-tier` |
| src/lib/area.fs | 3 | `area-go`* `area-made`* `area-new` |
| src/lib/c-heap.fs | 4 | `c-heap-shared` `c-heap-small-steps` `c-word`* `heap-set`* |
| src/lib/copies.fs | 10 | `apart` `copies-apart` `copies-own-shut` `copy-made` `fd-shut` `in-copy` `limited` `memory-limited` `sent` `two-pipes` |
| src/lib/folders.fs | 1 | `any-listed?`* |
| src/lib/helper.fs | 1 | `hp-begun` |
| src/lib/module.fs | 6 | `evaluate-in`* `module-close`* `module-open`* `named-in`* `order+`* `order-`* |
| src/lib/native/noted.fs | 7 | `note-primitive`* `note-room`* `noted-each`* `noted-end`* `notes-begun`* `notes-count`* `notes-doubled`* |
| src/lib/native/translate.fs | 2 | `given-back`* `words-translated` |
| src/lib/partial.fs | 1 | `open-stream?` |
| src/lib/process.fs | 45 | `?` `?` `?set` `again-3` `call-1`* `call-2`* `call-3`* `call-4`* `ended` `events-anew` `events-fd?`* `fd-close` `fd-moved`* `fd-onto` `fd-stat` `fds-of`* `fds-open` `fds-shut-but` `fid-stat`* `file-claimed` `file-placed`* `file-rights!` `file-stat` `input-none` `link-text` `lock-stands?` `locked-or-shut` `name-placed` `pipe-ends-told` `pipe-open` `process-alarm!` `process-closed?` `process-dies-with-parent` `process-dumpable!` `process-dumpable?` `process-end` `process-fork` `process-limit!` `process-limit@` `process-stop` `process-user` `signal-plain` `signals-mask` `steady-us` `waits` |
| src/lib/span-sha256.fs | 5 | `hasher-open` `hasher-shut` `message-hashed` `message-open` `named?` |
| src/lib/task.fs | 21 | `(spawn)`* `change-broadcast`* `change-wait`* `job-await` `job-finish` `job-next` `job-queue` `job-serve` `jobs-await` `pool-drain` `pool-ended` `pool-halt` `task+!`* `work-broadcast`* `work-signal`* `work-wait`* `worker-left` `worker-loop` `worker-start`* `worker-try` `workers-join`* |
| src/lib/text-run.fs | 1 | `floats-drop-to` |
| src/rt/float.fs | 7 | `float-2^` `float-get` `float-put` `float-sat-s` `float-sat-u` `float32-get` `float32-put` |
| src/rt/math.fs | 7 | `cbrt-r` `ceil-r` `exp2-r` `float-scaleb` `log2-r` `newton` `round-r` |
| src/rt/object.fs | 1 | `little-endian?` |
| src/rt/tasks.fs | 1 | `go-to` |
| tests/support/checks.fs | 4 | `case-failed`* `cases-done`* `rs-checked`* `run-case`* |
| tests/support/tester.fs | 2 | `host-checks-depth?`* `lf-test-fail`* |

## Test repairs 5b6e6a0e4 (4d19ac111..5b6e6a0e4; the Forth of c7ea2395c..5b6e6a0e4)

**GO.** 0 high, 0 medium, 3 low. The tests now fail for the sum over the seeds, and real runs show that the product is right. Reviewer: Opus 5.6, 2027-01-01, independent AI review. One process, nice 15, beside the full run.

**1. Does each test fail for its reason?** Yes, with one gap (T1).
- *Two sets of own seeds:* the folders differ too, but the sum has the seed's short name, not its folder. Checked: the same bytes copied to another folder are believed. With a sum that has the seed's name and not its bytes (my fault), both `build.fs` and `elab.fs` fail at the new lines.
- *Each member changed alone:* `other-record?` asks that One alone is run again and gives the same part. An edit that changed nothing would leave One taken over, so it fails as well. For `format`, `version`, `module` and `seeds` as `x`, the strict reading behind the comparison refuses too: two reasons, both right. `"known"` to `"own"`, `asStage0`, `lean`, `leanforth`, `source`, `options`, `package`, the import's module, marks and key are refused by the comparison alone.
- *Order in elab and warm:* the real seed files of the tests are read there, so the order is really tested.
- *The doubles:* in `build.fs` the double of `seeds-loaded` tells `init.seed` itself. So that test shows that `build` sums what it is told, in the right order, and not that the reading of real seeds tells it.
- *A real run was needed for that, and is made; no other is needed.* Two sets of Lean's real seeds that differ in one byte of `lean.seed`, as `--own-seeds`: `elab --kept` A, A, B, B, A: believed only the second time for the same set, else "another LeanForth, or other seeds, wrote its file". `build Init.Prelude` A, A, B, B: made, taken over, made, taken over; the records say `own` both times, with two different sums.

**2. Are all members covered?** Yes, all that `ours-said`, `head-said`, `pack-said` and `import-said` (build-record.fs) write: format, version, lean, leanforth, seeds, asStage0, module, source, options, package, and of an import module, marks and key. What stands behind them (files, opened, asked) has its own tests, which are older.

**3. Forth.** Words of one to three lines with stack comments, no locals, no PICK. `own-seeds,`, `own-1$` and `own-2$` are used again by the warm test; `one-again?`, `using$`, `told?` and `asked$` are reused. `check-duplicates.py`: none new. One new test variable, `own-bytes`, beside the double's others. No change in `src`.

- **T1, low.** With `seed-read.fs` telling of `init.seed` alone, `elab.fs` still passes: `own-set` changes only that seed. Repair, tried: `/init.seed'` becomes `/lean.seed'` in `own-set` (tests/cli/elab-runs.fs:508). The test then passes, and fails with that fault. It is worth a planted fault.
- **T2, low.** `own-set` and `seeds-copied` (line 112) both write `cp -r tests/cli/elab-seeds`. One word `: seeds-copied ( c-addr u -- )` serves both.
- **T3, low.** `own-set` does not look at the status of its `cp` and `sed`. A failure shows only as a wrong result later on.

The Python (adb90a124, c7ea2395c) was seen in the diff and not reviewed.

Answers (the integrator), 45aa5ee7c: T1: `own-set` changes `lean.seed`; the planted fault `kept-lean-seed-unsummed` leaves that seed out of the sum and is caught at the line with the two sets. T2: `seeds-copied ( c-addr u -- )` serves both. T3: both commands go through `shell`, which ends the test when one fails; the word stands like this in six test files beside it. These changes, and the Python of adb90a124, c7ea2395c and 10e5fdaf2, had no independent review: the lead agent of batch 9 (AI, Opus 5.6) read them, compared T1 with what the reviewer had tried, and accepted them; it ran nothing.
