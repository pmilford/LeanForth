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
