# Forth review: tr-batch-3 before its full run, 2026-12-28

Ranges `dc44f0f53..f62f83369`, `cff4336ed..cc273e6c6`, `f7ff1930c..e6cc88d03`, and what was written by hand in the merges eb3bd3fe7, a045fabd0, f7ff1930c, 8cc27e68a; head a0b7a7868. Independent Forth reviewer (Opus 5.6), read only, probes in a private clone.

**GO.** 0 high, 0 medium, 3 low (one line in the help, two comments). None needs to be repaired before the full run, and none changes a verdict.

## Findings

- **B1 (low), the help promises a run that is refused.** `src/cli/leanforth.fs:1803` has `[--kept | --no-kept | --final [--rested-on LIST]] [--jobs N] FILE.lean`, and so have `docs/user/COMMAND_LINE.md:438` and `:531`. Since e6cc88d03 the default is `--no-kept`, so `bin/leanforth elab --jobs 2 FILE.lean` ends with status 4 (run: `--jobs goes with --final, --kept or a list, ...`). `elab`'s own usage (`src/cli/elab.fs:247`) and ELAB.md say it rightly. Repair, in all three places: `[--kept [--jobs N] | --no-kept | --final [--jobs N] [--rested-on LIST]] FILE.lean`. `test_elab_listed` compares the set of options only, so it does not see this.
- **B2 (low), a fault's reason.** `tests/mutants/faults.d/tr-checker.toml:272` (`tc-lsubst-no-sync`) says "max where Lean makes imax". By reading, in its test the result comes back with its parameters not replaced. Say that.
- **B3 (low), a comment.** `src/kernel/replace-memo.fs:41` names the passes' recovery words without the new `lf-mls-reset`.

## The answers to earlier findings

| Finding | At the head |
|---|---|
| Checker M1, both reviews (no test for `lf-lmk-sync`) | closed: test and fault |
| Checker M2, `duo-more!` on an emptied table | closed: compares the number, then frees. Both halves planted away by me: caught |
| Checker L1, `lf-mls-reset` | closed: tested with a look that throws |
| Checker L2 to L4 and the kernel reviewer's low ones | closed. L5 is a plan row (9.4.9zzze1) |
| Parallel S1, folder compared as text | closed: `folder-of plain-name`, with a test that puts `str=` in place of `same-file?` |
| Parallel S2, a working folder without a name | closed: true, as the header says. Fault caught |
| Parallel S3, S4 | closed: 40 links, lost blocks; the doubled line is gone |
| The default in one word | `kept-unasked?` alone decides. Set to true, `tests/cli/elab-kept.fs` fails on the manual's sentence |

## The joins

- **Where two branches changed one source file** (`git merge-base` and both diffs): session.fs, elab-all.fs, process.fs in eb3bd3fe7; recheck.fs, elab-all.fs, elab.fs in 8cc27e68a; none in the other two. Only process.fs had a conflict in `src/`, two lists of call numbers, and both are there. Each side's changes are present. The verdict version is 11, as only tr-checker raised it.
- **`step-given`** is right: `kss-add` and `kss-add-open` have one stack effect, the taker is let go on a result and on a THROW, and the THROW goes on. Letting go before the call, swallowing the THROW, and exchanging the two adding words in either file: four faults, all caught.
- **The default** `--no-kept`: ELAB.md, the ADR and the code agree. A plain run wrote no store; `--kept --jobs 2` wrote one; `--final --jobs 2` gave status 0.
- **`known`** refuses unknown names and passes none and known ones. **`ELAB_FAST`**: `&&` between the commands, so a part that fails fails the target; its names are held to the lists by a test; both parts are in `test-differential` and in the classes. On gforth-fast I ran `false-import`, `skip-check-wrong` and `smuggled` only: as expected.

## Forth style

Seven files, 449 words, 99 % of five lines or fewer; one of ten lines (`lf-mls-first`, older). No new module-level state. The ratchet holds.

## Reuse

`check-duplicates.py`: 194 recorded groups, none new or grown. `check-lib-callers.py`, layers, portability, links: clean. New general words: `step-given` (replaces a second copy of the catch in ahead.fs), `kept-unasked?`; nothing older does either. `known` is shared by both scripts that have `--only` with these lists.

## What was run

- Twelve touched test files on Gforth 1.0 (duo, ways, process, mixed-instantiate, mixed-level-substitute and its crowded form, session, ahead, final-run, elab-kept, kept-closed, elab with elab-runs in it): all pass. On 0.7.3 duo, ways, process and mixed-level-substitute pass; kept-closed is excluded there, with its reason in the ratchet.
- Twelve faults of mine: ten caught. The other two change nothing: `lf-mls-reset` without emptying the memo (this pass numbers its calls, and no later call finds an older one's entries), and `lies-in?` asking the name instead of its folder (the way gives each folder too).
- Six real runs of `bin/leanforth elab` on a one-line theorem with the switches above; `DataOutsideGit` of test_tested_tree.py; `check-progress.py`.
- **Not run by me:** the tier, `make test-elab-fast` as a whole, elab_kept.py, elab_parallel.py, the ten step digests pinned anew in test_leanforth.py (read only), and the recorded faults of these commits. The converter's a0b7a7868 has no source; I read its test and fault only.

## The log

`check-forth-quality.py --strict` names six commits without a row: 548ca18ea, 67ff12dc9 (both read in the second looks at tr-speed-7, whose rows were never written), 61ec60001, 12c6e5b34, bf77fb04f, e6cc88d03. The rows are in LOG-rows-batch3.md.

## Answered

On `tr-batch-3`, by the session that joins the branches: B1, the help and both places of the manual have the form of `elab`'s own usage; B2, the reason says what the test sees; B3, the comment names `lf-mls-reset`. The three rows of the log are in.

Answered: B1 to B3, in af263488e; read by the same reviewer on 2026-12-29 with all up to d2ae529b4, no new finding.
