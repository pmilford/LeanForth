# Review: 1,000,000,000 steps for one declaration in `elab`, five for each heartbeat

Commit range reviewed: `ad604bf09..b70e00f0a` (branch tr-limit). Independent Forth reviewer.
Its own text did not reach the agent that repaired the findings: this is what the coordinating agent passed on.

## Verdict: FIX FIRST

- **R1** (reuse). `src/bridge/add-decl.fs`, `fuel-of`: `2dup u> if nip else drop then` is `umin`.
- **R2.** `session.fs` and ELAB.md say that `bin/leanforth check` has a limit of its own. Not so for `check --olean MODULE --session`: it has 1,000,000,000 now and refuses `--fuel`.
- **R3.** ADR 0027 says that an endless definition ends in under 4 minutes: measured at a tenth of this limit. ADR 0025 says that three theorems exceed the limit: all three (167 to 226 million) are under it now.
- **R4.** The comment "up to 1.82 steps" a heartbeat names no measurement.
- Besides: `tests/bridge/ask.fs` aborts on Gforth 0.7.3 when it is started directly, and passes with `-r 1M`.
- The repairs L1 to L5 of [ADR 0027's review](2026-12-25-unsafe-imports.md): closed, clean.

## Answers (branch tr-limit, 2026-12-25)

- **R1 repaired:** `umin`. The text of the fault `limit-heartbeats-overflow` moved with it.
- **R2 repaired:** the comment in `session.fs`, ELAB.md, and COMMAND_LINE.md's section of `--session`.
- **R3 repaired** in both ADRs. `Indization.lean` ran with status 0 under the new limit; the files of the other two theorems are not run yet, and the ADR says so. Nor was the endless definition run again.
- **R4 repaired:** [KERNEL_SPEED.md](../KERNEL_SPEED.md), section 12, computed anew from the recorded numbers. "At most 5.0 on Init" holds for declarations of 1,000 steps and more; 111 smaller ones, none over 660 steps, go up to 8.8.
- **`ask.fs`:** confirmed when started directly (3 of 3), but it passes as the Makefile starts it, through `scripts/gforth-strict.sh`, and in `scripts/test-hosts.py` (0 failed on 0.7.3). So the recipe is not changed.

## The reviewer's own text

**`ad604bf09..b70e00f0a` (tr-limit): FIX FIRST, one line.** 1 blocking by the reuse rule, 3 low. **ADR 0027 repairs, `ca4217cb7..5f37e00bf`: CLEAN**, L1 to L5 closed. No re-review is needed if R1 is taken as written.
- **R1 (blocking, reuse)** `src/bridge/add-decl.fs:146`: `2dup u> if nip else drop then` is `umin`, a host word already used in `src/rt/{array,string,tasks}.fs`. Write `max-n heartbeat-steps / umin heartbeat-steps * ;` and update `old` of fault `limit-heartbeats-overflow`. Tried: add-decl.fs passes on 1.0.0 and 0.7.3, and the portability check passes.
- **R2 (low, text)** `session.fs:157` and `docs/user/ELAB.md:687` say `bin/leanforth check` has its own limit, `--fuel`. Not so for `check --olean M --session`: it runs `new-unit`, so it now gets 1,000,000,000, and it refuses `--fuel` (`src/cli/leanforth.fs`, `cli-session-clash`). Add "except with `--session`" there, and the limit in COMMAND_LINE.md's `--session` section.
- **R3 (low, stale texts)** `docs/adr/0027-unsafe-imports.md:145`: "under 4 minutes" was run at a tenth of this limit; expect up to ten times that. `docs/adr/0025-library-checked-once.md:370`: three theorems "need more than the 100,000,000" and "a file that reaches one stops today"; all three (167 to 226 million) are now under the limit. Correct it after one real run.
- **R4 (low)** `add-decl.fs:141`: I found no source in the repository for "up to 1.82 steps" a heartbeat. Name the measurement. The 226 million is sourced (ADR 0014, line 2364: 226,013,339).
- **Edges:** `fuel-of` and its stack comment are right for 0, 1, max-n and -1: unsigned compare, no overflow, never negative. With `default-fuel` set to the largest value, the seven test files below pass (add-decl.fs without its two pinned-value lines), so nothing in them overflows near max-n.
- **Users:** `library-fuel` is gone. Library steps, base, second check, units-check and ask all use `default-fuel`; the first check uses `fuel-of`.
- **Faults and checks:** all 12 caught (4 new and 2 changed here, 6 of ADR 0027); 7,016 entries, 0 stale. Duplicates, style ratchet, layers, links and ADR status pass. No word over 5 lines, no new module state. Reuse searched: `src/` and LIBRARY_WORDS.md for `umin` and the limits.
- **Tests run:** session, add-decl, unsafe-imports, closure, recheck, units, ask, units-library, pinned and cli/elab pass on 1.0.0 and gforth-fast. On 0.7.3 all but ask.fs pass; cli/elab is excluded there and was not run.
- **Older than this branch:** `tests/bridge/ask.fs:172` aborts on 0.7.3 with the Makefile's options (also at ad604bf09 and ca4217cb7), passes with `-r 1M`, and is not in `tests/hosts-excluded.txt`. I used the wrapper `.claude/work/A/gforth073.sh`, not `make test-hosts`. If that fails too, add `-r 1M` to the recipe.
- **Correction to my earlier reports:** in the rounds on `ac0de0b2c..873762c4f` and `b1e882f9a..ca4217cb7`, my loops printed `basename`'s exit code, so "tests pass" there was not shown (1.0.0, 0.7.3, gforth-fast). Today's runs, with the right exit codes, replace it on this head, which contains both; the old heads were not rerun. Please correct the saved reviews. The fault results came from `mutants.py` and are not affected.
- **Not run:** Lean, module cases, a Mathlib file, any suite. `tr-limit` is now at `f12bded44` (ELAB.md text only); I read that diff and have no finding. Nothing was changed outside my private clone.
