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
