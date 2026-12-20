# Slice 6a1 progress notes (branch tr-6a1, base da1fb97d = tr-4a when branched)

## Finished (committed)
- core: term view split/live/session (terms.fs), name view tier pointer (names.fs), input steps
  (input.fs: lf-input-open / lf-input-step / lf-input-unstep, chained fingerprint).
- import: stage-session / stage-step / stage-unstep (stage.fs), lf-feed-session / lf-feed-step /
  lf-feed-unstep (feed.fs; the feed gives the stage's step back in order).
- kernel: visible sets in environment.fs (/lf-vset, lf-env-visible?, lf-env-begin-in,
  lf-env-replaying, lf-env-grow), lf-env-step-in and lf-env-first-of (env-publish.fs), new
  kernel/env-session.fs (kss-open, kss-ready, kss-set with rules i-iv plus whole blocks, kss-add
  returning first n outcome, kss-close).
- tests/core/env-session.fs (in make test-environment): all outcomes, rules, Q1 a-f, stepwise =
  whole on the dependent fixture, heap sweep over fresh sessions (17 runs, 7 refused before checks).
  Passes on gforth and gforth-fast. make test-core test-stage test-environment: exit 0.
- faults: tests/mutants/faults.d/session-6a1.toml, 13 faults: 12 caught, 1 known gap (scratch-kept).
  Four older faults re-targeted (names-unview-keeps-generation, fx9-input-intact-always,
  kr1-tin-at-offset, terms-input-binder-store-node), all caught.
- ADR 0012 Amendment 3, ADR 0016 Amendment 4 (with measurements).

## Measured (gforth-fast, 2026-12-19)
- M5: check --snapshot init-eqns.lfsn 07-add-comm.lf: 14.7 s, 663 MB (snapshot alone 12.2 s, 656 MB).
- Whole-run cost: whnf-slice (400 decls) check s old 0.458, new 0.474 (mean of 4), ~3 %, in noise.
- M3 time per add: 146 / 140 / 149 us at 10 / 100 / 1000 session decls (flat).
- Memory: peak RSS 22.5 / 23.8 / 25.5 MB at 0 / 1000 / 2000 adds (~1.3-1.7 kB per kept slot).
- M4 set of all session slots: 0.69 ms (100), 7.2 ms (1000).

## Half done / open
- pre-tier.sh failures still to fix: 7 shape-duplicate findings of check-duplicates.py (lf-input-step-print,
  kss-slot-rules?, feed-context-step/feed-levels-step, stage.fs record-resolve, 3 new groups), style
  ratchet growth (shuffles/rstack in input, feed, stage, env-session, environment, blocks; feed
  globals 7>6). Fixed: small copies, export list, blocks.fs example, ADR approval lines.
- No logged Forth review yet (reviewer's job).
- CLI demo (check --snapshot init.lfsn F.lf stepwise per `end NAME`) NOT started.
- Not run: make cover-changed BASE=da1fb97d, Init comparison targets, make test.
- FORTH_LIBRARY.md profile for block-grow0 / bit-off, docs/README index: not done.

## Exact next step
Run make cover-changed BASE=da1fb97d, then the duplicate groups (python3 scripts/check-duplicates.py --explain KEY), rerun scripts/pre-tier.sh with
GFORTH=/home/peter/code/LeanForth/.tools/gforth/bin/gforth.
