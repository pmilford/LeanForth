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
- BLOCKER: tests/front/instances.fs fails since commit 179a5dc6 (core: terms/names/input),
  base da1fb97d passes: its heap refusal sweep (refusals-ok?, line 122) hits
  "whnf-cases: no room" building full-goal at k=4 (term store full after the k=3 refused run).
  Not yet diagnosed. Suspects: names.fs lf-nview-tier (0 when not viewed), terms.fs live/finder.
  (finder now 0 = the probe, so no address into the record; did not fix it.)
- make cover-changed BASE=da1fb97d JOBS=2 (522 s): FAILED, 94 never-run blocks on changed lines
  (env-session 21, terms 19, stage 18, feed 14, environment 9, input 8, names 2, blocks 2, bits 1;
  mostly refusal branches); test files failing under coverage: contexts-main.fs (passes plainly,
  exit 0), instances.fs (the blocker), bits.fs (fixed since).
- pre-tier.sh: 7 shape-duplicate findings (check-duplicates.py), style ratchet growth
  (shuffles/rstack in input, feed, stage, env-session, environment, blocks; feed globals 7>6).
  Fixed: small copies, export list, blocks.fs example, ADR approval lines, portable-Forth test line.
- No logged Forth review yet. CLI demo (check --snapshot init.lfsn F.lf per `end NAME`) NOT started.
- Not run: Init comparison targets, make test. FORTH_LIBRARY.md profiles for block-grow0/bit-off.

## Exact next step
Diagnose tests/front/instances.fs (bisect inside 179a5dc6: names.fs lf-name-tier pointer first),
then cover the 94 blocks with refusal tests, then duplicates/ratchet, then pre-tier again.
