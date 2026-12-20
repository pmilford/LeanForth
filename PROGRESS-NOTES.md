# Slice 6d (check --olean): progress notes

Branch tr-6d (from tr-4a), worktree agent-aceda08fbdfa2a7c1. Part B (slice 4b) was not
started.

## Finished (committed)

- `bin/leanforth check --olean MODULE --lean-path DIR [--save-snapshot F] [--jobs N] [--json]`
  reads the module files with src/rt/region.fs only (no seed, no Lean runtime start-up),
  writes every safe constant as lean4export's records (src/bridge/module-export.fs, the
  block and quotient writers in src/bridge/export.fs), checks them with the unchanged
  kernel, and saves the snapshot. Its store identity is the module set (name, main part's
  size and SHA-256 per module, plus the githash). Reload: `check --snapshot F
  --any-lean-version`.
- Left out and counted: unsafe constants of every kind and partial definitions (Init: 601;
  522 partial, 62 unsafe defs, 9 unsafe opaques, 8 unsafe axioms). 128 theorems in two
  modules are kept once (the later, as Lean's finalizeImport).
- Tests: tests/bridge/module-export.fs (make test-module-export, unit; a world pinned in
  tests/bridge/fixtures/module-export.expected, every refusal, sink and heap sweeps,
  Init.Prelude counted) and tests/cli/test_olean.py (make test-olean, e2e). Both pass.
  Rows in tests/test-classes.txt.
- Planted faults: tests/mutants/faults.d/tr-6d.toml (42), and the 7 tr-4a faults that my
  edits made stale were updated. Run of all 49 with --jobs 2: all caught (before the style
  refactor below; 6 faults' old texts were updated after it and not yet run again).
- Fixes found by the comparison: letE nondep written false and a block's types first, as
  lean4export writes them; the writer counts the caller's constants once more in its maps.

## Measured (2026-12-19, gforth-fast, load average 4.5-9 on 10 cores, CPU mode day)

- Accepted: 65,371 of 65,371 written (Init), check --olean --jobs 4.
- Comparison with lean4export's export of Init (.claude/work/IM/init.ndjson): all 59,349
  shared names present; types and values equal for 59,349 of 59,349 under Lean's Expr ==
  (Expr.eqv: binder names and infos ignored), by a structural digest of each type and value
  (scratch compare.py). Binder names differ in 19,065 and binder infos in 1,019: lean4export's
  memo (visitedExprs : HashMap Expr Nat, LeanExport/Basic.lean 55) is keyed by Expr's BEq
  (eqv), so it writes the first alpha-equivalent copy's names.
- check --olean Init --jobs 4: 605.7 s wall (stage 68.8 s, check 516.5 s), peak 1.52 GB.
  check init.ndjson --jobs 4 (same day): 506.1 s (stage 15.6 s, check 484.4 s), 0.95 GB.
- check --olean Init --jobs 1: 15:30.85 wall, peak 842 MB. export --jobs 1 and leanchecker
  were still running when these notes were written (scratch measure/log).

## Half done (not committed when written; committed next as WIP)

- Style ratchet fixes (lines over 90 chars, words over 5 lines split; baseline entries
  added for the constant tables of decl.fs, expr.fs, module-export.fs). Bridge tests pass
  after them; test-olean, the CLI tests and the 6 updated faults not re-run yet.
- docs/user/COMMAND_LINE.md: the --olean section and row written. Not yet:
  docs/development/MODULE_FILES.md section "Constants written for the kernel" (the anchor
  the user page links to), with the measures above.

## Next steps, in order

1. Run `make test-module-export test-olean` (GFORTH=, LEAN= absolute), the CLI unit test
   (tests/cli/leanforth.fs) and the 6 re-texted faults (`scripts/mutants.py --only ...`).
2. Write the MODULE_FILES.md section; update its intro (module files now reach the kernel).
3. `scripts/pre-tier.sh`, `make cover-changed BASE=tr-4a`; commit; final report.
