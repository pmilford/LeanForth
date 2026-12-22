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
- check --olean Init --jobs 4: 357.3 s wall (/usr/bin/time; the report's own 605.7 s is wrong,
  see the finishing round below), stage 68.8 s, peak 1.52 GB.
  check init.ndjson --jobs 4 (same day): 270.3 s (the report said 506.1 s), 0.95 GB.
- check --olean Init --jobs 1: 15:30.85 wall, peak 842 MB. export --jobs 1 and leanchecker
  were still running when these notes were written (scratch measure/log).

## Done since the first notes (committed)

- Style ratchet holds (lines over 90 chars, words over 5 lines split; baseline entries for
  the constant tables of decl.fs, expr.fs, module-export.fs). Focused tests pass after it:
  make test-module-export test-olean test-cli-forth; all 49 planted faults caught again.
- docs/development/MODULE_FILES.md "Constants written for the kernel" with the measures;
  docs/user/COMMAND_LINE.md section and row. check-docs passes.
- Measures complete: olean --jobs 1 930.6 s (862 MB), export --jobs 1 787.1 s (651 MB),
  leanchecker --fresh Init 38.2 s (529 MB), same day, one at a time.

## make cover-changed BASE=tr-4a: FAILED (2026-12-19 19:58, 446 s)

231 never-run blocks on changed lines: module-export.fs 169, leanforth.fs 20, export.fs 16,
expr.fs 15, check-run.fs 7, decl.fs 3, eq.fs 1; src/cli/olean.fs has no unit test that loads
it; under coverage tests/bridge/module-export.fs failed (coverage runs the file bare: no
LF_LEAN_LIB, no -r 16M, so the Init.Prelude case fails and every later case never runs) and
tests/core/contexts-main.fs failed (it passes when run alone with gforth; cause not read).

## Bug found by the coverage tests (fixed, committed)

value-sound? (module-export.fs) read a Nat or Int mdata value's tag as an object: two
theorems of one name whose type held such a value crashed the run (Invalid memory address).
Fixed; tests of every level kind and mdata value kind, hostile shapes refused; faults
tr6d-value-unchecked and tr6d-level-kind-any caught.

## Coverage after the new tests (make cover FILE=..., unit tests only, 2026-12-19 20:15)

- src/bridge/module-export.fs: 608 blocks, 3 never run, recorded "unreachable:" in
  tests/coverage-baseline.json (lines 420, 426, 430: count checks kept to fail closed).
  New fixture tests/bridge/fixtures/PlainModule.{lean,olean} (a plain module file).
- Still never run, all on lines this branch wrote (commit 936206a6, the writers' shape
  refusals for hostile objects):
  export.fs 16 (malformed, malformed-0, zero#, name#, names-each, hints, bx-val, cinfo,,
  shaped-each, rule., rules-each, bx-quot's malformed), expr.fs 7 (name-link?,
  level-shaped?, list-shaped?, lit-shaped? x3, expr-shaped?), decl.fs 3 (bytes-ok?,
  val-shaped?, cinfo-shaped?), eq.fs 1 (value-field= of a tag above 4).
  Not yet measured again: check-run.fs (7 at the first run), leanforth.fs (20), and
  src/cli/olean.fs has no unit test that loads it. tests/core/contexts-main.fs failed under
  coverage (passes alone with gforth; cause not read).

## scripts/pre-tier.sh fixes (2026-12-19 20:40)

Byte tables of expr.fs and decl.fs in cells (portable Forth); state/mark share
count@/count!; const-ok?/proj-ok? share named-and?; text-given? (check-run.fs) for the
--lean-path and identity tests; 21 field readers excused in tests/small-copies-allowed.txt;
two members added to duplicate group 8c62bb325216; PlainModule.lean holds a def (no axiom).
Duplicates, new small copies, quality ratchet, portable Forth: pass. Focused tests pass.

## State at hand-back (2026-12-19 20:50, head after this commit)

scripts/pre-tier.sh passes (21 checks, exit 0, on 12c3a21a). 51 planted faults (44 of
tr-6d.toml, 7 of tr-4a.toml) all caught. make test-module-export test-olean test-cli-forth
pass; add-decl.fs, data.fs, terms.fs pass. make cover-changed BASE=tr-4a NOT passing: the
gaps listed above (export.fs 16, expr.fs up to 7, decl.fs 3, eq.fs 1, check-run.fs and
leanforth.fs not re-measured, olean.fs without a unit test, contexts-main.fs under coverage).

## Next steps, in order

1. Unit tests feeding bx-cinfo / bx-block / bx-quot hostile objects (tests/bridge/
   add-decl.fs or module-export.fs) for the export.fs/expr.fs/decl.fs/eq.fs blocks above.
2. A unit test that loads src/cli/olean.fs (cli-olean-misuse's messages, olean-n.,
   (olean-left.)), and the check-run.fs/leanforth.fs blocks (`make cover FILE=...`).
3. Why contexts-main.fs fails under coverage; then make cover-changed BASE=<branch point>.
4. Rebase on tr-4a's new head (805ecbd6; it moved after this branch started).

# Finishing round (branch tr-6d-fin, from tr-6d 56119e39, 2026-12-21)

1. main (69976204) merged without a conflict.
2. All of Init on ad09ad87's writer: 65,972 constants, 65,371 written, 65,371 accepted, 601
   left out, exit 0; 560.5 s real (another project loaded the machine), peak 1.42 GB. The
   writer changed after it (bx-block below), so a second run and the comparison with the
   export are on the final writer: result at the end of this file when finished.
3. Hostile-object tests (tests/bridge/module-export.fs) and tests/cli/olean.fs (make
   test-cli-olean, unit) cover every block of the bridge files and cli/olean.fs. Defects they
   found, fixed: bx-block wrote the line of a block it had refused and read a rule of another
   shape (a memory fault; mx-run refuses such rules earlier, so the command never did);
   olean-checked left its outcome on the stack; ck-manifest-sha had no caller. The
   "unreachable:" baseline entry of module-export.fs is gone: its three blocks are tested.
4. contexts-main.fs under coverage: Gforth's 8 MB dictionary overflowed by the counters;
   scripts/coverage-gforth.sh gives 32 MB.
5. text-given? is in src/lib/text-run.fs.
6. Seven faults added to tr-6d.toml.
Found, not fixed (also on main, not this slice's): with --jobs N above 1 the JSON report's
wall times of the check and the total are too large (995.2 s said, 560.5 s real; check --olean
Init.Prelude --jobs 4: 7.0 s said, 5.0 s real); with --jobs 1 they agree. Cause not found.

Final writer (447b3cdb; src/bridge unchanged since): Init 65,972 constants, 65,371 written,
65,371 accepted, 601 left out, exit 0, 350.5 s real, 1.54 GB; every declaration's verdict,
axiom bits and fuel the same as the first run's; compare.py (eqv) against init.ndjson: shared
59,349, equal 59,349, only theirs 0. pre-tier.sh and make cover-changed BASE=main exit 0; 59
planted faults (51 of tr-6d.toml, 8 of tr-4a.toml) caught. Not run: make tier, the Forth
review, the done check.
