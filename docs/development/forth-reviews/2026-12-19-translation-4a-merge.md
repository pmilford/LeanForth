# Forth review: tr-4a, the merge of main (slice 5a) into the kernel-calls branch

Range: `a8f7ca53..da1fb97d`, the merge resolution only, compared against both parents (`bdc4fea2` = main).
Findings: 0 blocking, 0 high, 0 medium, 2 low.
Verdict: **may merge.**

## Findings

- L1 (low), `tests/mutants/faults.d/tr-4a.toml`: no planted fault for the moved `except-ok` / `except-error`;
  neither parent had one. The reviewer planted `except-ok` as `0 ctor-1` by hand and `tests/rt/ctor.fs:60` caught
  it (exit 1). Fix: add that fault, caught by `tests/rt/ctor.fs`.
- L2 (low), `src/rt/ctor.fs:105`: the comment says "each holding x" but not that x is consumed, as the
  `list-cons` comment above it and the `kexc.fs` header do.

Both are in the brief of the next slice on these files (slice 6d, branch `tr-6d`, part 0).

## Checks that passed

- **Same behaviour as both originals.** Before the merge, `bridge/kexc.fs` (in lf-bridge) and `rt/interp.fs`
  (in lf-rt-private) both defined the words as `0 ctor-1` / `1 ctor-1`. The new `ctor.fs:106-107` (public lf-rt)
  has the same bodies: same tags, same consume-x reference counting. The tags match Lean: `Except.error` is
  constructor 0, `ok` is 1.
- **No caller left on a removed copy.** Each word has one definition, in `ctor.fs`; the callers (`interp.fs`,
  `add-decl.fs`, `kernel-debug.fs`) each load after it.
- **Require order** (`src/load/run.fs`): tr-4a's order with nothing added; main's `lf-rt order+` hook line still
  comes after `il/run.fs`; every hook source is defined exactly once; nothing loads twice.
- **Excuse lines** (`tests/small-copies-allowed.txt`): justified (`except-ok` has the layout of `option-some` but
  is a different Lean type); the four old lines of the parents are gone.
- **Re-entrancy.** The merge adds no module-level state.
- **Reuse.** `scripts/check-duplicates.py` on a scratch copy: 187 baseline groups, none new or grown.
- **Style.** `forth-metrics.py` over ctor.fs, kexc.fs, interp.fs and run.fs: 91 words, 96% of 1-2 lines, none over
  5; the merge adds no style finding.

## What the reviewer ran

In a `git archive da1fb97d` copy: `gforth tests/rt/ctor.fs` (all passed); the same with the planted `except-ok`
tag swap (INCORRECT RESULT at line 60, exit 1); `forth-metrics.py`; `check-duplicates.py`. No make target.

## Not checked

`tests/bridge/add-decl.fs` and `tests/rt/interp.fs` were not run by the reviewer (the tier runs them). The
search-order note in `run.fs` comes from tr-4a's own review and was not re-verified.
