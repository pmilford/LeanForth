# Done check: the cached Expr.Data word, ADR 0022 (2026-12-18)

Independent done checker (Sonnet), on main 291e5a9f. Nothing in the repository was changed.

MIXED, not Done. Snapshots and proofs work end to end for the cases run; the kernel's
metavariable rule is tested alone (no command-line input can reach it); the timing is written,
with no repository command that reproduces it.

## What differs from the claim

- **Timing.** "The five slowest Init omega helpers: 188.7 s before, 52.2 s after" is the
  implementer's one-thread run; no Makefile target or script in the repository reproduces it
  (`make reference-omega-init` runs every eighth helper). The checker did not re-time.
- **The kernel's refusal (diagnostic 102).** An export cannot name a metavariable and the front
  end hands the kernel none, so no user command reaches it. It is pinned by unit tests
  (`tests/core/check-declaration.fs`, `tests/core/check-block.fs`); the checker ran the first:
  0 cases failed, exit 0. It did not run `tests/reference/declaration-oracle.lean`.
- **The version 1 refusal** reads "unsupported: the snapshot was refused: information (record
  0)", exit 2; it does not say "version". `bin/leanforth` prints no tier version, so the
  difference shows only through the refusal.
- "Accepted as before" was shown as "accepted now": no run against a build before the change.
  None of the six hand proofs run calls omega.

## Cases

| Case | Exit | Outcome |
|---|---|---|
| `check tests/reference/composition.ndjson` | 0 | accepted |
| the same with `--save-snapshot` | 0 | accepted, snapshot written |
| `check --snapshot` of that file | 0 | accepted, "from snapshot, not re-checked" |
| a wrong export with `--no-manifest` | 1 | rejected, diagnostic 59 |
| the same saved and read back with `--snapshot` | 1 | rejected, the same diagnostic |
| `check --snapshot <version 1 Init snapshot>` with and without a text | 2 | refused, nothing accepted |
| six hand proofs (`add_sub_of_le`, `le_sub_of_add_le`, `addnat_zero`, `getelem_take`, `iff_symm_cases`, `length_set`) with the version 2 Init snapshot and its elaboration data | 0 | each accepted: 78,996 declarations, 78,995 from the snapshot, 1 checked in the run |
| their six `-wrong` twins | 4 | each "the LeanForth text was not checked" (errors 222, 89, 206) |
