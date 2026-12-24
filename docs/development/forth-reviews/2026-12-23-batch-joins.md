# Review of the joins of a batch: many files, waiting tasks, the import list (2026-12-23)

Forth reviewer (AI, Opus), on branch tr-lib2-join, `a2d95cc14..ac6aff8e1`: the conflict resolutions of the merges `ebea22671` (int-axioms), `ca3780df8` (tr-tasks) and
`ac6aff8e1` (tr-import-list with tr-trust-imports), and how the parts work together. Not the parts, which have reviews of their own ([LOG.md](LOG.md)), nor the later merge of
tr-tasks `b02245777` and `src/lib/area.fs`, which another reviewer has.

**Verdict: mergeable after one small fix (B1). "No combination I read or ran made LeanForth accept something false, give 0 where it should not, or drop a caveat."** 1 blocking, 2 medium, 5 low.

Run by the reviewer: 14 files of its own, four ways (in this run, `--separate`, and with `--trust-imports` as text and as JSON); the alarm and a left waiter on the doubles; three planted faults, of which
one survived (M2). Not run: the recorded suites, `--compare-all`, code that writes into memory, Gforth 0.7.3, real Mathlib files.

Findings and answers. The answers were not reviewed again; the tests named were run.

- **B1** (blocking by the reuse rule): `shown-in` of `units-check.fs` was `md-find` of `module-parts.fs` again. It is one word beside `md-find` now, and `believed.fs` uses it.
- **M1** (medium): a file whose code empties an array of its header had other statuses in a list than alone (5 and 2, 2 and 4); nothing was accepted. Where a check cannot read the modules any more,
  `?imports-changed` asks first whether the header is still that of the file's text: status 2, with the reason, in every way. Four cases in `tests/cli/elab.fs` and `elab-halves.fs`; faults
  `imports-list-unread-plain`, `imports-list-unread-module`. In a list such a report can still name a declaration as well, where `--separate` gives the reason alone.
- **M2** (medium): nothing held the alarm of the tasks under `--trust-imports`; the code was right. Tests, and the reviewer's fault as `trust-tasks-unread`.
- **L1**: only a second check asked whether a task still waits. `elaborated` asks it for every file; fault `pin-waiter-left-behind`. By reading, no real run gets there.
- **L2**: the header of the file's own import is found in two ways; plan row 9.4.9zy.
- **L3**: two sentences of BRIDGE.md, corrected.
- **L4**: `importsTrusted` is `false` when a file's process was ended from outside; the schema says so now.
- **L5**: the fields of Lean's header have their readers beside `kenv-header`, used by `parts-hidden?` too; the last column of a row of LOG.md.

Found while joining, before the review, by tests: `report` had lost the line that makes status 6 the best on trust; two words had the name `header-imports`, so that the checking copy of a list read syntax as a header; and a
file refused by R10 in a list had its declarations listed as accepted beside status 2 (`partial?`; fault `imports-list-partial`).

An AI review does not stand for the owner's approval of R10 (ADR 0024) and ADR 0026.
