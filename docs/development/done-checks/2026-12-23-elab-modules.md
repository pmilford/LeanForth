MIXED

# Done check: `bin/leanforth elab` on files with a `module` header, `elab --compare`, `check --olean` (2026-12-22 and 23)

Three checks of the branch by an independent checker (Sonnet, high effort) and a short re-check; each ran the command of an export
(`git archive`) on files of its own, beside pinned Lean 4.35.0. Sources: 1320fc97, ec8fe0f7, c8b0fee3. The suites were the coordinator's.

## "A user can run `bin/leanforth elab FILE.lean`, and every declaration listed `accepted` is what the finished file shows its importers, but for the limits that ELAB.md names."
Works end to end (c8b0fee3), for every case run.

- 1320fc97: NOT DONE. `N1.lean` and `N4b.lean` (`module` files): Lean code of the file publishes `Claim := False` beside the checked
  `Claim := True`; `elab`, `elab --compare` and `check --olean` ended with status 0, and pinned Lean proves `False` in an importer, no axioms.
  `check --olean` of `main` (18c74835) did the same (the coordinator's run). Everything else asked held.
- ec8fe0f7: N1, N4b status 2 in `elab`, 4 in the other two; seven new variants refused; honest files accepted. New: `W8.lean`, `W9.lean`, the
  file's code changes the flag `module` in one copy of the header: status 0.
- c8b0fee3: W8, W9 and four new variants status 2, nothing accepted; honest files with and without the header 0, in text and `--json`; no
  text of the file after the report's first line.

## "A user can compare the file's constants with those of Lean's module file (`--compare`)."
Works end to end: 0 for an equal file, 7 for another constant, 4 for a file whose parts differ.

## "A user can run `check --olean` and a module whose parts say different things is refused."
Works end to end: N1, N4b, W8 status 4; `At1` (a forged list of imports) status 1 (the coordinator's run).

## Limits, all named in ELAB.md
1. Lean code of a file that changes the list of imports that Lean writes: `elab` accepts, status 0 (`At1.lean`; plan 9.4.9zc, 9.4.9zf). `check
   --olean` rejects the module file.
2. A published constant that names one which the public part lacks (plan 9.4.9ze): the publishing file is accepted, the importer refused.
3. File code that writes into the process's memory.

## Not run by the checker
Test suites, coverage, CI, planted faults; Gforth 0.7.3; the place of a heartbeat time-out (plan 9.4.9z). Read only: an `error:` line of the
report is not escaped (plan 9.4.9zk).
