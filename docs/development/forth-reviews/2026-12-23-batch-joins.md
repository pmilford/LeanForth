# Review of the joins of a batch: many files, waiting tasks, the import list (2026-12-23)

Forth reviewer (AI, Opus), on branch tr-lib2-join, `a2d95cc14..ac6aff8e1`: the conflict resolutions of the merges `ebea22671` (int-axioms), `ca3780df8` (tr-tasks) and
`ac6aff8e1` (tr-import-list with tr-trust-imports), and how the parts work together. Not the parts, which have reviews of their own ([LOG.md](LOG.md)), nor the later merge of
tr-tasks `b02245777` and `src/lib/area.fs`, which another reviewer has.

**Verdict: mergeable after one small fix (B1). "No combination I read or ran made LeanForth accept something false, give 0 where it should not, or drop a caveat."** 1 blocking, 2 medium, 5 low.

Run by the reviewer: 14 files of its own, four ways (in this run, `--separate`, and with `--trust-imports` as text and as JSON); the alarm and a left waiter on the doubles; three planted faults, of which
one survived (M2). Not run: the recorded suites, `--compare-all`, code that writes into memory, Gforth 0.7.3, real Mathlib files.

Findings and answers. The answers were read in the re-check at the end; the tests named were run.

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

## Re-check (2026-12-24)

The same reviewer read `01bfdca47`, `a074f318a` and `e8452d7c6` (the answers above) and `9a0728e2c`, the repair of the waits for locks and references, with the lines that the reviewer of S2 had not seen ([2026-12-23-tasks-s2.md](2026-12-23-tasks-s2.md)).

**The answers: mergeable.** B1, M1, M2, L1, L3, L4 and L5 are closed (M1 run, the others read). One low point, probably older: a wrong theorem in a file refused for its list of imports is `rejected` in a list and `wrong as written` alone, status 2 both ways. ELAB.md names it.

**The repair of the waits: fix first.** Nothing read or run gave a false acceptance or a better status.

- **H1** (high, a regression): who gave a lock back stepped aside until no waiter for it could go on. A task that takes it and asks for it again and again, until the giver tells it to end, never lets that be so while the giver is asked:
  the run did not end, where Lean's does and LeanForth's did before.
- **M1** (medium): each giver walked all the others at every turn: 400, 800 and 1600 waiters took 133 ms, 1.3 s and 37.7 s.
- **Both closed** in `cb9cb113f` with the reviewer's words: the giver is one more who waits for the lock (`in-turn`), and who has waited longest goes first. Tests in tests/rt/waits.fs for the three kinds of lock and a reference, corpus file
  `lock-asked-for-until-its-giver-goes-on`, fault `wait-giver-until-none-could`. The times are now 3, 23 and about 160 ms.

**Re-check of `cb9cb113f`: mergeable.** Two tasks that only lock and unlock do not shut out a third waiter or the queue: both had their turn after 23 rounds, in a run of 1.2 million. One low point: such a run can now reach `handovers-most` and print once that tasks only wake each other;
no status depends on it (RUNTIME.md says so). Not run by the reviewer: the corpus, the planted faults, Gforth 0.7.3, Mathlib files.

## After the done check (2026-12-24)

Another reviewer (Forth reviewer, AI, Opus) read `fac1ac604`, the answers to the done check, and then `8e412407c`, the answers to this review. No verdict is affected by either.

- **Blocking, reuse:** whether an object has a key was written a third time. Now `json-has?` in src/lib/json.fs, which asks first whether it is an object; the copies in manifest.fs and elab-data.fs are gone. By reading, their callers ask for an object before or beside it, so no answer changed.
- **Medium, shown:** one line end makes no empty line when a file's code left its last line open, so lines that it wrote could pass for the report's: with `--all --json`, and since before this batch with `elab --json`. Two are written now. Faults `all-json-without-empty-line`, `json-report-after-open-line`.
- **Medium, shown:** with `> OUT` a file's code can write further on in `OUT`, and that stands after the report. ELAB.md says so, and that `>> OUT` on an empty file prevents it.
- **Low:** a key was looked for in lines that are no object (fault `json-has-in-no-object`); when a report has no `comparedWith` line (schema, ELAB.md); which files `--results` shows before one that never ends; no end-to-end case had a file that fails and has a module file (`Wrong.olean`, `Exits.olean` in tests/elab/elab_all.py).
- **Re-check:** all seven closed; one low, "the exit status rests on no output" was false for `--separate`, corrected after it.

Not run by the reviewer: the suites, the planted faults, Lean, Gforth 0.7.3.
