# Review: a malformed ordinary import is not told as an unsafe one (test only)

Range `92dad95d9..6ddb9273c` (branch tr-next2), `tests/bridge/closure.fs` only. By an independent Forth reviewer, 2026-12-25.
Verdict: **GO**; 0 blocking, 0 high, 0 medium, 2 low.

Why the change: the planted fault `mark-reason-of-all` survived the batch's full run. `cl-withheld?` (src/bridge/closure.fs) asks for a reason,
then for the outcome invalid, then whether the culprit is unsafe or partial; the older safe case stopped at the outcome and no longer reached the
last question.

- The new case passes the first two questions with a safe culprit, so that only `left-out?` can answer false; with the fault planted it is the only
  value that changes. Nothing that the older cases covered is lost. The outcome occurs: a safe type with a malformed `all` list gives it.
- L1 (low): the stack comment of `said-of` could be read two ways and did not say what 0 means.
- L2 (low): the case sets the refusal by hand; a real dump of a safe type whose `all` list is malformed would be stronger.
- Run by the reviewer: probes on Gforth 1.0 in a private copy, with and without the fault; forth-metrics, check-duplicates, check-lib-callers.

## Answers

L1: `( s|0 outcome name -- flag )   \ 0: refused without a reason`, the line split. L2: the type `B`, dumped through `withheld-by?`; the maker of
the unsafe type became `type+`, which both use. The test passes on gforth, gforth-fast and 0.7.3.
