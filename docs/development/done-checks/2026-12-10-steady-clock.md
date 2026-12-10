# Done check: the steady clock of `check --resources` (plan 9.4.8z19), 2026-12-10

Independent done checker (Sonnet), on main bd5efb9f (code f4626d00). The report follows as delivered.

MIXED, leaning DONE as scoped. Every check I could make passes, and the wording is mostly right. Two wording flags and two limits are below. I read only and changed no tracked file. I did not run make test, check or tier.

Claim: "A user can run `bin/leanforth check --resources` and read times that stay whole when the host's clock is set back: the total is never less than its parts and never 0 while parts are not, each worker's busy and waiting times add up to the jobs' run, a step back can cost the time between the two readings around it, and the verdicts are unchanged."
Stage: works end to end for the normal clock. Integrated, tested alone and reviewed for the clock step. I could not step the real clock.

(1) User commands, from the repository root with `ulimit -u 500` and `nice -n 10`, on tests/cli/nested.ndjson (107 declarations, 4586 terms):
- `bin/leanforth check --resources --jobs 3`, exit 0. Verdict line `accepted: 107; axioms: none`.
  - Phase table (s): stage 0.009, feed 0.002, check 0.038, total 0.050. The total is at least each phase and at least their sum, 0.049.
  - Workers section (s): jobs' run 0.036; driving busy 0.009 + waiting 0.027 = 0.036; workers 0.030+0.005, 0.029+0.006 and 0.030+0.006 = 0.035 to 0.036. This is within the printed millisecond.
- `bin/leanforth check --resources --jobs 1`, exit 0. Same verdict. stage 0.008, feed 0.000, check 0.070, total 0.081. The text has no workers section, as the documentation says.
- `bin/leanforth check --resources --json --jobs 3`, exit 0. Exact JSON values in microseconds:
  - Run wall 123625.
  - Driver 70522 busy + 53103 waiting = 123625.
  - Workers: 59573+64052 = 123625, 51260+72365 = 123625, 52559+71066 = 123625.
  - Stage 15034, feed 3363, check 127482, total 147079.
  - The sums hold exactly.
- The JSON with `--jobs 1` has no `workers` key. This matches the text and is not a defect.
- The nightly's other run: 2 measurements only, small input. I did not run a larger export (Init or Mathlib), so a long-run sample is missing.

(2) Fake-clock tests:
- `gforth tests/cli/leanforth.fs`: exit 0, "0 case(s) failed".
- `gforth tests/lib/lib.fs`: exit 0, "0 case(s) failed" (not in the output tail, which only showed a redefinition warning).
- `python3 -m unittest tests.cli.test_leanforth.Jobs`:
  - Without `GFORTH` set it fails: 10 failures and 4 errors, with `check` exiting 5 (`Jobs.test_spent` shows `5 != 0`). The file's own header says to run it with `GFORTH` set.
  - With `GFORTH=$PWD/.tools/gforth/bin/gforth`: 14 tests OK, 41 s, exit 0, including `test_spent`. The first failure was my environment, not a defect.
- The fake-clock cases do step the clock back:
  - tests/cli/leanforth.fs:1196-1203 replaces the clock word with `fake`.
    - `step-in` moves the clock +100, reads, moves -5000, reads, moves +40. The phase gives 140, the time on both sides and not the step.
    - `step-unread` makes the same moves with no reading inside the phase. It gives 0, never less.
  - leanforth.fs:1205-1208, `between`: the clock goes back 100000 between phases. The result is staged 100, fed 30, total 130, so nothing is lost and the total holds the phases. This is the gettimeofday case that once made the total 0.
  - leanforth.fs:1212-1215: a context's own clock never goes back (1000000, 1000500, 1000500, 1000510).
  - leanforth.fs:1220-1224: the flush and progress marks stay on the run's clock after a step back.
  - leanforth.fs:1234-1250, workers: each task's clock is skewed 1 s ahead, or 1000 s back, and the driver's clock is set back at declaration 30. All six properties stay true: each task's busy + waiting equals the jobs' run, the plan and run lie within the check phase, the total holds the phases, and so on.
  - tests/lib/lib.fs:172-190 tests `steady` and `steady-raise` directly, including a reading of -1 0.
  - These cases do not run the `bin/leanforth` command with a real clock step. That is the limit.

(3) Review and quality:
- docs/development/forth-reviews/2026-12-10-steady-clock.md exists.
- Its LOG.md row is at line 195: 0 blocking, 0 major, 3 minor, 4 low. m1-m3, L1 and L2 are fixed, L3 is kept as a guard, and L4 is unchanged. 1 of the reviewer's 5 own planted faults survived, as an equivalent mutant.
- `python3 scripts/check-forth-quality.py` exits 0: "ratchet holds; review log covers Forth changes since 3ac0558".
- I did not verify "tier exit 0" or CI. It is a claim in the documents and I did not re-run the tier.

(4) Wording:
- docs/user/COMMAND_LINE.md:1265-1280 matches the evidence. It says "costs at most the time between the two readings (a phase or check with no reading inside can lose its whole time)". That matches the `step-unread` case giving 0. It also says a clock set forward is counted as time, and nothing runs that case.
  - The "never 0 while parts are not" claim holds for the total because of `between` and the jobs' run, but not for a single phase with no reading inside it, which can be 0. The documentation says so.
- The sentence "The total is never less than the parts" needs the qualifier that a step-back phase can be 0 and a skewed worker's busy time can be 0 (the `behind-check` case). This is covered in the docs but not in the PROGRESS entry.
- docs/project/PROJECT_PROGRESS.md:32: "stay whole when the host's clock is set back" slightly overstates. Corrected wording: "stay whole (never negative, never less than their parts) when the host's clock is set back; a step back can lose the time between the readings around it, and a phase with no reading inside it can count 0". The entry correctly says "integrated" and "done check pending". With this report it may say "works end to end as scoped, tested only with a faked clock".
- The plan row, 9.4.8z19 in docs/project/PLAN_DRAFT.md (a very long single line, near line 858), says "done check pending for the steady clock". It still needs this report cited.
- "Verdicts are unchanged" is shown only for 107 accepted on nested.ndjson. The harness's own tests (the Jobs class) cover rejected cases. I did not run a rejecting export.

Not checked: a real clock step (impossible here), a larger export, the nightly's original failure (only that `test_spent` passes now), `make tier` and coverage records, the non-fake-clock behaviour on other engines (the review log says 3 engines, which I did not repeat), and `tests/lib/lib.fs` cases beyond its exit code.
