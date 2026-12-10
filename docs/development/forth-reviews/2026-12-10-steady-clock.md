# Forth review: clock-twins, fc407062..b768b42e (steady clock for check --resources)
Range fc407062..b768b42e (6fbd48e0, b768b42e). Findings: B 0, M 0, m 3, L 4. Verdict: may merge after the three minor fixes (documentation and one named-field change; no behaviour change needed).

## Findings
- m1 docs/development/FORTH_LIBRARY.md:28 (steady profile): it describes another algorithm ("keeps an offset and the last reading given ... adds the shortfall to the offset"). The code (src/lib/bounds.fs:150-166) keeps the reading given and the reading taken and adds max(d - taken, 0). Without a raise the two agree; after steady-raise they differ: the offset model would stand still until the clock caught up, while the code goes on from the raised value (bounds.fs:42, lib.fs:184). Fix: copy the record description from bounds.fs:150-156.
- m2 docs/user/COMMAND_LINE.md:1269-1272 and src/lib/bounds.fs:153-154: "a step back counts as no time while the time before and after it counts" is too strong. The interval between the two readings around a step back s counts as their difference, never below 0, so it loses min(s, e), where e is the interval. That can be a whole phase or check with no reading inside it, as the test step-unread pins (0, not 140; leanforth.fs:1203). Fix wording: "a step back costs at most the time between the two readings around it; every other interval counts in full".
- m3 src/lib/bounds.fs:159-161: raw field offsets (`4 cells constant /steady`, `: steady-taken 2 cells + ;`, and the given double used as a bare 2@ at offset 0). FORTH_STYLE.md:84 forbids this. Factoring (Forth-2012 +FIELD; portability.fs supplies BEGIN-STRUCTURE on 0.7.3):
    lf-lib set-current  begin-structure /steady  lf-lib-private set-current
      2 cells +field steady-given   \ the reading given last
      2 cells +field steady-taken   \ the reading taken last
    end-structure  lf-lib set-current
    : steady ( d steady -- d' ) dup >r steady-taken steady-step r@ steady-given d+! r> steady-given 2@ ;
    : steady-raise ( d steady -- ) steady-given dup >r 2@ dmax r> 2! ;
  The metric counts do not change.
- L1 bounds.fs:163 (optional): `: steady-step ( d addr -- d' ) >r 2dup r@ 2@ d-floor 2swap r> 2! ;` uses 2 return-stack ops instead of 3 and has the same shuffle count. My probe found it identical to the current code over 5000 random readings. This takes the raise to 21 instead of 22.
- L2 tests/lib/lib.fs:181-187: every test uses one record. Add a test that interleaves two records (re-entrancy, class 6), e.g. `T{ sclock0 rb0 100 sread 5 0 rb steady 2drop 40 sread 9 0 rb steady -> 100 0 100 0 9 0 }T`. My probe covers this (0 failures).
- L3 src/cli/check-run.fs:373 ck-since: its d-floor can no longer be reached for wall laps (both readings come from one steady record; cputime does not go back). My fault P7 (floor removed) survived as an equivalent mutant. Keep the floor as a guard; do not add it as a fault.
- L4 tests/cli/leanforth.fs (faked, between, marks) and tests/lib/lib.fs:182: four added lines are 91-95 characters long, over the 90-character limit.

## Ratchet decision (bounds.fs rstack 14->22, shuffles 4->5)
The old baseline cannot hold this formulation. Interface ( d steady -- d' ): d must be both stored as the reading taken and subtracted from it, so it must be copied. The low cell of d sits under the address. The only stack words that reach the third cell are counted ones (rot, -rot, 2over, 2swap, pick) or the return stack; otherwise the cell is consumed by 2!, d+ or dmax. An address-first or 2variable-shaped record has the same problem one cell higher. The offset record (given - taken) also needs both values. The raise is justified. L1 is an optional saving of one op (22 -> 21). No formulation reaches 14/4.

## Re-entrancy and threads (4a)
No new VARIABLE, VALUE or CREATE. There are two new fields in the documented run-global ck-state (check-run.fs:113-118, "Only the driving task writes them"):
- ck-clock-xt: written at load (ck-host-clock!), by ck-start (ck-words-start) and by tests (ck-clock-word!) before the jobs. Workers read it in place, as they read ck-checker.
- ck-steady: written by the driving task (ck-run-now, ck-run-floor) and erased by ck-start.
A context record cannot hold the run clock: keep and tick run in the driver with a worker's context current (env-schedule.fs:60-62), and ck-keep reaches ck-flush, which reads ck-run-now.
New context member: ck-own-steady. A worker writes it in its job (ck-timed-check, lf-sch-timed-check). The driver writes it in its home context (waits). I found no path where the driver reads a worker's ck-own-steady while that worker's job runs. This was traced from the comments, not proven.
The pool is stopped between runs, so no worker reads ck-clock-xt during ck-start's erase.

## Probes (Gforth 1.0.0 unless stated; ulimit -u 500)
- probe-steady.fs: 39202 random readings (about 1/3 step back), two interleaved records, random steady-raise, a base near 2^64 (low-cell carry), and a negative first reading. Output never decreases, equals the model (the sum of forward steps, raises included) and is never negative. 0 failures on gforth, gforth-fast and 0.7.3.
- ntime vs utime: both epoch-based (1796929833.96 s, while /proc/uptime is 103052 s). 0.7.3 has no ntime. The claim holds.
- bin/leanforth check --resources on tests/cli/nested.ndjson, worktree vs main, --jobs 1 and 3, and --json --resources --jobs 3: all exit 0. The verdict lines are identical. Text and JSON reports have the same shape once digits are masked.
- Unplanted tests/cli/leanforth.fs in the farm: exit 0, 8 s.

## Planted faults (own; one symlink farm .claude/work/clock-review/farm; logs beside it)
- P1 the old behaviour (raw ck-run-now and ck-wall-now, no floor): caught, leanforth.fs:1203 step-in.
- P3 workers' clock on the run's shared record (ck-wall-now -> ck-run-steady): caught by `2 took-facts` (an existing test).
- P4 taken := max(taken, d) (the old catch-up behaviour): caught, lib.fs:182.
- P6 floor before the jobs: caught (the run throws).
- P7 ck-since without its floor: survived; an equivalent mutant (L3).
- P8: an invalid plant (it did not compile), discarded.
I did not re-run the implementer's 12 faults in faults.d/clock.toml.

## Coverage classes
Covered:
- pass/outcomes: n/a (steady is a total function).
- malformed input: a negative or huge double (probe).
- interfaces: T{ }T exact stacks.
- workflow: the fake-clock and skewed-worker runs, and my CLI comparison.
- resources: carry across the low cell.
- state: next-clock (ck-start resets the source).
- regression: `between` (the nightly's total of 0).
Gap: L2 (two records).

## Reuse
Searched src/ for utime, ntime, cputime, "monoton", "set back" and "goes back", plus LIBRARY_WORDS.md. No other steady or monotonic clock exists; timed and d-floor are reused. scripts/check-duplicates.py: 183 baseline groups, none new or grown. scripts/check-lib-callers.py: no output for steady. steady has its caller (check-run.fs) in this branch.

## Style (forth-metrics --words 10)
- bounds.fs: 41 words, 39 of 1-2 lines, 2 of 3-5, none longer; globals 0; deep shuffles 5; rstack 22.
- check-run.fs: 385 words, 298 of 1-2 lines, 87 of 3-5, none longer; globals 20 (unchanged); context members 2 (+ck-own-steady); shuffles 13; rstack 66 (baseline 67); long lines 5 (baseline 5).
- The new words are 1-2 lines. No PICK/ROLL, no IF chains, no emulated locals. The `ck-clock-word execute` phrase appears twice (trivial).

## Not checked
- The implementer's faults and suites.
- Gforth 0.7.3 on the CLI tests.
- A real clock step on the host.
- 32-bit cells.
- Full proof of which context is current during the driver's waits.
Tokens: about 85k.

## Resolution

Fixed by the coordinator on branch `clock-int` (from `b768b42e`) in `7de2e28c`; the changed tests pass on Gforth 1.0.0,
gforth-fast and Gforth 0.7.3 and the five re-pointed faults are caught. Not re-checked by a second reviewer: the
code change is the review's own text for m3 and L1, the rest is wording and one test.

| Finding | Status | Commit |
| --- | --- | --- |
| m1 the profile describes another algorithm | fixed: the record as `bounds.fs` describes it | `7de2e28c` |
| m2 "a step back counts as no time" too strong | fixed in `COMMAND_LINE.md` and `bounds.fs`: a step back costs at most the time between the two readings around it | `7de2e28c` |
| m3 raw field offsets | fixed: `begin-structure /steady` with `steady-given`, `steady-taken` | `7de2e28c` |
| L1 `steady-step` | taken (the metric counts stay 22 and 5) | `7de2e28c` |
| L2 two records in turn | test added (`tests/lib/lib.fs`) | `7de2e28c` |
| L3 `ck-since`'s floor unreachable for wall laps | kept as a guard; no fault lists it | - |
| L4 test lines over 90 characters | not changed: the limit is checked for `src/`, and both test files have many such lines | - |
| the ratchet raise of `bounds.fs` (return-stack ops 14 to 22, shuffles 4 to 5) | accepted by the review: no formulation fits the old baseline | `b768b42e` |
