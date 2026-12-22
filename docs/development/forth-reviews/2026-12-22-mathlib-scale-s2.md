# Forth and trust review of slice S2 (branch tr-s2), 2026-12-22

Range `a36f9180..df3ffba6` (six commits, three merges of tr-k3). Findings: 0 critical, 0 high, 4 medium, 6 low.
Reviewer: Opus 5.6, high effort. M = I ran it, R = read in the source. Probes: `/tmp/claude-1000/s/332615979086/scratchpad/s2-review/t/`.

## For the owner
**Verdict: not yet. The verdicts are safe; the comparison with Lean's files is not yet reliable, and the survey is built on it.**

- I found no way for a wrong theorem to be accepted, or for a refusal to be lost, because of the new tasks. Statuses agreed with Lean's
  in what I tried, apart from the two hanging files below and the documented status 4 for a bad option.
- `--compare` is wrong in both directions:
  - It says "not Lean's" about constants that are exactly Lean's when a proof or type carries a piece of source text inside
    it. That holds for 141 of the 8,643 Mathlib module files: they could never be reported as equal.
  - It says "all Lean's" when an argument is `(a)` in one file and `{a}` in the other. Files that use the constant depend on that.
- No test has the answer "all are Lean's". I made the command end with 7 always, and the unit tests still passed.
- A file whose own `#eval` leaves an endless task behind hangs here; Lean ends with 0.

M1 to M3 should be fixed before the merge, and the reuse finding L2 by the project's rule. None touches the kernel.

## Findings

### M1. MEDIUM. `--compare` calls identical constants different (M)
`src/bridge/module-parts.fs` `value-sound?` (a DataValue of tag 5, a Syntax, is refused), used by `same-expr?`, and so by `compare.fs` `how`.
- Reproduce: `names.lean` (Ackermann by `termination_by`). `lean -o` twice gives byte-identical files (md5 equal). Comparing one with the other:
  69 equal, 1 "same statement, other proof": `ack._unary.eq_def`. The same from `bin/leanforth elab --compare names.olean names.lean`: status 7.
- Extent, asked of pinned Lean over all of Mathlib's built files (8,643): 141 files hold 266 such constants. In 90 the Syntax is in the type (44 definitions,
  42 theorems, 4 others): by the code these are "different". In 176 it is in the value: 161 theorems "other proof", 15 definitions "different".
- The header of `compare.fs` says such an expression "is never found equal"; ELAB.md does not, and the report's words are then false.
- Fix: let `value-sound?` walk a Syntax's shape (missing, node, atom, ident) and leave the equality to `data-value=`, which already hands tag 5 to
  Lean's own `data-value-beq`. Or compare the two ConstantInfos as object graphs (tag, size, scalar bytes, children, with a memo of pairs), which needs no
  shape rule and cures M2 too; use the present words only to name the kind of difference. If something still cannot be compared, count it as
  "not comparable", not as different.

### M2. MEDIUM. `--compare` says "all Lean's" when binder kinds or hints differ (M)
`compare.fs` `how` uses `expr-eqv`, which ignores binder names and binder kinds. Tried against `base.olean`:

| altered file | result |
|---|---|
| `def imp {a : Nat} (b : Nat)` against `(a : Nat) (b : Nat)` | all equal, 48 of 48; through `elab` status 0 |
| `theorem th (p : Prop)` against `{p : Prop}` | all equal |
| `abbrev ab` against `def ab` (reducibility hints) | all equal |

- ELAB.md mentions names of bound variables ("which mean nothing") and hints, but not binder kinds, recursor rules, the numbers of an inductive type, or the
  "all" lists. The header of `compare.fs` lists them, then says "What a later module that imports the file would find is then what LeanForth made": not true.
- Fix: `expr-equal` exists (`src/bridge/eq.fs:159`, names and kinds compared). Use it for "equal", compare hints, "all" lists and numbers, and give what
  only `expr-eqv` accepts a group of its own ("equal but for bound variables or hints"). At the least: say it in ELAB.md and in the report line.

### M3. MEDIUM. Nothing tests that `--compare` can say yes, nor the command as a user runs it (M)
`tests/cli/elab.fs` compares only with a file of other constants; no test passes `--compare` to `bin/leanforth` (searched tests, scripts, Makefile). My faults
that the unit tests let through: `always7` (status 7 whatever the result), `elab-not` (text always "not all Lean's"), `json-same` (`"same"` always false).
Status 107 to 7 in `scripts/leanforth-run.sh` is not exercised, and no test validates `elab`'s JSON against its schema (one report of mine, 32 lines, is valid).
- Fix: one test in `tests/cli/elab.fs` whose result is equal (0, text and JSON); one run through the launcher with a small `.olean` that is Lean's (0) and an
  altered one (7), its `--json` checked with `schema_subset.py`; the three faults added to `tr-s2.toml`.

### M4. MEDIUM. Two kinds of file hang where Lean ends 0 (M; the code is older than S2)
- `endless.lean`: `#eval` starts `IO.asTask (while true ...)` and goes on. Lean ends the process without waiting (`Shell.lean`, `IO.Process.exit`). We run every queued task
  (`finalize-task-manager`, `drain`, called at `src/cli/elab.fs:238`): no end in 90 s, with no report, since the report comes after.
- `poll.lean`: a task loops on an `IO.Ref` that a task still queued would set. No wait is involved, so the deadlock message cannot come: no end in 90 s.
- A real deadlock (a wait) does end with its message and status 2 (R; corpus case `task-deadlock`, not repeated).
- Fix: for the first, do not drain in `elab`: the final environment asks for what it needs, and the end audit catches a constant never checked. For
  the second, one sentence in ELAB.md, and a time limit for each file in the survey.

### L1. LOW. `--lean-path` after `--compare FILE` is refused (M)
`scripts/leanforth-run.sh`: the option loop stops at the value of `--compare`, so a later `--lean-path DIR` reaches the Forth side: usage error, status 4. Fix: a case for
`--compare` beside the one of `--seeds`, which takes the value too.

### L2. LOW, blocking by the reuse rule. Clock and seconds are written again
- `lib/stopwatch.fs` reads `utime` as it is and admits a part can lose time. `lib/bounds.fs` has `/steady` and `steady` for exactly this, since "WSL's clock sync sets it back
  several times a day" (`check-run.fs`). A negative part prints wrongly: `-600000 .seconds` gives `-1.4` (M), and JSON a negative `wallMs`. Keep a `/steady` in `/sw-head`.
- `.seconds` and `.pair` (`elab.fs`) stand beside `cli-us>s` and `cli-sec.` (`src/cli/leanforth.fs:704-707, 797`). Move those to a shared word and use them.
- `sw-clocks` repeats `ck-cpu-now` (`cputime d+`, `check-run.fs:362`): one shared word.

### L3. LOW. Faults in `--times` that no unit test sees (M)
Survived `tests/cli/elab.fs`: processor and wall swapped in `.pair`; swapped in `both+`; the total without "the rest"; `times-second` left out of `second-check`; "Lean's code" not
charged (`part-lean during` removed). Fix: one test with parts set by hand (for example 1.0 and 2.0 s) and the exact lines; the sum checked against the parts.

### L4. LOW. "the file's own checked (N constants)" is not the number of the file's constants (M)
`names.lean`: 109, where the report and the comparison have 74. `ks-each` counts every slot the session took. I did not trace the other 35; they are
not in the final environment. Say in ELAB.md what is counted, or count those in the final environment.

### L5. LOW. A shape check without a fault (M)
`compare.fs` `lean-known`: with the `name-shaped?` test removed, `tests/bridge/compare.fs` still passes. Add a constant whose name is malformed.

### L6. LOW. What the comparison does not look at in a module file (R)
A module file holding two constants of one name counts as if it had one (`lean-one` finds the name and drops it), and `constNames` is not held against `constants`
(`mp-index` does both checks). Lean writes neither. Compare the two sizes (`even?`) and refuse a repeated name.

## The questions
1. **Trust: no hole found.** The kernel's check runs no Lean task (R). A THROW passes through every waiter: `run-worker` and `sw-in` pass it on, `eval-const` keeps
   only Lean's own exceptions (`caught-text`). Every constant of the final environment must be an object the session inserted (end audit). Refusals are kept on our side
   whatever Lean does with the message. M: `ord.lean`, four refusals in several declarations, each under its own name, status 1 as Lean; `ex.lean`, a refused example whose error is
   dropped, NOT PROVED and 0 as Lean. `0 checked!` runs after a stop and passes the first code on.
2. **`--compare`:** M1, M2. Counts are shown; ELAB.md says that simp sets, instances and attributes are not covered; unsafe and partial constants have a line of their own.
3. **Lean's source:** streams per thread are as in `io.cpp` (R), and the planted fault on the heartbeats is caught. Standard error of `ord.lean` identical, standard output the same lines;
   three lines printed directly by tasks come earlier here, which Lean's timing leaves open. Names with async on: `names.lean`, all 73 names agree. `set_option Elab.async false in`
   and `-DElab.async=false` work. `-D` goes through Lean's own `setConfigOption`: six cases agree in text (table).
4. **`--times`:** reading the clock decides nothing (R); parts are exclusive and add up, nested too (M, `names.lean`); a `module` file has both passes. L2 to L4.
5. **Forth:** below.
6. **Documents:** ELAB.md is wrong or silent on M1, M2 and M4; COMMAND_LINE.md, BRIDGE.md and the schema fit what I ran.

**Merges:** `09399f36`, `463e1c21`, `df3ffba6` read with `--remerge-diff`: conflicts in `elab.fs`, `ELAB.md` and `tests/bridge/recheck.fs` only. They take tr-k3's side for the
header and its test, S2's for the options; nothing was lost. The replaced test of `as-met?` for an unknown name follows tr-k3's changed rule.

## What I tried

| what | Lean | ours |
|---|---|---|
| `names.lean` with `--compare` | 0 | 7 (M1); without that constant all equal |
| `base.lean` compared with a file whose binder is explicit | 0 | 0, "all Lean's" (M2) |
| `ModT.lean` (`module` header), own file, JSON and times | 0 | 0; 34 and 2 equal |
| the same, a file with another definition | 0 | 7; 2 different and 1 other proof, named |
| `ord.lean`: refusals, tasks, streams, limits | 1 | 1 |
| `ex.lean`: refused example, error dropped | 0 | 0, NOT PROVED |
| `poll.lean`, `endless.lean` | 0, 0 | no end in 90 s (M4) |
| `-Dweak.autoImplicit=3`; `-D=3` | 1; 1 | 1; 1, same text |
| `-DmaxRecDepth=abc`; `-Dfoo` | 1; 1 | 4; 4, same text (documented) |
| `-DautoImplicit` given twice; `-Dpp.all=true` with a weak linter option | 0; 0 | 0; 0 |

Module files given to `compare-with` directly: truncated, header only, empty, another build's hash, `.private` missing, `.server` missing, `.private` truncated, a
folder: all refused with a reason. A missing axiom, another proof, value, opaque value or safety, constructors in another order, a class for a structure, a
renamed constant: all found. `@[irreducible]` removed: equal, as documented.

## Reuse
Searched: `LIBRARY_WORDS.md` for timed, cputime, utime, elapsed; `src/` for the same, for seconds printers, PersistentHashMap walks and `catch`. `check-duplicates.py`: 185 baseline
groups, none new or grown. `check-lib-callers.py`: clean.
- `stopwatch.fs` is justified beside `timed`: `timed` gives one interval of one clock, not exclusive parts that nest. But it must use `/steady` (L2).
- `own-each` is the only walk of Lean's persistent map; it generalises the audit's old walk and replaces it. `both+` is no copy by name or shape.
- `same-expr?` is factored out of `same-type?`: right. `run-worker` restores three cells, which `finally` (one cell) cannot hold.

## Forth style
`forth-metrics.py --words 10` on compare, module-parts, times, elab, stopwatch, tasks: 380 words, 72% of one or two lines, 27% of three to five, none longer, none without a stack
comment. No new module-level state: new state is in the context records `cp`, `tm` and `el`. No style finding beyond L2. Suggestion only: `elab.fs` has 167 words;
the comparison's and the times' printers could be two files of `src/cli`. The new tests define `beside`, `timed` and `names` in their own word list, after the modules are loaded: harmless.

## Own faults
15 planted. Caught (6): proof as equal, `mp-start` always, the add uncharged, status 7 not known to `elab-code?`, heartbeats not restored, `sw-in` without its catch.
Survived (9): see M3 (3), L3 (5), L5 (1). Each was run against the unit test files named there, not the corpus.

## Not checked
Mathlib's `Order/Basic` and `Identities` (the implementer's runs); any `#eval` or `run_tac` in CoreM, so `refusal-in-task`, `refusal-caught` and `task-deadlock` are read, not run; the second
check's memory order that the implementer notes (`pass-free` before `ks-close`); Gforth 0.7.3; stack depth with many nested tasks; whether `expr-equal` holds between our
constants and Lean's over Mathlib (needed for M2's fix). `IO.sleep` has no word yet: status 5, "internal fault", where 2 would be right; older than S2.


# Re-check of the fixes, `df3ffba6..3c78bd0a` without tr-k3's own commits, 2026-12-22

**For the owner: may merge.** `--compare` now says yes to a file whose constants are Lean's and no when only `(a)`/`{a}` or `def`/`abbrev` differs. Two theorems of
different meaning cannot count as one because of the new rule. Findings: 0 critical, 0 high, 0 medium, 2 low. M = I ran it, R = read.

## Findings
- **N1. LOW. The end-to-end test does not reach the case it names (M).** `tests/elab/elab_compare.py:17` says that the pattern of `pairs` puts a Syntax in the metadata
  of its type. Asked of pinned Lean: none of the 26 constants of that text carries a Syntax. So M1's fix is tested on built objects only (`tests/bridge/module-export.fs`
  218-275, thorough). Fix: add a function by `termination_by` (Ackermann: `ack._unary.eq_def` carries one) and correct the comment.
- **N2. LOW. A sentence of `src/bridge/compare.fs:4-5` says too much (R).** "What a later module that imports the file would find is then what LeanForth made" holds for the
  constants only, not for simp sets, instances and attributes. ELAB.md has it right.

## The questions
1. **M1: fixed, and safe.** Lean's `==` on a Syntax (`structEq`, `Init/Meta/Defs.lean`) compares the kind, children, text, name and what a name resolves to; it leaves out only the
   place in the source. Nothing a proof depends on is there: metadata has no part in typing, and `mdata=` (`eq.fs`) compares the expression under the metadata first,
   whatever the data say. So even a wrong answer about a Syntax could not make two statements of different meaning equal. A Syntax of another shape, a value of an unknown kind and
   a command without Lean's code give "not equal" (R, and unit tests). M: `M.lean` with Ackermann through `bin/leanforth elab`: 72 and 3 equal, status 0 (7 before). With one letter
   of the source text inside that Syntax altered in the module file (`compare-with`): "other proof", `ack._unary.eq_def`. I did not run `IsLocalization.mk'_surjective`.
2. **M2, L5, L6: fixed.** The table `val-fields` has every field of Lean's eight kinds, checked against the declared shapes (R). M: the altered files for binder kind and hints are now
   "equal but for binders or hints"; my files have other module names, so their made-up binder names differ too, as ELAB.md now says. Constructor order, safety, a renamed constant and
   a truncated file: found or refused as before.
3. **M3, L1: fixed.** `elab_compare.py` covers status 0 and 7, text, JSON and schema (read, not run). M: `--lean-path` after `--compare FILE` works.
4. **M4: I agree.** Nothing is lost by keeping the drain. My proposed cure was wrong: without the drain `endless.lean` still had not ended after 60 s (M). The sentence in ELAB.md is true.
5. **L2, L3: fixed.** No other copy of the clocks or of the printer of seconds is left in `src` (`now-ns` in `io.fs` is another clock, for 0.7.3). All nine faults that survived are
   caught: eight planted again, the ninth in the code that replaced its line. Eleven more in the new code (names, doubles, flags, hints, rules, a rule's body, constructor numbers, other
   proof, identifier shape, the result of Lean's `==`, the steady clock): all caught. A change without effect is not reported as caught.
   L4 is answered in ELAB.md.
6. **Merges.** `013ee979` had no conflict and equals Git's own merge. `047c870d` had one, a comment in `recheck.fs`; there it lost `during-own`, restored in `66a5b0f9`. Compared
   with both parents, the changed lines of tr-k3 are all in the result once, and nothing of S2 is missing at `3c78bd0a`.

**Reuse:** `check-duplicates.py` and `check-lib-callers.py` were run, with a search for clocks and seconds printers: no finding. **Style:** no finding; no new module-level state (`cp-same` is in
the context record, `val-fields` a table written at load).
**Not checked:** the suites, `elab_compare.py`, `elab_modules`, Mathlib files, Gforth 0.7.3, tr-k3's own commits. Runs: two of `elab`, the unit tests of five files, 20 planted faults.
