# State before the change of route (2026-12-18)

This page records what LeanForth is and measures on 2026-12-18, the day the owner stopped the hand-porting of
Lean's tactics and elaborator to Forth. The tree it describes is to carry the tag `pre-complete-rewrite`.
The new route is not designed yet; this page does not describe it beyond the owner's direction.

## What works (each with its command and record)

- **Re-checking Lean's exported proofs.** `bin/leanforth check` on Lean 4.35.0's export of `Init` gives Lean's
  verdicts ([project progress](PROJECT_PROGRESS.md)). This is the kernel path and is unaffected by the change.
- **LeanForth proof text checked by the kernel.** `bin/leanforth check FILE.lf` with hand-ported tactic words
  (`by-simp`, `by-omega`, `by-rw[`, `by-cases`, `by-ext`, `by-split`, `by-induction` and others,
  [language reference](../user/LANGUAGE_REFERENCE.md)).
- **Reading Lean source.** `bin/leanforth parse FILE.lean` gives pinned Lean's syntax tree for all 9,089
  commands of the Init measure ([PARSE.md](../user/PARSE.md)); `bin/leanforth convert FILE.lean` writes LeanForth
  text for theorems ([CONVERT.md](../user/CONVERT.md)).

## Measured on this tree

| Measure | Result | Command |
|---|---|---|
| Init's one-line `simp` goals equal to Lean | 715 of 787, 0 different | `make reference-simp-init` (with equation data) |
| Init's `omega` goals | 397 of 398, 0 different | `make reference-omega-init` |
| Init theorems (tactic proofs of two or more steps) converted from Lean source | 2,049 of 9,089 (22.5%) | `make reference-convert-init` |
| of the first 1,000: equal to Lean's term / accepted as Lean / stop in the prover / not converted | 245 / 98 / 161 / 495; 0 different, 0 wrongly refused | the same |
| Hand-translated proofs equal to Lean's terms | 24 of 29; 19 wrong texts refused | `make reference-convert-hand` |

## Size (lines of Forth, counted 2026-12-18)

| Area | Lines |
|---|---|
| Kernel, term store, export reader (`src/kernel`, `src/core`, `src/import`) | 31,400 |
| General libraries (`src/lib`) | 9,800 |
| Hand-ported elaborator and tactics (`src/front`) | 40,400 |
| Lean parser and converter (`src/syntax`, `src/convert`) | 3,500 |
| LeanForth text reader and command line (`src/author`, `src/cli`) | 8,400 |
| Tests and comparison harnesses (`tests`) | 167,000 |

## Not completely tested

This tree is tagged `pre-complete-rewrite` at the owner's request (2026-12-18) without a `make daily` run:
the last full nightly run passed on 2026-12-14, on an older tree. What ran on this tree is each batch's
change tier and the push checks, with the pinned-Lean comparisons of the Lean cache. Gforth 0.7.3 and the
whole-suite coverage ratchet have not run on it. `make tag-check` therefore does not pass for this tag.

## Why the route changes

Lean's own elaborator and tactic framework are about 175,000 lines of Lean (`Lean/Meta`, `Lean/Elab`), Mathlib's
tactics 81,000 and Aesop 24,000 (counted in the pinned toolchain and the Mathlib checkout). `src/front` re-writes
such code by hand, one tactic at a time: 40,400 lines of Forth reach 22.5% of Init's theorems from source, and
nothing of Mathlib's source. The owner, 2026-12-18: the hand ports stop; Lean's source is to be translated to
LeanForth, which compiles it to a small intermediate language (Lean's has 26 forms) that Forth runs. A timing
experiment the same day ran two Lean benchmark programs, translated from that intermediate language to Forth by
17 fixed rules, at 4.5 to 14 times optimised native Lean on gforth-fast (2.4 to 5.2 times with three cheap rules),
and 4 to 26 times faster than Lean's own interpreter; closures, arrays, strings and a full-size program are not
measured.

## What is expected to carry over, and what is not

- Carries over: the kernel and export re-check, the libraries, the tests and the Init measures (they become the
  acceptance tests of the new route), the LeanForth text reader.
- Open, to be settled by the design: the Lean parser and converter, and the elaboration-data formats.
- Expected to be replaced once the new route passes the same measures: the hand-ported tactics and elaborator
  steps of `src/front`, except the words that stay as fast paths (substitution, metavariable filling).
