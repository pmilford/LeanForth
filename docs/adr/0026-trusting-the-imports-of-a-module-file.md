# ADR 0026: a switch that trusts the hidden proofs of a file's imports

Approval status: proposed 2026-12-22; building approved by the owner the same day, on a branch; the merge is asked again (plan 9.4.9y, branch tr-trust-imports). Sentences marked (built) were made exact when it was built, 2026-12-23; gate: import (which constants of the imports a verdict rests on)

It would add an exception, only by a switch, to rules R1 and R2 of [ADR 0024](0024-two-checks-of-a-module-file.md).

## For the owner, in plain words

**What it does.** Nearly all of Mathlib's files start with the word `module`. Lean hides from such a file the proofs of what it imports, so
an imported theorem looks like an assumption. We check these files twice: once as Lean does, over what the file sees, and once more
over the hidden proofs. The second check takes most of the time. With `elab --trust-imports` it is left out, as you asked on
2026-12-22: the file's own proofs are checked by our kernel, and what the imports hide is believed, as Lean believes it.

**What you gain.** `QuasiCompact` would take about 160 processor seconds in place of 1,365. It is for one file at a time: to see quickly whether a
file runs and what stops it.

**The risk.** If a hidden proof is wrong or is only `sorry`, we do not notice, and everything built on it looks fine. A `sorry` in another
file of your own project is the likely case. The other risk is that such a result is taken for a full check later. So the report never
says `accepted` alone but `accepted on trust`, the exit status is 6 and never 0, and nothing that keeps or compares results takes it.

**Recommendation: yes.** It is small, off by default, and says what it is. It is no way to check Mathlib: ADR 0025 is, at about
the same speed and with nothing trusted.

**The question.** *May we build `elab --trust-imports`, off by default, which says `accepted on trust` and never ends with status 0? Yes or no.*

## Context

- M = measured, E = estimate. `QuasiCompact` (M, 2026-12-22): the second check is 88% of 1,365 CPU s; about 160 s are left.
  (built) Both ways on the same day, 2026-12-23, gforth-fast (M): 905 and 115 CPU s; the ratio is 7.8. Two smaller files: 92 and 33,
  49 and 26. Of the 115, 64 are the first check of 4,246 visible constants. On gforth, the checking engine: 2,425 and 305.
- The trial of 10 files (M, ADR 0025, fact 1): 3,076 of 3,783 CPU s are the second check. Without it a file takes 71 s on average, and
  8,423 files E 165 h; ADR 0025 plans E 175 to 195 h with every proof checked.
- What the exported view holds: definitions with the bodies that the module exposes; a theorem, and a definition with a hidden body, as
  an axiom of its type. The first check already runs the kernel over every visible constant that a declaration reaches.

## Decision (proposed)

- **T1 The switch** is `--trust-imports`, of `elab` alone, never set by an environment variable, an option in the file or another
  command. In a file without the `module` header it changes nothing, and a line says so: that file is checked in full.
- **T2 What is still checked:** every declaration and `example` of the file, by the same kernel; each imported constant that they reach, as the file
  sees it: its type, and its body where the module shows it. The rules for the file's own constants stay (R4 and R5 of ADR 0024 as in a file without the header).
  (built) R9, the file's own public part, stays whole, and so does the one answer to whether the file is a `module`. An import that Lean code
  replaced or added must be what its module shows, by the data Lean read of it. For a name that a declaration uses the very object is
  asked for, as in a full check of such a file. An import that the first check refuses stays refused.
- **T3 What is not checked:** the proof of any imported theorem; a body that a module hides; what those rest on; whether the exported and
  the private part of a module agree (R6); two hidden constants of one name (R7).
  (built) The private parts, which Lean has mapped already, are read for two things only. The kind of each constant that the file sees as
  an axiom: only when it is no axiom there is it believed; one that is an axiom there, `unsafe`, or missing, is named as an axiom. And the type of a
  constant that a visible body names and the file does not see, as the first check has always read it. No proof or body is.
- **T4 A false hidden proof** is not found. A theorem of the file that uses it is `accepted on trust`, even one that says `False`. A full check
  says `rejected`, status 1. A hidden `sorry` is not seen either; a full check says `NOT PROVED`.
- **T5 Words of the report** (the numbers here and in T6 are examples). The first line, before any declaration:
  `TRUSTED IMPORTS (--trust-imports): what the imports hide was not checked; this is not a full check`.
  A declaration: `NAME: accepted on trust; axioms seen: propext; uses 28 imported constants, 19 of them believed, not checked`
  (`axioms seen: none` where there are none; never `axioms: none`). A `sorry` or an axiom of the file itself, or one that the file sees, is
  `NOT PROVED` as before. The counts: `accepted on trust: 2 declarations; refused: 0`, then
  `imported constants: 1434 reached; 502 checked as the file sees them, 932 believed, not checked`.
  Refusals, wrong attempts and `error:` lines are as today; a run cut short says `stopped early` after the first line.
  (built) A run cut short tells only what was refused until then: what rests on imports has no verdict before the finished file is known.
  Its counts say `accepted on trust: 0 declarations`. When Lean reported errors: `not accepted on trust: Lean reported errors`.
- **T6 `--json`.** A declaration has `"verdict":"accepted on trust"`, `"proved":false`, `"axiomsSeen":[...]` in place of `"axioms"`, and
  `"importedBelieved":19`. The summary has `"importsTrusted":true`, `"accepted":0`, `"acceptedOnTrust":2` and `"importedBelieved":932`. A tool
  that counts `accepted` or `proved` so counts none. All are new optional fields of the schema; a report without the switch is unchanged.
  (built) The helpers that the elaborator made are `"acceptedOnTrustAuxiliary"`, and `"acceptedAuxiliary"` is 0. `"importedChecked"` leaves out
  those believed. With the switch and a file without the header, `"importsTrusted"` is `false` and the rest as ever. The schema
  refuses a report with `"importsTrusted":true` whose `accepted` is not 0 or whose status is 0.
- **T7 Exit status** 6 where a full check would give 0 ("accepted, but something is NOT PROVED"), with or without `--strict-axioms`. The other
  statuses stay, and the more severe wins.
- **T8 It counts nowhere as a full check.**
  - `scripts/mathlib-survey.py` never passes the switch, and gives a stored output with `importsTrusted` a verdict of its own, outside
    `equal` and every share.
  - No record, snapshot or receipt is written from such a run, and none takes one as input.
  - `--compare` with the switch is refused, status 4: "all constants are Lean's" beside unchecked imports would read as a full check.
  - No document or progress report counts a file as working because of it.

## Relation to the other records

- **ADR 0024** stays the default. T1 lifts R1 and R2 for one run; R3 (an exported view without a second check is refused) holds in every
  run without the switch.
- **ADR 0025** checks each library constant once for many files and trusts nothing. Its library process refuses the switch: a copy whose
  library is checked gains nothing by believing it. If 0025 is built, the switch is left for one file alone, where no such process runs.

## Tests and planted faults, with the build

- Cases in `tests/elab/modules.txt`, beside pinned Lean, each with and without the switch: a good file (6 and 0); a false hidden proof (6 and 1); a hidden
  `sorry` (6; without the switch `NOT PROVED`); parts that disagree (6 and 4); the file's own `sorry`; a wrong theorem of the file (1 and 1); a file without the header.
- Unit tests in `tests/cli/elab.fs`: each line of T5; T6 against the schema; T7 beside every other status; a run cut short; `--compare`
  refused; the count of believed constants against a model. The survey's test: a stored output of such a run is never `equal`.
- Planted faults: the switch on by default; `accepted` in place of `accepted on trust`; status 0; the first line left out; `proved` true; an axiom that
  the view makes of a theorem counted as checked; the switch obeyed without being given (R3 lifted); the survey counting the run.
- To measure: `QuasiCompact` and the ten files of the trial, CPU seconds with and without.

## Rejected alternatives

- **Status 0 and `accepted`, as Lean.** A script that asks only for the status would take it for a full check.
- **Check the hidden proofs only of the theorems that the file names itself.** Still slow, and still no full check: those proofs rest on others.
- **Believe a list of modules the user names.** More to explain and to test; ADR 0025 removes the need.
- **Do nothing and wait for ADR 0025.** Possible: it is the larger gain, but it does not help someone who works on one file.

## Consequences

One more way to run `elab`, with verdict words of its own; no change to the kernel or the importer. The user guide would describe it beside
"Files with a `module` header", with the risk first.
