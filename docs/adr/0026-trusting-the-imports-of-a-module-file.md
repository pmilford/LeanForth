# ADR 0026: a switch that trusts the hidden proofs of a file's imports

Approval status: proposed 2026-12-22; building approved by the owner the same day, **accepted** for `main` on 2026-12-24 ([OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md), "Four parts of `elab`: the merge approved"; plan 9.4.9y). Sentences marked (built) were made exact when it was built, 2026-12-23; gate: import (which constants of the imports a verdict rests on)

It would add an exception, only by a switch, to rules R1 and R2 of [ADR 0024](0024-two-checks-of-a-module-file.md).

## For the owner, in plain words: may it be merged?

1. **What it does.** `elab --trust-imports` checks a file's own proofs with our kernel and believes the proofs that its imports hide, as Lean does.
2. **What it gains.** Processor seconds, measured 2026-12-23: `QuasiCompact` 905 to 115; two smaller files 92 to 33 and 49 to 26.
3. **Risk 1: a wrong proof or a `sorry` hidden in an import, or a module that shows a definition otherwise than it was checked, is not found.** Then even a theorem that says `False` passes, on trust.
4. **Risk 2: the file's own code.** Code in a file can no longer add an import, or a made-up proof, that is then believed (the review found that; fixed). Code
   that writes into the program's memory still could: do not use the switch to judge a file you do not trust.
5. **Risk 3: someone takes the result for a full check.** So each line says `accepted on trust`, the status is 6 and never 0, and nothing counts it.
6. **Recommendation: yes, merge**, once the re-check, the full tests and the done check are clean. It is off by default; without it nothing changes.

## Context

- M = measured, E = estimate. `QuasiCompact` (M, 2026-12-22): the second check is 88% of 1,365 CPU s; about 160 s are left.
  (built) Both ways on the same day, 2026-12-23, gforth-fast (M): 905 and 115 CPU s; the ratio is 7.8. Two smaller files: 92 and 33,
  49 and 26. Of the 115, 64 are the first check of 4,246 visible constants. On gforth, the checking engine: 2,425 and 305.
  (review) Once more with the switch after the review's fixes, at a busier hour: 134, every part slower alike; the part that has the new comparisons took 0.6.
- The trial of 10 files (M, ADR 0025, fact 1): 3,076 of 3,783 CPU s are the second check. Without it a file takes 71 s on average, and
  8,423 files E 165 h; ADR 0025 plans E 175 to 195 h with every proof checked.
- What the exported view holds: definitions with the bodies that the module exposes; a theorem, and a definition with a hidden body, as
  an axiom of its type. The first check already runs the kernel over every visible constant that a declaration reaches.

## Decision

- **T1 The switch** is `--trust-imports`, of `elab` alone (of `elab --all` only with `--separate`, else refused with status 4), never set by an environment variable, an option in the file or another
  command. In a file without the `module` header it changes nothing, and a line says so: that file is checked in full.
- **T2 What is still checked:** every declaration and `example` of the file, by the same kernel; each imported constant that they reach, as the file
  sees it: its type, and its body where the module shows it. The rules for the file's own constants stay (R4 and R5 of ADR 0024 as in a file without the header).
  (built) R9, the file's own public part, stays whole, and so does the one answer to whether the file is a `module`. An import that Lean code
  replaced or added must be what its module shows, by the data Lean read of it. For a name that a declaration uses the very object is
  asked for, as in a full check of such a file. An import that the first check refuses stays refused.
  (2026-12-26, proposed with the last amendment of [ADR 0024](0024-two-checks-of-a-module-file.md)) It is never *assumed*, as every import is when a second check follows: with the switch the first check is the verdict.
  (2026-12-24) So is a visible safe constant that uses an unsafe or partial one, hidden or not: status 4 as in a full check (before: 2, "not in the finished file" or "without the hidden parts").
  (review) The modules are those of the file's text: Lean's own import of them ends before the file's first command, and its header is that of the first Environment
  that the front end marks as persistent (`file-kenv`). When the finished file's header, in its kernel's copy or in the one that Lean writes the module from, has another array of imports, modules, module data or regions, code of
  the file changed them, and nothing counts, status 2: `the file's code changed or reloaded what the file imports`.
- **T3 What is not checked:** the proof of any imported theorem; a body that a module hides; what those rest on; whether the exported and
  the private part of a module agree (R6) on a body that the file sees; a constant of the file that a hidden one shares its name with (case
  `name-of-unseen`).
  (2026-12-24) Two constants of one name in the imports (R7) are no longer in this list: the modules that Lean left out are read, for the names in them, and a
  name of two that the file reaches is refused, status 2, as in a full check. A name behind a hidden proof or body is not reached. It costs 1 % to 5 % of the
  time (`Order/Basic` 39.4 -> 39.9 s, `Data/Finset/Defs` 24.8 -> 26.0 s of processor time, two runs each).
  (built, and stricter since the review) The private parts, which Lean has mapped already, are read for two things only. The kind and the statement of each
  constant that the file sees as an axiom: it is believed only when it is no axiom there and says the same. One that is an axiom there, `unsafe` or
  `partial` behind a safe axiom, of another statement, or missing, is named as an axiom: NOT PROVED. And the type of a
  constant that a visible body names and the file does not see, as the first check has always read it. No proof or body is.
  (2026-12-24) And whether that one is unsafe or partial. Such a constant is never believed, also when its axiom is `unsafe` too. Behind a hidden proof
  or body it is not seen (T4): `accepted on trust`, status 6; a full check gives 4.
- **T4 A false hidden proof** is not found. A theorem of the file that uses it is `accepted on trust`, even one that says `False`. A full check
  says `rejected`, status 1. A hidden `sorry` is not seen either; a full check says `NOT PROVED`.
  (review) **What remains of the file's own code.** Lean code that the file runs cannot supply such a proof by importing one more module or by changing
  what a module holds in Lean's memory (T2). What stays: code that writes into the memory of the process (`unsafe`); code of an *import* that runs while Lean
  imports it (an `initialize`), which is trusted like the import's proofs; a module file that was changed on disk, before the run or by the file's own code during it (what was checked is then not
  what the next reader of that import gets); and code that acts otherwise in LeanForth than in Lean, so that the module file Lean writes is another than the one judged. All of these but a module file changed before the run are open in a full check too. So the switch is not for judging a file, or imports, that you do not trust.
  A full check asks the same of the imports by [ADR 0024](0024-two-checks-of-a-module-file.md), R10.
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

## Amendment 2026-12-28: a theorem that two modules hold

Approval status: accepted 2026-12-28, gate: trust in imports, the merge ([OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md), "ok, for the trust-imports."); built on branch `tr-speed-6` with its tests (plan 9.4.9zzu), joined on branch `tr-batch-3`, not integrated. The independent review says GO ([report](../development/forth-reviews/2026-12-28-trust-twins.md)); it reaches `main` when the full tests of the batch are clean.

**In plain words.** Lean makes some small theorems on demand, so two modules can hold the same one. `ite.congr_simp` is such a theorem: `Init.Data.NeZero` has it and hides the proof, `Init.ByCases` has it and shows the proof.
Lean then uses the one with the proof, but goes on naming the *first* module for it. With `--trust-imports` our kernel checked that theorem, proof and all, and afterwards asked whether the module that Lean names shows it. That one shows only an axiom, so honest files ended with status 2: "it uses 'ite.congr_simp', which is not what its module holds".

**The rule.** An import's constant is also what its module holds when all of this is true:

- it is a theorem, and the module that Lean names for it shows an axiom that hides it: same name, same parameters, same statement, neither one unsafe;
- behind that axiom, in the module's private part, stands a theorem that is equal in everything, **the proof too** (`one-declared?`, the rule by which ADR 0025 takes two objects for one).

**Why it is safe.** Nothing more is believed than before: the theorem that the file uses comes with its proof, and the kernel checked that proof in this run. The axioms told are those of the theorem that the kernel checked.
The same proof does not by itself mean the same axioms in both modules: it can name a helper theorem that the first module proves in another way, over other axioms. It is safe because the same question is asked of *every* constant that the theorem uses (`settle`): a helper that fails takes the theorem with it, status 2.
When all of them pass, the two modules agree on everything below, and so on the axioms.

**What stays refused, status 2:** a hidden proof that differs, be it true or false; a true axiom, an unsafe definition or another statement behind the shown axiom; a theorem that the file's own code put in the axiom's place with a proof of its own.
A false proof that the file sees is never accepted: the kernel looks at it.

**Evidence.**

- Over all of Mathlib (10,976 modules, Lean's own included) 1,002 names were found in the public parts of two modules or more. In 152 of them the axiom comes first and the theorem later; 151 of these have the very same proof.
  The one other is `List.alternatingSum.eq_def` (`Mathlib.Algebra.BigOperators.Fin` and `Mathlib.Data.Nat.Digits.Lemmas`): a file that uses it over both stays refused, though it is honest.
- Four of the five files that ended with status 2 end with status 6 and nothing refused (2026-12-28, `elab --trust-imports`): `NumberTheory/Padics/RingHoms` (77 declarations), `Topology/Category/Profinite/Nobeling/Span` (17),
  `Tactic/Inclusion/Extension/Interval` (116), `Analysis/SpecialFunctions/Elliptic/Weierstrass` (144).
- Unit tests of each condition in `tests/cli/elab.fs`; ten cases with modules that pinned Lean compiled (`twin-*` in `tests/elab/modules.txt`), each with and without the switch; six planted faults (`trust-twin-*`).

**Not repaired: `WittVector/Isocrystal`.** `WittVector.Basic` shows the body of a private instance (`comm_ring_aux₂`) that is well typed only for one who can look into another (`comm_ring_aux₁`), and hides that one. Lean never checks an import, so it does not notice.
This switch checks each body that the file sees over what the file sees (T2), and there it cannot.
Tried on a private copy: give the kernel the hidden *definition* itself, to be checked, and not an axiom in its place. Then `Isocrystal` gets status 6 (58 declarations), and four other files take the same time.
But the kernel then sees more than Lean's own does, also in the file's own declarations: the case `hidden-type-asked-assumed` of `tests/elab/modules.txt`, which pinned Lean and the full check refuse, was accepted on trust. So this is not proposed.
A repair would have to let only the check of an *import* look behind what the file sees; no design for that exists.

**Risk.** The rule reads a proof that is hidden, to compare it. A comparison that takes two different proofs for one would let a theorem count as its module's though it is not; its own proof would still have been checked.
**Recommendation:** take the rule; leave `Isocrystal` at status 2, which is an honest answer, and use the check without the switch for such a file.

## Relation to the other records

- **ADR 0024** stays the default. T1 lifts R1 and R2 for one run; R3 (an exported view without a second check is refused) holds in every
  run without the switch.
- **ADR 0025** checks each library constant once for many files and trusts nothing. Its library process refuses the switch: a copy whose
  library is checked gains nothing by believing it. If 0025 is built, the switch is left for one file alone, where no such process runs.

## Tests and planted faults, with the build

- Cases in `tests/elab/modules.txt`, beside pinned Lean, each with and without the switch: a good file (6 and 0); a false hidden proof (6 and 1); a hidden
  `sorry` (6; without the switch `NOT PROVED`); parts that disagree (6 and 4); a false proof that the file's own code imports, or makes in memory (2 and 1); the file's own `sorry`; a wrong theorem of the file (1 and 1); a file without the header.
- Unit tests in `tests/cli/elab.fs`: each line of T5; T6 against the schema; T7 beside every other status; a run cut short; `--compare`
  refused; the count of believed constants against a model. The survey's test: a stored output of such a run is never `equal`.
- Planted faults: the switch on by default; `accepted` in place of `accepted on trust`; status 0; the first line left out; `proved` true; an axiom that
  the view makes of a theorem counted as checked; the switch obeyed without being given (R3 lifted); the survey counting the run; the file's imports not asked, or one of the header's four arrays; a hidden `partial` constant or another statement believed.
- To measure: `QuasiCompact` and the ten files of the trial, CPU seconds with and without.

## Rejected alternatives

- **Status 0 and `accepted`, as Lean.** A script that asks only for the status would take it for a full check.
- **Check the hidden proofs only of the theorems that the file names itself.** Still slow, and still no full check: those proofs rest on others.
- **Believe a list of modules the user names.** More to explain and to test; ADR 0025 removes the need.
- **Do nothing and wait for ADR 0025.** Possible: it is the larger gain, but it does not help someone who works on one file.

## Consequences

One more way to run `elab`, with verdict words of its own; no change to the kernel or the importer. The user guide would describe it beside
"Files with a `module` header", with the risk first.
