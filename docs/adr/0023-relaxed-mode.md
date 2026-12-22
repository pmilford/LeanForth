# ADR 0023: Lean's relaxed mode for `unsafe` and `partial` declarations

Approval status: accepted 2026-12-21, gate: kernel (what is checked and what is reported) and format (a group mark in LeanForth's own export lines), [OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md) section "The relaxed mode may merge when its checks are clean (2026-12-21)": the owner approved the merge on four conditions, all met on 2026-12-22 (that section lists the evidence)

The owner approved the direction on 2026-12-19: "yes approve the grow only kernel input as suggetsed and leans relaxed
mode." The gate summary was given and answered on 2026-12-21. This record amends
[ADR 0012](0012-checked-environment.md) (slots, lookup, publishing, the session) and plan task 5.2.7 (declarations
Lean's replay skips). Its rules carry the changes of the design review of 2026-12-21.

## Summary in plain words

Lean's elaborator gives its kernel helper definitions that may use themselves without a proof that they end. The kernel
checks their types in full and marks them `unsafe` or `partial`. An ordinary declaration may never name a marked one.
LeanForth's kernel skipped them, so no file with a recursive definition could be followed. This record adds the same check.
The result is a mark of its own, not an acceptance: it proves nothing, is counted apart, and is invisible to every ordinary
check.

## Context

Lean is 4.35.0; the lines are of `src/kernel/`.

- Lean checks an unsafe definition's type, adds the constant, then checks the value (environment.cpp:163-179). A mutual
  group of unsafe or partial definitions goes the same way, all types first (:225-269). A partial definition given alone
  and every opaque declaration are checked in safe mode (:181, :215). An unsafe axiom's type is checked in unsafe mode
  (:156).
- One test bars marked constants (type_checker.cpp:109-117): an unsafe one needs an unsafe check; a partial definition
  needs a partial or unsafe check.
- `unsafe u : False := u` passes Lean's kernel. The bar on naming `u` is all that keeps it from proving False.
- LeanForth's slots are final once published, a lookup sees only final slots, and a check's verdict depends on its
  recorded lookups (ADR 0012, [ADR 0020](0020-checked-snapshot.md) I1.3). An inductive block already answers its own
  names during its check without publishing.

## Decision

- **R1 The mark, and who makes it.** A relaxed check ends with its true outcome: `ok` when it passed. Only the publisher
  turns that into the slot's outcome `rejected` with the mark `relaxed` (unsafe or partial), after its full re-check, and
  it reads the class from each member's own safety in the input, never from the check's candidate. So a declaration that is
  not safe is never stored as accepted, and a refused or stopped check is never stored as relaxed. A relaxed slot keeps its
  declaration, dependencies, axioms and lookups as an accepted one does. Words that count, print or reuse accepted slots do
  not change, and do not see it.
- **R2 The mode.** Each check has a mode: safe (0, also the value outside a check), partial or unsafe. It follows Lean's
  table: the group's safety for a mutual group; unsafe for an unsafe definition or axiom given alone; safe for everything
  else, a lone partial definition and an unsafe opaque declaration included. One word computes it from the declaration's
  kind, safety and group record. The environment sets it when a check, or a replay of a check's lookups, begins; the
  publisher computes it again and refuses a difference. Nothing stores it, and no caller gives it.
- **R3 Use.** A relaxed slot is usable only in a mode that allows its class: partial in partial and unsafe, unsafe in
  unsafe. To any other check it is absent, at deciding and aside queries alike: rejected, with a diagnostic that says why.
- **R4 Names.** A relaxed slot's name is taken, in every mode. The test is inside `lf-env-unused`, which every name query
  goes through (a declaration's own name, a recursor Lean generates, the quotient's names) and which a replay asks again.
- **R5 The publisher tests again**, without the lookup's own words: every dependency, and every slot that a recorded
  lookup of the check answered with, is safe or of a class the recomputed mode allows; else invalid. Lookups made aside
  (unfolding, eta, literals) record no dependency, so the second half is what covers them. The publisher uses the check's own
  words for the mode and the group's rules, on the input and not on what the check wrote down: it guards against a wrong
  candidate, not against a wrong rule. The rules are guarded by the comparisons with pinned Lean.
- **R6 Own names.** A group's types are checked with its own names hidden, its values with them shown and unfolding. They
  are answered from the input during that check only: the switch is in the check's candidate, which every begin, view and
  replay clears. The group is published once, whole: all marked, or all refused.
- **R7 The member checked.** While a group is checked, its own name, universe parameters and axiom bit are those of the
  member being checked; the limit of what a check may see stays at the group's first slot. The group's rules run in Lean's
  order, per member: same safety, same universe parameters in the same order, a name given twice, then its header. The
  publisher tests names given twice, safety and parameters again.
- **R8 The rest of the check is unchanged:** names, universe parameters and arguments, no metavariable, types, conversion.
- **R9 Groups are blocks to the environment.** A group's members share one header (first member, count, given as a mutual
  group or alone), as an inductive block's do, so the words that find a slot's first (visible sets, the run's driver, the
  parallel scheduler) treat both alike. A set holds a group whole or not at all.
- **R10 Visible sets.** A set may hold relaxed slots. Rule (iv) asks a slot's lookups again in the mode of R2 for that
  slot, and so does the reuse of a snapshot's verdict.
- **R11 Input.** The group record comes only from LeanForth's own writers: a member `group` of a definition, opaque or
  axiom line, with the value `alone`, `more` (another member follows) or `last`. A declaration without it stays skipped
  when it is unsafe or partial, so files from lean4export keep today's answer, which is Lean's replay's. A theorem,
  quotient record or inductive declaration never reaches the relaxed check: the reader knows no `group` member on their
  lines and passes over it as over any unknown one, and the declaration is judged in full. An input whose record of a
  theorem or quotient names a group all the same is invalid. A group that
  runs past the end of the input or is broken off is invalid.
- **R12 Reports.** "Checked in Lean's relaxed mode; proves nothing", counted apart, never as accepted, proved or a theorem.
  The session's step gives a result of its own for it, which a caller must take apart from accepted. A refusal or an
  undecided check there is a failure of the run.
- **R13 Snapshots.** A snapshot does not hold relaxed slots yet: writing one is refused. When it does (slice 6b3) it must
  keep the group record too, because the declaration alone does not tell a lone partial definition (safe mode) from a
  partial group of one (partial mode).
- **Not decided here:** unsafe inductive types. They stay unchecked and end a file as unsupported.

## Consequences

- A file with recursive definitions or `#eval` can be followed by the kernel; no declaration enters unchecked.
- Safe verdicts do not depend on relaxed slots: removing every relaxed slot changes no accepted verdict. By induction over
  the slots: a safe slot was checked with mode 0, each name it used was an accepted slot, the publisher tested that again,
  and own names are never answered in mode 0. This is also a test, not only an argument.
- The question "is this name taken" and the question "may this check use it" have different answers from now on. Each word
  that scans slots must say which it asks.
- The verdict version does not change with slices 6b1 and 6b2: no stored field of a declaration without a group record can
  differ, and a snapshot holds none with one.
- A relaxed check may unfold for ever; the fuel ends it as unknown or exhausted. Lean may answer where we do not, and the
  reverse.

Differences from Lean, all on the refusing side unless stated:

- A literal brings in constants no term names (`Nat`, `String`, `Bool.true`). Lean does not test their safety; to a safe
  check of LeanForth an unsafe constant of such a name is absent. It can matter only in a file without Lean's prelude.
- A group of one from a module file (slice 6b3) cannot be told from a lone partial definition, because Lean's map keeps
  only the names. The writer will have to choose the group, the looser check: such a definition may then use itself where
  Lean's build refused it. It proves nothing either way.
- An unsafe axiom's slot is in no table of axioms the reports print: no accepted declaration can rest on it.

Evidence owed before the merge: twins of every row of R2 and R3 against pinned Lean with equal verdicts; the attacks and
planted faults of the design and its review; refusal sweeps of a group's check; Init's 65,371 verdicts, fuel and axiom sets
unchanged; an independent review of the exact change with no open finding.

## Rejected alternatives

- **Enter the helpers unchecked.** Simple, and what Lean's replay does by skipping. But a later relaxed declaration would
  rest on a type nobody checked, and the owner's decision excludes it.
- **Publish the slot before its value is checked, and take it back on refusal.** This is Lean's order read literally. Lean's
  map is a value and a failed copy is dropped; our slots are final, so it would need an open state others must not read, and
  a rollback of published slots. Answering own names during the check gives the same verdicts without either.
- **Outcome `ok` with a warning mark.** Every reader that forgot the mark would count a proof of False as accepted. With
  `rejected` and a mark, a forgotten reader reports too little.
- **The check itself sets the mark.** A refused check also ends `rejected`, so a mark set too early would publish a refused
  group as checked, and the publisher re-checks only what ends `ok`.
- **Bar the use only at the deciding query, as Lean's code does.** Same verdicts, but the argument then needs every aside
  query to be harmless. Hiding the slot needs no such argument.
- **Bar it in the front end or the bridge.** They are untrusted.
- **Turn on the relaxed check for lean4export files too.** It would change today's answers, which follow Lean's replay, and
  such a file carries no group records. It can come later as a switch.
