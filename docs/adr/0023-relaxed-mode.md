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
  quotient record never reaches the relaxed check: the reader knows no `group` member on their
  lines and passes over it as over any unknown one, and the declaration is judged in full (an inductive declaration was the same until Amendment 1, I1). An input whose record of a
  theorem or quotient names a group all the same is invalid. A group that
  runs past the end of the input or is broken off is invalid.
- **R12 Reports.** "Checked in Lean's relaxed mode; proves nothing", counted apart, never as accepted, proved or a theorem.
  The session's step gives a result of its own for it, which a caller must take apart from accepted. A refusal or an
  undecided check there is a failure of the run.
- **R13 Snapshots.** A snapshot does not hold relaxed slots yet: writing one is refused. When it does (slice 6b3) it must
  keep the group record too, because the declaration alone does not tell a lone partial definition (safe mode) from a
  partial group of one (partial mode).
- **Not decided here:** unsafe inductive types; [Amendment 1](#amendment-1-unsafe-inductive-types-and-imported-mutual-groups) decides them. Until it is built they stay unchecked and end a file as unsupported.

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

## Amendment 1: unsafe inductive types, and imported `mutual` groups

Approval status: accepted 2026-12-30, gate: kernel (blocks in the relaxed mode) and import (which imported marked constants are checked), [OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md) section "Batch five: the index beside the seeds, two warm processes, `init_quot`, the new spellings (2026-12-30)": the merge once the tests of the batch are clean; slice 3a of [OWN_BUILD](../design/OWN_BUILD.md), plan rows 9.4.9e and 9.4.9zzb; the text had an independent AI trust review on 2026-12-30 (its findings M1 to M3, L2, L5 to L8 are worked in)

It decides what this record left open ("Not decided here: unsafe inductive types"), and takes back two limits of [ADR 0027](0027-unsafe-imports.md): U7, and U2 "as built". Lines are of Lean 4.35.0's `inductive.cpp` unless another file is named. M = measured with pinned Lean on 2026-12-30
(`.claude/work/own/lean-unsafe/`), R = read.

### What needs it (M, all 2,374 modules of Init, Std and Lean)

- **Four files declare an unsafe inductive type** and are refused today, status 2: `Lean/Util/FoldConsts`, `NumApps`, `NumObjs` and `Lean/LibrarySuggestions/Basic`. Each is one structure `State`, without parameters, indices, recursion or nesting.
- **No module reaches an imported one, or an imported definition of a `mutual` group,** by the closure of its own marked constants (127 modules use a marked import at all). Mathlib has none either (ADR 0027).
- 652 marked definitions of these modules are in groups of two and more, 2,887 alone. In every group each member's `all` list is the same list, and all members are marked definitions of one safety and one list of universe parameters. **OWN_BUILD slice 3b needs them:** its library process checks a whole module from the module file, marked constants too.

### Lean's rules (R, M)

A declaration has one flag `isUnsafe` for the block, so a block is never mixed. Its check is `add_inductive` in mode unsafe:

| | Rule | Where |
|---|---|---|
| S1 | Every type check of the block, the nested occurrences and the restored recursors included, runs in mode unsafe | 214, 1315-1350 |
| S2 | Strict positivity is not asked. **Everything else is as for a safe block:** the reserved prefix, uniform occurrences, parameters, universes of the fields, the constructor's result, names, the elimination level, K, the recursors and their check. Nested occurrences are replaced at negative places too, as `replace` looks everywhere | 486; 1023-1055; 134-164, 456-497, 522-616, 829-866 |
| S3 | A field is *recursive* only when its type, reduced and its binders opened, is a valid application: the block's parameters, and **no type of the block in an index**. In a safe block positivity has refused every other occurrence before; in an unsafe one such a field simply has no induction hypothesis | 381-409, 426-433, 690-709 |
| S4 | Types, constructors and recursors are added with `is_unsafe` | 360-375 (373), 515, 817 |
| S5 | Any check that is not unsafe is refused when it names one | type_checker.cpp:109-113 |
| S6 | `is_rec_argument` puts the type of **every** field in whnf, binder by binder to its end, whether it mentions the block or not. `whnf` can refuse, and then the block is refused | 426-433; type_checker.cpp:308-313 |

M: `S.mk : (S → Nat) → S`: refused as safe; accepted as unsafe, the field without a hypothesis. `(S → S) → S`: the field has the hypothesis `(x : S) → motive (f x)`. `V.mk : V (V Nat → Nat) → V Nat` accepted, no hypothesis (S3); the same with a plain index has one. A field `f (H f)` for a parameter `f` accepted, no hypothesis.
A result with the type in an index, a too large universe, a parameter that is not uniform: refused, unsafe or not. A safe type over an unsafe one, directly or nested in it: refused, "it uses unsafe declaration". An unsafe type nested in an unsafe one: accepted, with `rec_1`.

### Decision

- **I1 The mark.** LeanForth's own writers give the line of an unsafe block the member `group` with the value `alone` (R11), in the text and in the direct form ([ADR 0030](0030-constants-without-text.md)). The kernel's input keeps it in a fifth cell of the block's header, `lf-hdr-mark` (a relaxed group's header has the cell too, always 0). The header lives in memory only: no snapshot, seed or kept result holds it.
  A block without the mark stays skipped, as Lean's replay does, so files of lean4export keep today's answers. A marked block with a safe member, or `more` or `last` on a block, is invalid. `lf-idecl-group` goes on to say "no group" for a block's member, so the three places that ask it for the mode, for a snapshot and for the re-check ask for the mark beside it (I2, I12, I6).
- **I2 The mode** of a marked block is unsafe, by the one word of R2, from the header and the members' own safety.
- **I3 The check** is the block check of ADR 0015, in the same order, with three differences and no other, each asked of the block's own mark:
  positivity's two refusals are left out (S2); in its place every field's type is reduced to its end, its binders opened on the way, and what whnf refuses or cannot follow ends the block (S6); and a field is recursive only when no index of its end mentions the block (S3).
  Of `is_valid_ind_app` the recursor builder asks the head and the indices, not the levels and parameters: these are uniform since C1, and the builder also runs at a later use's own levels, where the comparison would be wrong (guard: the case `after.list-at-renamed`).
  **A safe block runs exactly the code that it runs today:** its verdicts, recursors and fuel cannot move, so neither the verdict version nor the seeds change.
- **I4 All or nothing.** ADR 0015's decision 11 keeps the names of a safe block whose recorded recursors alone differ (`lf-env-added!`), and *such slots are usable by every check, whatever the mode*. **A marked block never gets that state:** any difference refuses it whole. The publisher tests it again: a marked block that claims it is a fault, invalid.
- **I5 Its recursors must all be there,** exactly those that the check generates, the auxiliary ones (`T.rec_1`, ...) too, each once. For a safe block a missing recursor is made when it is asked for, and its name is held (decisions 9 and 12), by look-ups that know accepted types alone. A marked block without one of its recursors is invalid; our writers always write them.
  The check compares the numbers after B3 has found each recorded recursor among the generated ones (their names differ from each other by B0), and the publisher compares them again, with the number of auxiliary types in the block's recipe.
- **I6 The slots.** As R1: after its full re-check the publisher marks every member's slot unsafe, reading each member's own safety in the input; the outcome is `rejected` with the class, never `ok`. The shapes stay with the slots.
- **I7 Use** is R3 and R4 without a change: every query, a deciding one or one made aside (iota, K, eta for structures, projections, the look for nested occurrences), finds the slots by the same word, `lf-slot-usable?`, in mode unsafe alone; to any other check the constants are absent, and their names are taken. During the block's own check its types are shown to its constructors as a safe block's are.
- **I8 Not repeated:** Lean's check of its own recursors (829-866) is not run, as for safe blocks (ADR 0015, G4). The argument does not use positivity: each hypothesis of a minor premise and the value that the rule gives for it are made from the same field and the same binders. A field without a hypothesis has neither.
- **I9 The bridge** builds the block's recursors as for a safe one, with the test of I3, and its audit is asked in mode unsafe. Where it cannot follow Lean's reduction it says "not supported", as today.
- **I10 Imported unsafe types** (ADR 0027 U7 falls): asked for by a marked constant only (U1). The unit is the whole block with its recursors, the mark on its line; every member must be unsafe, else the import is malformed. It counts as taken only when all its slots are relaxed (U3); any other ending refuses the import.
- **I11 Imported `mutual` definitions** (ADR 0027 U2 as it was reviewed): the unit is the group that the definition's `all` list names, in that order, with the marks `more` and `last`; the kernel then applies add_mutual's rules (R6, R7). The list is taken only when every definition that it names is a marked definition of the import *with the same list*; so two groups never overlap and the order of asking cannot matter.
  A list that does not name its owner is a group of the owner alone, as now. Any other list is malformed, status 4. The file is not believed in this: another grouping can give a refusal or a relaxed slot, never `ok`.
  Where a file's code runs over imports that are *assumed* ([ADR 0024](0024-two-checks-of-a-module-file.md): the first check of a file with a `module` header, lists, `--final`, kept proofs, `warm`), the group is audited as this one unit too, each member; its slots are relaxed, and no verdict rests on them. (Added 2026-12-30: until then only the first member was audited there, and a right file was refused as malformed.)
- **I12 Snapshots** still hold no relaxed slot (R13): writing one with a marked block is refused, by a test of the mark of its own.
- **I13 The report** is unchanged: `State: relaxed (unsafe); proves nothing`, for the type, its constructors and its recursors, counted apart.

### Why no safe verdict can change

The induction of "Consequences" has to hold for blocks too. A safe check finds a slot by `lf-slot-usable?` only: accepted, relaxed with a class its mode allows, or *added*. A marked block's slots are never accepted (I6) and never added (I4), so to a safe check they are absent; I5 closes the one way by which a type is reached without a slot of its name.
The three differences of I3 are asked only of a marked block, so nothing is argued about safe ones: the code that they run is the same.

### Words, size, tests

| File | Change | Lines, estimated |
|---|---|---|
| core/input.fs, import/stage-records.fs, feed.fs, lean-records.fs, ndjson-emit.fs | the mark on a block's line and in its header | +25 |
| kernel/environment.fs, env-publish.fs | the mode; the re-check of a marked span; no `added` | +20 |
| kernel/inductive-block.fs, check-block.fs, inductive-recursor.fs | the audit's branch, positivity, the test of a field's indices | +20 |
| bridge/export.fs, inductive.fs, add-decl.fs | the mark; the recursive field; the mode of the audit | +20 -10 |
| bridge/closure.fs, session.fs | I10, I11 | +35 -12 |

About 120 lines new, 65 of them on the kernel's side; tests about 350. No general helper is needed: `lf-blk-indices-free?` of check-block.fs has the test of I3 and is used where it is, or moved down to the module both need.

- *Pass, beside pinned Lean, the recursor's type and rules equal:* each accepted case above; parameters, indices, a `mutual` block, nested in a safe type and in an unsafe one, `Prop` with K; the four files, with `--compare` and `-o`.
- *Refused:* each refused case above; every use of an unsafe type, constructor, recursor, projection and `match` in a safe theorem, definition, opaque constant, type, `example` and `partial` definition; its names declared again, `T.rec` too.
- *The kernel's line alone,* the bridge's refusals out of the way: a safe step over a marked block, by each query of I7; a marked block with a wrong recursor, then a safe step that names its type (I4); one without a recursor, then `T.rec` (I5).
- *Malformed:* the mark on a safe and on a mixed block, `more`, a mark with another value; `all` lists that overlap, name nobody, a safe member, a theorem, one name twice; an import whose block has a safe constructor.
- *State, order, resources:* imported types and groups in both orders of asking, in a list, with `--separate`; the session goes on after a refused one; fuel and memory out during a marked block; an unsafe definition that never ends in a constructor's type.
- *The oracle* of ADR 0027 (no `ok` slot rests on a relaxed one) after each.
- **Planted faults:** positivity left out for a safe block; the reduction of a field that does not mention the block left out (S6); the index test left out; a marked block written to a snapshot; the auxiliary recursors not counted (check and publisher); `added` allowed for a marked block (check and publisher, one each); a missing recursor let through; the class read from the first member only; the mark lost in the text, in the direct form, on an import; a block's mode 0; `lf-ind-usable?` true for relaxed slots; a group cut to one, or its order changed; an overlapping list taken.

**Cases beside pinned Lean, measured in the trust review** (unsafe blocks; each a test):

| Case | Lean |
|---|---|
| a field's type is `Nat.rec .. (Nat.pow 1 4294967296)`, the same with `Nat.shiftLeft`, through a definition, with a recursive field beside it, and behind a binder `Nat → ..` | refused, "the kernel refused to evaluate" |
| `mk : (List S → Nat) → S`; `mk : ((List S → Nat) → Nat) → S` | accepted, `motive_2 : List S`, the field without a hypothesis (safe: refused) |
| `mk : List (List S → Nat) → S` | accepted, three motives |
| `J.mk : (J a → a) → J a` unsafe, `K.mk : J K → K` | accepted; the auxiliary type's field `J K → K` has a hypothesis |
| `JN (a : Type) (n : Nat)`, `K1.mk : (n : Nat) → JN K1 n → K1` | refused: parameters cannot contain local variables |
| an unsafe type named `Quot` after the quotient; two constructors of one name; a safe `K2.rec_1` after an unsafe nested `K2` | refused, already declared |

### Rejected alternatives

- **Read `isUnsafe` alone, without a mark.** Files of lean4export would then change their answers (R11).
- **Positivity as a warning, or asked anyway.** Not Lean's rule; the first changes the reports of safe blocks, the second refuses what Lean accepts.
- **Check only the type of an imported marked constant** (OWN_BUILD section 2 of 2026-12-22). Already rejected by ADR 0027: a declaration would rest on what nobody checked.
- **Leave I10 and I11 out,** as no file of the libraries needs them for its own check. Then slice 3b's library process could not check 652 constants from a module file; and a user's file that imports such a type stays refused.

### Not found out

- *Answered on 2026-12-30:* what stood behind the refusal in each of the four files. Nothing: with the amendment built, all four have status 0 and the bytes of Lean's module files (`Lean/LibrarySuggestions/Basic` once `interpreter.prefer_native=false` was supported too, plan 9.4.9k, no matter of the kernel).
- *Found while building:* pinned Lean refuses a **safe** block too when a field `Nat → X` ends in an `X` that whnf refuses (`Nat.pow` by 2^32 and more), since `is_rec_argument` reduces every field to its end. LeanForth's positivity check of a safe block stops at the first type that does not mention the block, and accepts it. This is older than the amendment and not unsound (the field's type was inferred); to repair it would change the fuel of safe blocks and the verdict version, so it is a plan row of its own ([9.4.9zzzk](../project/PLAN_DRAFT.md)).
- `example`s and helpers that Lean drops are in no module file, so the counts above do not have them.
