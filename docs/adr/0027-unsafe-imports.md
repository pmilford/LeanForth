# ADR 0027: the imported `unsafe` and `partial` constants that a file's own unsafe code uses are checked too

Approval status: accepted 2026-12-24, gate: import (which constants of the imports are checked, and when a file with unsafe code ends with status 0), [OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md) section "Imported `unsafe` and `partial` constants that unsafe code uses (2026-12-24)"; built 2026-12-25 on branch tr-unsafe-build ("As built" below), merged 2026-12-25 with tr-next2

It extends [ADR 0023](0023-relaxed-mode.md) (the relaxed mode; R1 to R13 below are its rules) from a file's own declarations to its imports. It builds on
[ADR 0024](0024-two-checks-of-a-module-file.md), [ADR 0025](0025-library-checked-once.md) and [ADR 0026](0026-trusting-the-imports-of-a-module-file.md).
**No file of `src/kernel`, `src/core` or `src/import` changes.** A summary in plain words is at the end.

Words: a constant is *marked* when it is unsafe or partial (`left-out?` of closure.fs). A *relaxed slot* is a kernel slot whose declaration passed Lean's
relaxed check (R1): its outcome is `rejected`, never `ok`, and it has a class, unsafe or partial.

## Context

M = measured 2026-12-24 for this record, R = read in the source. Lean is 4.35.0, files of `src/kernel/`.

### Lean's rule (R)

One test bars marked constants: `infer_constant`, type_checker.cpp:109-117. It compares the constant with the mode of the check, and is asked only when a term
is *checked* (`infer_only` false), not in unfolding or comparing. An unsafe constant of any kind needs mode unsafe; a partial definition needs mode partial or unsafe.

| Declaration | Lean's mode for it | LeanForth's kernel today |
|---|---|---|
| unsafe definition, alone or `mutual` | unsafe; types first, then the values with the own names known (environment.cpp:163-179, 225-269) | the same (check-mutual.fs) |
| partial definitions given as `mutual`, also one alone (what Lean's elaborator does) | partial, in the same two phases (:225-269) | the same |
| a partial definition given alone | safe (:181) | the same |
| unsafe axiom (`lcProof`) | unsafe; its type only (:156) | the same |
| unsafe opaque (`ptrAddrUnsafe`) | **safe** (:215): it may use no marked constant, but is one itself | the same |
| `partial def f` of a source file | `f` is a *safe* opaque constant; the marked one is its helper `f._unsafe_rec` | the same |
| unsafe inductive type | unsafe, without the test of positivity (inductive.cpp:214, 486); its constructors and recursors are unsafe too (:515, 817) | unsupported |

The questions of Lean's code (`Lean.Kernel.check`, `whnf`, `isDefEq`) are asked in mode safe (library/elab_environment.cpp; type_checker.h:125-128).

So the kernel has every rule that is needed. What is missing is in the bridge: closure.fs refuses each marked constant (`withheld`), and add-decl.fs says "not supported yet".

### What needs it (M, pinned Lean over all 10,976 modules that `Mathlib` imports)

- 4,762 constants are marked. No safe constant uses one. No unsafe opaque uses one.
- Of Mathlib's 8,625 modules, 384 have a marked declaration and **37 use an imported marked constant** in one. They name 14; with what those use it is **20: 16 unsafe definitions, 3 unsafe
  opaque constants, 1 unsafe axiom**. None is partial, none in a group of two, **none an unsafe inductive type**. (The survey's part of 1,043 files stopped at 11.) An `example`, or a
  helper that Lean drops again, is in no module file, so it is not counted.
- To check the 20, only 120 constants are needed that no safe constant of Mathlib needs, the 20 among them.
- A module file does not say how a group was given. The definition's `all` list does: 713 marked definitions are in groups of two or more, each list the group exactly; 19 lists (helpers `X.rec._@...` of `compile_inductive%`)
  name an inductive type and not the definition. With rule U2 below, **Lean's own kernel accepts all 4,232 marked units** of the 10,976 modules when they are given to it again under other names.
- LeanForth's kernel took a file with copies of the shapes needed (an axiom like `lcProof`, `Quot.unquot`, `ptrAddrUnsafe`, `unsafeCast`, a mutual group, a partial helper, a user of all): status 0, 11 relaxed. The 20 themselves were not run.

## The invariant, and its one place

> **No accepted slot ever rests on a relaxed one**: neither as a dependency nor as the answer of a look-up by name. So no safe declaration, no theorem and no list of axioms does.

- **The place is the kernel's look-up: `lf-slot-usable?` (src/kernel/environment.fs).** Every constant that a check uses is found by it. A relaxed slot is usable only when `lf-mode-sees?` allows its class in the mode of the check; to any other
  check the name is absent, and the declaration is rejected (R3). The mode is computed from the declaration being checked (`lf-decl-mode`, R2); no caller can give it.
- **The publisher asks again** before a slot becomes `ok`: `lf-recheck-mode?` (env-publish.fs) computes the mode anew and tests each dependency and each look-up (R5).
- **Why it holds for every route.** Take the slots in order. A slot is `ok` only when its declaration is safe (the publisher writes any other as relaxed, `lf-member-class`), so its mode was safe; what it used was then `ok`, or a block that Lean's kernel holds though ours rejects its record (ADR 0015, decision 11), whose members are safe and were checked in mode safe too. The argument mentions neither who made a slot nor when.

| Route | Why it changes nothing |
|---|---|
| any order of constants or files; `--all`; a copy of the library process | the class is a field of the kernel's slot. A copy (`fork`) has the slot itself; a file takes over whole steps (taken.fs) and the kernel admits their set anew (rule (iv), each look-up in the slot's own mode, R10) |
| `--separate`, one file alone | the same words in a new process |
| the two checks of a `module` file | two sessions, each with its own slots; each asks. An import comes with its mark in both (U5) |
| `--trust-imports` | the slots of the first check, same kernel. A hidden marked constant is there an *unsafe* axiom (U5) |
| `Lean.Kernel.check`, `whnf`, `isDefEq` | a question is a step in mode safe that always ends rejected; one that names a marked constant is answered before the kernel, as today, and brings none into the session |
| `addDeclCore` from a file's code | the ordinary add |
| a list of axioms | made of dependencies of an `ok` slot |

- **Newly trusted: no line of the kernel.** Kernel code that until now met only a file's own relaxed slots now meets imported ones too, in a session that lasts for many files. In the bridge, on the trust boundary: the step's test in U3 (about 6 lines) and the mark in U5 (2 lines).
  If U3 is wrong, a refused import could be told as relaxed, which claims nothing; it cannot make a slot `ok`.
- **The bridge's own refusals (U1, the audit of add-decl.fs) are not relied on.** They give Lean's words. Tests go round them, so that the kernel's line itself is seen to refuse.

## Decision

- **U1 When a marked import is checked:** only when something marked asks for it: a marked declaration of the file, or a marked import being checked. The closure knows who asks (`cl-asks`, kept over each constant's dump; safe unless said otherwise). When a *safe* constant of an import names
  a marked one, the import is wrong and is refused as today: malformed, status 4. This is asked also of a marked constant that has a slot already (`held?` skips those today), so that the answer does not depend on the order.
  `check --olean` and the export writer ask for safe constants only: nothing changes there, and no switch is needed.
- **U2 How it is given to the kernel:** as Lean's elaborator gives a file's own. An axiom or opaque constant: alone. A definition: as a `mutual` group of the definitions that its `all` list names, in that order, or of itself when the list does not name it. Each member must be a marked definition found under its name,
  else the import is malformed. The kernel then applies add_mutual's rules (R7). The export lines have the group record of R11. The module file is not believed in this: another grouping gives a refusal or a relaxed slot, never `ok`.
  A partial definition that was given alone is so checked by the looser rule, as ADR 0023 already accepts.
- **U3 One step, once.** It is a library step like any other: checked at the first need, over the library's slots alone, with the library's fuel, never twice in a session. With `--all` the library process does it when a file's built module shows the need (`library-plan`); the files take the slot over.
  A step counts as taken when all its slots are `ok` and the unit is safe, **or all are relaxed (`kss-relaxed?`) and the unit is marked**, with as many lines and slots as it has members. Anything else is a refusal of the import, with its outcome.
- **U4 What is in the slot:** type, value, dependencies, look-ups, class. The value unfolds for a check that may use it, as in Lean. `ks-accepted#` counts slots that are `ok`, so it never counts these.
- **U5 The mark travels with the constant.** Every place that copies one keeps it: the export line, the group record, the slot, and `as-axiom` (recheck.fs), which today makes a **safe** axiom of a hidden constant that a visible body names. It must make an unsafe axiom of a marked one, as Lean's `addDecl` does (AddDecl.lean).
  Two consequences, both refusals. A wrong import, whose safe visible body names a hidden marked constant, is refused in the first check too, with the true reason and status 4 as in the second (before: 4 by default, by the second check; 2 with `--trust-imports`, "not in the finished file"; both run by the review). And a visible *partial* body over a hidden *partial* one is LeanForth's limit there, status 2; none of the 10,976 modules has one (measured 2026-12-24).
  A marked constant is never believed as a hidden proof, whatever its axiom says (`hides-proof?`, review D1). This much of U5 is built by itself, on branch `tr-mark`.
- **U6 In the checking copy of `--all`** a unit's names are asked for as if a marked one asked (`handed-needs`). Whether a unit is safe is there the word of another process, so the kernel alone decides: a safe unit over a marked import is rejected.
- **U7 (taken back by [Amendment 1 of ADR 0023](0023-relaxed-mode.md#amendment-1-unsafe-inductive-types-and-imported-mutual-groups), 2026-12-30, which checks them) Not in this batch: unsafe inductive types,** own or imported. An imported one is refused as "unsafe inductive types are not supported yet", status 2 (since 2026-12-25 also where the type stands in the declaration's own type or in a `match`: plan 9.4.9zzb). No file of Mathlib reaches one (M); eight exist in the 10,976 modules (Aesop 3, Batteries 1, Lean 4). They need a change of the kernel's block check.
- **U8 The report.** A file's own marked declaration is told as now: `NAME: relaxed (unsafe); proves nothing`. Status 0 when nothing else is wrong. The count of imports says how many are marked:
  `imported constants: 1192 reached and checked in this run, 3 of them unsafe or partial (relaxed: they prove nothing); the other ...`. In JSON the new optional `importedRelaxed`, how many of `importedChecked`; left out when 0, so other reports stay as they are, byte for byte.
  A marked import that the kernel refuses: `it uses the imported 'X', which LeanForth's kernel rejected`, status 1, or its limit, 3.
  Before it says `accepted` of a declaration, the report looks at the slots that it reaches, which it walks anyway: a relaxed one among them is an internal fault, status 5. This can only take a verdict away.
- **U9 `--compare`** stays: the file's own constants beside Lean's, the marked ones counted apart. Imported constants are not compared there.

## Words, size, tests

**Exist and are used as they are:** the kernel's relaxed check, sets and `kss-relaxed?`, `kss-set-grow`; `alone-mark`, `member-mark`, `bx-marks!`; `left-out?`, `val-all`, `of-kind`, `met!`, `all-written`; `during-imported`; `library#`. No new general helper is needed, so nothing new belongs in `src/lib`.

| File | Change | Lines, estimated |
|---|---|---|
| closure.fs | who asks (`cl-asks`); `held?` and `(dump)` with it; a marked definition's group as one unit; unsafe types refused | +28 |
| export.fs | `bx-group ( vals -- )`: a group's lines with their marks | +6 |
| session.fs | the marks on a library step's lines; U3's test in place of `one-line`; `ks-need-for ( e marked? -- )`, with `ks-need` as `false ks-need-for` | +16 |
| add-decl.fs | `needs-exc` says who asks; `left-out-exc` and the four words before it go | +3 -24 |
| recheck.fs, units-check.fs | `term-needs` and `handed-needs` say who asks; the mark in `as-axiom` | +6 |
| cli/elab.fs, its schema | U8 | +14 |

About 75 lines new, 25 gone, none in the kernel; tests about 150. One slice. It ends in `bin/leanforth elab --compare ... Mathlib/Data/Quot.lean` with status 0. In the same branch: ELAB.md, BRIDGE.md, LANGUAGE_REFERENCE.md, the schema.

**Tests by class**
- *Pass:* `Quot.unquot` over `lcProof`; an opaque; a chain of three; a group of two and of one; a partial helper used by a partial and by an unsafe declaration; a list that does not name its definition. Corpus cases `unsafe-cast` and "imported unsafe constant" go from status 2 to 0.
- *Refused, each beside pinned Lean:* a theorem, definition, opaque, type and `example` over an imported unsafe and an imported partial constant; a partial declaration over an unsafe import; an unsafe opaque that names a marked import; a marked import with a wrong value or type.
- *The kernel's line alone:* the bridge told that a marked one asks, and a safe import, a safe unit of a hand-over and a safe step given: rejected with `uses-unsafe` or `uses-partial`, by each route of the table above.
- *Order:* a safe import that names a marked one, before and after that one has a slot: the same answer. The files of a run in both orders. `--all` and `--separate` give equal reports.
- *State:* `kss-set-grow` with relaxed slots and groups (no test of it was found); after a refused marked import the session goes on; a waiting copy; fuel out (status 3).
- *An oracle over a whole session:* no `ok` slot has a relaxed one among its dependencies or look-ups; run at the end of each test that has marked imports.
- *Malformed:* an `all` list with a name nobody has, a safe member, a theorem, a name twice, members of different classes; a cycle through two units.
- *Real input:* the 37 files, each `--compare`, by both ways; the 100 files of the survey of 2026-12-22 with reports equal to before.

**Planted faults**, each to be found by a test: the mark lost on the import's line, on the group record, in `as-axiom`, in the hand-over's lines; a relaxed step taken for a safe unit; a refused marked step taken as relaxed; only the first member of a group asked; the group cut to one; who asks not put back after a dump; `held?` without it;
`lf-slot-usable?` true for every relaxed slot (with the bridge's refusals out of the way, by each route); the publisher's look-ups not read; relaxed imports counted as accepted; the report's own test left out; `importedRelaxed` wrong. ADR 0023's faults of the kernel stay.

**Attack cases** (module files on private copies): `lcProof` marked safe in a module file (a safe axiom then: NOT PROVED, by its name); a theorem `False` whose proof names `lcProof`, in an import, before and after the honest use; `False` through an exposed body over a hidden `unsafe` one, also with `--trust-imports`; two modules with one name, safe in one and
unsafe in the other, in one run; a hand-over that calls its unsafe unit safe, and a theorem with a group record; Lean code that changes the mark of an import's object, or adds `lcProof` again as safe; a question about a term with `lcProof` before and after it has a slot; an instance found by a safe file that an unsafe import declares.

## Rejected alternatives

- **Take a marked import by its type, unchecked.** Smaller, but ADR 0023 rejected it: a relaxed declaration would rest on what nobody checked.
- **Let the closure refuse nothing, and leave the wrong imports to the kernel too.** Simpler by a few lines, but `check --olean` and the export writer would need a switch, and the status of a malformed library would change. The tests reach the kernel's line in another way.
- **A session of its own for marked imports.** Then nothing marked is ever beside a safe slot, but the constants that both need are checked twice, and a file's own unsafe declarations stand beside safe ones already.
- **A second flag "library, unsafe" outside the kernel.** Two places for one invariant.

## Not found out

- Whether each of the 37 files ends with status 0: nothing was built, and another gap may stand behind this one. The Physlib file of the brief was not looked at.
- What the closures of `Lean.Environment.evalConstCheck` and `Lean.Elab.Term.evalTerm` cost for one file alone. The number of constants is small beside the file's others (above); the seconds were not measured.
- How many `example`s and dropped helpers of Mathlib use a marked import.

## As built (2026-12-25)

Where this section and the design differ, this section counts. It has the findings of the design review (D1 to D7).
- **U2, smaller (D3, D4), until Amendment 1 of ADR 0023 (I11), which builds U2 as it was reviewed, the lists compared:** an imported marked definition is a mutual group of itself. One whose `all` list names it and others is refused as not supported, status 2; none of the 20 units of Mathlib is one. So `bx-group` was not
  needed, and overlapping lists cannot depend on an order.
- **U1:** the closure's field is `cl-asking`; `ks-need-for` sets it at each start, so a check that threw leaves nothing (D5). A refusal by the kernel is no longer told as "a safe constant uses it" (`cl-withheld?` asks for the closure's own reason).
- **U3:** `taken-as`, `relaxed-only` and `relaxed-run?` (session.fs), 6 lines: the part outside the kernel where a mistake could call an import checked that was not.
- **Files:** LANGUAGE_REFERENCE.md, named above, is not changed: it has nothing about these constants.
- **D6:** `libraryConstants` of `--all` counts accepted constants alone; `importedChecked` counts the relaxed ones too, and the schema says so.
- **Limit:** when the kernel refuses a file's own unsafe declaration over a marked import, Lean's exception names the two types and ours can lack them: told, status 2.
- **Endless:** an imported unsafe definition may unfold to itself for ever. Its check ends when its fuel does, status 3, and no slot is made. Run once by hand (under 4 minutes, so no test of the suite; that was with a limit of 100,000,000 steps: since 2026-12-25 it is 1,000,000,000, and the same run can take ten times as long, not measured); the steps are tested one by one.
- **Real files (2026-12-25), each run alone:** Mathlib's Data/Quot, Tactic/Trace, Tactic/SuccessIfFailWithMsg, Tactic/GCongr/ForwardAttr, Data/Multiset/Sort and Tactic/Linarith/Frontend end with status 0, all constants Lean's (`--compare`), with 1 to 6 marked imports each. The other files of the survey that name one, and Physlib's, are not run yet.
- Tests: tests/bridge/unsafe-imports.fs, cases in recheck-cases.fs, units.fs, closure.fs, tests/cli/elab.fs, tests/elab. Planted faults: tests/mutants/faults.d/unsafe-imports.toml.

## For the owner, in plain words

1. **What changes for you.** Some files contain `unsafe` helper code, for the compiler or for printing values, that uses Lean's own `unsafe` helpers. Today `elab` says "not supported yet", status 2. After this it checks those helpers as Lean does, and the file can end with status 0. In Mathlib 37 of 8,625 files have this.
2. **What it does not claim.** Such code proves nothing, in Lean and here. The report goes on to say `relaxed (unsafe); proves nothing`, and counts these helpers apart.
3. **The guard.** A theorem can never use one: the kernel's look-up does not show it to an ordinary check, and the kernel asks again before it accepts. Both exist since the relaxed mode that you approved on 2026-12-21.
4. **Newly trusted:** no line of the kernel; about 8 lines around it, where a mistake could wrongly call a helper checked, but not make a theorem accepted.
5. **Risk 1:** the mark `unsafe` gets lost on the way. If `lcProof`, which "proves" anything, were taken for an ordinary axiom, theorems over it would show NOT PROVED with its name. Most of the tests are for this. One such place was found and is repaired.
6. **Risk 2:** another gap may show in some of the 37 files once this one is closed.
7. **Left out:** `unsafe inductive` types; no Mathlib file needs them.
8. **Recommendation: yes, build it,** after the independent review; the merge is asked separately, with the results of the 37 files.
