# ADR 0037: `init_quot`: the quotient of an environment that starts empty

Approval status: accepted 2026-12-30, gate: kernel (what the session takes from a file), [OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md) section "Batch five: the index beside the seeds, two warm processes, `init_quot`, the new spellings (2026-12-30)": the merge once the tests of the batch are clean; slice 3a of [OWN_BUILD](../design/OWN_BUILD.md), plan 9.4.9e; the text had an independent AI trust review on 2026-12-30 (no high finding, its three medium and nine low ones are worked in here and in the amendment)

It goes on from [ADR 0015](0015-inductive-types.md) section 6 (Q1, Q2: the kernel's quotient) and [ADR 0012](0012-checked-environment.md) (the session). **No file of `src/kernel`, `src/core` or `src/import` changes for it.**
The unsafe inductive types and the imported `mutual` groups of the same slice are [Amendment 1 of ADR 0023](0023-relaxed-mode.md#amendment-1-unsafe-inductive-types-and-imported-mutual-groups).

M = measured on 2026-12-30 with pinned Lean 4.35.0 or today's `elab`, R = read in Lean's source. C++ files are of `src/kernel/`, Lean files of `src/lean/Lean/`.

## Summary in plain words

`Init/Prelude.lean`, the first file of Lean's library, imports nothing. At line 450 it says `init_quot`, and Lean's kernel then adds four constants that it makes itself: `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`.
LeanForth's kernel has had the same four constants and their rule since 2026-11-05, for files that it reads, and it has them in the base of every session over a file that imports `Init`. Only the way from the command `init_quot` to the kernel is missing: our bridge refuses it.
This record builds that way. The kernel checks each of the four as it does today, and what Lean refuses is refused with Lean's words.

## Context: Lean's rules (R)

| | Rule | Where |
|---|---|---|
| L1 | The declaration `quotDecl` has no data. When the environment's flag `quotInit` is set, it changes nothing and is accepted | quot.cpp:48-49 |
| L2 | `Eq` must exist, else `unknownConstant 'Eq'` | quot.cpp:20, environment.cpp:78-85 |
| L3 | `Eq` is an inductive type with one universe parameter and one constructor | quot.cpp:21-26 |
| L4 | `Eq`'s type is `{α : Sort u} → α → α → Prop`, `u` its own parameter, compared with `==` (binder names and kinds do not count, metadata does) | quot.cpp:27-35 |
| L5 | Its constructor, whatever its name, has the type `{α : Sort u} → (a : α) → @Eq.{u} α a a`, by the same `==` | quot.cpp:36-44 |
| L6 | Then none of `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` may be declared, asked in this order | quot.cpp:53-56 |
| L7 | The four are added with types built there, not checked again, all four at once, and the flag is set | quot.cpp:57-103 |
| L8 | `Quot.lift` and `Quot.ind` reduce only when the flag is set, and are then found by their names alone | type_checker.cpp:394-398, quot.h:39-66 |
| L9 | An environment made by an import has the flag set exactly when the import list is not empty: "We assume `Init.Prelude` initializes quotient module" | Environment.lean:2366 |
| L10 | The command is `addDecl Declaration.quotDecl`; the declaration has no asynchronous form | Elab/BuiltinCommand.lean:286-287, AddDecl.lean `addDeclCore` |

What pinned Lean does in the cases that the rules leave to read (M; the inputs are in `.claude/work/own/lean-quot/` and become corpus cases):

| Case | Lean |
|---|---|
| no `Eq` (with or without an own `Quot`) | `unknown constant 'Eq'` |
| `axiom Eq` of the right type | "environment does not have 'Eq' type" |
| two constructors; `Type u` for `Sort u`; `refl (a b : α) : Eq a b` | "unexpected number of constructors …"; "'Eq' has an expected type"; "unexpected type for 'Eq' type constructor" |
| `(β : Sort u) → β → β → Prop` with explicit `β`, its constructor named `rfl'` | accepted |
| `unsafe inductive Eq` of the right form | `init_quot` accepted; an ordinary declaration that names `Eq` itself is refused, one that names only `Quot.lift` is not |
| `init_quot` twice | the kernel accepts the second; Lean's own `Environment` code prints a PANIC line ("duplicate normalized declaration name Quot"), status 0 |
| own `Quot` or own `Quot.lift` before it | "constant has already been declared 'Quot'" ('Quot.lift') |
| `axiom Quot.ind` after it | "`Quot.ind` has already been declared" |
| `import A`, where no import ever said `init_quot` | L9: `init_quot` is accepted and adds nothing (PANIC lines, `Quot` stays unknown) |
| the same, and the file declares its own `Quot`, `Quot.mk`, `Quot.lift` | L8 and L9 together: Lean's rule for the quotient is applied to the file's own constants, and **`theorem bad : False` is accepted** by `addDecl`, and by `leanchecker` without `--fresh` ("Lean's assumption", below) |

## What LeanForth has (R)

- **The kernel** (`src/kernel/quot.fs`, `environment.fs`): a quotient record is accepted when its name is one of the four, none of the four is taken (L6), `Eq` has the form of L3 to L5, and its type is Lean's, which the kernel builds itself; another type is accepted with a warning and then *used with Lean's type*.
  A later record asks only for its own name. The rule of L8 applies only to a constant that the check's environment holds *as a quotient record*.
- **The session** (`env-session.fs`) takes quotient records as steps, "Quot first". The question "is the quotient there" is a recorded look-up (`lf-look-quot`), so rule (iv) of the visible sets asks it again. Measured on 2026-12-22 with `kss-add` alone: `Eq`, the four, and a theorem by `Quot.lift`'s reduction, seven steps, seven times `ok`.
- **The bridge** refuses `quotDecl` (`kind-exc`, add-decl.fs), and refuses the four as library steps when the session's base lacks them (`no-quot`, session.fs, whose two comments "a session takes no quotient record" are wrong).

## Decision

- **Q1 The way in.** `quotDecl` becomes four quotient records, `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` in this order, each one ordinary step of the session (`kss-add`) and each checked by the kernel's existing steps for such a record. The first is checked over the slots visible to the call, each later one over these and the earlier of the four (`kss-set-grow`).
  The four `ConstantInfo`s are built by the bridge as quot.cpp:57-101 builds them, binder names and kinds included, since they go into Lean's map and into module files. The bridge is not believed: the kernel compares each type with its own.
- **Q2 All four or none.** They are inserted into Lean's map, and the flag is set by Lean's own `markQuotInit`, only when each of the four steps ended `ok` (never relaxed, which the session asks for itself although the kernel checks these four in the safe mode alone), wrote one record, has one slot of the right name, and has *no warning* (a warning means another type than Lean's). After any other ending nothing is inserted: the slots that did pass get no owner and are in no later set, as a failed branch's are.
- **Q3 Lean's order and words.** Before the kernel is asked, the bridge goes through L1 to L6 in Lean's order on Lean's own objects and answers with Lean's exceptions. Between L6 and the kernel it asks one thing more, for Q5: whether `Eq` is unsafe (its constructor is then too). This audit can only refuse. It is also where metadata in `Eq`'s type is seen (L4), which the kernel's lines do not carry.
- **Q4 A second `init_quot`.** When the call's Environment has the flag (`isQuotInit`), the answer is that Environment, unchanged. The kernel is not asked, nothing is inserted, and the report counts nothing. The flag is a claim of Lean's code, and a false one does no harm: set without cause it adds nothing; unset without cause, the kernel finds the four names taken.
- **Q5 `Eq` missing or another `Eq`:** refused as in Lean, status 1. An `Eq` that is *unsafe* is a relaxed slot, which a safe check never sees: "not supported", status 2, where Lean accepts. That answer is the audit's (Q3): the kernel's step would end `rejected`, which the bridge would tell as a wrong declaration, status 1. It is on the refusing side, and only a file with its own prelude can have it. A file that imports such a module and uses the quotient gets the same answer, and so does `check --olean` of the module: it is no fault of the import.
- **Q6 A `Quot` that someone declares:** before `init_quot` it is an ordinary constant, without any rule of the quotient, and `init_quot` is then refused (L6). After it the four names are taken, by the kernel's own test and not only by Lean's.
- **Q7 The rule needs the kernel's own four constants** (unchanged since 2026-11-05). LeanForth does not take over L9's assumption. See the next section.
- **Q8 As library steps.** `no-quot` refuses only where the Environment's own base was refused before. In a session that was opened before any `Eq` was there, the four are library steps after `Eq`, in the order of the closure, and grow the library's set like any other; a warning refuses the unit (`unwarned?`, as today).
  **They are never assumed:** in a session that believes its imports (`--trust-imports`, the first pass over a file with a `module` header, a file whose declarations another process checks) a library step is judged by an audit alone, which tests of a quotient record neither the names nor `Eq` nor the type, and so never warns. So the four, and the unit of `Eq`, get the kernel's full check in every session (`assumed-unit?`): no session has an `Eq` that was only assumed, so the four never rest on one.
  So one library process can start before `Init.Prelude` (OWN_BUILD slice 3b). A session over an Environment that has them opens with the base of five as today. `ks-own-base?` keeps its meaning: "opened without the quotient".
- **Q9 The second check, and lists.** `Init/Prelude.lean` has the `module` header, so it is checked a second time from its finished constants ([ADR 0024](0024-two-checks-of-a-module-file.md)), and in a list its declarations go to another process ([ADR 0025](0025-library-checked-once.md)). There the four are four units of one line, each a step. Each must end `ok` *and without a warning*, there too, since the warning is all that the kernel says of a type that is not Lean's. One that is left out is a constant without a slot, which both ways already report.
- **Q10 The report.** The four are told one by one as accepted, with no axioms, and counted as constants that the kernel accepted. `Quot.sound` is an axiom of its own and is not part of this.

### Why nothing false gets in

1. No rule is added and none is widened: each of the four is accepted by the steps that `check` uses for Init today (ADR 0015 Q1), over a set that rule (i) to (iv) admitted.
2. Reduction uses only a slot that is an accepted quotient record. While one of the four is there, the names cannot be another declaration's in the same set (`lf-env-quot-holding`, asked again by the publisher).
3. A declaration checked *before* `init_quot` keeps its verdict: its look-ups are answered from the slots below it, as in Lean, where the flag was not yet set.
4. Two branches that both say `init_quot` have four slots each; a set holds one slot a name (rule (i)).
5. **Newly on the trust boundary:** Q2's test in session.fs (about 10 lines: four outcomes, four names, no warning). If it is wrong, Lean's map can get a constant whose slot is not accepted. What rests on such a constant is still refused by the kernel, which does not know it.

### Lean's assumption (L9), a difference in both directions

In an environment whose imports never said `init_quot`, Lean's kernel treats *any* constants named `Quot.lift` and `Quot.mk` as its own. With `inductive Quot | mk (a b c : N)` and `def Quot.lift … := N.z` it accepts both `Quot.lift … N.s … (Quot.mk ..) = N.s N.z` and `… = N.z`, and from them `False`, without an axiom (M: `lean-quot/Own.lean`; `leanchecker Own` 0, `leanchecker --fresh Own` 1).
`leanforth check --olean` on that module today: 18 accepted, `viaQuot` rejected (declared type mismatch), and what rests on it. That stays.
The other direction: over the same module, `theorem viaRefl : Quot.lift .. (Quot.mk z z z) = N.z := Eq.refl N.z` is **refused by pinned Lean**, whose rule gives `N.s N.z`, and **accepted by LeanForth** (and by `leanchecker --fresh`): it is true by the file's own definition.
No file of Lean's libraries or Mathlib is in such an environment. All but one reach `Init.Prelude`; `Init/Grind/ToInt.lean` imports nothing and has no `init_quot`, so its own flag is not set (R), but a file that imported only this module would be in it.
AGENTS.md asks for exactly Lean's answers by default; here Lean's own comment states what it relies on, and LeanForth keeps the statement and not the oversight. It is in [BEYOND_LEAN.md](../project/BEYOND_LEAN.md) (BI-37) and in the owner's summary.

## Words, size, tests

**Exist and are used as they are:** `kss-add`, `kss-set-grow`, `kss-set-free`; `bx-quot`, `quot-line`; `stepped`, `unwarned?`, `own-name?`; `cval-new`, `cinfo-new`, the expression builders of `src/bridge/expr.fs`; `text-exc`, `quoting`, `taken`. **To look for before writing:** a word that builds a Lean `Expr` from a statement text, as the kernel's `lf-stmt:` entries do for its own terms; if there is none, the four types are written with the builders. No general helper is expected.

| File | Change | Lines, estimated |
|---|---|---|
| add-decl.fs | `quotDecl`: the audit of Q3, the call of Q1, Q4 | +35 -5 |
| new quot-decl.fs (bridge) | the four `ConstantInfo`s; `Eq`'s two expected types | +45 |
| session.fs | `ks-run-quot`: four steps, one outcome (Q2); `no-quot` (Q8) | +18 -4 |
| recheck.fs, units.fs, units-check.fs | the four as units (Q9) | +10 |

About 110 lines, none in the kernel; tests about 200. It ends in `bin/leanforth elab Init/Prelude.lean -o DIR/Init/Prelude.olean`, status 0.

**Tests by class**
- *Pass:* `Init/Prelude.lean`, all constants Lean's (`--compare`), alone, in a list and with `--separate`; a small prelude with the quotient, a theorem by `Quot.lift`'s and one by `Quot.ind`'s reduction, and one checked before `init_quot`. The four inserted objects equal Lean's field by field, binder names and kinds included.
- *Refused, each beside pinned Lean with its text:* every line of the table of cases above; metadata in `Eq`'s type; `Eq` of a `mutual` block; each of the four names taken, by a constant, a constructor, and a recursor's name.
- *State:* a refused `init_quot`, then a right one after a right `Eq` in another branch; a step made to fail at each of the four places; `init_quot` in a branch that is taken back, then again; twice; the session goes on after each.
- *Library:* a session opened over a prelude module without the quotient, then a module that has it; an import with a false type of `Quot.lift` (refused, as in the base); the same in a session that believes its imports, and there an `Eq` of a wrong shape (Q8).
- *Resources:* fuel and memory out at each of the four steps. *Interfaces:* `--json`, the counts, `Lean.Environment.addDeclCore` with `quotDecl` called by a file's own code, in its own Environment and in one of another import; `warm`, a text with `init_quot` twice in one process, the four shown to `step-shown` as every accepted step is; `--final`, `--no-machine-code`, `--kept` on a small own prelude.
- *Malformed:* a unit text that leaves out one of the four, gives them in another order, or gives one twice; one with a type that is not Lean's (Q9).

**Planted faults:** a step's outcome not read; the warning not asked; the four inserted after three; the earlier steps' slots missing from the next set; the flag not set; the flag believed without the Environment (Q4 for a fresh one); `no-quot` skipped where the base was refused; two of the four swapped; `Eq`'s constructor looked up as `Eq.refl`; the audit's order changed; an unsafe `Eq` not asked for; the four given to the audit of a session that believes its imports; the warning not asked in the second check.

**Attack cases** (private copies): the module of "Lean's assumption" with both of its theorems, as a file and through `importModules` in Lean code; Lean code that sets or clears `quotInit`; an own `Quot.mk` with three arguments declared in one branch and `init_quot` in the other, both offered in one environment; a hand-over that calls another declaration a quotient record.

## Rejected alternatives

- **A second session whose base has the quotient,** opened when `init_quot` comes. All that was checked before would be checked again or be believed.
- **One step with four records.** A step is one declaration or one block, and each of its records is checked over the step's set, which lacks the others. The kernel would have to learn a new kind of block.
- **Take over L9.** It would make LeanForth accept a proof of `False` that Lean accepts by an oversight.
- **Refuse the names `Quot.*` in an environment without the quotient.** Lean accepts them there, and without the rule they are harmless.

## Not found out

- (Found out: the whole of `Init/Prelude.lean` ends with status 0, all constants Lean's; M, 2026-12-30.)
- **Its bytes are not all Lean's:** in that trial four of the five parts are equal, and `.olean.private` is 208 bytes longer, "only sharing": numbers of 2^64 (`USize.size_eq`) are single objects in Lean's memory and several in ours. That is `ShareCommon`, OWN_BUILD section 3, no matter of the kernel; it needs its own small slice before "the same bytes" can be said of this file.
- (Found out: a second `init_quot` prints Lean's PANIC lines; case `quot-twice`.)
