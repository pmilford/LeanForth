# Diagnostics: why a check failed

Status: implemented 2026-11-02 in `src/core/diagnostics.fs`, a first,
minimal form of [plan section 6.7](../project/PLAN_DRAFT.md#67-error-and-diagnostic-reporting).
Untrusted, like the rest of the checker: a diagnostic explains a failure,
it is never part of a verdict.

## What it is

Every check ends with an outcome ([ADR 0008](../adr/0008-outcome-vocabulary.md)):
ok, invalid, exhausted, unknown, rejected, unsupported or full. The outcome
says *what* happened; the diagnostic says *why*: when a check fails, the
place where it failed records

- a **reason code** from the catalogue below (for example 2, *term store
  full*),
- the **site**: the module and word that found the failure, as a counted
  string (for example `terms lf-term-add`),
- **two numbers** whose meaning the code defines (for example the store's
  count and capacity, 64 and 64).

Rules:

- **The first failure wins.** Once a diagnostic is recorded, later failures
  are ignored until the caller clears the record. A failure deep inside a
  check therefore keeps its own, more specific reason: a type inference
  that runs out of room because the term store is full reports *term store
  full at `terms lf-term-add`*, not the inference's own *full*. One
  exception: a rejection rule of ADR 0011 that decides an undecided step
  replaces that step's record with the rule's (codes 55–60), so that a
  *rejected* outcome is always explained by its rule.
- **Clear before, read after.** Call `lf-diag-clear` before a check and read
  the record only after a failed outcome. A record holds whatever failed
  first since it was last cleared, even in an earlier check.
- **It never changes an outcome, a result or fuel.** Recording only writes
  the record, and no check reads it. Evidence below.
- **One record per checker context** (`lib/context.fs`): each task, and
  each context, explains its own failures. A new context starts clear.

## Using it

| Word | Stack effect | Meaning |
| --- | --- | --- |
| `lf-diag-clear` | `( -- )` | Clear the record. |
| `lf-diag-clear?` | `( -- flag )` | True while nothing is recorded. |
| `lf-diag-code@` | `( -- code )` | The reason code, 0 while clear. |
| `lf-diag@` | `( -- n1 n2 site code )` | Everything recorded; `site` is a counted string (0 while clear). |
| `lf-diag.` | `( -- )` | Print it, or `no diagnostic`. |
| `lf-diag-name` | `( code -- c-addr u )` | The printed name of a code. |
| `lf-diag-note` | `( n1 n2 site code -- )` | Record, unless something is recorded already (for sites). |

A check whose result does not fit (Forth, after `require src/main.fs`;
`root` and `id` are the handle of a term whose type needs more nodes than
the term store has left):

```forth
lf-diag-clear
token root id 100000 lf-mixed-infer   \ gives -1 0 6: no type, full
lf-diag.                              \ term store full at terms lf-term-add: 64 64
```

Tests compare codes and numbers, never the printed wording.

## Catalogue

Numbers are stable. Unless the table says otherwise, the two numbers are
what was used and the limit.

| Code | Printed name | Outcome | First number | Second number | Recorded at |
| --- | --- | --- | --- | --- | --- |
| 0 | (no diagnostic) | — | 0 | 0 | — |
| 1 | fuel exhausted | exhausted | fuel left (0; negative if corrupted) | 0 | every walk and recursive pass (see *Sites*), `level-value`, `level-normalize` (level comparison), `mixed-infer`, `mixed-signature-audit` |
| 2 | term store full | full | count | capacity | `terms lf-term-add` |
| 3 | level store full | full | count, or the index a new node would get | capacity | `levels lf-level-add`; `level-substitute lf-lsubst` before it adds a node |
| 4 | name store full | full | count | capacity | `names lf-name-intern` |
| 5 | name bytes full | full | bytes needed | byte capacity | `names lf-name-intern` (a string component) |
| 6 | reference store full | full | count | capacity | `constant-references lf-cref-new` |
| 7 | signature index full | full | count | the room every array holds | `mixed-signature-probe lf-msp` (in `lf-msp-put`): the heap would not grow the index's arrays (no fixed number since plan task 6.2.0; it held 32) |
| 8 | identity serial spent | full | the store's serial | identities needed | the term, level, name and reference stores (1 needed); `level-substitute lf-lsubst` (1, before it adds a node) |
| 9 | work stack full | full | cells pending | capacity | every walk; `level-normalize` (the arguments of a `max` being normalized) |
| 10 | frame limit | full | the frames' stack cells in use | its capacity | a pass whose explicit stack the heap would not grow (plan task 6.2.0): `mixed-shift`, `mixed-instantiate`, `mixed-beta`, `mixed-open`, `mixed-infer`, `level-value`, `level-normalize` (also for is_geq) |
| 11 | depth limit | full | depth | limit | none since plan task 6.2.0 (formerly `level-value` and normalize's level frames); kept so the code's meaning stays fixed |
| 12 | binder context full | full | binders | limit | `constant-term-scope` and `mixed-rebuild lf-rebuild-binary` (a binder depth at the largest cell, `max-n` twice); `mixed-infer` (the binders opened on its scope, the scope's capacity); `local-context lf-lctx-local` (the local context's entries, its capacity: plan task 4.2.2a) |
| 13 | value at cell maximum | full | the value | the amount to add | `level-value` (a successor of `max-n`: value, 1); `mixed-shift` (variable index, shift amount) |
| 14 | heap allocation failed | full | bytes | the `ALLOCATE` ior | reserved: no site in `core/` or `kernel/` allocates; see *Not yet covered* |
| 15 | dependency list full | full | dependencies recorded | the list's room | `environment lf-env-depend` (the check's candidate): the heap would not grow the list (no fixed limit since plan task 6.2.0; it held 16) |
| 16 | dependency pool full | full | dependencies needed (in the pool plus the candidate's) | the pool's capacity | `env-publish lf-env-append`: the heap refused a larger pool, or the pool's identities are spent (the pool grows since plan task 6.2.0; it held at most 65,536) |
| 20 | invalid input: bad argument | invalid | the value | 0 | negative fuel: `mixed-infer`, `level-compare`, `mixed-signature-audit` |
| 21 | invalid input: stale handle | invalid | index | identity | `constant-term-boundary lf-cterm-check`, through which every kernel pass audits its roots |
| 22 | invalid input: malformed graph | invalid | the node being visited (-1 when the walk ended before its first visit) | 0 | every walk, when nothing more specific was recorded; `mixed-infer` (a free variable that the local context does not name) |
| 23 | invalid input: out of scope | invalid | variable index, or parameter ID | binders, or 0 for a parameter | `constant-term-scope` (an unbound variable), `level-scope` (a parameter outside the context), `mixed-infer` (a bound variable beyond the binders open on its scope, which preflight finds first in any input: its index, the binders open) |
| 24 | invalid input: corrupted store | invalid | count | capacity | the four stores, when a store fails its own checks |
| 25 | invalid: environment handle | invalid | the handle's (or snapshot's) environment identity | the slot | `environment lf-env-handle?`; `environment lf-env-accepted` (a dependency or parameter query on a slot the snapshot may not read, or not accepted) |
| 26 | invalid: check started too early | invalid | the same-named slot that is not final | the declaration checked | `environment lf-env-lookup` (also for N2 on the declaration's own name) |
| 27 | invalid: no snapshot | invalid | the context's snapshot identity (0 for none) | the current environment's identity, or 0 | `environment lf-env-snapshot` (no valid current environment for this context's input, or a snapshot of another one) |
| 28 | invalid: publisher re-check failed | invalid | the declaration | the part: 1 dependencies, 2 axiom set, 3 provenance, 4 name (N2, K5, G-P5: a same-named earlier slot not final, not rejected, or skipped; or a corrupted name store), 5 kind, safety, value or parameters, 6 the snapshot (the check began another declaration), 7 a skipped claim on a declaration the input does not mark unsafe or partial (plan task 5.2.7), 8 a claim from a check that found a slot below its declaration not final (it began too early, G-P5; plan task 7.3.1: the parallel scheduler runs such a check again instead) | `env-publish lf-env-hand-over` (parts 1–5, 7, 8), `env-publish lf-env-step` (part 6); a fault in LeanForth |
| 29 | invalid: internal fault | invalid | the declaration | the `THROW` code, or 0 | `env-publish lf-env-step` (a check threw, including -4096 `lf-env-unbalanced` for a check that changed the stack and -4110 `lf-env-refused` for one that called an internal word writing the environment; also `lf-env-thrown` and `lf-env-hand-over-job`, for a job that threw), `env-publish lf-env-hand-over` (the publisher threw; 0: a publication ended without a final slot), `environment lf-env-begin` (0: the context is spent, a check in it threw, G-P6) |
| 30 | undecided: terms or levels differ | unknown | left node or level | right node or level (0 after a walk that is not paired) | `mixed-compare`, `mixed-convert` (the pair being compared), `level-compare` (its two roots); `defeq lf-defeq` (step 8's `reduce_proj_core` where `kernel/iota.fs` is not loaded to give it: the term and the projection leaf; plan task 5.2.2). Since plan task 5.2.2's projection steps (2026-11-10) `whnf lf-whnf` no longer records it: a projection leaf alone is malformed (invalid) |
| 31 | undecided: function type not a Pi | unknown | the function's type node | 0 | `mixed-infer` |
| 32 | undecided: type not a Sort | unknown | the type node | 0 | `mixed-infer` |
| 33 | undecided: no candidate signature | unknown | the constant's name ID | 0 | `mixed-signature-probe lf-msp` (in `lf-msp-specialize`) |
| 34 | undecided: symbolic level | unknown | the level | 0 | `level-value` |
| 35 | undecided: dependency undecided | unknown | the earlier slot (the first of that name) | its outcome | `environment lf-env-lookup` (K5; also for N2) |
| 36 | undecided: Lean's level depends on sharing (K6) | unknown | the `max` or `imax` node of the constant's type | 0 | `level-substitute lf-lsubst` (ADR 0011, Amendment 1: Lean keeps the node only when the universe arguments are the very objects in memory its type holds) |
| 40 | unsupported construct | unknown | the node's tag | 0 | `mixed-infer` (a constructor outside its subset; in a declaration's check the audit finds every unsupported form first, code 43, so inference never meets one there) |
| 41 | unsupported: dependency unsupported | unsupported | the earlier slot | 0 | `environment lf-env-lookup` (K5; also for N2) |
| 42 | unsupported: declaration kind (U1) | unsupported | the declaration's kind (`lf-kind-…`) | its safety (`lf-safety-…`) | `check-declaration lf-check-declaration` (a kind its check does not cover; since plan tasks 5.3.1, 4.2.6 and 5.2.4 a safe axiom, opaque declaration or quotient record is checked as Lean checks it, and since plan task 5.2.7 an unsafe or partial one is skipped, code 97); `inductive-block lf-ind-audit` (an inductive block with both safe and unsafe members, which Lean never writes: a gap, task 5.2.7 part b, as replay adds such a block when one type is safe) |
| 43 | unsupported: term form (U2) | unsupported | the form (`lf-form-…`: 1 let, 2 natural-number literal, 3 string literal, 4 metadata, 5 projection) | the node | `check-declaration lf-check-declaration` (the declaration audit, before any typing). Since plan task 4.2.3 the feed stages a `let` as a let term (`core/let-terms.fs`), so form 1 comes only from the first importer, `import/checker-input.fs`, which still stages a let as its leaf (as it does a literal or projection). Since the string part of plan task 5.2.3 (2026-11-10) the feed stages a string literal as a string leaf (`core/string-literals.fs`), so form 3 too comes only from `import/checker-input.fs`; it stays in use there, so it is not retired, and no form number is ever reused |
| 50 | rejected: unknown constant | rejected | the name ID | the declaration checked | `environment lf-env-lookup` (N1: unknown, forward and self references; also inside a comparison, where Lean's `is_def_eq` throws `unknownConstant`: the typer, structure eta and unit-like types, `infer_proj`; the comparison's step keeps this record instead of 59, 60 or 94) |
| 51 | rejected: name already declared | rejected | the name ID | the accepted slot (or the skipped one; for `lf-env-skip`, the earlier declaration of that name) | `environment lf-env-own-name` (N2; also after a skipped declaration of the name, plan task 5.2.7); `environment lf-env-skip` (an unsafe or partial declaration whose name an earlier one has: lean4export's parser refuses a name given twice); `inductive-block lf-ind-audit` (a block with an unsafe member whose two constructors have one name, before it is skipped; the earlier constructor's declaration; review rvUNNI B1). A skipped declaration does not take the name of a recursor Lean's kernel generates that the block leaves out (`T.rec`, `T.rec_k`; review rvUNNI M1) |
| 52 | rejected: wrong number of universe levels | rejected | levels given | the constant's parameters | `environment lf-env-arity?` (L1) |
| 53 | rejected: undeclared universe parameter | rejected | the name ID | 0 | `environment lf-env-param?` (L2) |
| 54 | rejected: duplicate universe parameter | rejected | the declaration | 0 | `environment lf-env-own-params` (L3) |
| 55 | rejected: type expected (S1) | rejected | the declared type's type, reduced (Lean's whnf, `whnf.fs`, since plan task 4.2.2c; whnfβ before); for is_prop, the type's type, reduced | 0 | `mixed-definition-probe lf-mixed-definition-probe`; `check-declaration lf-check-declaration`; since the follow-up of task 5.2.1b also Lean's `is_prop` (type_checker.cpp 383-389), whose `ensure_sort` throws `typeExpected` when a type's type is stuck: `infer-proj lf-infer-proj` (infer_proj, and iota's structure eta, `to_cnstr_when_structure`) and `defeq` (proof irrelevance) |
| 56 | rejected: binder domain not a type (S2) | rejected | the domain's type, reduced | 0 | `mixed-infer lf-mixed-infer` (a λ's or Π's domain; since plan task 4.2.3 also a `let`'s declared type, which Lean's `infer_let` checks with the same `ensure_sort_core`: `typeExpected`) |
| 57 | rejected: theorem type not a proposition (S3) | rejected | the level of the statement's Sort | 0 | `mixed-definition-probe lf-mixed-definition-probe` (`lf-mixed-theorem-probe`); `check-declaration lf-check-declaration` |
| 58 | rejected: function expected (F1) | rejected | the function's type, reduced (Lean's whnf) | 0 | `mixed-infer lf-mixed-infer` (an application: Lean's `ensure_pi_core`) |
| 59 | rejected: argument type mismatch (D1-D5) | rejected | 0 (until plan task 4.2.2d the D rules used: 1 D1, 2 D2, 4 D3, 8 D4, 16 D5, added) | 0 | `mixed-infer lf-mixed-infer` (an argument's type against the function's domain: Lean's `is_def_eq` says no, `appTypeMismatch`; ADR 0011's rules D1-D5, each a sufficient condition for that no, were retired by plan task 4.2.2d) |
| 60 | rejected: declared type mismatch (D1-D5) | rejected | 0, as for 59 | 0 | `mixed-definition-probe lf-mixed-definition-probe`, `check-declaration lf-check-declaration` (the value's type against the claim: Lean's `is_def_eq` says no, `declTypeMismatch`) |
| 61 | rejected: Pi body not a type (S4) | rejected | the body's type, reduced | 0 | `mixed-infer lf-mixed-infer` (a Π's body; ADR 0011, Amendment 2) |
| 62 | invalid input: inductive block shape (B0) | invalid | the block's first member | 0 | `inductive-block lf-ind-audit` (ADR 0015 B0: members, kinds, all and ctors lists, induct, recursors naming the block, distinct names, as lean4export writes them) |
| 63 | unsupported: inductive block outside tasks 5.2.1a-b, 5.2.5a | unsupported | the block's first member | no longer given: 1 (a mutual block) since task 5.2.5a, 2 (a recursive block, or the type in a result index) since task 5.2.1b, 3 (a nested block) since task 5.2.5b | `inductive-block lf-ind-audit` |
| 64 | undecided: Lean may unfold a definition here (K1) | unknown | the node whose head is a constant | 0 | `whnf lf-whnf` (a constant at the head of whnf outside a check of the checked environment, whose signature-index candidate does not say whether it has a value); `defeq lf-defeq` (outside a check, a constant at a head of lazy delta reduction: a doubt, and the comparison's no is unknown with it; plan task 4.2.2d) |
| 65 | rejected: reserved prefix _nested (T0) | rejected | the block's first member | 0 | `inductive-block lf-ind-audit` (`check_no_nested_aux`: a constant named under `_nested`, or a projection whose structure is, inductive.cpp 1228; review rvUNNI M3) |
| 66 | rejected: non-uniform occurrence of the type (C1) | rejected | the occurrence's node | its binder depth | `inductive-block lf-ind-audit` (`check_uniform_ind_occs`) |
| 67 | rejected: too few parameter binders (T1) | rejected | the type's binders | numParams | `inductive-block lf-ind-audit` (`get_params`) |
| 68 | rejected: inductive type not ending in a Sort (T2) | rejected | the type's result, reduced (whnfβ) | 0 | `check-block lf-block-check` (`check_inductive_types`: Lean's `typeExpected`) |
| 69 | rejected: constructor parameter mismatch (C2) | rejected | the D rules used, as for 59 | 0 | `check-block lf-block-check` (`check_constructors`) |
| 70 | rejected: constructor field universe too big (U1) | rejected | the constructor's member | the field's binder (from 0) | `check-block lf-block-check` (`check_constructors`, Lean's `is_geq`) |
| 71 | rejected: invalid constructor return type (C3) | rejected | the constructor's member | 0 | `check-block lf-block-check` (`is_valid_ind_app`) |
| 72 | rejected: duplicate constructor name (C4) | rejected | the constructor's member | 0 | `check-block lf-block-check` (`check_constructors`) |
| 73 | rejected: constructor differs from Lean's (B3) | rejected | the constructor's member | the field that differs (1 levelParams, 2 induct, 3 cidx, 4 numParams, 5 numFields) | `check-block lf-block-check` (Lean's replay: "Invalid constructor") |
| 74 | rejected: recursor differs from Lean's (B3) | rejected | the recursor's member | the field that differs (1 name, 2 levelParams, 3 type, 4 all, 5 numParams, 6 numIndices, 7 numMotives, 8 numMinors, 9 rules, 10 k) | `check-block lf-block-check` (Lean's replay: "Invalid recursor") |
| 75 | rejected: recursor Lean does not generate (B3) | rejected | the recursor's member | 0 | `check-block lf-block-check` (Lean's replay: "No such recursor") |
| 76 | inductive block: too many constructors | full | the block's constructors | the room held for them | `inductive-block lf-ind-audit`: the heap would not grow the constructors' cells (no fixed limit since plan task 6.2.0; it held 512); review rvI21 B1: the whole block is *full*, before anything is written for its constructors |
| 77 | undecided: a constant Lean's kernel holds, no slot accepted | unknown | the name | the slot that holds it | `environment lf-env-lookup`: a reference to `T.rec` that no slot holds, of a type `T` (accepted, or rejected only by B3) that left no recipe to build it again (ADR 0015 decision 12: a telescope only whnf shows). Lean's kernel holds the constant. Also one of `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` that no slot holds while an accepted quotient record has initialised the quotient (Lean's `add_quot` adds all four at once), and a second quotient record of one name (`add_quot` accepts it unchanged); the slot is that quotient record's. Each a gap, closed by a follow-up of plan task 5.2.4 |
| 78 | rejected: an inductive block without types | rejected | the block's declaration | 0 | `check-block lf-block-check`: an empty inductive record, which the importer stages as one declaration (ADR 0016 amendment 1); Lean's emptyBlock (inductive.cpp, elim_nested_inductive_fn) |
| 79 | rejected: non-positive occurrence of the type (P1) | rejected | the constructor's member | the field's binder (from 0) | `check-block lf-block-check` (plan task 5.2.1b; Lean's `check_positivity`: the type in the domain of a Pi of a field's type, after whnf: "non positive occurrence") |
| 80 | rejected: non-valid occurrence of the type (P2) | rejected | the constructor's member | the field's binder (from 0) | `check-block lf-block-check` (plan task 5.2.1b; Lean's `check_positivity`: a field's type, after whnf through its Pis, mentions the type but is no valid application of it, `is_valid_ind_app`: "non valid occurrence") |
| 81 | undecided: a recursor reduction LeanForth does not port yet | unknown | the recursor constant at the head | 0 | `whnf lf-whnf`: Lean's `whnf_core` would try iota reduction (`reduce_recursor`, type_checker.cpp 393-407) on an application whose head names a recursor (a usable slot, or Lean's generated recursor); since plan task 5.2.1b `iota.fs` (the hook) reduces a slot's recursor on a constructor application, and since task 5.2.1c's K part puts the nullary constructor in place of a `k` recursor's major premise as Lean's `to_cnstr_when_K` does; since the follow-up of task 5.2.1b (agent IO) K and structure eta also type a major premise with loose bound variables read under the inference scope, whose binders a block's check opens as Lean's `mk_local_decl_for` (steps 8 and 9); it answers unknown for the routes it does not port: a major premise that is no constructor application where K could not run as Lean (outside environment mode, loose bound variables of binders no scope holds -- the recursor builder's, a gap: rows `k.field-variable`, `k.field-after-binder-variable` --, an inference, whnf or comparison that is unknown) or whose type may be a non-recursive structure that R3 cannot expand there (`to_cnstr_when_structure`), and Lean's generated recursor that no slot holds |
| 82 | undecided: a constant Lean's kernel matches by name (K7) | unknown | the constant at the head | 0 | `whnf lf-whnf`, `defeq lf-defeq`: where Lean's `reduce_nat` computes a literal (ADR 0014 Q8; plan task 5.2.3) -- a constant named `Nat.succ` with one argument, or one of Lean's fourteen binary `Nat` operations with two, without universe arguments, whose arguments' whnf are the constant `Nat.zero` (Lean's literal 0); in `whnf` before a delta step, in lazy delta reduction while neither side has a free variable (or in eager mode). Where `reduce_nat` gives nothing, Lean goes on, and so does LeanForth (since plan task 4.2.2d; `is_def_eq_offset` is ported) |
| 83 | rejected: mutual types' parameters differ (T3) | rejected | the D rules used, as for 59 | 0 | `check-block lf-block-check` (plan task 5.2.5a; Lean's `check_inductive_types`: a later type's parameter domain, after whnf, not definitionally the first type's: "parameters of all inductive datatypes must match") |
| 84 | rejected: a mutual type has too few parameters (T3) | rejected | the type's member | the parameter binders found | `check-block lf-block-check` (plan task 5.2.5a; Lean's `check_inductive_types`: "number of parameters mismatch in inductive datatype declaration") |
| 85 | rejected: mutual types in different universes (T4) | rejected | the type's member | 0 | `check-block lf-block-check` (plan task 5.2.5a; Lean's `check_inductive_types`: a later type's result level not `is_equivalent` to the first's: "mutually inductive types must live in the same universe") |
| 86 | unsupported: a declaration named Nat.pow or Nat.shiftLeft | unsupported | the declaration | 0 | Retired by plan task 5.2.3: no check gives it since; Lean's refusal is computed (code 92). Until then `check-declaration lf-check-declaration` and `inductive-block lf-ind-audit` gave it to a declaration named Nat.pow or Nat.shiftLeft (review rvN1 B1). |
| 87 | undecided: proof irrelevance may decide (no typer) | unknown | the left term | the right term | `defeq lf-defeq`: only a bare comparison (no typer, as unit tests make): step 4 of `is_def_eq_core` cannot tell whether the left term is a proof, so a final no is unknown (the doubt record). Since plan task 4.2.5 a check, which always has a typer, never gives it: step 4 compares the two terms' types, as Lean does (until then it was given where the left term was a proof, K2) |
| 88 | undecided: eta may decide (no typer) | unknown | the left term | the right term | `defeq lf-defeq`: only a bare comparison: step 11 cannot type the side that is not a lambda (neither a free variable nor a Sort or Pi), so a final no is unknown. Since plan task 4.2.4 a check never gives it: step 11 eta-expands that side, as Lean does (until then it was given where exactly one side was a lambda, K3) |
| 89 | undecided: structure eta or a unit-like type may decide | unknown | the left term | the right term | `defeq lf-defeq`: steps 12 (structure eta) and 14 (unit-like types) where they cannot be decided: the constants cannot be looked up (an inductive block's own while it is checked, or outside a check), or, only in a bare comparison, a side's type cannot be had (no typer; a final no is then unknown). Since plan task 5.2.2 (agent SE, 2026-11-05) a check decides both steps as Lean does (`try_eta_struct_core`, `is_def_eq_unit_like`); until then it was given wherever either step might apply |
| 90 | rejected: not definitionally equal | rejected | the left term | the right term | `mixed-convert lf-mixed-convert`: Lean's `is_def_eq` says no (a caller that knows the step records its own rule in its place: 59, 60, 69) |
| 91 | rejected: invalid projection (J2) | rejected | the projection's leaf | 0 | `infer-proj lf-infer-proj` (plan task 5.2.2; Lean's `infer_proj`, `type_checker.cpp` 247–292: the projected term's type in whnf is no application of the projection's structure, an inductive type with one constructor and as many arguments as parameters and indices; the constructor's type gives no Pi for a parameter or field; or a data field is projected out of a proof, or stands for one: `invalidProj`). Aside (test P2) it is unknown |
| 92 | rejected: Nat.pow or Nat.shiftLeft by 2^32 or more (L1) | rejected | 0 | 0 | `reduce-nat lf-reduce-nat` (plan task 5.2.3): Lean's `reduce_nat` refuses Nat.pow with an exponent, or Nat.shiftLeft of a nonzero number by a shift, of 2^32 or more (`get_count_arg`, `type_checker.cpp` 305–313), a fixed rule, so Lean rejects the declaration; where the refusal ends a comparison of the declaration's check, the mismatch's code is kept instead |
| 93 | full: a Nat over the size limit, or no memory to compute it | full | 0 | 0 | `nat-ops lf-nat-lit-op` (plan task 5.2.3; `reduce-nat lf-reduce-nat` until plan S3a moved the computation to `src/core/nat-ops.fs`, which the kernel's `reduce_nat` and the front end's `reduceNat?` share): a result, or Nat.pow's or Nat.shiftLeft's estimate, over 2^30 bits (Lean's default LEAN_NAT_MAX_SIZE, a setting), or no heap for the scratch arena |
| 94 | rejected: let value type mismatch | rejected | 0 | 0 | `mixed-infer lf-mixed-infer` (plan task 4.2.3; Lean's `infer_let`, `type_checker.cpp` 216–220: a `let`'s value's type is not `is_def_eq` to its declared type, Lean's `letTypeMismatch`) |
| 95 | rejected: Eq is not the type quotients need (Q1) | rejected | the quotient record | 0 | `quot lf-quot-check` (plan task 5.2.4; Lean's `check_eq_type`, `quot.cpp` 19–45: `Eq` is no inductive type with one universe parameter and one constructor, or its type or its constructor's is not Lean's; Lean's "failed to initialize quot module") |
| 96 | rejected: not one of Lean's four quotient constants (Q1) | rejected | the quotient record | 0 | `quot lf-quot-check` (plan task 5.2.4; `add_quot`, `quot.cpp` 47–100, builds `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind` itself: a record with another name is refused, a gap of task 5.2.4 that no export Lean writes reaches, as Lean's replay ignores it; one of the four names with other universe parameters or another type is accepted with the warning `lf-warn-quot-record` and typed as Lean's own, ADR 0015 Q1) |
| 97 | skipped: unsafe or partial, as Lean's replay skips it | rejected, reported *skipped* (exit status 0) | the declaration's kind (`lf-kind-…`; an inductive block's first type for a block) | its safety (`lf-safety-…`) | `environment lf-env-skip`, from `check-declaration lf-check-declaration` (U1) and `inductive-block lf-ind-audit` (every member unsafe) (plan task 5.2.7; `Lean/Replay.lean` 180–183: Lean's replay never checks an unsafe constant or a partial definition, so nothing is checked and any later use is an unknown constant, code 50; the name stays taken, code 51 at `environment lf-env-skip` or `environment lf-env-own-name`, as lean4export's parser refuses a name given twice, `Parse.lean` 78–80) |
| 98 | rejected: nested occurrence's parameter has a local variable (N2) | rejected | the occurrence's node | the binders between it and the parameters | `inductive-nested lf-nest-translate` (plan task 5.2.5b; Lean's `is_nested_inductive_app`, `inductive.cpp` 1023–1055: a nested occurrence `I Ds is` whose parametric arguments `Ds` mention a variable bound after the block's parameters, Lean's `nestedLocalVariable`) |
| 99 | rejected: ill-formed nested inductive declaration (N1, N3) | rejected | the node or name met | 0 | `inductive-nested lf-nest-translate` (plan task 5.2.5b): a type of the nested occurrence's block with fewer Pi binders than its parameters (`instantiate_pi_params`, 1057–1063, "ill-formed declaration"), its universe arguments not as many as its parameters, a declaration of that block or constructor Lean's environment does not hold (`m_env.get`), or a restored application with fewer arguments than parameters (`restore_nested`, 927–975, "failed to restore nested inductive types") |
| 100 | lookup list full | full | the declaration | the lookups recorded | `env-publish lf-env-hand-over` (plan task 6.2.5, step SN3): the heap could not grow the list of names the check looked up (`kernel/environment.fs`, "Lookups"), so the list a snapshot would store is incomplete; the declaration is full whatever its check found |
| 101 | memory limit per check | full | the bytes the check asked for (its scratch with the record refused) | the limit in bytes | `check-declaration lf-check-declaration` (`check --memory-per-check MB`; `core/scratch-meter.fs`, ADR 0014 Amendment 8): the check's scratch, counted per record made, would pass the limit; it replaces the record of the store that refused, and the declaration is full whatever its check found (a refused cache entry is only a miss, so the check may have gone on) |
| 102 | rejected: declaration has metavariables (M) | rejected | the node: the root whose data word names a metavariable, or the leaf U2's walk found in a root without data | 0 | `check-declaration lf-check-declaration` or `inductive-block lf-inductive-block` (`core/constant-term-scope.fs`'s `lf-cts-no-mvar`, ADR 0022): a declaration's type or value, or an inductive block's type or constructor type, mentions a term or level metavariable, assigned or not; Lean's kernel refuses it the same way (`check_no_metavar`, `environment.cpp` 87-90, `inductive.cpp` 261 and 468; `KernelException.declHasMVars`) |
| 103 | rejected: uses an unsafe declaration, but is not unsafe | rejected | the name | its slot | `environment lf-env-lookup` (ADR 0023, Lean's relaxed mode): a declaration that is not `unsafe` names one that passed only as `unsafe`; Lean's kernel refuses it the same way (`infer_constant`, `type_checker.cpp` 111: "invalid declaration, it uses unsafe declaration") |
| 104 | rejected: a safe declaration uses a partial one | rejected | the name | its slot | `environment lf-env-lookup` (ADR 0023, Lean's relaxed mode): a safe declaration, which every theorem is, names one that passed only as `partial`; Lean's kernel refuses it the same way (`infer_constant`, `type_checker.cpp` 115: "invalid declaration, safe declaration must not contain partial declaration") |
| 105 | rejected: mutual definition not marked unsafe or partial | rejected | the declaration | 0 | `check-declaration lf-check-declaration` (`kernel/check-mutual.fs`, ADR 0023): the first member of a mutual group of definitions is marked safe (`add_mutual`, `environment.cpp` 230-232) |
| 106 | rejected: mutual definitions of different safety | rejected | the declaration | 0 | `check-declaration lf-check-declaration` (`kernel/check-mutual.fs`, ADR 0023): a member is marked otherwise than the group's first (`add_mutual`, `environment.cpp` 239-240) |
| 107 | rejected: mutual definitions of different universe parameters | rejected | the declaration | 0 | `check-declaration lf-check-declaration` (`kernel/check-mutual.fs`, ADR 0023): a member's universe parameters are not those of the group's first, in the same order (`add_mutual`, `environment.cpp` 241-242) |
| 108 | rejected: a name given twice in a mutual definition | rejected | the declaration | 0 | `check-declaration lf-check-declaration` (`kernel/check-mutual.fs`, ADR 0023): a member has the name of an earlier member of its group (`add_mutual`, `environment.cpp` 243-248) |
| 109 | session's expression numbers used up | full | the expressions the session would hold, its base's included | the most it may | `feed-session feed-live`: a session (`leanforth elab`) numbers at most 2^28 expressions above its base (`import/feed.fs`'s `feed-session-room`; all of Mathlib has 106.1 million), and the step needed more; the step is not checked and changes nothing. No lack of memory: `elab` says so, with both numbers, of an imported constant and of a declaration of the file's own |
| 110 | malformed: unsafe inductive block without all its recursors | invalid | the recursors given | the recursors that the block generates | `check-block lf-block-check` (`kernel/check-block.fs`, `lf-blk-recs-all`; ADR 0023, Amendment 1, I5): an unsafe block marked for Lean's relaxed check lacks a recursor, which nobody would make later. LeanForth's own writers always write them |

Codes 1–16 explain *exhausted* (more fuel would help) and *full* (more
memory or a larger limit would help); 20–29 explain *invalid* input or
state; 30–35 explain *unknown* (a stronger rule, or a decided dependency,
would help); 40–43 name a construct, a dependency, a declaration kind or
a term form still to be built; 50–60 explain
*rejected*: 50–54 by the checked environment (ADR 0011's rules N1, N2,
L1–L3), 55–60 by comparison and inference (S1–S3, F1, D1–D5; plan task
2.2.1). A rejection by 55, 56, 58, 59 or 60 decides a step that was
undecided and had recorded why (codes 31, 32 or 30); the rejection
*replaces* that record, the one exception to "the first failure wins",
because the rule is the more specific reason for the same failure. When
the rule cannot decide, the undecided record stays. The first number of
codes 55–58 may be a node (55, 56, 58: a reduced type) or a level (57)
that the check made, and the failed check's rollback frees those: the
number is a plain index for reading, not a live handle, and the store may
have reused that slot since. The D rules record the
rules used from the compared pair down to the pair that decided: in
`type-identity.wrong-argument` of the
[expected results](../reviews/FIRST_CHECKER_EXPECTED.md) the claim and
the proof's type are Πs (D4) whose bodies `P y` and `P x` apply the same
variable (D5) to different variables (D3), so the first number is
8 + 16 + 4 = 28.

Codes 15, 16, 25–29, 35, 41 and 50–54 are the checked environment's
([its page](CHECKED_ENVIRONMENT.md)), added 2026-11-02.
`lf-env-begin` clears the record before each check, and the serial driver
reads it per declaration. Codes 42 and 43 are check-declaration's
declaration audit (plan task 2.2.3, the same day). In a declaration's
check, inference meets constants and Sorts in Lean's order and asks the
environment there (`src/kernel/env-signature.fs`), so codes 35, 41 and
50–53 are recorded at the first constant or Sort, in that order, that
fails. While inference runs aside (test P2) a failed lookup may note a
code too, but only inside the rejection analysis, after the undecided
comparison recorded its own (code 30), which the first-failure rule
keeps.

Every code is a constant in `src/core/diagnostics.fs`, and its printed name
is an entry of one table there, `lf-diag-catalogue` (code order, ending
with the entry that names every other code "unknown code"), which
`lf-diag-name` searches. `tests/core/check_diagnostics_catalogue.py` (in
`make test`) checks that this page's table lists exactly the table's codes
and printed names, in the same order.

### Sites

Each module that records defines one site word, `lf-X-site ( -- site )`,
naming the module and its word (`mixed-signature-probe lf-msp` for both of
that module's failures, which differ by code). Walk sites (codes 1, 9 and 22, and 30 for paired comparisons) are
recorded after each walk, by `lf-diag-walk`, at: `level-scope
lf-lscope-check`, `constant-term-boundary lf-cterm-check`,
`constant-term-scope lf-constant-term-scope`, `generation-handles
lf-hterm-check`, `symbolic-session lf-ssession-check`,
`tagged-sort-boundary lf-repr-check`, `level-substitute lf-lsubst`,
`mixed-compare lf-mixed-compare` (term and level walks),
`mixed-convert lf-mixed-convert` and `mixed-level-substitute
lf-mixed-level-substitute`. Recursive-pass sites (codes 1 and 10) are
recorded after each pass, by `lf-diag-frames`, at `mixed-shift
lf-mixed-shift`, `mixed-instantiate lf-mixed-instantiate` and `mixed-beta
lf-mixed-beta`. A failure some check inside a walk or pass recorded first
is kept.

Code 1 at `check-declaration lf-check-declaration` (the U2 audit),
`constant-term-boundary lf-cterm-check`, `constant-term-scope
lf-constant-term-scope` or `mixed-open lf-instantiate` meant, before
2026-11-10 (agent EX), a term shared along very many paths: those walks and
passes visited each path, so an `omega` proof of a few thousand nodes
(2^40 paths in `tests/cli/sharing.lean`) ran out of fuel. Each now checks
or rebuilds a node once (per depth, per offset), as Lean reads the data a
node keeps; a repeated visit costs its own unit only. Code 1 there now
means a term that is large in nodes, or, inside inference, the remaining
quadratic work of plan task 6.5.5 (closing each argument, auditing each
comparison).

## Evidence (2026-11-02)

- `tests/core/diagnostics.fs` (in `make test`, Gforth 1.0 and 0.7.3): the
  record and its first-failure rule; every store's full, spent-serial and
  corrupted cases; a fuel sweep of every walk and pass that finds each
  site's own exhaustion and the fuel code on every exhausted run; the room
  limits a 64-node store cannot reach, white-box (a work stack or frames
  whose growth the heap refuses, the cell maximum, full binder contexts); the shift past the largest cell, the shift with no room for a
  binder, a substitution that fills the level store or spends its serial,
  a shift that fills the term store; and each invalid and undecided code.
- Over random checker work (`tests/support/checker-trial.fs`, 8 trials of
  1,000 steps, cleared before every check) every outcome is explained by
  its family: 9,953 checks, 0 unexplained; 4,567 ok with nothing recorded;
  all 1,923 exhausted and 44 full outcomes recorded (codes 1 and 2); 1,999
  of 1,999 unknown and 1,112 of 1,420 invalid outcomes recorded (codes 21,
  22, 23, 30–34). Since the rejection rules (plan task 2.2.1), 248 of the
  1,999 unknown checks are rejected instead, each recorded with its rule
  (55: 34, 56: 1, 58: 50, 59: 39, 60: 124), and every other count is the
  same.
- Outcomes, results and fuel are unchanged: the randomized differentials
  against the code before diagnostics and contexts (commit `f8aa35d`;
  group H's harnesses, seeds 1–150; group B's, seeds 1–300 of 3,000
  operations on Gforth 1.0 and seeds 1–60 on 0.7.3) show no difference,
  and the digests of 24 trials of 2,000 steps are identical with and
  without diagnostics.
- The trial also folds each check's diagnostic (code and numbers, cleared
  before the check) into its digest, so `tests/core/contexts.fs` checks
  that every context records the same diagnostics interleaved, as jobs and
  alone (2026-11-02, review M3).
- Planted faults are caught: a record that overwrites the first failure
  (by the unit test, and without it by the shift case, whose frames'
  room would hide the cell maximum), a site that forgets to record, and a
  wrong code.
- Cost: the fixed checker workload of the [library notes](../development/FORTH_LIBRARY.md#design-per-task-contexts-and-how-modules-convert)
  took about 1% longer.

## Not yet covered

The plan's full design adds what this first form lacks: a stage (read,
decode, check, print), a location in the input (file, NDJSON line, record,
declaration), the rule involved, the expected and found terms printed, a
hint, and text and JSON renderers. Also missing:

- **Invalid input is not always explained.** Many invalid paths, such as a
  negative fuel at most entry points or an argument out of range, record
  nothing yet (308 of 1,420 random invalid checks above).
- **Outside `core/` and `kernel/`.** The NDJSON reader (`src/import/`,
  `src/lib/bytes.fs`, `json.fs`) has its own error messages and would
  record code 14 for a failed `ALLOCATE` and its own invalid-input codes;
  `src/program/` and `src/present/` record nothing yet; `context-new` and
  the job pool report allocation failures as iors.
- **No record of recovered failures.** None is known in the checker, but a
  caller that tries one check and then another must clear between them.
