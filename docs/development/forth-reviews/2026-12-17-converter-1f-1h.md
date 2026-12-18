# Forth review: converter batches 1f to 1h (2026-12-17)

`bin/leanforth convert` grows: an open's namespace resolved as Lean's resolveNamespace
(`rn-namespace`, src/core/resolve-name.fs, shared with the authoring words), dot notation's binder
types matched as Lean's typeMatchesBaseName, rows for `cases`, `induction .. generalizing`,
`generalize`, `(t; t')` and `omega`, auto-bound universes left to the front end, stops at a
scope's attributes (narrowed to the steps that read the simp set) and at an open Lean refuses,
named arguments as Lean's elabAppArgs (src/convert/named.fs), and in the parser what follows
`open X in` read with X's scoped syntax active (src/syntax/parse.fs, syntax data format 2); the
library word `unsupported-if` (lib/outcome.fs).

Range `6a4e10c5..175f97a3` (branch fconv-1f, rebased on main before the merge; the rebase's four
conflicts were in test tables and documents). Two independent reviews by the Forth reviewer
(Opus), each followed by a fix round. An AI review does not replace the owner's human review; the
owner approved the parser change on 2026-12-17.

## Outcome

- First review (batch 1f, 52 probes): no statement or term different from pinned Lean 4.35.0; 1
  medium (a missing test), 3 low. All fixed in batch 1g. The batch's own run had found two
  theorems with another universe order and one wrong refusal: both causes were found in Lean's
  source and removed in batch 1g (auto-bound universes are no longer declared; a scope's local
  instance stops its theorems).
- Second review (batches 1g and 1h, 75 probes and 20 parse comparisons): one high finding, a
  named argument written as an explicit application accepted with a term other than Lean's (Lean
  fills binders that appear once the result type unfolds); 5 low, 3 on style. All nine fixed in
  the fix round: a named argument now stops unless the function's conclusion is a sort or an
  inductive type applied; the reviewer's probe stops, three others equal Lean's term.
- The parser change: after `open X in` the rest of that command, term or tactic is read with X's
  notations switched on, with a cache of its own, as Lean's withOpenDeclFnCore; only a plain or
  scoped open switches notations on. 20 commands compared with pinned Lean's parse, all equal;
  `make reference-parse-init`: 9,089 of 9,089 Init commands equal (the fix implementer's run).
- The steps that read the simp set were checked one by one against Lean's source; no missing
  reader found.
- On the head before the rebase (the fix implementer's runs): `make tier` exit 0;
  `make reference-convert-init N=1000`: 196 equal to Lean's term, 0 different, 0 refused where
  Lean accepts, 0 errors; 1,311 of Init's 9,089 theorems convert (750 before these batches).

## Open (plan 9.4.8z21)

- A named argument whose expected type opens an implicit lambda: Lean accepts, LeanForth refuses
  (error 96). A front-end mode for a call without `@` is the cure.
- Finding 2 of the second review (the stack floor reset inside an open) is in the code without a
  test: no grammar LeanForth reads shows the difference.
- `private`, `check FILE.lean` directly, dot notation on a term, rows for `ext`, `split`,
  `rcases`.

## The first review, as reported

Independent Forth reviewer (Opus), on a git archive. Verdict: mergeable once finding 1 has its test
and fault. Findings: 0 high, 1 medium, 3 low. None of 52 probes gives a statement or term
different from pinned Lean's; two are accepted from a file Lean rejects (finding 2), with the
term Lean elaborates after its error.

## Findings
1. Medium (test gap, Lean fidelity). src/cli/leanforth-convert.fs cvl-plain? (`over tag-pi tag-let
   within`): nothing fixes where the "plain" tags end. Fault G4 (upper bound moved to tag-proj)
   made a binder type with a `let` at its head answer 0 ("no match") instead of -1 ("unsure"), and
   tests/convert/library.fs still passed. Lean's whnfCore expands the let and can then find the
   type's head (typeMatchesBaseName, Elab/App.lean:1712-1725); an answer of 0 skips a binder Lean
   matches, so dot notation could put its argument at a later binder. Fix: a library test with a
   let-headed binder type expecting -1, plus a fault.
2. Low (what the user is told). src/syntax/module.fs md-fail / md-open-cut: an open Lean refuses is
   dropped without a word. Probe: `namespace Lean`, `open Omega`, `open Int hiding le_of_not_gt`:
   Lean reports "ambiguous namespace `Int`: `[Int, Lean.Omega.Int]`" (Elab/Open.lean:99,
   ResolveName.lean:353-356); convert exits 0 and check accepts the file's theorems, from a file
   Lean rejects. Fix: stop, or tell the user ("an open Lean refuses").
3. Low (style). cvl-step dispatches on the tag through an IF chain; a table written only while
   loading is allowed (as md-opens):
   `create cvl-steps ' cvl-bvar , ' cvl-no , ' cvl-const , ' cvl-arg+ , ' cvl-lam , ...`
   `: cvl-step ( e -- e' ) dup lfc-tag 1- cells cvl-steps + @ execute ;`
4. Low (style). The fields md-sought-a / md-sought-u carry X through md-resolve -> md-plain-hit ->
   md-hides? / md-dotted like a register; the phrase `dup 1+ swap ?do .. j execute .. loop` appears
   twice (parse-opens-each, md-found-each): name it or keep xt on the stack.

## Fidelity read line by line, no further findings
rn-namespace = resolveNamespaceUsingScope? (ResolveName.lean:220-230) incl. `_root_`; md-resolve =
resolveNamespace (:252-255); the forms of open = elabOpenDecl (Elab/Open.lean:74-118); the
namespace marks = registerNamePrefixes (AddDecl.lean:54-66); cvl-matches = canUnfoldDefault and
unfoldDefinition? (WHNF.lean:844-928), answering -1 for a class field, `_sunfold`, a matcher, a
recursor and at the 256-step cap.

## The run's D 2 and R 1 (the reviewer's reading; not fixed here)
- D (Sum.swap_swap, Prod.swap_inj): a difference in `check`'s front end, not in the converter's
  text. Lean orders a `max` while the universes are still level metavariables, by metavariable id
  = creation order (Level.lean:293), names them u_1, u_2 afterwards (Elab/DeclUtil.lean:79-88) and
  does not order the max again. LeanForth elaborates with named universes, so it orders by name
  (Level.lean:286). The two terms are equal up to level normalization (the kernel accepts) but
  differ node for node.
- R (Lean.Grind.IsCharP.natCast_eq_zero_iff): cause not confirmed; 221 at `end` points at the
  instance chosen when `rw [<- ofNat_eq_natCast]` rewrites a coerced x. A refusal, not an acceptance.

## Probes and faults
52 theorems: 35 equal node for node; 0 D, 0 R; 5 stopped in convert (an ambiguous overloaded name;
`cases h : n`; two generalize arguments; `@inl`; `at h |-`); 3 where check does not support a step
yet; 2 accepted from the file Lean rejects (finding 2). 7 faults planted: 6 caught, G4 missed.
Metrics: 323 words in 4 changed files, none over 5 lines; no new module-level mutable state.

## The second review, as reported

Independent Forth reviewer (Opus), on a git archive. Verdict: NOT mergeable until finding 1 is fixed.
9 findings: 1 high, 5 low, 3 low on style.

## High: differs from pinned Lean
1. A named argument is accepted with a term other than Lean's. src/convert/named.fs:101-116
   (cvn-write, cvn-call). Probe:
     theorem hand_n10 {α β : Type} (r : α → α → Prop) (s : β → β → Prop) :
         Subrelation (Sum.LiftRel r s) (Sum.Lex r s) := by
       exact Sum.liftRel_subrelation_lex (r := r)
   The converter writes `_ ' r _ _ @ Sum.liftRel_subrelation_lex by-exact`; check accepts with
   `fun α β r s => @lex α r β s` where pinned Lean has `fun α β r s => fun {x y} => @lex α r β s x y`.
   Cause: Lean does not treat `f (x := e)` as `@f`: the expected type may open implicit lambdas,
   and implicit binders that appear only once whnfForall unfolds f's result type are filled
   (fTypeIsForall, Elab/App.lean:238-249). LeanForth's `@` blocks both, as Lean's own `@` does.
   The positional form of the same call stops correctly in the front end ("an implicit lambda").
   Fix: in cvn-call, stop unless f's conclusion after its own binders is headed by an inductive
   type or a sort; better, emit a form the front end elaborates with Lean's rules for a call
   without `@`. Add hand_n10 as a test and a planted fault.

## Low
2. src/syntax/parse.fs:328: open-run keeps the stack floor; Lean runs with the floor reset to 0
   (withStackDrop 0, Types.lean:539-549), as p-reset-cache already does. No Init grammar shows
   the difference. Fix: `['] run-unfloored renewed`.
3. src/cli/convert-stored.fs:184: cv-depends? walks cvs-uses? without the cvs-deepest depth
   guard that cvs-written and cvs-left-type? apply.
4. Test gap: no test checks the fresh cache in open-run (fault: `renewed` removed passed
   tests/syntax/parse.fs).
5. Test gap: a trailing instance binder after all arguments is untested (fault: instance binder
   handled as strict-implicit passed convert.fs and library.fs).
6. parse.fs declares parse-open-in / parse-open-out with no default; loaded alone, an
   `open X in` hits an unset deferred word. Fix: defaults (`' drop is parse-open-in`,
   `' noop is parse-open-out`).
## Style
7. named.fs:90: cvn-kind used as a register across one line:
   `: cvn-step ( n-addr n-u kind -- ) -rot cvn-find if nip cvn-take else cvn-by-kind then ;`
8. module.fs: md-set-node and md-other-node differ only by a 0=: `: md-attr-class ( stx -- 0|1|2 )`.
9. leanforth-convert.fs: cvl-tag-any? is an or-chain of four elab-tagged? tests: a table and a loop.

## The parser change (owner approval), in plain words
After `open X in`, the parser reads the rest of that command, term or tactic with X's notations
switched on, as Lean's withOpenDeclFnCore does, with a cache of its own, and switches them off at
the node's end. Only a plain or scoped open switches notations on (hiding, only and renaming
forms switch nothing on, as in Lean's parser); several names are each resolved against the opens
before them; a name Lean cannot find switches nothing on; an X the syntax data cannot resolve
stops the parse, as before; format-1 syntax data is refused. Evidence: 20 commands compared with
pinned Lean's parse, all equal (Rat's scoped `/.`, all five open forms, nested opens, several
names, a parse error inside and the restore after it, an unknown namespace, term- and
tactic-level opens). In the converter every `open .. in` theorem still stops. Recommendation:
approve once finding 2 and a test for finding 4 are in.

## The steps that read the simp set
Marked: simp, simp_all, dsimp (unless `only`); cases, induction, obtain, rintro, contradiction
(unifyEqs? -> acyclic -> getSimpTheorems); trivial. Checked, no reader: exact/apply/refine,
intro, have, constructor, left/right, rfl, assumption, exfalso, omega, subst, clear, specialize,
change, rw/rwa, unfold, by_cases, generalize. Readers with no row, so they stop: simpa, simp?,
split, xs[i], decide, decreasing_tactic, match. `simp only` ignores a local simp attribute
(Simp.lean:564-568). No missing reader found.

## The measure's fix: helpers compared by name; a missing one makes the sides differ; no way found to hide a difference.
## Probes: 75 theorems: 38 K, 1 other term (finding 1), 3 refused by both, 22 named stops in convert,
7 unsupported in check; Sum.swap_swap K, Prod.swap_inj equal statement and universe order. 20 parse comparisons equal.
## Faults: 8 planted, 4 caught, 2 are findings 4 and 5, 2 equivalent.
## Metrics: 820 words in 10 files, none over 5 lines; no new module-level mutable state; no new duplicate group.
