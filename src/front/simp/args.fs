\ Simp's bracket items and locations (plan row FE9; simp group 4, pass 3,
\ the plan .claude/work/briefs/simp-group-4-architect.md section 3, moved
\ from tactics/simp-only.fs so that simp only [..] and simp [..] share
\ them): Lean 4.35.0's elabSimpArgs (src/lean/Lean/Elab/Tactic/Simp.lean:
\ 336-370 and 268-300) and simpLocation's locations (761-778).
\ - lf-simp-args ( i -- ): each item of tactic step i, in order, applied
\   to simp's set as it stands (simp/theorems.fs: simp only's builtins, or
\   the default set, where a rule's root is built first and the rule goes
\   in after its values, Lean's insertion into thmsArray[0], 434). A rule
\   naming a constant whose type is a proposition is
\   mkSimpTheoremFromConst's (simp/preprocess.fs's lf-simp-add-const: the
\   constant itself for an equation, else helper theorems, also for <-),
\   its origin un-erased first; one naming a hypothesis or a variable of
\   proposition type h is mkSimpTheoremFromExpr's of h, inverted when
\   written with <- (Lean's ←): lf-simp-add-term, with Lean's errors 502
\   and 503 for <- on a rule to True or to False. A variable a that is no
\   proposition and no let is Lean's error 501 "Invalid argument: Variable
\   `a` is not a proposition or let-declaration". A constant whose type
\   is no proposition (a definition) is mkSimpEntryOfDeclToUnfold's
\   (preprocess.fs's lf-simp-add-unfold-decl: its equation theorems, or
\   the name in toUnfold, or both); with <- Lean's error 516 "Invalid `←`
\   modifier: `f` is a declaration name to be unfolded" (Lean's hint
\   after it is not printed). -' NAME erases a rule,
\   '* adds every hypothesis that is a proposition after the other items
\   (below). Lean elaborates every item before it applies any; one pass in
\   order is the same here, as no elaboration reads the set and no
\   application fails. Not supported yet (99): any other rule (a let
\   variable, a simproc, a term: SL3a), a theorem LeanForth's text
\   declared (its defeq tag).
\ - lf-simp-args-from ( i k0 -- ): the same from step i's argument k0 on
\   (simpa's rules, after its term: tactics/simpa.fs).
\ - lf-dsimp-args ( i -- ): the same for dsimp (SimpKind.dsimp): a
\   definition is the name to unfold alone, no equation (:281-282;
\   awkward case 14: dsimp uses no equation theorem, whose defeq tag is
\   not the rfl one).
\ - lf-simp-all-args ( i -- ): the same for simp_all (SimpKind.simpAll,
\   eraseLocal true, :804): -' h of a hypothesis erases its .fvar h
\   without '*.
\   '* anywhere in dsimp's or simp_all's brackets is Lean's parse error
\   515 "unexpected token '*'; expected ']'", before any item is applied
\   (their syntax has no simpStar, Init/Tactics.lean:735-736, 743-744).
\ - lf-simp-rule ( i k -- ): argument k of step i alone, a rule (a
\   constant's, a hypothesis's or a variable's, <- kept), as the items
\   above apply it (simp_rw's one rule a simp only: tactics/simp-rw.fs).
\ - lf-simp-only-set ( -- ): simp's set made simp only's
\   (mkSimpContext's simpOnlyBuiltins, Elab/Tactic/Simp.lean:565-567):
\   eq_self and iff_self in a new set (no simprocs), the rules to follow.
\ - lf-simp-only-guard ( i*x xt -- j*x ): xt run, simp's set made new
\   after it, whether it threw or not (the simp only tactics' runs);
\   lf-simp-default-guard ( i*x xt -- j*x ) the same for a step on the
\   default set (simp's, simpa's), where a root of the data refused while
\   xt ran (default-set.fs's lf-simp-data-refused?) is error 504 in place
\   of xt's own outcome. Both are here, where simp faces the tactics, so
\   that the data layer (default-set.fs) requires no tactic file directly
\   (it still loads tactic-run.fs through theorems.fs and aux-lemma.fs).
\ - lf-simp-locs ( goal i -- goal target? fvars ): whether the target is
\   a location, and the hypotheses named, in order, resolved in the main
\   goal's context after the set (tactic-core.fs's lf-with-location; no
\   at[ ] is the target alone); for at[ * ] (Location.wildcard) the target
\   and every hypothesis of the main goal that is a proposition nothing
\   else depends on (meta-tactic/goal.fs's lf-goal-nondep-prop-hyps).
\ Lean call list: elabSimpArgs -> lf-simp-args; simpOnlyBuiltins'
\ foldlM addConst -> lf-simp-only-set; Term.resolveId? -> the
\ rule's node (a constant's declaration, else lf-tac-elab-for-apply: an
\ identifier with no argument inserted, so a ¬ hypothesis's type is not
\ unfolded); isProp -> lf-meta-is-prop; mkSimpTheoremFromExpr ->
\ lf-simp-add-term; applyStarArg -> lf-simp-add-prop-hyps; getFVarIds ->
\ lf-with-location; getNondepPropHyps ->
\ lf-goal-nondep-prop-hyps.
\ Throws as the tactic words do. Untrusted: a rule only proposes
\ rewrites the kernel checks. State: none of its own.

require ../../lib/runs.fs
require ../tactic-api.fs
require ../meta-tactic/goal.fs
require ./theorems.fs
require ./preprocess.fs
require ./default-set.fs

501 lfa-lean s" Invalid argument: Variable" lfa-code: lfa-e-simp-not-prop
516 lfa-lean s" Invalid `←` modifier:" lfa-code: lfa-e-simp-symm-unfold
515 lfa-lean s" unexpected token '*'; expected ']'" lfa-code: lfa-e-star-item

begin-structure /sar
  field: sar-star   \ true: '* came (starArg)
  field: sar-kind   \ SimpKind: sar-k-simp, sar-k-dsimp or sar-k-simp-all
end-structure
/sar context-record: sar
0 constant sar-k-simp   1 constant sar-k-dsimp   2 constant sar-k-simp-all
: sar-simp-all? ( -- flag ) sar sar-kind @ sar-k-simp-all = ;

\ ---- The rules, each in order (elabSimpArgs, :411-471). A constant:
\ its origin un-erased (uneraseSimpEntry, :440), then mkSimpTheoremFromConst.
: sar-node-decl ( node -- d ) syn-a@ lfa-decl-name lf-menv-find lf-must ;
: sar-thm ( symm? d -- )
  swap 2dup lf-simp-decl-origin lf-simp-unerase true swap lf-simp-add-const ;
\ A declaration whose type is no proposition (elabDeclToUnfoldOrTheorem,
\ :268-285): with <- Lean's error 516, else mkSimpEntryOfDeclToUnfold.
: sar-unfold-name. ( name -- outcome )
  s"  " lf-pp-emit lf-tac-.name s"  is a declaration name to be unfolded" lf-pp-emit
  outcome-ok ;
: sar-symm-unfold ( d -- )
  lf-menv-name ['] sar-unfold-name. lf-tac-inline lfa-e-simp-symm-unfold lf-tac-stop ;
\ dsimp's kind takes the name to unfold alone (:281-282).
: sar-unfold ( symm? d -- )
  swap if sar-symm-unfold then
  sar sar-kind @ sar-k-dsimp = if lf-simp-add-unfold else lf-simp-add-unfold-decl then ;
: sar-decl ( symm? node -- )
  sar-node-decl dup lf-menv-type lf-is-prop! if sar-thm else sar-unfold then ;
\ A variable that is no proposition: a let (to unfold, slice SL3a), else
\ Lean's error naming it (Elab/Tactic/Simp.lean:292).
: sar-var-end. ( -- outcome )
  s"  is not a proposition or let-declaration" lf-pp-emit outcome-ok ;
: sar-var. ( e -- outcome ) ['] sar-var-end. lf-tac-spaced. ;
: sar-not-prop ( e -- )
  dup lf-fvar-let? if lf-tac-unported then
  ['] sar-var. lf-tac-inline lfa-e-simp-not-prop lf-tac-stop ;
\ A hypothesis's or a variable's node elaborates to its free variable.
: sar-hyp ( symm? node -- )
  lf-tac-elab-for-apply dup lf-infer! lf-is-prop! 0= if dup sar-not-prop then
  swap lf-simp-stx-origin lf-simp-add-term ;
: sar-one ( i k -- )
  2dup lf-tac-arg-symm? -rot lf-tac-arg dup syn-kind@ case
    syn-k-const of sar-decl endof
    syn-k-var of sar-hyp endof   syn-k-hyp of sar-hyp endof
    lf-tac-unported endcase ;
: lf-simp-rule ( i k -- ) sar-k-simp sar sar-kind ! sar-one ;
\ -' NAME (simpErase, :332-351, 446-455): after '*, or in simp_all's
\ brackets (eraseLocal), a hypothesis's origin .fvar h erased at once
\ (eraseCore); a constant's .decl c _ false through
\ erase (theorems.fs's lf-simp-erase: Lean's warning for a name not in
\ the set changes nothing). Not supported yet (99): a hypothesis before
\ '* (Lean resolves NAME as a global constant), a constant of a
\ simproc's type (Lean asks isSimproc, Simproc.lean:76, whether NAME has
\ simproc keys registered, and erases a simproc from the simprocs:
\ eraseSimproc; LeanForth's data has no such registry, so it stops at
\ the type: tests/front/tactics/simp-5/u-erase-simproc.lf), NAME with <-.
: sar-simproc? ( d -- flag )
  lf-menv-type dup s" Lean.Meta.Simp.Simproc" lf-meta-const-named?
  swap s" Lean.Meta.Simp.DSimproc" lf-meta-const-named? or ;
: sar-erase-decl ( node -- )
  sar-node-decl dup sar-simproc? outcome-unsupported and lf-must
  false lf-simp-decl-origin lf-simp-erase ;
: sar-erase-local ( node -- )
  sar sar-star @ sar-simp-all? or 0= if lf-tac-unported then
  lf-tac-elab-for-apply lf-simp-fvar-origin lf-simp-erase-core ;
: sar-erase-node ( node -- )
  dup syn-kind@ case
    syn-k-const of sar-erase-decl endof
    syn-k-var of sar-erase-local endof   syn-k-hyp of sar-erase-local endof
    lf-tac-unported endcase ;
\ -' NAME is two arguments (tactic-syntax.fs: -' runs before NAME is
\ read), the item, then NAME's value: the item takes it, and the value
\ is passed over as the argument after an erase item.
: sar-erase ( i k -- )
  1+ 2dup lf-tac-arg-symm? if lf-tac-unported then lf-tac-arg sar-erase-node ;
: sar-named? ( i k -- flag )
  dup 0= if 2drop false exit then 1- lf-tac-arg-mod lf-tac-mod-erase = ;
\ '* (simpStar): simp's alone, sar-starless refused it for the others.
: sar-star-item ( -- ) true sar sar-star ! ;
: sar-item ( i k mod -- )
  dup lf-tac-mod-erase = if drop sar-erase exit then
  lf-tac-mod-star = if 2drop sar-star-item exit then sar-one ;
: sar-rule ( i k -- ) 2dup sar-named? if 2drop exit then 2dup lf-tac-arg-mod sar-item ;
\ '* in dsimp's or simp_all's brackets: their syntax has no simpStar
\ (Init/Tactics.lean:735-736, 743-744), so Lean's parser refuses the step
\ before any item is elaborated (515).
: sar-star-or ( flag i k -- flag' ) lf-tac-arg-mod lf-tac-mod-star = or ;
: sar-star? ( i -- flag ) false swap ['] sar-star-or lf-tac-args-fold ;
: sar-starless ( i -- i )
  sar sar-kind @ sar-k-simp <> over sar-star? and if lfa-e-star-item lf-tac-stop then ;
\ '* (applyStarArg, :392-402): after the other items, every hypothesis
\ that is a proposition and not erased as .fvar h, origin .fvar h
\ (preprocess.fs's lf-simp-add-prop-hyps).
: sar-args ( i k0 kind -- )
  sar sar-kind ! false sar sar-star ! swap sar-starless swap ['] sar-rule lf-tac-args-from
  sar sar-star @ if lf-simp-add-prop-hyps then ;
: lf-simp-args-from ( i k0 -- ) sar-k-simp sar-args ;
: lf-simp-args ( i -- ) 0 lf-simp-args-from ;
: lf-dsimp-args ( i -- ) 0 sar-k-dsimp sar-args ;
: lf-simp-all-args ( i -- ) 0 sar-k-simp-all sar-args ;

\ ---- simp only's set (mkSimpContext, :565-567): simpOnlyBuiltins,
\ eq_self and iff_self, in a new set.
: sar-builtin ( c-addr u -- ) lfa-intern lf-menv-find lf-must true lf-simp-add-decl ;
: lf-simp-only-set ( -- )
  lf-simp-set-new s" eq_self" sar-builtin s" iff_self" sar-builtin ;
: lf-simp-only-guard ( i*x xt -- j*x ) catch lf-simp-set-new throw ;
\ A run on the default set (default-set.fs): the data refused while it ran
\ is error 504 in place of the run's own outcome (exit 4), the set made new
\ first.
504 outcome-invalid
  s" elaboration data refused: two simp records of a root key with one rank, or a gap"
  lfa-code: lfa-e-simp-ranks
: sar-refused ( code flag -- code ) if drop lfa-e-simp-ranks lf-tac-stop then ;
: lf-simp-default-guard ( i*x xt -- j*x )
  catch lf-simp-data-refused? lf-simp-set-new sar-refused throw ;

\ ---- simpLocation: whether the target is a location, and the hypotheses
\ named, in order (getFVarIds in the main goal's context, after the set);
\ at[ * ] the target and getNondepPropHyps of the main goal.
: sar-loc-hyp ( target? fvars fvar -- target? fvars' ) run-push lf-tac-must ;
: sar-loc-goal ( target? fvars -- true fvars ) nip true swap ;
: lf-simp-locs ( goal i -- goal target? fvars )
  dup lf-tac-loc-all? if drop true over lf-goal-nondep-prop-hyps exit then
  false swap 0 swap ['] sar-loc-hyp ['] sar-loc-goal lf-with-location ;
