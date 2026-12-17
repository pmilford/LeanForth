\ Simp's rules that need preprocess (plan row FE9, simp slice SL1b of
\ docs/design/TACTIC_SIMP.md; simp family slice 1): Lean 4.35.0's
\ preprocess (src/lean/Lean/Meta/Tactic/Simp/SimpTheorems.lean:319-390)
\ in both its modes, for mkSimpTheoremFromExpr's term (492-502) and for
\ mkSimpTheoremFromConst's constant (453-473).
\ - preprocess e type inv: type whnf'd (reducible, as both modes run),
\   then by its shape: a pi: its binders opened as locals
\   (forallTelescopeReducing, telescope.fs's lf-forall-open), e applied
\   to them walked on, every part closed over them (mkLambdaFVars and
\   mkForallFVars); an Eq: (e, type), with inv (Eq.symm e, rhs = lhs); an
\   Iff: (propext e, lhs = rhs), with inv (Eq.symm (propext e), rhs =
\   lhs); Not p: with inv Lean's error 503 "Invalid `←` modifier: Cannot
\   be applied to simp theorems of the form `¬ P`", its note naming p;
\   p an Eq to Bool.true (Bool.false): (Bool.of_not_eq_true e, lhs =
\   Bool.false) (of_not_eq_false, = Bool.true); else (eq_false e, p =
\   False); an And: its projections e.1 and e.2 walked on, the left first,
\   with the And's two sides as types; anything else p: with inv Lean's
\   error 502 "Invalid `←` modifier: Cannot be applied to a rule that
\   rewrites to `True`", its note naming p; else (eq_true e, p = True).
\   A Ne is no case of its own: whnf at reducible unfolds it (a reducible
\   definition) to Not, before Lean's ne? test, which so never holds
\   (review SHOULD FIX 3). In global mode an Eq's and an Iff's sides go
\   through checkBadRewrite (306): the left side reduced (discr-keys.fs's
\   lf-dt-reduce-root under simpGlobalConfig) a free variable that is the
\   right side: Lean's error 506 "Invalid simp theorem: Equation is
\   equivalent to" with the equation.
\ - lf-simp-add-term ( h inv o -- ): a hypothesis or term h, under
\   mkIndexConfig (lf-with-simp-index), preprocessed in term mode, each
\   part's proof added to the set with origin o (simp/theorems.fs's
\   lf-simp-add-hyp-as: head-only keys, post).
\ - lf-simp-add-prop-hyps ( -- ): every hypothesis of the current context
\   that is a proposition (meta-tactic/goal.fs's lf-prop-hyps, getPropHyps)
\   and whose origin .fvar h is not erased, added as above with origin
\   .fvar h, in order (applyStarArg, Elab/Tactic/Simp.lean:392-402: simp's
\   '*; SimpAll.lean:43-49: simp_all's rules).
\ - lf-simp-add-const ( d post inv -- ): mkSimpTheoremFromConst d, under
\   simpGlobalConfig (lf-with-simp-keys): C.{us} (d at its own universe
\   parameters, meta-env.fs's lf-meta-const-own) of a type that must be a
\   proposition (else unsupported: Lean's error "Expected a proposition"
\   is not ported); with inv, or when shouldPreprocess (311: the type's
\   telescope body no Eq; an Eq's sides go through checkBadRewrite), each
\   part preprocessed in global mode becomes a helper theorem
\   (aux-lemma.fs's lf-aux-lemma, kind _simp, its universe parameters
\   d's, defeq inv and d's defeq tag) whose constant is the set's theorem
\   (full keys, its helper's tag its rfl flag); else d itself. Each
\   theorem's origin is .decl d post inv (lf-simp-decl-origin).
\ - lf-simp-add-unfold-decl ( d -- ): mkSimpEntryOfDeclToUnfold
\   (SimpTheorems.lean:559-590) of a definition d, for simp [d]: a
\   projection function or reducible d (ignoreEquations, 534) goes in
\   toUnfold (theorems.fs's lf-simp-add-unfold); else d's equation
\   theorems (eqns.fs's lf-eqns-get: realized in the user's file where
\   Lean does it on demand, unsupported when the data left them out), the
\   i-th of n added as above (post, not inv, origin un-erased first) at
\   priority 100 - i (more than 100: 1, the last 0; lf-simp-with-prio),
\   and d in toUnfold too when it has smart unfolding or is not recursive
\   (unfoldEvenWithEqns, 550); d with no equations in toUnfold alone.
\ Lean call list: whnf -> lf-whnf-r!; forallTelescopeReducing ->
\ lf-forall-open; mkAppN -> lf-mk-app; mkLambdaFVars, mkForallFVars ->
\ lf-mk-lambda-fvars, lf-mk-forall-fvars; mkEq -> lf-mk-eq; mkEqSymm ->
\ lf-mk-eq-symm; mkPropExt, mkAppM -> lf-mk-app-m; mkEqFalse ->
\ lf-mk-eq-false; mkProj -> lf-proj-of; mkEqTrue -> lf-mk-eq-true;
\ reduceDT -> lf-dt-reduce-root; mkAuxLemma -> lf-aux-lemma;
\ mkSimpTheoremCore -> lf-simp-add-hyp-as, lf-simp-add-decl-as;
\ getPropHyps -> lf-prop-hyps.
\ Throws as meta-must.fs's words do, the errors as tactic errors.
\ Untrusted: a rule only proposes rewrites whose proofs the kernel checks;
\ a helper theorem is checked by the kernel like any other.
\ State: the walk's slabs spp-work (the terms to walk with their types,
\ the next on top, each with the count of locals over it), spp-xs (the
\ locals open, which a term with fewer cuts back; a local cut stays in the
\ view, as no term made later names it) and spp-out (the parts: proof
\ and type), and the record spp, each valid within one call; the locals
\ are dropped at its end.
\ Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../../lib/lib.fs
require ../../lib/slab.fs
require ../../lib/context.fs
require ../../lib/runs.fs
require ../../core/projections.fs
require ../telescope.fs
require ../tactic-msg.fs
require ../discr-keys.fs
require ../aux-lemma.fs
require ../eqns.fs
require ../meta-tactic/goal.fs
require ./theorems.fs

502 lfa-lean
  s" Invalid `←` modifier: Cannot be applied to a rule that rewrites to `True`"
  lfa-code: lfa-e-simp-symm-true
503 lfa-lean
  s" Invalid `←` modifier: Cannot be applied to simp theorems of the form `¬ P`"
  lfa-code: lfa-e-simp-symm-not
506 lfa-lean s" Invalid simp theorem: Equation is equivalent to"
  lfa-code: lfa-e-simp-bad-rewrite

begin-structure /spw  field: spw-e  field: spw-type  field: spw-n  end-structure
begin-structure /spo  field: spo-proof  field: spo-type  end-structure
/spw context-slab: spp-work
1 cells context-slab: spp-xs
/spo context-slab: spp-out
\ The walk's mode for one call (inv, global, the constant's source),
\ read deep in the walk; post and the origin go on the stack.
begin-structure /spp
  field: spp-inv  field: spp-n  field: spp-global  field: spp-e  field: spp-source
end-structure
/spp context-record: spp
: spp-n@ ( -- n ) spp spp-n @ ;
: spp-inv? ( -- flag ) spp spp-inv @ ;
: spp-push ( e type n -- )
  spp-work slab-claim-one lf-must tuck spw-n ! tuck spw-type ! spw-e ! ;
: spp-pop ( -- e type n )
  spp-work slab-last dup spw-e @ over spw-type @ rot spw-n @ spp-work slab-drop ;

\ ---- The refusals of inv, their note naming p (SimpTheorems.lean:370, 387).
: spp-to. ( c-addr u -- outcome )
  lf-pp-emit s" `, which should not be applied in the reverse direction" lf-pp-emit
  outcome-ok ;
: spp-to-true. ( -- outcome ) s"  to `True" spp-to. ;
: spp-to-false. ( -- outcome ) s"  to `False" spp-to. ;
: spp-note. ( p xt -- outcome )
  s\" \n\nNote: This simp theorem will rewrite" lf-pp-emit lf-tac-spaced. ;
: spp-true. ( p -- outcome ) ['] spp-to-true. spp-note. ;
: spp-false. ( p -- outcome ) ['] spp-to-false. spp-note. ;

\ ---- checkBadRewrite (306), in global mode only.
: spp-reduced ( lhs -- lhs' ) ['] lf-dt-reduce-root lf-with-simp-keys lf-must ;
: spp-bad? ( lhs' rhs -- flag ) over lf-meta-fvar? if lf-eqv! else 2drop false then ;
: spp-bad ( lhs' rhs -- )
  lf-mk-eq ['] lf-tac-indented. lf-tac-detail lfa-e-simp-bad-rewrite lf-tac-stop ;
: spp-check ( lhs rhs -- )
  spp spp-global @ 0= if 2drop exit then
  swap spp-reduced swap 2dup spp-bad? if spp-bad else 2drop then ;

\ ---- The leaves: a part and its type, closed over the locals open.
: spp-xs-n ( -- addr n ) spp-xs slab-base spp-n@ ;
: spp-leaf ( p t -- )
  spp-xs-n lf-mk-forall-fvars >r spp-xs-n lf-mk-lambda-fvars
  spp-out slab-claim-one lf-must tuck spo-proof ! r> swap spo-type ! ;
: spp-sides ( t -- lhs rhs ) lf-eq? drop rot drop ;
: spp-eq ( e t -- p t' )
  dup spp-sides 2dup spp-check spp-inv? 0= if 2drop exit then
  rot drop swap lf-mk-eq >r lf-mk-eq-symm r> ;
: spp-iff ( e t -- p t' )
  lf-meta-args2 2dup spp-check spp-inv? if swap then lf-mk-eq >r
  lf-mk-propext spp-inv? if lf-mk-eq-symm then r> ;
\ Not p with p an Eq to Bool.true or Bool.false (372-376), else p = False.
: spp-bool-side ( b -- code )   \ 1 Bool.true, 2 Bool.false, else 0
  dup s" Bool.true" lf-meta-const-named? if drop 1 exit then
  s" Bool.false" lf-meta-const-named? 2 and ;
: spp-bool-thm ( code -- c-addr u )
  1 = if s" Bool.of_not_eq_true" else s" Bool.of_not_eq_false" then ;
: spp-bool-rhs ( code -- t ) 1 = if s" Bool.false" else s" Bool.true" then lf-mk-const0 ;
: spp-not-bool-of ( e lhs code -- p t )
  >r swap r@ spp-bool-thm rot 1 lf-mk-app-m swap r> spp-bool-rhs lf-mk-eq ;
: spp-not-bool ( e p -- p' t true | e p false )
  dup lf-eq? 0= if false exit then
  spp-bool-side ?dup 0= if 2drop false exit then
  2swap 2drop spp-not-bool-of true ;
: spp-not-eq ( e p -- p' t ) s" False" lf-mk-const0 lf-mk-eq >r lf-mk-eq-false r> ;
: spp-not ( e p -- p' t )
  spp-inv? if dup ['] spp-false. lfa-e-simp-symm-not lf-tac-inline-stop then
  spp-not-bool 0= if spp-not-eq then ;
: spp-true ( e t -- p t' )
  spp-inv? if dup ['] spp-true. lfa-e-simp-symm-true lf-tac-inline-stop then
  dup s" True" lf-mk-const0 lf-mk-eq >r drop lf-mk-eq-true r> ;

\ ---- The inner nodes: a pi's binders opened, an And's two projections.
: spp-x+ ( fvar -- ) dup spp-xs slab-push lf-must spp spp-e @ swap lf-mk-app spp spp-e ! ;
: spp-open ( e t -- )
  swap spp spp-e ! ['] spp-x+ lf-forall-open spp spp-e @ swap spp-xs slab-count spp-push ;
: spp-proj ( e name i type -- ) >r lf-proj-of lf-must r> spp-n@ spp-push ;
: spp-split ( e t -- )   \ e.2 below e.1, so e.1 is walked first
  dup lf-meta-args2 2>r lf-meta-head lf-const-name
  2dup 1 2r> swap >r spp-proj 0 r> spp-proj ;

\ ---- preprocess's go: one term of the worklist.
: spp-leaf-of ( e t -- p t' )   \ an Eq, an Iff, a Not or anything else
  dup lf-eq-app? if spp-eq exit then
  dup lf-iff-app? if spp-iff exit then
  dup lf-not-app? if lf-term-second@ spp-not exit then spp-true ;
: spp-shaped ( e t -- )
  dup lf-term-pi? if spp-open exit then
  dup lf-and-app? if spp-split exit then spp-leaf-of spp-leaf ;
: spp-go ( e t n -- ) dup spp spp-n ! spp-xs slab-cut lf-whnf-r! spp-shaped ;
: spp-walk ( e t -- )
  spp-work slab-clear spp-xs slab-clear spp-out slab-clear
  0 spp-push begin spp-work slab-count while spp-pop spp-go repeat ;

\ ---- Term mode (preprocessProof, 486; mkSimpTheoremFromExpr, 499-502).
: spp-term ( h -- ) false spp spp-global ! dup lf-infer! lf-instantiate! spp-walk ;
: spp-indexed ( h -- ) ['] spp-term lf-with-simp-index ;
: spp-add ( o i -- o ) spp-out slab-at spo-proof @ over true swap lf-simp-add-hyp-as ;
: lf-simp-add-term ( h inv o -- )
  swap spp spp-inv ! swap ['] spp-indexed lf-with-new-locals
  spp-out slab-count 0 ?do i spp-add loop drop ;
\ Each proposition hypothesis h not erased as .fvar h, origin .fvar h.
: spp-hyp ( fvar -- outcome )
  dup lf-simp-fvar-erased? if drop outcome-ok exit then
  false over lf-simp-fvar-origin lf-simp-add-term outcome-ok ;
: lf-simp-add-prop-hyps ( -- ) lf-prop-hyps ?dup if ['] spp-hyp run-each lf-must then ;

\ ---- Global mode (mkSimpTheoremFromConst, 453-473).
: spp-src ( -- d ) spp spp-source @ ;
: spp-should? ( type -- flag )   \ shouldPreprocess (311)
  ['] drop lf-forall-open dup lf-eq-app? 0= if drop true exit then
  spp-sides spp-check false ;
: spp-const-type ( -- e type )   \ the constant at its own universes
  spp-src lf-meta-const-own lf-must dup lf-infer! lf-instantiate! ;
\ lean4export writes one node for types equal up to binder kinds, so d's
\ stored type may carry another declaration's (meta-env.fs) and a helper
\ made from it would too, where Lean's has d's own (the data's): such a d
\ is not supported yet (Std.lt_iff_le_and_not_ge's [LT α] stored as {}).
: spp-node-kind ( pi -- kind ) 0 swap lf-pres-kind@ if nip then ; \ none: explicit
: spp-kind-differs? ( pi k -- flag ) \ binder k: d's kind (telescope.fs) not the node's
  over spp-src rot lf-binder-kind! swap spp-node-kind <> ;
: spp-kinds-differ? ( type -- flag )
  0 begin over lf-term-pi? while 2dup spp-kind-differs? if 2drop true exit then
    1+ swap lf-term-second@ swap repeat 2drop false ;
: spp-helped ( e type -- plain? ) \ each part a helper (465-470)
  dup spp-kinds-differ? if lf-unported then spp-walk false ;
: spp-const-body ( -- plain? )   \ true: d itself is the theorem
  true spp spp-global ! spp-const-type dup lf-is-prop! 0= if lf-unported then
  spp-inv? 0= if dup spp-should? 0= if 2drop true exit then then spp-helped ;
: spp-const-walk ( -- plain? ) ['] spp-const-body lf-with-simp-keys ;
\ Each part a helper theorem (465-470), then the set's theorem.
: spp-defeq ( -- flag ) spp-inv? dup if drop spp-src lf-defeq-tag? then ;
: spp-part ( i -- type proof )
  spp-out slab-at dup spo-type @ lf-instantiate! swap spo-proof @ lf-instantiate! ;
: spp-helper ( post o i -- )
  spp-part spp-src spp-defeq lf-aux-simp lf-aux-lemma drop -rot lf-simp-add-decl-as ;
: spp-helpers ( d post o -- ) spp-out slab-count 0 ?do 2dup i spp-helper loop 2drop drop ;
\ The request: the walk's mode and source kept, d's origin .decl d post inv.
: spp-request ( d post inv -- d post o )
  dup spp spp-inv ! >r over spp spp-source ! over r> lf-simp-decl-origin ;
: lf-simp-add-const ( d post inv -- )
  spp-request ['] spp-const-walk lf-with-new-locals
  if lf-simp-add-decl-as exit then ['] spp-helpers lf-with-simp-keys ;

\ ---- mkSimpEntryOfDeclToUnfold (559-590): ignoreEquations (534) puts
\ a projection function or reducible definition in toUnfold alone; else
\ getEqnsFor?'s theorems (eqns.fs), the i-th of n at priority 100 - i
\ (more than 100: 1, the last 0), each un-erased first (Elab/Tactic/
\ Simp.lean:440); toUnfold too when unfoldEvenWithEqns (550: smart
\ unfolding, or not recursive), or when there are none.
: spu-ignore? ( d -- flag )
  dup lf-menv-proj-fn? lf-must if drop true else lf-menv-reducible? lf-must then ;
: spu-recursive? ( d -- flag ) lf-menv-elab dup if drop lf-recursive? lf-must then ;
: spu-even? ( d -- flag )
  dup lf-menv-smart? lf-must if drop true else spu-recursive? 0= then ;
: spu-prio ( n i -- prio ) over 100 > if 1+ = if 0 else 1 then exit then nip 100 swap - ;
: spu-add ( eqn -- ) true false lf-simp-add-const ;
: spu-eqn ( n i eqn -- )
  dup false lf-simp-decl-origin lf-simp-unerase
  -rot spu-prio ['] spu-add lf-simp-with-prio ;
: spu-eqn-at ( a n i -- a n ) >r over r@ cells + @ over r> rot spu-eqn ;
: spu-eqns ( a n -- ) dup 0 ?do i spu-eqn-at loop 2drop ;
: lf-simp-add-unfold-decl ( d -- )
  dup spu-ignore? if lf-simp-add-unfold exit then
  dup lf-eqns-get dup 0= if 2drop lf-simp-add-unfold exit then
  spu-eqns dup spu-even? if lf-simp-add-unfold else drop then ;

base !   \ the BASE this file was loaded with
