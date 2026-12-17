\ split's goal operations for if-then-else (prover batch C, item 2):
\ Lean 4.35.0's splitTarget? and splitLocalDecl? (src/lean/Lean/Meta/
\ Tactic/Split.lean:329-375) for the if-then-else they find, with
\ findSplit? (SplitIf.lean:41-128), splitIfAt? (261-271),
\ simpIfTarget and simpIfLocalDecl under backward.split (its default
\ true; Init never sets it), splitIfTarget? and splitIfLocalDecl?
\ (316-341).
\ - lf-goal-split-target ( goal -- pos neg true | false ): splitTarget?
\   with splitIte: the goal's target instantiated; findSplit? of kind
\   both; an if-then-else (ite or dite) found is split (below); none
\   found, or both new goals as they were, is false with the goal as it
\   was (commitWhenSome?, meta-must.fs's lf-commit-when).
\ - lf-goal-split-local ( goal fvar -- pos neg true | false ):
\   splitLocalDecl?: the same in fvar's type, the new goals' fvar
\   simplified in place of the target.
\ - lf-split-cases-kind ( type -- c-addr u | 0 0 ): Elab/Tactic/
\   Split.lean:113-127's mkCasesHint word: conjunction (And), pair
\   (Prod); a structure with fields (isStructure, the structure
\   extension, which the data do not hold) not supported yet, as any
\   structure-like type with fields; none for one without (True).
\ Design (one search, then Lean's steps):
\ 1. findSplit? e .both: instantiateMVars, then FindSplitImpl.visit in
\    Lean's order, an explicit stack walk (lib/walk.fs, a growable
\    context walk; the meta budget its fuel): at each node the candidate
\    test first (isCandidate?: ite or dite applied to 5 arguments or
\    more whose getArg! 1 5, the 4th from the end, has no loose bound
\    variable gives its 5-argument prefix; a matcher's application,
\    which splitMatch would split, is not supported yet: 99, as is a
\    constant whose matcher facts the data lack); else a closed proof
\    (isProof) is passed over; else the children in Lean's order: a
\    lambda's body (not its binder), a projection's structure, an
\    annotation's child, a pi's domain then body, a let's value then
\    body, an application's arguments then its head, each argument at
\    or past the head's FunInfo (getFunInfo, read before any child is
\    visited: fun-info.fs keeps only the last) and the explicit ones
\    that are no proposition. Lean's visited set (a PtrSet) only spares
\    visits: a node seen again finds what it found before, nothing. go
\    then looks again in the condition of each if-then-else it finds
\    (cond, argument 1 of 5) and takes the innermost. The search of kind
\    ite in splitIfAt? (findIfToSplit?) finds the same term: no matcher
\    comes before it in the walk, or the first search had stopped there.
\ 2. splitIfAt?: byCasesDec cond dec with a fresh h (by-cases.fs's
\    lf-goal-by-cases-dec: h inaccessible, tags isTrue and isFalse).
\ 3. Each new goal simplified (simpIfTarget, simpIfLocalDecl): Simp.main
\    with getSimpContext (142-151): the set {ite_eq_left, ite_eq_right,
\    dite_eq_left, dite_eq_right} (addConst, post), the congruence
\    lemmas, neutralConfig with dsimp off (simp/main.fs's
\    lf-simp-neutral-with), no simprocs, the discharger below; the target
\    with mayCloseGoal false (lf-goal-apply-simp-target), a hypothesis
\    through simpLocalDecl (simp/goal.fs's lf-goal-simp-step-local).
\ 4. Neither goal changed: false, all undone (commitWhenSome?).
\ The discharger, discharge? (174-197, useDecide false): prop
\ instantiated; among the locals below lctxInitIndices (simp/main.fs's
\ lf-simp-lctx-init: none a binder visit made), the newest that is no
\ auxDecl (an implementation detail is not passed over) whose type is
\ isDefEq prop gives its free variable; else, prop being ¬¬q
\ (Expr.notNot?, no whnf), isDefEq q type gives not_not_intro q h; each
\ local both tests in that order. The proof is unified with the
\ metavariable (synthesizeArgs).
\ Lean call list: instantiateMVars -> lf-instantiate!; findSplit? ->
\ lf-split-find; isProof -> lf-is-proof!; hasLooseBVars -> lf-closed!;
\ getFunInfo -> lf-meta-fun-info; isMatcherAppCore? -> lf-menv-matcher?;
\ byCasesDec -> lf-goal-by-cases-dec; simpTarget -> msp-target-in;
\ simpLocalDecl -> lf-goal-simp-step-local; commitWhenSome? ->
\ lf-commit-when; findDeclRevM? -> find-last-index (lib/find.fs);
\ isDefEq -> lf-defeq!; mkConst/mkApp2 not_not_intro -> lf-mk-app-n.
\ Throws as meta-must.fs's words do. Untrusted: the kernel checks the
\ finished term. State: the walk msp-walk and four cells (msp-infos,
\ msp-hit, msp-q, msp-fvar), each written then read by one call with no
\ other in between, in the checker context (ADR 0009).
\ Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../../lib/lib.fs
require ../../lib/walk.fs
require ../../lib/context.fs
require ../../lib/find.fs
require ../../core/terms.fs
require ../../core/annotations.fs
require ../../core/projections.fs
require ../../core/let-terms.fs
require ../../present/binder-table.fs
require ../meta-must.fs
require ../meta-env.fs
require ../meta-spine.fs
require ../term-eqv.fs
require ../fun-info.fs
require ../whnf.fs
require ../app-builder.fs
require ../ctor-app.fs
require ../simp/theorems.fs
require ../simp/goal.fs
require ./by-cases.fs

lf-walk-room context-walk: msp-walk
1 cells context-record: msp-infos   \ the head's FunInfo: its parameters
1 cells context-record: msp-hit     \ the candidate the walk found
1 cells context-record: msp-q       \ the discharger's q of prop ¬¬q, else 0
1 cells context-record: msp-fvar    \ split at's hypothesis, else 0

\ ---- isCandidate? (SplitIf.lean:41-58).
: msp-ite-head? ( head -- flag )
  dup s" ite" lf-meta-const-named? swap s" dite" lf-meta-const-named? or ;
: msp-ite ( e n -- c true | false )
  dup 5 < if 2drop false exit then
  2dup dup 4 - lf-term-arg lf-closed! 0= if 2drop false exit then 5 - lf-term-fns true ;
: msp-matcher? ( head -- flag )
  dup lf-term-const? 0= if drop false exit then
  lf-const-name lf-menv-find lf-must lf-menv-matcher? lf-must ;
: msp-candidate ( e -- c true | false )
  dup lf-meta-head-args swap dup msp-ite-head? if drop msp-ite exit then
  msp-matcher? if lf-unported then 2drop false ;

\ ---- visitApp?'s arguments, pushed last first above the head (n >= 1:
\ do, not ?do, which would skip the one argument of n = 1).
: msp-want? ( i -- flag )
  dup msp-infos @ < 0= if drop true exit then
  lf-meta-param 0= swap lf-binder-default = and ;
: msp-infos! ( head n -- )
  over lf-closed! if lf-meta-fun-info lf-must else 2drop 0 then msp-infos ! ;
: msp-arg ( flag node i -- flag' node' )
  msp-want? if dup lf-term-second@ msp-walk walk-push rot and swap then lf-term-first@ ;
: msp-args ( head e n -- outcome )
  >r swap msp-walk walk-push swap r> 1- 0 swap do i msp-arg -1 +loop drop room>outcome ;
: msp-app ( e -- outcome ) dup lf-meta-head-args 2dup msp-infos! rot swap msp-args ;

\ ---- visit: the candidate, a closed proof passed over, the children.
: msp-push2 ( first second -- outcome ) msp-walk walk-push2 ;
: msp-one ( e -- outcome ) msp-walk walk-push-outcome ;
: msp-binder ( e -- outcome )
  dup lf-term-pi? if dup lf-term-second@ swap lf-term-first@ msp-push2 exit then
  lf-term-second@ msp-one ;
: msp-child ( e -- outcome )
  dup lf-term-tag@ lf-tag-projection = if lf-proj-struct msp-one exit then
  dup lf-annot? if lf-annot-child msp-one exit then drop outcome-ok ;
: msp-children ( e -- outcome )
  dup lf-meta-app? if msp-app exit then
  dup lf-term-binder? if msp-binder exit then
  dup lf-let? if dup lf-let-body swap lf-let-value msp-push2 exit then msp-child ;
: msp-proof? ( e -- flag ) dup lf-closed! if lf-is-proof! else drop false then ;
: msp-visit ( walk -- outcome )
  walk-node @ dup msp-candidate if msp-hit ! drop outcome-rejected exit then
  dup msp-proof? if drop outcome-ok exit then msp-children ;
\ find?: one walk, the found candidate's outcome rejected (its stop).
: msp-ran ( outcome -- c true | false )
  msp-walk walk-fuel @ lf-meta-budget!
  dup outcome-rejected = if drop msp-hit @ true exit then lf-must false ;
: msp-find ( e -- c true | false )
  lf-meta-budget msp-walk walk-budget drop ['] msp-visit msp-walk walk-run msp-ran ;
\ go: the innermost if-then-else of the conditions.
: msp-nested ( c -- c' ) begin dup 5 1 lf-term-arg msp-find while nip repeat ;
: lf-split-find ( e -- c true | false )
  lf-instantiate! msp-find dup if drop msp-nested true then ;

\ ---- discharge? (SplitIf.lean:174-197).
: msp-not-not ( prop -- q|0 )
  dup lf-not-app? if 1 0 lf-term-arg dup lf-not-app? if 1 0 lf-term-arg exit then then
  drop 0 ;
: msp-q-fits? ( type -- flag ) msp-q @ ?dup if swap lf-defeq! else drop false then ;
: msp-fits? ( prop k -- prop flag )
  lf-mctx-view swap lf-view-local dup lf-local-aux? if drop false exit then
  lf-local-fvar lf-fvar-type 2dup lf-defeq! if drop 0 msp-q ! true exit then msp-q-fits? ;
: msp-proof ( fvar -- p )
  msp-q @ ?dup 0= if exit then swap s" not_not_intro" lf-mk-const0 -rot 2 lf-mk-app-n ;
: msp-discharge ( x type -- flag )
  lf-instantiate! dup msp-not-not msp-q !
  lf-simp-lctx-init ['] msp-fits? find-last-index 0= if drop false exit then
  lf-mctx-fvar msp-proof lf-defeq! ;

\ ---- simpIfTarget, simpIfLocalDecl: Simp.main with split's methods.
: msp-set ( -- )
  lf-simp-set-new s" ite_eq_left" lf-simp-add-named s" ite_eq_right" lf-simp-add-named
  s" dite_eq_left" lf-simp-add-named s" dite_eq_right" lf-simp-add-named ;
: msp-simp ( e -- e' h ) ['] msp-discharge lf-simp-neutral-with ;
: msp-target-in ( goal -- goal' )
  lf-goal-not-assigned dup lf-goal-type lf-instantiate! dup msp-simp
  lf-goal-apply-simp-target ;
: msp-local-in ( goal fvar -- goal' )
  over lf-goal-not-assigned drop dup lf-fvar-type lf-instantiate! msp-simp
  lf-goal-simp-step-local ;
: msp-simp-goal ( goal -- goal' )
  msp-fvar @ ?dup if over ['] msp-local-in lf-with-goal exit then
  dup ['] msp-target-in lf-with-goal ;

\ ---- splitIfTarget?, splitIfLocalDecl?: the cases, each simplified;
\ neither changed is none.
: msp-changed ( goal -- goal' flag ) dup msp-simp-goal tuck <> ;
: msp-both ( pos neg -- pos' neg' flag )
  swap msp-changed rot msp-changed rot or ;
: msp-cases ( goal c -- pos neg )
  dup 5 1 lf-term-arg swap 5 2 lf-term-arg lf-goal-by-cases-dec ;
: msp-if ( goal c -- pos neg true | false )
  msp-cases msp-both dup 0= if nip nip then ;
: msp-split ( goal e -- pos neg true | false )
  lf-split-find 0= if drop false exit then msp-set msp-if ;
: msp-run ( goal e -- pos neg true | false ) ['] msp-split lf-commit-when ;
: msp-target ( goal -- pos neg true | false )
  0 msp-fvar ! lf-goal-not-assigned dup lf-goal-type msp-run ;
: lf-goal-split-target ( goal -- pos neg true | false ) dup ['] msp-target lf-with-goal ;
: msp-local ( goal fvar -- pos neg true | false )
  dup msp-fvar ! lf-fvar-type msp-run ;
: lf-goal-split-local ( goal fvar -- pos neg true | false )
  over ['] msp-local lf-with-goal ;

\ ---- mkCasesHint's kind.
: msp-fields? ( data -- flag ) lf-ity-ctors@ drop @ lf-menv-find lf-must lf-ctor-fields 0> ;
: msp-structure? ( head -- flag )
  lf-match-const-induct 0= if false exit then
  lf-menv-data! dup lf-structure-like? if msp-fields? else drop false then ;
: lf-split-cases-kind ( type -- c-addr u | 0 0 )
  lf-meta-head dup s" And" lf-meta-const-named? if drop s" conjunction" exit then
  dup s" Prod" lf-meta-const-named? if drop s" pair" exit then
  msp-structure? if lf-unported then 0 0 ;
base !   \ the BASE this file was loaded with
