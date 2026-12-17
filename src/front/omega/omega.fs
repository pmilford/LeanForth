\ The omega algorithm and its tactic's core: Lean 4.35.0's omegaImpl,
\ splitDisjunction, omega and omegaTactic's body (src/lean/Lean/Elab/
\ Tactic/Omega/Frontend.lean:614-696), over omega/facts.fs and
\ problem.fs. Its caller is by-omega (tactics/omega.fs).
\ - lf-omega-false ( fvars -- prf ): in the current goal's context,
\   omega's proof of False from the hypotheses fvars (a run, the local
\   context's order): OmegaM.run (omegaImpl { facts }); the case splits
\   on disjunctions last found first, each branch in a local h₁ or h₂.
\ - lf-omega-goal ( goal -- ): omegaTactic's body on a goal of the
\   current view: falseOrByContra, then the proof of False hidden in a
\   helper theorem over the hypotheses it uses (mkAuxTheorem, zetaDelta:
\   closure.fs and aux-lemma.fs, kind _proof), the goal assigned with it.
\ - om-fail-hook ( -- ): what to do when omega finds no contradiction
\   and no usable constraint (Lean's error "omega could not prove the
\   goal" with formatErrorMessage's first line); the tactic sets it.
\ Not supported yet (unsupported): the error's counterexample text for a
\ problem with constraints (formatErrorMessage's second case); a helper
\ whose closure has universe parameters (Lean renames them u_1, u_2 ...).
\ Throws as meta-must.fs's words do. Untrusted: the kernel checks the
\ helper and the proof. State: none of its own.

require ./facts.fs
require ../closure.fs
require ../aux-lemma.fs
require ../meta-tactic/false-or-by-contra.fs
require ../../author/declarations.fs

defer om-fail-hook ( -- )
: om-no-hook ( -- ) lf-reject ;
' om-no-hook is om-fail-hook
: om-fail ( m -- ) mp-pb pb-empty? if om-fail-hook then lf-unported ;

\ ---- splitDisjunction (Frontend.lean:620-646): q holds m, the
\ disjunction h (the list's head), the rest t and h's type through whnfD.
defer om-impl ( m -- e )
: q-ty ( q i -- ty ) swap om-4@ swap 2 lf-meta-nth-arg ;
: q-mt ( q -- m t ) dup om-1@ swap om-3@ ;
: om-lam ( e fvar -- e' ) 1 om-claim cell+ tuck ! 1 lf-mk-lambda-fvars ;
: om-branch ( m t h -- m' )   \ {m with facts := [h], disjunctions := t}, its own problem
  lf-run1 rot mp-copy 2 om-put 3 om-put dup mp-pb pb-copy swap 1 om-put ;
: try-h1 ( m t h1 -- p1|0 )
  dup >r om-branch om-process 0= if drop r> drop 0 exit then om-impl r> om-lam ;
: try-h2 ( m t h2 -- p2 ) dup >r om-branch om-impl r> om-lam ;
: split-1 ( m t ty1 -- p1|0 )   \ withoutModifyingState
  om-save 2>r s" h₁" lfa-intern lf-binder-default ['] try-h1 lf-with-local-decl
  2r> om-restore ;
: split-2 ( m t ty2 -- p2 )
  s" h₂" lfa-intern lf-binder-default ['] try-h2 lf-with-local-decl ;
: or-elim ( q -- f ) dup 0 q-ty swap 1 q-ty s" False" lf-mk-const0 3 s" Or.elim" om-call ;
: split-both ( q p1 -- e )   \ Or.elim ty1 ty2 False h p1 p2
  >r dup or-elim over om-2@ lf-mk-app r> lf-mk-app swap
  dup q-mt rot 1 q-ty split-2 lf-mk-app ;
: split-q ( m -- q )
  dup mp-disj dup 0 run@ swap 1 run-after lf-must over lf-infer! lf-whnf-d!
  lf-meta-cleanup-annotations dup 2 s" Or" lf-meta-app-of? 0= if lf-reject then om-rec4 ;
: om-split ( m -- e )
  dup mp-disj run-count 0= if om-fail then split-q
  dup q-mt 2 pick 0 q-ty split-1 ?dup if split-both exit then
  q-mt 3 om-mp! recurse ;

\ ---- omegaImpl (Frontend.lean:649-664): the facts read, the problem
\ eliminated; possible: a case split, else its proof of False.
: om-false ( p -- e ) pb-false @ om-proof lf-instantiate! ;
:noname ( m -- e )
  om-process drop dup mp-pb dup pb-ok @ if pb-eliminate then
  dup pb-ok @ if drop om-split else nip om-false then ; is om-impl
: om-start ( fvars -- e ) 0 pb-new swap 0 0 om-mp om-impl ;
: lf-omega-false ( fvars -- prf ) ['] om-start lf-omega-run ;

\ ---- omegaTactic's body (Frontend.lean:683-696).
: om-proof-kind ( -- c-addr u ) s" _proof" ;
\ lf-aux-lemma takes the helper's universe parameters from a declaration:
\ the closure's are none (no-params?), as False's.
: om-src ( -- d ) s" False" lfa-intern lf-menv-find? 0= if lf-unported then ;
: no-params? ( type value -- flag ) lf-term-no-params? swap lf-term-no-params? and ;
: om-aux ( type value -- name )
  om-src false ['] om-proof-kind lf-aux-lemma drop lf-menv-name ;
: om-helper ( type value -- e )   \ mkAuxTheorem type value (zetaDelta := true)
  lf-value-type-closure >r 2dup no-params? 0= if lf-unported then
  om-aux 0 lf-mk-const-id r> lf-mk-app-run ;
: om-close ( goal -- )
  dup lf-goal-type lf-local-hyps lf-omega-false om-helper lf-mvar-assign lf-must ;
: lf-omega-goal ( goal -- )
  lf-goal-false-or-by-contra ?dup if dup ['] om-close lf-with-goal then ;
