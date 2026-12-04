\ Unfolding one definition in a term (simp family slice 2, plan row
\ 9.4.8z19): Lean 4.35.0's Meta.unfold (src/lean/Lean/Meta/Tactic/
\ Unfold.lean:19-32) with getUnfoldEqnFor? (Meta/Eqns.lean:312-332).
\ Public word:
\   lf-unfold-decl ( e name -- e' )  unfold e name: when name has an
\       eq_def theorem (getUnfoldEqnFor? with nonRec false: eqn-data.fs's
\       lf-unfold-eqn-for, which the data gives a recursive definition
\       alone), Simp.main with pre tryTheorem? of it and reduceMatcher?
\       (Unfold.lean:21-31): not supported yet (thrown unsupported); a
\       declaration of the user's file has none (it has no data, and
\       LeanForth's text makes no recursive definition); data older than
\       format 4.2, or a declaration whose equations the export left out,
\       answers unsupported (eqn-data.fs), never "none"; else deltaExpand
\       e (· == name) (meta-tactic/delta.fs's lf-delta-expand: the term
\       with no proof, Simp.Result's proof? none). An unknown name is
\       invalid (a fault: the tactic gives a constant).
\ Lean call list: getUnfoldEqnFor? -> muf-eq-def?; deltaExpand ->
\ lf-delta-expand.
\ Untrusted: only the kernel's check of the finished term decides.
\ State: none of its own. Throws as meta-must.fs's words do.

require ../meta-env.fs
require ../eqn-data.fs
require ../meta-must.fs
require ./delta.fs

\ getUnfoldEqnFor? d: the data's eq_def, none for a declaration of the
\ text (no data of its own: lf-menv-elab).
: muf-eq-def? ( d -- flag )
  lf-menv-elab if lf-unfold-eqn-for lf-must nip else false then ;
: lf-unfold-decl ( e name -- e' )
  dup lf-menv-find lf-must muf-eq-def? if lf-unported then lf-delta-expand ;
