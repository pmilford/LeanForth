\ Unfolding one definition in a term (simp family slice 2, plan row
\ 9.4.8z19): Lean 4.35.0's Meta.unfold (src/lean/Lean/Meta/Tactic/
\ Unfold.lean:14-29) with getUnfoldEqnFor? (Meta/Eqns.lean:312-332).
\ Public word:
\   lf-unfold-decl ( e name -- e' h )  unfold e name: when name has an
\       eq_def theorem (getUnfoldEqnFor? with nonRec false: eqns.fs's
\       lf-unfold-eqn-get, the data's eq_def: the library's own, recursive
\       definition or not, else a recursive definition's, realized in the
\       user's file where Lean does so, the helper counter moved),
\       Simp.main of e with Meta.unfold's methods (simp/main.fs's
\       lf-simp-unfold: neutral configuration, pre tryTheorem? of the
\       eq_def and reduceMatcher? of its result, done): the result and its
\       proof h; a declaration of the user's file has none (no data, and
\       LeanForth's text makes no recursive definition); data older than
\       format 4.2, or a definition whose equations the export left out,
\       answers unsupported (eqns.fs), never "none"; else deltaExpand e
\       (· == name) (meta-tactic/delta.fs's lf-delta-expand) with no proof
\       (lf-simp-none: Simp.Result's proof? none). An unknown name is
\       invalid (a fault: the tactic gives a constant).
\ Lean call list: getUnfoldEqnFor? -> lf-unfold-eqn-get; Simp.main ->
\ lf-simp-unfold, with mkContext's set of one theorem -> lf-simp-set-new,
\ lf-simp-thm-of; deltaExpand -> lf-delta-expand.
\ Untrusted: only the kernel's check of the finished term decides.
\ State: none of its own (simp's set, made anew). Throws as meta-must.fs's
\ words do.

require ../meta-env.fs
require ../eqns.fs
require ../meta-must.fs
require ../simp/goal.fs
require ./delta.fs

: muf-simp ( e thm -- e' h ) lf-simp-set-new lf-simp-thm-of lf-simp-unfold ;
: lf-unfold-decl ( e name -- e' h )
  dup lf-menv-find lf-must lf-unfold-eqn-get if nip muf-simp exit then
  lf-delta-expand lf-simp-none ;
