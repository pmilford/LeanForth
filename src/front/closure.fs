\ The closure of a term over the local variables it uses: Lean 4.35.0's
\ Closure.mkValueTypeClosure (src/lean/Lean/Meta/Closure.lean:342-391)
\ with zetaDelta := true, as mkAuxTheorem calls it (:457-460); its first
\ caller is by-omega (omega/omega.fs), whose proof becomes a theorem of
\ its own over the hypotheses it uses.
\ - lf-value-type-closure ( type value -- type' value' fvars ): every free
\   variable of type and value, and of their types in turn, abstracted:
\   type' the pi over them, value' the lambda, each binder the local's
\   name, kind and type (mkForall and mkLambda of the new local
\   declarations, whose order is the local context's: process picks the
\   latest first and the declarations are reversed, :347-350), fvars the
\   run of the variables in that order (exprArgs, the arguments the
\   helper is applied to).
\ Not supported yet (unsupported): a let variable (zetaDelta would put
\ its value in), a metavariable (a hole the closure would abstract), a
\ variable that is no hypothesis of the current view (an implementation
\ detail). Level parameters are left as they are: mkValueTypeClosure
\ renames them u_1, u_2 ... in their order of first use, which leaves a
\ term over the parameters u_1 ... un unchanged when they are first used
\ in that order; a caller that needs the renaming refuses a term with
\ parameters (lf-term-no-params?).
\ Throws as meta-must.fs's words do. Untrusted: the kernel checks the
\ helper. State: the record clo (the set being built) and the slab
\ clo-xs (the ordered variables), valid until the next call.

require ./meta-must.fs
require ./telescope.fs
require ./term-find.fs
require ./meta-tactic/goal.fs
require ../lib/runs.fs
require ../lib/slab.fs
require ../lib/context.fs

begin-structure /clo  field: clo-set  end-structure
/clo context-record: clo
1 cells context-slab: clo-xs

: clo-fvar? ( leaf -- flag ) lf-term-tag@ lf-tag-fvar = ;
: clo-new? ( fvar -- flag ) clo clo-set @ run-has? 0= ;
: clo-add ( fvar -- ) clo clo-set @ swap lf-run+ clo clo-set ! ;
: clo-leaf ( fvar -- )
  dup lf-fvar-let? if drop outcome-unsupported lf-term-find-refuse exit then
  dup clo-new? if clo-add else drop then ;
: clo-note ( x leaf -- x false )
  dup lf-term-tag@ lf-tag-mvar = if drop outcome-unsupported lf-term-find-refuse false
  exit then
  dup clo-fvar? if clo-leaf else drop then false ;
: clo-scan ( e -- ) 0 ['] clo-note lf-term-holds-with? lf-must drop ;
\ process: each variable's type scanned in turn, the set growing.
: clo-types ( -- )
  0 begin dup clo clo-set @ run-count < while clo clo-set @ over run@ lf-infer!
  lf-instantiate! clo-scan 1+ repeat drop ;
: clo-keep ( fvar -- ) dup clo-new? if drop else clo-xs slab-push lf-must then ;
: clo-xs-n ( -- addr n ) clo-xs slab-count dup if 0 clo-xs slab-at swap else 0 swap then ;
: clo-order ( -- addr n )
  clo-xs slab-clear lf-local-hyps dup run-count 0 ?do dup i run@ clo-keep loop drop
  clo-xs slab-count clo clo-set @ run-count <> if lf-unported then clo-xs-n ;

\ instantiateMVars of the type and the value, before and after.
: clo-made ( a b -- a' b' ) lf-instantiate! swap lf-instantiate! swap ;
: lf-value-type-closure ( type value -- type' value' fvars )
  0 clo clo-set !  clo-made over clo-scan dup clo-scan clo-types clo-order 2>r
  2r@ lf-mk-lambda-fvars swap 2r@ lf-mk-forall-fvars swap clo-made 2r> lf-run-cells ;
