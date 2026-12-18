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
\   helper is applied to). Each universe parameter becomes u_i (collectLevel,
\   :150-166), i its place in the order the closure meets them: the
\   type's, the value's (a function before its argument, a binder's type
\   before its body, a constant's universes from the left, a max's left
\   side first: elab-level.fs's lf-level-first), then the variables'
\   types from the latest (process picks the latest first, :250-311).
\ - lf-closure-universes ( -- addr n ): the last closure's u_1 .. u_n
\   (levelParams, the helper's universe parameters), names in cells.
\ - lf-closure-level-args ( -- l1 .. ln n ): the parameters they stand
\   for (levelArgs, the helper's universes where it is used).
\ Not supported yet (unsupported): a let variable (zetaDelta would put
\ its value in), a metavariable or level metavariable (a hole the closure
\ would abstract), more than 8 universe parameters (a declaration's
\ room), a variable that is no hypothesis of the current view (an
\ implementation detail).
\ Throws as meta-must.fs's words do. Untrusted: the kernel checks the
\ helper. State: the records clo (the set being built) and clu (the
\ universes) and the slab clo-xs (the ordered variables), valid until the
\ next call.

require ./meta-must.fs
require ./telescope.fs
require ./term-find.fs
require ./meta-tactic/goal.fs
require ./elab-level.fs
require ./level-params.fs
require ./level-simp.fs
require ../lib/find.fs
require ../lib/runs.fs
require ../lib/slab.fs
require ../lib/context.fs

begin-structure /clo  field: clo-set  end-structure
/clo context-record: clo
1 cells context-slab: clo-xs

: clo-new? ( fvar -- flag ) clo clo-set @ run-has? 0= ;
: clo-add ( fvar -- ) clo clo-set lf-run+! ;
: clo-leaf ( fvar -- )
  dup lf-fvar-let? if drop outcome-unsupported lf-term-find-refuse exit then
  dup clo-new? if clo-add else drop then ;
: clo-note ( x leaf -- x false )
  dup lf-term-tag@ lf-tag-mvar = if drop outcome-unsupported lf-term-find-refuse false
  exit then
  dup lf-tag-fvar lf-term-tag? if clo-leaf else drop then false ;
\ The scan skips a node whose word shows no free variable and no term
\ metavariable, the root first, as Lean's visitExpr does one with none of
\ these and no universe parameter (Closure.lean:139): this scan collects
\ only variables (the universes apart, below), and clo-note sees no leaf
\ but those two kinds.
: clo-scan ( e -- )
  dup lf-term-fvar-mvar-free? if drop exit then
  0 ['] clo-note ['] lf-term-fvar-mvar-free? lf-term-holds-skip-with? lf-must drop ;
\ process: each variable's type scanned in turn, the set growing.
: clo-types ( -- )
  0 begin dup clo clo-set @ run-count < while clo clo-set @ over run@ lf-infer!
  lf-instantiate! clo-scan 1+ repeat drop ;
: clo-keep ( fvar -- ) dup clo-new? if drop else clo-xs slab-push lf-must then ;
: clo-xs-n ( -- addr n ) clo-xs slab-count dup if 0 clo-xs slab-at swap else 0 swap then ;
: clo-order ( -- addr n )
  clo-xs slab-clear lf-local-hyps dup run-count 0 ?do dup i run@ clo-keep loop drop
  clo-xs slab-count clo clo-set @ run-count <> if lf-unported then clo-xs-n ;

\ ---- The universes: rounds of a search for the first parameter not yet
\ met (or a level metavariable) in the type, the value, then the
\ variables' types from the latest; each one met is the next levelArg.
begin-structure /clu
  field: clu-n
  lf-decl-universe-capacity cells +field clu-args    \ the parameters met
  lf-decl-universe-capacity cells +field clu-names   \ their names
  lf-decl-universe-capacity cells +field clu-us      \ u_1 .. u_n
  lf-decl-universe-capacity cells +field clu-new     \ their levels
end-structure
/clu context-record: clu
: clu-at ( i xt -- addr ) clu swap execute swap cells + ;
: clu-put ( x i xt -- ) clu-at ! ;
: clu-arg@ ( i -- level ) ['] clu-args clu-at @ ;
: clu-arg= ( level i -- level flag )   \ the same parameter's name
  clu-arg@ lf-level-first@ over lf-level-first@ = ;
: clu-met? ( level -- flag ) clu clu-n @ ['] clu-arg= find-index dup if nip then ;
: clo-unmet? ( level -- flag )
  dup lf-level-mvar-live? if drop true exit then
  dup ld-param? if clu-met? 0= else drop false then ;
: clo-in ( level|0 e -- level|0 )
  over if drop exit then nip ['] clo-unmet? lf-level-first lf-must ;
: clo-latest ( i -- type )   \ the type of the i-th variable from the latest
  clo-xs slab-count swap - 1- clo-xs slab-at @ lf-infer! lf-instantiate! ;
: clo-in-types ( level|0 -- level|0 )
  clo-xs slab-count 0 ?do dup if leave then i clo-latest clo-in loop ;
: clo-first ( type value -- type value level|0 )
  2dup >r 0 swap clo-in r> clo-in clo-in-types ;
: clo-met ( level -- )
  dup ld-param? 0= clu clu-n @ lf-decl-universe-capacity = or if lf-unported then
  clu clu-n @ ['] clu-args clu-put 1 clu clu-n +! ;
: clo-u ( i -- )   \ entry i's name, u_i+1 and its level
  dup clu-arg@ lf-level-first@ over ['] clu-names clu-put
  dup 1+ lf-universe-name 2dup swap ['] clu-us clu-put
  lf-level-param 0= if -1 outcome-full lf-must then swap ['] clu-new clu-put ;
: clo-levels ( type value -- type value )
  0 clu clu-n !  begin clo-first ?dup while clo-met repeat
  clu clu-n @ 0 ?do i clo-u loop ;
: clo-renamed ( e -- e' )
  0 ['] clu-names clu-at 0 ['] clu-new clu-at clu clu-n @
  lf-meta-instantiate-level-params lf-must ;
: lf-closure-universes ( -- addr n ) 0 ['] clu-us clu-at clu clu-n @ ;
: lf-closure-level-args ( -- l1 .. ln n ) clu clu-n @ dup 0 ?do i clu-arg@ swap loop ;

\ instantiateMVars of the type and the value, before and after.
: clo-closed ( type value addr n -- type' value' )
  2>r clo-levels 2r@ lf-mk-lambda-fvars swap 2r> lf-mk-forall-fvars swap mtg-inst2 ;
: lf-value-type-closure ( type value -- type' value' fvars )
  0 clo clo-set !  mtg-inst2 over clo-scan dup clo-scan clo-types clo-order 2dup 2>r
  clo-closed clo-renamed swap clo-renamed swap 2r> lf-run-cells ;
