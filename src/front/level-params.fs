\ Universe-parameter instantiation of the front end (plan FE1c; ADR 0021
\ D6), ports of Lean 4.35.0's Level.instantiateParams (Lean/Level.lean:
\ substParams with getParamSubst) and Expr.instantiateLevelParams
\ (Lean/Util/InstantiateLevelParams.lean), which put a constant's
\ universe arguments into its type or value (delta, inferType).
\ - lf-meta-level-params ( level names levels n -- level' outcome ): the
\   parameter names[i] becomes levels[i] (the first equal name, as
\   getParamSubst), for n names and levels in cells at the two addresses.
\   A level without parameters is kept, so is one whose parameter is not
\   named; a successor whose part changes is a new successor; a max or
\   imax over a parameter is rebuilt as Lean's updateMax! and updateIMax!
\   do: with mkLevelMax' or mkLevelIMax' when a part changes, else
\   simplified by simpLevelMax' or simpLevelIMax' (level-simp.fs).
\ - lf-meta-instantiate-level-params ( term names levels n -- term'
\   outcome ): every Sort's level and every constant's universe arguments
\   in term, as above; a node whose data word shows no parameter (Lean's
\   hasLevelParam test) is kept, so is a node whose parts do not change;
\   a constant gets a new reference with its levels' images (level-map.fs,
\   shared with mvars.fs's instantiation), a binder keeps its name and kind,
\   a smart-unfolding annotation (core/annotations.fs, Lean's mdata) its
\   key over its child's image (a `_sunfold` body's recursive call is
\   under one); with n = 0 the term is returned as it is, as Lean does for
\   empty lists.
\ Both walks are dag-walk.fs's, one over levels and one over terms (a
\ memo per node, heap stacks: no depth needs the host's stacks, plan task
\ 6.2.0); the level walk runs inside the term walk's builds.
\ Outcomes: ok; invalid for a negative count or a term or level not in
\ the store; full when a store or the heap has no room. Untrusted
\ front-end code.
\ - lf-meta-level-images ( node walk -- i1 i2 ) and lf-meta-level-parts
\   ( node walk -- i1 i2 node kept? ): a max's or imax's parts' images in
\   a level walk, the second with whether they are its own; mvars.fs's
\   level walks use them too.
\ Words: lf-meta-level-params, lf-meta-instantiate-level-params,
\ lf-meta-level-images, lf-meta-level-parts.
\ State: the record lp-state (the substitution and the walks), a member of
\ the checker context (ADR 0009).

require ../lib/lib.fs
require ../core/terms.fs
require ../core/levels.fs
require ../core/generation-handles.fs
require ../core/constant-references.fs
require ../core/constant-term-boundary.fs
require ../core/tagged-sort-boundary.fs
require ../core/annotations.fs
require ../present/binder-table.fs
require ./dag-walk.fs
require ./meta-spine.fs
require ./offset-walk.fs
require ./level-simp.fs
require ./level-map.fs

begin-structure /lp
  field: lp-names-at     \ address of the parameter names' cells
  field: lp-levels-at    \ address of their levels' cells
  field: lp-n            \ how many
  /dw +field lp-dw       \ the term walk
  /dw +field lp-ldw      \ the level walk
end-structure
/lp context-record: lp-state

\ The substitution: Lean's getParamSubst, the first equal name.
: lp-count ( -- n ) lp-state lp-n @ ;
: lp-name ( i -- name ) lp-state lp-names-at @ cell-at@ ;
: lp-arg ( i -- level ) lp-state lp-levels-at @ cell-at@ ;
: lp-index ( name -- i true | false )
  lp-count 0 ?do dup i lp-name = if drop i true unloop exit then loop drop false ;
: lp-set ( names levels n -- ) lp-state lp-names-at cell-triple! ;

\ Levels: Lean's substParams. A level's parts are visited when it holds
\ a parameter (hasParam); a named parameter is its level.
: lp-arity ( level -- n )
  dup ls-succ? if drop 1 else ls-tag lf-level-binary-tag? 2 and then ;
: lp-second-pending ( node walk n -- child true | false )
  1 = if 2drop false else swap lf-level-second@ swap dw-want then ;
: lp-open-arity ( level -- n ) dup lf-level-params? swap lp-arity and ;
: lp-l-pending ( node walk -- child true | false )
  over lp-open-arity ?dup 0= if 2drop false exit then
  >r over lf-level-first@ over dw-want if nip nip r> drop true exit then
  r> lp-second-pending ;
: lp-lrefuse ( outcome -- ) lp-state lp-ldw dw-refuse ;
: lp-l-result ( w outcome -- w ) dup ok? if drop else lp-lrefuse then ;
\ A max's or imax's parts' images in a level walk, and with kept? when
\ both are its own parts (Lean's ptrEq test in updateMax!), shared with
\ mvars.fs's instantiation.
: lf-meta-level-images ( node walk -- i1 i2 )
  over lf-level-first@ over dw-image -rot swap lf-level-second@ swap dw-image ;
: lp-l-same? ( i1 i2 node -- i1 i2 flag )
  >r 2dup r@ lf-level-second@ = swap r> lf-level-first@ = and ;
: lf-meta-level-parts ( node walk -- i1 i2 node kept? )
  over >r lf-meta-level-images r@ lp-l-same? r> swap ;
: lp-l-binary ( node walk -- image ) lf-meta-level-parts lf-meta-update lp-l-result ;
: lp-l-succ ( node walk -- image )
  over lf-level-first@ swap dw-image 2dup swap lf-level-first@ = if drop exit then
  nip lf-level-succ room-result lp-l-result ;
: lp-mapped ( param -- level true | false )
  lf-level-first@ lp-index if lp-arg true else false then ;
: lp-l-param ( node -- image ) dup lp-mapped if nip then ;
\ A level holding a parameter is a parameter, a successor, a max or an
\ imax; the last two, the case's default, rebuild their two parts.
: lp-l-build ( node walk -- image )
  over lf-level-params? 0= if drop exit then
  over ls-tag case lf-level-tag-param of drop lp-l-param endof
    lf-level-tag-succ of lp-l-succ endof  >r lp-l-binary r> endcase ;
' lp-l-build ' lp-l-pending 2constant lp-l-hooks
: lp-lwalk ( -- walk ) lp-l-hooks lp-state lp-ldw dw-on-levels ;
: lp-level ( level -- level' outcome )
  dup lf-level-params? if lp-lwalk dw-run else outcome-ok then ;
: lp-count-ok? ( n -- flag ) 0< 0= ;
: lf-meta-level-params ( level names levels n -- level' outcome )
  dup lp-count-ok? 0= if 2drop 2drop -1 outcome-invalid exit then lp-set
  dup lf-level-root? if lp-level else drop -1 outcome-invalid then ;

\ The term walk: a node's children are its parts (an annotation's, its
\ child: Lean's instantiateLevelParams goes through mdata), unless its
\ data word shows no parameter.
: lp-refuse ( outcome -- ) lp-state lp-dw dw-refuse ;
: lp-fixed? ( node -- flag ) lf-term-no-params? ;
: lp-inner ( node walk -- child true | false )
  over lf-annot? if swap lf-annot-child swap dw-want else dw-want-parts then ;
: lp-pending ( node walk -- child true | false )
  over dup lp-fixed? swap lf-term-inner? 0= or if 2drop false else lp-inner then ;

\ Images of a binary node: rebuilt, with its binder's name, when a part
\ changes.
: lp-same? ( i1 i2 node -- i1 i2 flag )
  >r 2dup r@ lf-term-second@ = swap r> lf-term-first@ = and ;
: lp-named ( new old -- new ) lf-meta-named lp-refuse ;
: lp-rebuild ( i1 i2 node -- image )
  dup >r lf-term-tag@ lf-term-binary if r> lp-named exit then
  r> drop outcome-full lp-refuse -1 ;
: lp-parts ( node walk -- i1 i2 node kept? ) over >r dw-part-images r@ lp-same? r> swap ;
: lp-pair-build ( node walk -- image ) lp-parts if nip nip else lp-rebuild then ;

\ A Sort's level and a constant's universe arguments get their images
\ (level-map.fs rebuilds the node when one changes).
: lp-image ( level -- level' ) lp-level dup ok? if drop else lp-refuse then ;
: lp-remapped ( image outcome -- image ) dup ok? if drop else lp-refuse then ;
: lp-sort-build ( node -- image ) ['] lp-image lf-meta-sort-remap lp-remapped ;
: lp-const-build ( node -- image ) ['] lp-image lf-meta-const-remap lp-remapped ;

: lp-leaf-build ( node -- image )
  dup lf-term-tag@ case lf-tag-symbolic-sort of lp-sort-build endof
    lf-tag-constant of lp-const-build endof endcase ;
\ An annotation over its child's image, with its key (offset-walk.fs).
: lp-annot-build ( node walk -- image )
  over lf-annot-child swap dw-image swap lf-meta-annot-over lp-remapped ;
: lp-inner-build ( node walk -- image )
  over lf-annot? if lp-annot-build else lp-pair-build then ;
: lp-build ( node walk -- image )
  over lp-fixed? if drop exit then
  over lf-term-inner? if lp-inner-build else drop lp-leaf-build then ;
' lp-build ' lp-pending 2constant lp-hooks
: lp-walk ( -- walk ) lp-hooks lp-state lp-dw dw-on-terms ;
\ No names: the term as it is (Lean's test of empty lists; the Level
\ version has none and simplifies even then).
: lp-run ( term -- term' outcome ) lp-count if lp-walk dw-run else outcome-ok then ;
: lf-meta-instantiate-level-params ( term names levels n -- term' outcome )
  dup lp-count-ok? 0= if 2drop 2drop -1 outcome-invalid exit then lp-set
  dup lf-term-root? if lp-run else drop -1 outcome-invalid then ;
