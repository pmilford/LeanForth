\ Instantiation with beta of the front end (plan FE1c; ADR 0021 D6): a
\ port of Lean 4.35.0's Expr.instantiateBetaRevRange
\ (Lean/Meta/InferType.lean), which inferType and Meta's telescopes use
\ to put arguments in for a type's bound variables.
\ lf-meta-instantiate-rev-beta ( body addr m -- term outcome ): the m
\ terms in cells at addr, a0 .. am-1, put in for body's loose bound
\ variables, #k (k < m, counted from the depth of each occurrence) by ak,
\ as Lean's instantiateRev, and each larger loose index m less; and where
\ an application's head is a bound variable, its image applied to its
\ arguments' images takes them by one head beta step (Lean's betaRev: a
\ motive put in for #1 in `#1 #0` becomes its body). A subterm with no
\ loose bound variable at its depth is kept (its data word tells), so is
\ a node whose parts do not change; a rebuilt binder keeps its name and
\ kind (present/binder-table.fs). An argument with loose bound variables
\ is put in lifted by the depth of the variable it replaces (Lean's
\ visitBVar: liftLooseBVars 0 offset, InferType.lean:56;
\ instantiate.fs's lf-meta-lifted), and a beta step under a binder, whose
\ arguments then have loose ones, is front/instantiate.fs's, which lifts
\ them under the lambda's own binders as Lean's betaRev does.
\ The walk is offset-walk.fs's (pending (node, depth) pairs on a heap
\ stack, the image of each pair made once, as Lean's cache), so no depth
\ needs the host's stacks (plan task 6.2.0); the beta case is its own.
\ Outcomes: ok; invalid for a term that is not in the store (the body or
\ an argument) or a negative m; full when a store or the heap has no
\ room. A failure gives -1 for the term. Untrusted.
\ State: the record ib-state (the arguments, whether one has loose bound
\ variables, and the rebuild walk) and the
\ slab ib-spine, in the checker context; the walk's blocks are freed with
\ the context. Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../core/terms.fs
require ../core/mvar-leaves.fs
require ../core/annotations.fs
require ../present/binder-table.fs
require ./instantiate.fs
require ./meta-spine.fs
require ./offset-walk.fs

begin-structure /ib
  field: ib-xs                 \ the arguments: the address of their cells
  field: ib-xs#                \ and how many
  field: ib-lifts              \ true: an argument has loose bound variables
  /ow +field ib-replace        \ the rebuild walk (offset-walk.fs)
end-structure
/ib context-record: ib-state
1 cells context-slab: ib-spine     \ the beta case's arguments, last first
:noname ( -- ) ib-state ib-replace ow-free ; context-teardown

: ib-head ( node -- head ) begin dup lf-term-app? while lf-term-first@ repeat ;
\ An application whose head is a bound variable: Lean's beta case.
: ib-beta? ( node -- flag )
  dup lf-term-app? if ib-head lf-term-bvar? else drop false then ;

\ Bound variables: #k below the depth is itself; one of the m an
\ argument, lifted by the depth (visitBVar); a larger one m less. A pair
\ with no loose bound variable at its depth is kept (in-closed?,
\ instantiate.fs).
: ib-made ( index true | false -- image ) room-result ow-fail ;
: ib-x ( k -- x ) ib-state ib-xs @ cell-at@ ;
: ib-m ( -- m ) ib-state ib-xs# @ ;
: ib-j ( node depth -- node depth j ) 2dup swap lf-term-first@ swap - ;
: ib-lifted ( x depth -- image ) ib-state ib-lifts @ if lf-meta-lifted else drop then ;
: ib-lower ( node -- image ) lf-term-first@ ib-m - lf-term-bvar ib-made ;
: ib-bvar ( node depth -- image )
  ib-j dup 0< if 2drop exit then
  dup ib-m < if ib-x swap ib-lifted nip else 2drop ib-lower then ;
: ib-leaf ( node depth -- image ) over lf-term-bvar? if ib-bvar else drop then ;

\ The beta case: the head's image applied to the spine's arguments'
\ images (each at the depth, in ib-spine, last first), one head beta step
\ taken when the head's image is a lambda (Lean's betaRev).
: ib-spine-fill ( node -- outcome ) ib-spine lf-meta-spine nip ;
: ib-spine-arg ( i -- arg ) ib-spine lf-meta-arg ;
: ib-apply ( f depth -- f' )
  ib-spine slab-count 0 ?do
    i ib-spine-arg over ow-image rot swap lf-term-app ib-made swap
  loop drop ;
: ib-lam? ( term -- flag ) dup 0< if drop false else lf-term-lam? then ;
: ib-head-beta ( f -- f' )
  dup 0< if exit then lf-meta-head-beta ok-or-none ow-fail ;
: ib-head-image ( node depth -- image ) swap ib-head swap ib-bvar ;
: ib-beta-apply ( himage depth -- image )
  over >r ib-apply r> ib-lam? if ib-head-beta then ;
: ib-beta-image ( node depth -- image )
  over ib-spine-fill dup ok? 0= if ow-fail 2drop -1 exit then drop
  tuck ib-head-image swap ib-beta-apply ;
: ib-arg ( node depth -- arg depth ) swap lf-term-second@ swap ;
: ib-args-pushed? ( node depth -- pushed? )
  false -rot begin over lf-term-app? while
    2dup ib-arg ow-push-if if rot drop true -rot then ow-first
  repeat 2drop ;
: ib-step-beta ( node depth -- )
  2dup ib-args-pushed? if 2drop exit then 2dup ib-beta-image ow-done ;
\ The walk's own case: an application headed by a bound variable.
: ib-own ( node depth -- node depth false | true )
  ['] ib-beta? ['] ib-step-beta ow-own-if ;
' in-closed? ' ib-leaf ' ib-own ow-kind constant ib-kind
: ib-run ( body -- term outcome ) ib-kind ib-state ib-replace ow-run ;
\ The arguments: terms of the store; whether one has loose bound
\ variables (then each is lifted where it is put in).
: ib-xs! ( addr m -- ) ib-state ib-xs cell-pair! false ib-state ib-lifts ! ;
: ib-lifts+ ( range -- ) 0> ib-state ib-lifts @ or ib-state ib-lifts ! ;
: ib-x-ok ( x -- outcome )
  dup lf-term-root? 0= if drop outcome-invalid exit then
  lf-meta-loose ok-then? if ib-lifts+ outcome-ok then ;
: ib-args-ok ( -- outcome ) outcome-ok ib-m 0 ?do i ib-x ib-x-ok outcome-and loop ;
: lf-meta-instantiate-rev-beta ( body addr m -- term outcome )
  dup 0< if 2drop drop -1 outcome-invalid exit then ib-xs!
  dup lf-term-root? 0= if drop -1 outcome-invalid exit then
  ib-args-ok dup ok? 0= if nip no-result exit then drop
  ib-m 0= if outcome-ok exit then ib-run ;

base !   \ the BASE this file was loaded with
