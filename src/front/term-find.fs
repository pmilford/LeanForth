\ Whether a term holds a leaf that passes a test (Lean's Expr.find? for a
\ predicate on leaves): a bottom-up walk (front/dag-walk.fs, heap stacks,
\ a memo per node) whose image is 1 where a leaf passes, the or of the
\ two parts' at a binary node (application, binders, let, projection).
\ A smart-unfolding annotation (core/annotations.fs) is a leaf to the
\ first three entries below: the test sees it; the fourth walks its child.
\ lf-term-holds? ( term xt -- flag outcome ), xt ( leaf -- flag ): ok, or
\ full when the walk's heap blocks are refused (dag-walk.fs's outcomes).
\ lf-term-holds-with? ( term x xt -- flag outcome ), xt ( x leaf -- x
\ flag ): the same with a context x the test reads (Lean's findMVar? or
\ getMVars with a closure, plan 9.4.8l L5), so that no test reads a
\ register set for it.
\ lf-term-has? ( term x -- flag outcome ): whether the leaf x (a free
\ variable, a metavariable, a constant) is in term (Lean's occurs,
\ containsFVar, findMVar? of one), an annotation a leaf.
\ lf-term-holds-node? ( term xt -- flag outcome ), xt ( node -- flag ):
\ the same with every node shown to the test, the term itself and each
\ binary node too (Lean's Expr.find? with a predicate on any expression,
\ for instance a let node; review s3a-decide B2), each node once.
\ lf-term-holds-through? ( term xt -- flag outcome ), xt ( leaf -- flag ):
\ lf-term-holds? with each annotation entered as Lean's Expr.find? goes
\ into mdata: its child is walked, the annotation never shown to the
\ test (binder-hint.fs's hasBinderNameHint; re-check R2 of 2026-12-09).
\ lf-term-find-refuse ( outcome -- ): a test's own failure ends its walk
\ with that outcome (reduce-nat.fs's lf-meta-has-mvar-fvar?).
\ lf-term-holds-skip-with? ( term x xt skip -- flag outcome ), skip ( node
\ -- flag ): lf-term-holds-with? that neither tests nor enters a node skip
\ is true of (its image 0), as Lean's walks test a node's cached data
\ first; skip must be true only of a node below which no leaf can pass
\ (core/terms.fs's readers: lf-term-mvar-free? for a test that passes
\ only on a metavariable or a level one, HasAssignableMVar.lean:27;
\ lf-term-expr-mvar-free? for one that passes only on a term
\ metavariable, elimMVarDeps; lf-term-fvar-mvar-free? for one on a free
\ variable or a term metavariable, the closure's scan, Closure.lean:139).
\ lf-term-holds-skip? ( term xt skip -- flag outcome ): the same with
\ xt ( leaf -- flag ).
\ Users: meta-tactic/goal.fs and tactic-core.fs (open holes, outside variables),
\ meta-tactic/rewrite.fs, meta-tactic/apply.fs, telescope.fs,
\ app-builder.fs, front/whnf.fs (dite in a matcher's value,
\ unfoldNestedDIte), tactics/decide.fs (a let in decide's goal, every
\ node). Moved from tactic-basic.fs (S2 merge B) so that whnf.fs, loaded
\ before it, can use it.
\ Not re-entrant: one walk at a time per context (the test must not
\ start another).
\ Untrusted front-end code.
\ State: the record tf (the test and the walk) in the checker context.

require ../lib/lib.fs
require ../core/terms.fs
require ../core/annotations.fs
require ./dag-walk.fs

begin-structure /tf
  field: tf-test         \ the leaf test ( x leaf -- x flag )
  field: tf-x            \ and its context x
  field: tf-skip         \ the skipping walks' test ( node -- flag )
  /dw +field tf-walk     \ and its walk
end-structure
/tf context-record: tf

\ The test's answer on a node (a leaf, or any node for lf-term-holds-node?).
: tf-leaf ( node -- 0|1 ) tf tf-x @ swap tf tf-test @ execute nip 1 and ;
: tf-build ( node walk -- 0|1 )
  over lf-term-binary? if dw-part-images or else drop tf-leaf then ;
\ The same with every node shown to the test once: a binary node's image
\ is its own answer or its parts'.
: tf-build-node ( node walk -- 0|1 )
  over lf-term-binary? if over tf-leaf >r dw-part-images r> or or else drop tf-leaf then ;
\ With annotations entered (dag-walk.fs's dw-want-inner): an annotation's
\ child is its one part, the child's image its own.
: tf-build-in ( node walk -- 0|1 )
  over lf-annot? if dw-annot-image else tf-build then ;
: tf-run ( term x xt build pending -- flag outcome )
  tf tf-walk dw-on-terms drop tf tf-test ! tf tf-x ! tf tf-walk dw-run swap 0<> swap ;
: lf-term-holds-with? ( term x xt -- flag outcome )
  ['] tf-build ['] dw-want-binary tf-run ;
: tf-bare ( xt leaf -- xt flag ) over execute ;
: tf-skip! ( skip -- ) tf tf-skip ! ;
: tf-skip? ( node -- flag ) tf tf-skip @ execute ;
: tf-want-skip ( node walk -- child true | false )
  over tf-skip? if 2drop false exit then dw-want-binary ;
: tf-build-skip ( node walk -- 0|1 ) over tf-skip? if 2drop 0 exit then tf-build ;
: lf-term-holds-skip-with? ( term x xt skip -- flag outcome )
  tf-skip! ['] tf-build-skip ['] tf-want-skip tf-run ;
: lf-term-holds-skip? ( term xt skip -- flag outcome )
  ['] tf-bare swap lf-term-holds-skip-with? ;
: lf-term-holds? ( term xt -- flag outcome ) ['] tf-bare lf-term-holds-with? ;
: tf-is? ( x leaf -- x flag ) over = ;
: lf-term-has? ( term x -- flag outcome ) ['] tf-is? lf-term-holds-with? ;
: lf-term-holds-node? ( term xt -- flag outcome )
  ['] tf-bare ['] tf-build-node ['] dw-want-binary tf-run ;
: lf-term-holds-through? ( term xt -- flag outcome )
  ['] tf-bare ['] tf-build-in ['] dw-want-inner tf-run ;
\ A test that fails itself (a level walk refused, say) ends its walk with
\ that outcome, the first kept: the walk's answer is then that failure.
: lf-term-find-refuse ( outcome -- ) tf tf-walk dw-refuse ;
