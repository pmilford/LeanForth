\ binderNameHint resolved: Lean 4.35.0's Meta/BinderNameHint.lean (19-102,
\ Expr.hasBinderNameHint and Expr.resolveBinderNameHint), a word of the
\ Meta core (docs/design/LF_LIBRARIES.md section 1.1). binderNameHint v b
\ e is an abbrev for e (Init/BinderNameHint.lean:49); simp's rewrite
\ (simp/rewrite.fs; Simp/Rewrite.lean:152) and rw (meta-tactic/
\ rewrite.fs; Meta/Tactic/Rewrite.lean:54) resolve it in their result.
\ - lf-has-binder-name-hint? ( e -- flag ): e holds the constant
\   binderNameHint (hasBinderNameHint: find? with isConstOf). An
\   annotation is opaque to it, as to term-find.fs's walks: only the
\   smart-unfolding bodies of the elaboration data carry one.
\ - lf-meta-resolve-binder-name-hint ( e -- e' outcome ): each
\   application of binderNameHint to exactly six arguments (isAppOfArity)
\   replaced by its last argument, itself resolved; one to fewer
\   arguments kept, one to more rebuilt over its six-argument head's
\   image; every other node rebuilt over its parts' images, the same node
\   where none changes (offset-walk.fs's memoised walk: each (node, depth)
\   pair once, so a DAG costs its size, and no host stack). Outcomes: ok;
\   invalid for a term not in the store; full when the store or the heap
\   has no room, with -1 for the term.
\ - lf-resolve-binder-name-hint ( e -- e' ): the same, a failure thrown
\   (meta-must.fs's lf-must); so is lf-has-binder-name-hint?'s.
\ - lf-binder-hint-resolved ( e t -- e' ): e resolved when t holds
\   binderNameHint, else e (both callers' `if t.hasBinderNameHint then
\   e.resolveBinderNameHint`: t simp's theorem type, rw's rule's right side).
\ Not ported, a difference in display only: the renaming of the binder v
\ points to, to b's binder name or a fresh macro-scoped one
\ (BinderNameHint.lean:58-75, mkFreshUserName); the kernel, Lean's ==
\ and the comparisons with pinned Lean ignore binder names, so the term
\ is node for node Lean's. Nor simp's resolving of a congruence lemma's
\ hypotheses (Simp/Main.lean:610), which changes the term simp works on:
\ such a lemma is refused (unsupported) by congr.fs (sc-telescope).
\ Untrusted: the kernel checks every finished term, and binderNameHint
\ unfolds to e by delta.
\ State: the walk record bh-walk (offset-walk.fs's /ow) in the checker
\ context, its blocks freed with the context; a resolve runs no other
\ resolve, so one record serves. Loads in decimal whatever BASE is, then
\ restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../core/terms.fs
require ../core/annotations.fs
require ./offset-walk.fs
require ./term-eqv.fs
require ./term-find.fs
require ./meta-must.fs

/ow context-record: bh-walk
:noname ( -- ) bh-walk ow-free ; context-teardown

: bh-const? ( node -- flag ) s" binderNameHint" lf-meta-const-named? ;
: lf-has-binder-name-hint? ( e -- flag ) ['] bh-const? lf-term-holds? lf-must ;

\ A leaf is its own image: the walk goes into binary nodes and annotations.
: bh-leaf? ( node depth -- flag ) drop dup lf-term-binary? swap lf-annot? or 0= ;
\ binderNameHint with exactly six arguments: its image is its last
\ argument's, made first.
: bh-hint? ( node -- flag ) 6 s" binderNameHint" lf-meta-app-of? ;
: bh-resolve ( node depth -- )
  2dup ow-second ow-push-if if 2drop exit then 2dup ow-second ow-image ow-done ;
: bh-own ( node depth -- node depth false | true ) ['] bh-hint? ['] bh-resolve ow-own-if ;
' bh-leaf? ' drop ' bh-own ow-kind constant bh-kind
: lf-meta-resolve-binder-name-hint ( e -- e' outcome )
  dup lf-term-root? 0= if drop -1 outcome-invalid exit then bh-kind bh-walk ow-run ;
: lf-resolve-binder-name-hint ( e -- e' ) lf-meta-resolve-binder-name-hint lf-must ;
: lf-binder-hint-resolved ( e t -- e' )
  lf-has-binder-name-hint? if lf-resolve-binder-name-hint then ;

base !   \ the BASE this file was loaded with
