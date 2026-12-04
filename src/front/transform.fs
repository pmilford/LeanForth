\ Term transformation with pre and post steps (plan row 9.4.8z19, simp
\ family slice 2; .claude/work/briefs/simp-family-plan.md recommendation
\ 5): Lean 4.35.0's Core.transform (src/lean/Lean/Meta/Transform.lean:
\ 44-72) and zetaDeltaFVars (220-230), over the term store.
\ - lf-transform ( e pre post -- e' ): Core.transform e: each node met
\   is first looked up in the run's cache (its image when it was visited
\   before: Lean's checkCache by ExprStructEq, pointer equality; here the
\   node), else given to pre ( e -- e' step ): done e' is the image;
\   visit e' is e' visited, then its image given to post; continue e' (e'
\   = e for continue alone) visits e''s parts and gives the node rebuilt
\   from their images to post. An application f a1 .. an has the parts f
\   and each ai (withApp: no partial application is visited); a binder
\   and a projection their two parts (core/terms.fs's binary nodes); a
\   let its two, the value and the lambda binding its body (core/
\   let-terms.fs: Lean visits the type, the value and the body, which a
\   pre or post that leaves a lambda as it is, as this file's, does not
\   tell apart); an annotation (Lean's mdata) its child; any other node
\   none. post (
\   e -- e' step ): done e' or continue e' is the image, visit e' is e'
\   visited (as a new node). A node rebuilt from images all equal to its
\   parts is the node itself (offset-walk.fs's lf-meta-rebuilt). Bound
\   variables stay loose, as Core.transform leaves them. The steps are
\   lf-tf-done, lf-tf-visit and lf-tf-continue (TransformStep).
\   lf-tf-pre-none ( e -- e step ) and lf-tf-post-none ( e -- e step ) are
\   Lean's defaults (continue; done).
\ - lf-zeta-delta-fvar ( e fvar -- e' ): zetaDeltaFVars e #[fvar]: every
\   application of the let variable fvar (fvar alone included) replaced
\   by its value (instantiated) applied to the arguments with head beta
\   (Expr.beta: instantiate.fs's lf-meta-beta-rev), then visited again.
\   Lean runs it on Meta.transform (179), which opens each binder with a
\   new local; its pre reads no local context and the value of a let
\   variable of the context names no binder's local, so the image is the
\   same term as here, where binders stay closed (the head beta of a
\   value over arguments with loose bound variables is instantiate.fs's
\   to refuse where it is not ported).
\ Machine: no host recursion (plan task 6.2.0): a visit is a frame of the
\ context slab xf-frames (its node, the node its parts are taken from,
\ the next part and what the result returned to it is for), the parts'
\ images wait on the context slab xf-vals; one run at a time (a pre or
\ post that runs a transform again is unsupported), at most xf-depth-max
\ visits in progress (more unsupported, never Lean's maxRecDepth error,
\ whose start LeanForth does not know). The cache is the context memo
\ xf-cache, emptied at each run's start.
\ Throws as meta-must.fs's words do (the hooks' throws pass through; the
\ frames are emptied at the next run). Untrusted: the kernel checks
\ every finished term. State: xf-frames, xf-vals, xf-cache and the record
\ xf (the run's hooks, whether a run is in progress); zetaDeltaFVars's
\ record tzd (its variable) and slab tzd-args (an application's
\ arguments), all in the checker context (ADR 0009).
\ Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/slab.fs
require ../lib/memo.fs
require ../lib/context.fs
require ../core/terms.fs
require ../core/annotations.fs
require ../core/local-context.fs
require ./meta-spine.fs
require ./term-eqv.fs
require ./offset-walk.fs
require ./instantiate.fs
require ./mvars.fs
require ./meta-must.fs

0 constant lf-tf-done   1 constant lf-tf-visit   2 constant lf-tf-continue
384 constant xf-depth-max
: lf-tf-pre-none ( e -- e step ) lf-tf-continue ;
: lf-tf-post-none ( e -- e step ) lf-tf-done ;

begin-structure /xf  field: xf-pre  field: xf-post  field: xf-busy  end-structure
/xf context-record: xf
\ What a result returned to a frame is for: a part's image, the image of
\ pre's visit (given to post next) or post's visit (the frame's image).
0 constant xf-for-part   1 constant xf-for-post   2 constant xf-for-image
begin-structure /xff
  field: xff-key   \ the node visited (the cache's key)
  field: xff-e     \ the node its parts are taken from (pre's continue)
  field: xff-k     \ its next part
  field: xff-n     \ its parts
  field: xff-base  \ its first part's image in xf-vals
  field: xff-for   \ what the next result returned is for
end-structure
/xff context-slab: xf-frames
1 cells context-slab: xf-vals
/memo context-record: xf-cache
:noname ( -- ) xf-cache memo-free ; context-teardown
: xff ( -- addr ) xf-frames slab-last ;
: xf-n ( -- n ) xff xff-n @ ;   : xf-e ( -- e ) xff xff-e @ ;
: xf-base ( -- i ) xff xff-base @ ;

\ ---- The cache.
: xf-cached ( e -- image true | e false )
  dup 0 xf-cache memo@ if nip true else false then ;
: xf-remember ( image key -- image ) over swap 0 xf-cache memo! lf-must ;

\ ---- A node's parts: an application's head and arguments, a binary
\ node's two parts, an annotation's child.
: xf-parts# ( e -- n )
  dup lf-meta-app? if lf-meta-args# 1+ exit then
  dup lf-term-binary? if drop 2 exit then lf-annot? 1 and ;
: xf-app-part ( e k -- x ) ?dup if 1- lf-meta-app-arg else lf-meta-app-head then ;
: xf-bin-part ( e k -- x ) if lf-term-second@ else lf-term-first@ then ;
: xf-part ( e k -- x )
  over lf-meta-app? if xf-app-part exit then
  over lf-annot? if drop lf-annot-child else xf-bin-part then ;
: xf-image@ ( k -- x ) xf-base + xf-vals slab-at @ ;

\ ---- The node rebuilt from its parts' images.
: xf-arg-kept? ( e k -- e flag ) 2dup xf-part swap xf-image@ = ;
: xf-app-kept? ( e -- e flag ) xf-n ['] xf-arg-kept? all? ;
: xf-arg+ ( f k y -- f' outcome ) + xf-image@ lf-meta-app ;
: xf-app ( e -- e' )
  xf-app-kept? if exit then drop 0 xf-image@ xf-n 1- 1 ['] xf-arg+ ok-fold lf-must ;
: xf-rebuilt ( e -- e' )
  dup lf-meta-app? if xf-app exit then
  dup lf-annot? if 0 xf-image@ swap lf-meta-annot-over lf-must exit then
  0 xf-image@ 1 xf-image@ rot lf-meta-rebuilt lf-must ;

\ ---- Frames: a visit opened, its image remembered and returned.
: xf-open ( key -- )
  xf-frames slab-count xf-depth-max > if lf-unported then
  xf-frames slab-claim-one lf-must dup /xff erase tuck xff-key !
  xf-vals slab-count swap xff-base ! ;
: xf-for! ( for -- ) xff xff-for ! ;
\ The frame's image: cached under its node, its parts' images dropped.
: xf-finish ( image -- image false )
  xff xff-key @ xf-remember xf-base xf-vals slab-cut xf-frames slab-drop false ;
\ post's step on x: the image, or x visited for the frame's image.
: xf-post-of ( x -- x' enter? )
  xf xf-post @ execute lf-tf-visit = if xf-for-image xf-for! true else xf-finish then ;
\ pre's continue on e: its first part visited, or with none post at once.
: xf-parts ( e -- x enter? )
  dup xff xff-e ! dup xf-parts# dup xff xff-n !
  0= if xf-post-of exit then xf-for-part xf-for! 0 xf-part true ;
: xf-pre-of ( e -- x enter? )
  xf xf-pre @ execute case
    lf-tf-done of xf-finish endof
    lf-tf-visit of xf-for-post xf-for! true endof
    drop xf-parts 0 endcase ;
\ A node entered: its cached image returned, else a visit opened.
: xf-enter ( e -- x enter? )
  xf-cached if false exit then dup xf-open xf-pre-of ;
\ A part's image kept; the next part visited, or the node rebuilt.
: xf-k+ ( -- k flag ) xff xff-k dup @ 1+ tuck swap ! dup xf-n < ;
: xf-next-part ( -- x enter? )
  xf-k+ if xf-e swap xf-part true exit then drop xf-e xf-rebuilt xf-post-of ;
: xf-returned ( r -- x enter? )
  xff xff-for @ case
    xf-for-part of xf-vals slab-push lf-must xf-next-part endof
    xf-for-post of xf-post-of endof
    drop xf-finish 0 endcase ;

\ ---- The run.
: xf-step ( x enter? -- x' enter?' ) if xf-enter else xf-returned then ;
\ Until a result is returned with no visit open.
: xf-busy? ( x enter? -- x enter? flag ) dup if true else xf-frames slab-count 0<> then ;
: xf-run ( e -- e' ) true begin xf-busy? while xf-step repeat drop ;
\ A run's start: refused while one is in progress, the cache made ready
\ (full when the heap refuses it) before the run is marked in progress.
: xf-start ( pre post -- )
  xf xf-busy @ if lf-unported then 1 1 xf-cache memo-ready lf-must
  xf xf-post ! xf xf-pre ! true xf xf-busy ! xf-frames xf-vals 2 slabs-clear ;
: xf-end ( -- ) false xf xf-busy ! ;
: lf-transform ( e pre post -- e' )
  xf-start ['] xf-run catch xf-end throw ;

\ ---- zetaDeltaFVars of one let variable: its record (the variable, one
\ run at a time as the transform's).
begin-structure /tzd  field: tzd-fvar  end-structure
/tzd context-record: tzd
1 cells context-slab: tzd-args   \ the application's arguments, last first
: tzd-value ( e -- e' )
  tzd-args lf-meta-spine lf-must lf-fvar-value lf-instantiate!
  tzd-args lf-meta-beta-rev lf-must ;
: tzd-head? ( e -- flag ) lf-meta-app-head tzd tzd-fvar @ = ;
: tzd-pre ( e -- e' step )
  dup tzd-head? if tzd-value lf-tf-visit else lf-tf-continue then ;
: lf-zeta-delta-fvar ( e fvar -- e' )
  tzd tzd-fvar ! ['] tzd-pre ['] lf-tf-post-none lf-transform ;

base !   \ the BASE this file was loaded with
