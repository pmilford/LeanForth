\ The frame of compiled Lean code: every IR variable of a body is one cell
\ of a frame on Gforth's locals stack, the stack Gforth's own locals use,
\ addressed by the same primitives Gforth compiles for `{: ... :}`. The
\ emitter (emit.fs) does not use named locals: Gforth keeps their names in
\ a 16 KiB section, room for about 170, and Lean's bodies have up to 8,453
\ statements (measured 2026-12-18: 1,000 named locals overflow it; a
\ frame of 1,000,000 cells compiles in 0.86 s on gforth-fast). Untrusted.
\
\ Slot k (0-based) is the cell at lp + k cells. On entry the frame takes
\ the parameters from the data stack, the first parameter ending in slot
\ 0, after room for the other slots (not set: every IR variable is
\ written before it is read):
\   frame-enter, ( params slots -- )  compiles the entry
\   frame@, ( k -- )                  compiles a fetch of slot k  ( -- x )
\   frame!, ( k -- )                  compiles a store to slot k  ( x -- )
\   frame-leave, ( slots -- )         compiles the frame's removal
\ Gforth 1.0 (gforth, gforth-fast) and Gforth 0.7.3 have the primitives,
\ under different names; loading on another Forth aborts.
\
\ Example: : add ( a b -- a+b ) compiled by hand from a frame of three.
\   :noname [ 2 3 frame-enter, 0 frame@, 1 frame@, ] + [ 2 frame!, 2 frame@,
\   3 frame-leave, ] ; 3 4 rot execute .   \ prints: 7
\
\ State: none of its own; Gforth's deferred xt-location is changed while a body compiles.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./il.fs

lf-il-private module-open
lf-il set-current
[defined] @localn [if]          \ Gforth 1.0: the offset as a literal before the primitive
: frame@, ( k -- ) cells postpone literal postpone @localn ;
: frame!, ( k -- ) cells postpone literal postpone !localn ;
: lp+, ( n -- ) postpone literal postpone lp+! ;
[else] [defined] @local# [if]   \ Gforth 0.7.3: the offset inline after the primitive
: frame@, ( k -- ) postpone @local# cells , ;
: frame!, ( k -- ) postpone laddr# cells , postpone ! ;
: lp+, ( n -- ) postpone lp+!# , ;
[else] .( frame.fs: this Forth has no Gforth locals-stack primitives ) cr abort
[then] [then]
\ Gforth 1.0 keeps a source position, a cell, for each cell it compiles; what is compiled
\ from a seed has none. without-positions ( i*x xt -- j*x ) runs xt with that off and puts
\ it back, after a THROW too, as Gforth's create-local (glocals.fs) does.
[defined] xt-location [if]
: without-positions ( i*x xt -- j*x ) ['] xt-location defer@ {: kept :}
  ['] noop is xt-location  catch  kept is xt-location  throw ;
[else]
: without-positions ( i*x xt -- j*x ) execute ;
[then]
: frame-enter, ( params slots -- )
  over - ?dup if cells negate lp+, then 0 ?do postpone >l loop ;
: frame-leave, ( slots -- ) ?dup if cells lp+, then ;
module-close
base !   \ the BASE this file was loaded with
