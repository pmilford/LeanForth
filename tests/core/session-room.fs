\ Tests of the room a session has for expressions (import/feed.fs's
\ feed-session-room): a step that takes the session past 2^22 expressions,
\ the room until 2026-12-22 and what about 40,000 of Mathlib's constants
\ need, is fed and checked like any other, and the audit's page directory
\ (core/constant-term-boundary.fs) then has a cell for every page. A step
\ past the room itself: tests/core/session-refusals.fs. In a file of its own
\ for its time, about 10 seconds. Test-only.
include ../support/heap-watch.fs
require ../../src/load/checker.fs
include ../support/tester.fs
include ../support/session-steps.fs
decimal

4194304 constant old-room
106100000 constant mathlib-exprs   \ all of Mathlib's (ADR 0020)
: tview ( -- view ) lf-term-view ;
: session-exprs ( -- n ) lf-term-live tview lf-tview-split @ - 2/ ;
: session-tier ( -- tier ) kss-session-stage stage-tier ;

\ A step's lines after 2^22 applications of 2,048 bound variables to each other.
2048 constant row
: bvar-row ( -- first )   \ the bound variables, numbered one after another
  session-tier tier-exprs cons-numbers row 0 do i session-tier expr-bvar 2drop loop ;
: filler ( first i -- )
  row /mod >r over + swap r> + session-tier expr-app 2drop ;
: crowded-step ( -- outcome )
  bvar-row old-room 0 do dup i filler loop drop step-produce ;

: directory-covers? ( -- flag ) lf-mark-pages# lf-mark-pages slab-capacity > 0= ;
: directory-empty? ( -- flag )
  lf-marks-release
  true lf-mark-pages slab-capacity 0 ?do i lf-mark-page @ 0= and loop ;

T{ base-read session outcome-and -> outcome-ok }T
\ The numbers set aside leave room for all of Mathlib, and for a check's own.
T{ lf-term-input-records mathlib-exprs 2* > lf-term-base u32-mask 2/ u< -> true true }T
T{ directory-covers? directory-empty? -> true true }T
T{ s" c1" step! ' crowded-step every kss-add session-exprs old-room > -> 6 1 outcome-ok true }T
T{ s" rich" every add nip nip directory-covers? directory-empty? -> outcome-ok true true }T
\ No two input nodes share a unit of the marks, or a marking walk would skip one of
\ them unread: the last one's and one 2^k numbers below, the first's and one 2^k above.
\ The last node has a page of its own, not the spare unit.
: apart? ( node node' -- flag ) lf-input-mark-at swap lf-input-mark-at <> ;
: far-apart? ( -- flag )
  true 30 1 do
    lf-term-base 1- dup 1 i lshift - apart? and
    1 1 i lshift 1+ apart? and loop ;
T{ far-apart? lf-marks-release -> true }T
T{ lf-term-base 1- lf-input-mark-at lf-mark-spare = lf-marks-release -> false }T
\ A page made by a check is given back when the next step comes, and its cell
\ emptied, though the directory did not grow.
: page-marked ( -- n ) 1 lf-input-mark-at drop lf-mark-made slab-count ;
T{ page-marked 0> lf-term-view-grown lf-mark-made slab-count directory-empty?
   -> true outcome-ok 0 true }T
\ A directory that has to grow is all empty after it: every cell set, the
\ block given back, a smaller one made in it.
lf-lib-private order+   \ slab-block!
: dirtied ( -- ) lf-mark-pages slab-base lf-mark-pages slab-capacity cells -1 fill ;
: shrunk ( -- ) lf-mark-pages slab-base 16 lf-mark-pages slab-block! ;
T{ dirtied shrunk lf-term-view-grown directory-covers? directory-empty?
   -> outcome-ok true true }T
.( session-room: all passed) cr
bye
