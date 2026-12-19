\ Unit tests of src/bridge/names.fs (name maps) and src/bridge/scope.fs (Lean's scope_cache.h):
\ found, absent, replaced, taken out and put back; names of one hash told apart by Lean's name
\ equality; counts (every block freed); a scope's entries valid from their result scope to
\ the scope they were stored in, lost when a scope they depend on is left or entered again
\ (the generation check and its walk down), the stored result reused for sharing, and each
\ allocation refused in turn (the out-of-memory panic, never another answer).
include ../support/heap-watch.fs
include support.fs
create m /memo allot  m /memo erase
: n-a ( -- n ) s" a" nm ;   : n-b ( -- n ) s" b" nm ;
: put ( x c-addr u -- ) nm dup >r m nmap! r> dec ;
: get ( c-addr u -- x true | false ) nm dup >r m nmap@ r> dec ;

\ ---- name maps
T{ s" a" get -> false }T                       \ an empty (not live) map
T{ 7 box s" a" put s" a" get -> 7 box true }T
T{ s" b" get -> false }T
T{ 8 box s" b" put s" a" get s" b" get -> 7 box true 8 box true }T
T{ 9 box s" a" put s" a" get -> 9 box true }T  \ replaced
T{ 0 box s" a" put s" a" get -> false }T       \ taken out
T{ 5 box s" a" put s" a" get -> 5 box true }T  \ put back
T{ n-a dup m nmap@ rot dec -> 5 box true }T
\ Two names of the same string are one key; a.1 and a are two.
T{ s" a" nm 1 nm# dup >r 6 box swap m nmap! r> dup m nmap@ rot dec -> 6 box true }T
T{ s" a" get -> 5 box true }T
\ Values counted: a value held by the map lives until replaced or the map is freed.
s" v" mk-string constant v
T{ v dup inc s" c" put v rc@ -> 2 }T
T{ 0 box s" c" put v rc@ -> 1 }T
T{ v dup inc s" c" put m nmap-free v rc@ -> 1 }T
T{ m memo-live? -> false }T
T{ m nmap-free -> }T                           \ freeing a map that is not live
: fill-k ( -- ) 100 0 do i 1+ box s" k" nm i nm# dup >r m nmap! r> dec loop ;
: probe ( i -- x ) s" k" nm swap nm# dup >r m nmap@ drop r> dec ;
T{ ' fill-k rs-checked 0 probe 99 probe -> 1 box 100 box }T
: blocks-after ( xt -- n ) live-blocks @ >r execute live-blocks @ r> - ;
m nmap-free
T{ ' fill-k blocks-after 0> -> true }T
T{ ' fill-k blocks-after ' fill-k blocks-after -> 0 0 }T  \ the same keys again: nothing new
m nmap-free
T{ live-blocks @ ' fill-k execute m nmap-free live-blocks @ - -> 0 }T

\ ---- the scope cache: results are scalars here (box n), keys two cells
create sc /scope allot
: at-key ( k -- rs r true | rs false ) 0 0 sc scope-lookup ;   \ result scope 0 in
: store ( r k rs -- r' ) >r 0 r> sc scope-insert ;
sc scope-init
T{ sc scope-level -> 0 }T
T{ 1 at-key -> 0 false }T
T{ 10 box 1 0 store 1 at-key -> 10 box 0 10 box true }T
T{ sc scope-push sc scope-level 1 at-key -> 1 0 false }T     \ stored at 0: not at 1
T{ 11 box 1 0 store 1 at-key -> 10 box 0 10 box true }T      \ the stored result reused
T{ sc scope-pop 1 at-key -> 0 10 box true }T                 \ moved down to 0
T{ sc scope-push 12 box 2 1 store 2 at-key -> 12 box 1 12 box true }T
T{ sc scope-pop 2 at-key -> 0 false }T                       \ depends on the scope left
T{ sc scope-push 14 box 9 0 store drop sc scope-pop sc scope-push 9 at-key -> 0 false }T
T{ sc scope-pop 9 at-key -> 0 14 box true }T                 \ entered again: valid below only
T{ sc scope-level -> 0 }T
T{ 20 box 4 0 store 21 box 4 0 store -> 20 box 20 box }T
T{ sc scope-push 22 box 4 1 store 4 at-key -> 22 box 1 22 box true }T  \ another result scope
T{ sc scope-pop 4 at-key -> 0 20 box true }T
\ Re-entry with an outer scope kept: the walk down finds the level whose generation agrees.
T{ sc scope-push sc scope-push 30 box 5 1 store drop sc scope-pop sc scope-push 5 at-key -> 0 false }T
T{ sc scope-pop 5 at-key -> 1 30 box true }T
T{ sc scope-pop 5 at-key -> 0 false }T
T{ sc scope-push 31 box 6 1 store drop sc scope-pop sc scope-push 6 at-key -> 0 false }T
T{ sc scope-pop 6 at-key -> 0 false }T                       \ no level left to walk down to
\ Counted results.
T{ v dup inc 7 0 store v = -> true }T
T{ v rc@ -> 3 }T                        \ the test's, the entry's and the one given back
v dec
T{ 7 at-key >r nip dec r> -> true }T
T{ sc scope-free v rc@ -> 1 }T
T{ live-blocks @ sc scope-init 40 box 8 0 store drop sc scope-free live-blocks @ - -> 0 }T

\ ---- each allocation refused in turn
variable fulls  variable bads
: busy ( -- )
  sc /scope erase sc scope-init 50 0 do i box i 0 store drop sc scope-push loop
  50 0 do sc scope-pop loop sc scope-free ;
: refused ( k -- more? )
  heap-refusals ! ['] busy catch heap-refusals @ 0 heap-refusals ! >r
  ?dup if rt-internal-panic <> if 1 bads +! then 1 fulls +! sc sc-gens @ if sc scope-free then then r> 0= ;
: sweep ( -- ) 0 fulls ! 0 bads ! 1 begin dup refused while 1+ repeat drop ;
sweep
T{ bads @ -> 0 }T
T{ fulls @ 0> -> true }T
bye
