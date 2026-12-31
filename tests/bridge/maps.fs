\ Unit tests of src/bridge/names.fs (name maps) and src/bridge/scope.fs (Lean's scope_cache.h):
\ found, absent, replaced, taken out and put back; names of one hash told apart by Lean's name
\ equality; counts (every block freed); a scope's entries valid from their result scope to
\ the scope they were stored in, lost when a scope they depend on is left or entered again
\ (the generation check and its walk down), the stored result reused for sharing, and each
\ allocation refused in turn (the out-of-memory panic, never another answer).
include ../support/heap-watch.fs
include support.fs
include leaks.fs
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
: numbered-anew ( n -- n' )   \ what the map has for a, which gets n
  n-a {: name :}  name m nmap-number swap name m nmap-number!  name dec ;
T{ 6 numbered-anew 5 numbered-anew -> 5 6 }T
T{ n-a dup m nmap-number swap dec  s" nowhere" nm dup m nmap-number swap dec -> 5 0 }T
T{ n-a dup m nmap-has? swap dec  s" nowhere" nm dup m nmap-has? swap dec -> true false }T
\ Two names of the same string are one key; a.1 and a are two.
: a.1-put-get ( -- x flag ) s" a" nm 1 nm# dup >r 6 box swap m nmap! r> dup m nmap@ rot dec ;
T{ a.1-put-get -> 6 box true }T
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
T{ ' fill-k leaked-by -> 0 }T  \ the same keys again: nothing new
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
: held? ( -- flag ) 7 at-key >r nip dec r> ;   \ the result let go, the flag kept
T{ held? -> true }T
T{ sc scope-free v rc@ -> 1 }T
\ An entry dropped gives its result back, a scope left its generation's node.
T{ sc scope-init sc scope-push v dup inc 7 1 store dec v rc@ -> 2 }T
T{ sc scope-pop sc sc-gens @ rc@ -> 2 }T   \ the scope's and the entry's node's
T{ 7 at-key v rc@ sc sc-gens @ rc@ -> 0 false 1 1 }T
sc scope-free
T{ live-blocks @ sc scope-init 40 box 8 0 store drop sc scope-free live-blocks @ - -> 0 }T

\ ---- each allocation refused in turn (heap-throw-sweep): the answer or the out-of-memory
\ panic, never another; the counts are the runs' allocations (2026-12-19)
: busy ( -- r )
  sc scope-init 50 0 do i box i 0 store drop sc scope-push loop
  50 0 do sc scope-pop loop 0 at-key if nip else drop 0 then ;
: busy-run ( -- r ) sc /scope erase ['] busy catch sc sc-gens @ if sc scope-free then throw ;
: box0? ( x -- flag ) 0 box = ;
T{ ' busy-run ' box0? rt-internal-panic heap-throw-sweep -> 7 0 }T
: fill-run ( -- x ) m /memo erase ['] fill-k catch ?dup if m nmap-free throw then 99 probe m nmap-free ;
: box100? ( x -- flag ) 100 box = ;
T{ ' fill-run ' box100? rt-internal-panic heap-throw-sweep -> 9 0 }T
bye
