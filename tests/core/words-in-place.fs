\ The code of the words compiled in place (src/lib/macro.fs) in the words that use them: a
\ definition of NAME alone must hold the very cells of NAME's own code, for every such word that
\ src/main.fs loads, those of src/lib, src/core and src/kernel (review of tr-fast, L4: the
\ other tests see a fault of the code in place by its results alone, and coverage runs and
\ Gforth 0.7.3 compile calls). Gforth 1.0 keeps a word's code as cells only with
\ --no-dynamic, which this test's line of the Makefile gives. A branch's cell is an address in
\ its word, so it is compared as a distance from the word's start. Where a use is a call
\ nothing is compared.
include ../support/tester.fs
here constant before
require ../../src/main.fs
lf-lib order+

in-place? [if]
variable placed   variable differing
: compiler-of ( xt -- xt' ) >namehm @ >hmcompile, @ ;
: plain ( -- ) ;   ' plain compiler-of constant a-call
\ A colon word made since this test began that has an optimizer of its own.
: placed? ( xt -- flag )
  dup before here within over >code-address docol: = and swap compiler-of a-call <> and ;
\ Cell i of the code at start, u address units long, a branch's as a distance.
: cell-of ( i start u -- x )
  {: start u :} cells start + @ dup start - dup u u< if nip else drop then ;
: same-code? ( a-addr1 a-addr2 u -- flag )
  {: a b u :} true u 1 cells / 0 ?do i a u cell-of i b u cell-of = and loop ;
\ NAME's code beside a new definition that holds NAME alone.
: use-of ( xt -- a-addr u ) >r :noname r> compile, postpone ; >body here over - ;
: compared ( nt -- true )
  dup name>interpret dup placed? if
    1 placed +!  dup >body swap use-of same-code?
    if drop else 1 differing +! cr ." not its own code in place: " name>string type then
  else 2drop then true ;
: all-compared ( wid -- ) ['] compared swap traverse-wordlist ;
' all-compared map-vocs
\ The one that differs is lib/macro.fs's macro-trial, whose optimizer compiles another code on
\ purpose: the comparison sees a difference.
T{ differing @ -> 1 }T
\ 110 and macro-trial on 2026-12-26: they may not lose their place unseen.
T{ placed @ 111 < -> false }T
cr .( words in place, each compared with its own code: ) placed ?
[then]
cr .( words-in-place.fs: all tests passed) cr
bye
