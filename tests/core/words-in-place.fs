\ The code of the words compiled in place (src/lib/macro.fs) in the words that use them: a
\ definition of NAME alone must hold the very cells of NAME's own code, for every such word that
\ src/main.fs and src/load/elab.fs load, those of src/lib, src/core, src/kernel, src/rt and
\ src/bridge (review of tr-fast, L4: the other tests see a fault of the code in place by its
\ results alone, and coverage runs and Gforth 0.7.3 compile calls). This file's own words come
\ first, so that none of theirs is taken for one. Gforth 1.0 keeps a word's code as cells only with
\ --no-dynamic, which this test's line of the Makefile gives, with -m 32M: both programs in one
\ dictionary are more than Gforth's own size holds. A branch's cell is an address in
\ its word, so it is compared as a distance from the word's start. Where a use is a call
\ nothing is compared.
include ../support/tester.fs
here constant before
require ../../src/lib/macro.fs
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
[then]
require ../../src/main.fs
require ../../src/load/elab.fs
in-place? [if]
' all-compared map-vocs
\ The one that differs is lib/macro.fs's macro-trial, whose optimizer compiles another code on
\ purpose: the comparison sees a difference.
T{ differing @ -> 1 }T
\ 853 on 2026-12-28 (854 the day before, with lib/htab.fs's htab-tally, a word of the tests and
\ benches alone since then), macro-trial and both entries of a runtime word among them: they may
\ not lose their place unseen. 1583 since the names of the context's members (lib/context.fs) are.
T{ placed @ 1583 < -> false }T
cr .( words in place, each compared with its own code: ) placed ?
[then]
cr .( words-in-place.fs: all tests passed) cr
bye
