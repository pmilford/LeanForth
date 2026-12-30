\ The index beside the seeds with forged rows and right SHA-256s (ADR 0036, "What a bad
\ index can do"): refused, as it is not the one that LeanForth knows. And were it that one
\ (pin): each such row's use THROWs, with a message, or finds nothing; no function gets
\ another's text.
include ./seed-index-cases.fs
require ../../src/il/run.fs
lf-lib order+  lf-il order+  lf-il-private order+

\ An index made as ever, but for what forge does to its rows and records before they are
\ sorted and written.
: forged ( xt -- outcome )
  {: xt :}  maker-begun  seeds# 0 do i seed-name i seed-taken loop
  xt execute  rows-sorted  index-name written ;
: its-row ( c-addr u -- row )
  name-key mk mk-rows slab-data 0 ?do 2dup row-name @ = if nip unloop exit then
  /index-row + loop 2drop 0 ;
: place! ( offset closed? k c-addr u -- ) its-row >r >place r> row-place ! ;
: closed-flipped ( c-addr u -- ) its-row row-place dup @ 4 xor swap ! ;
: its-place ( c-addr u -- x ) its-row row-place @ ;
: replaced-text ( c-addr u c-addr2 u2 k -- )   \ in the other records of seed k, once
  {: a u b v k :}  mk mk-others k /slab * + slab-data a u search 0= abort" no such text"
  drop b swap v move ;
: forge ( -- )
  s" Ix.twice" its-place s" Ix.a b" its-row row-place !       \ another function's text
  1 s" Ix.late" its-row row-text +!                           \ another hash
  100000 false 1 s" Ix.init1" place!                          \ behind the end
  0 false 3 s" Ix.init2" place!                               \ of no seed
  s" Ix.v1" closed-flipped  s" Ix.k" closed-flipped           \ a closed term, and none
  s" N init Ix.io %" s" B xxxx Ix.io %" 1 replaced-text ;
T{ ' forge forged indexed -> outcome-ok why-unknown outcome-ok }T
pin
\ (An N record of a closed term is refused, as in a seed.)
T{ indexed -> 0 outcome-invalid }T
\ (And ends a run with status 4.)
new-run constant rn  ld rn rn-ld !
: run-indexed ( -- status n )
  [: ['] seed-name index-name rn load-by-index ;] catch run-throw-base swap - rn rn-seeds @ ;
T{ run-indexed -> 4 0 }T
: name-thrown ( c-addr u -- outcome ) ['] info-find catch dup if nip nip seed-caught then ;
: read-thrown ( c-addr u -- flag ) info-find ['] constant-value catch nip 0<> ;
T{ s" Ix.init1" name-thrown s" Ix.init2" name-thrown -> outcome-invalid outcome-invalid }T
T{ s" Ix.init1" name-thrown -> outcome-invalid }T        \ and again
\ (At its place is a record, of another name: then nothing is known of it, as of a name that
\ a file declares and whose hash is that of one of Lean's.)
T{ s" Ix.a b" info-find -> 0 }T
T{ s" Ix.late" read-thrown s" Ix.late" read-thrown -> true true }T
T{ s" Ix.k" value-of unbox 4 s" Ix.twice" call1 -> 7 8 }T
cr .( tests/il/seed-index-forged.fs: all tests passed) cr
bye
