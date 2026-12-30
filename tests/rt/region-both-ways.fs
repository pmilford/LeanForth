\ The two forms of the walk over a module file (src/rt/region.fs), read-walk, which a read
\ runs, and region-walk with the reader's actions, the definition, on altered files: the
\ fixture's three parts, each with the parts before it as its dependencies, 10,000 times each
\ with one to three alterations (a bit, a byte, a kind, a pointer moved by some bytes, a cell
\ of elsewhere, a number near a limit, the file cut). Both must take it and leave the same
\ memory and the same object map, or refuse it with the same THROW code at the same object.
\ The numbers come from a counter, so each run makes the same files; a failure names its
\ number, and  N seed ! altered  makes that file again.
include ../support/tester.fs
include ../support/checks.fs
require ../../src/rt/region.fs
lf-lib order+ lf-rt order+ lf-rt-private order+
include ./region-forms.fs

\ ---- A part, and the parts it points to
s" tests/rt/fixtures/RegionFixture.olean" 2constant main-path
s" tests/rt/fixtures/RegionFixture.olean.server" 2constant server-path
s" tests/rt/fixtures/RegionFixture.olean.private" 2constant private-path
: part-read ( c-addr u deps -- deps' )
  dup 2swap rot >r mk-string r> compacted-region-read
  dup io-result-is-ok 0= abort" region-both-ways.fs: a part was not read"
  io-result-get-value 1 ctor-get dup inc array-push ;
mk-empty-array constant no-deps
mk-empty-array main-path rot part-read constant one-dep
mk-empty-array main-path rot part-read server-path rot part-read constant two-deps
2variable part   variable part-deps

\ ---- The altered file
variable seed
: any ( n -- u )   \ below n
  1 seed +! seed @ hash-fmix $7fffffff and swap mod ;
create image 8192 allot   variable image#
: any-cell ( -- addr )
  image# @ objects-start - 3 rshift any cells objects-start + image + ;
: any-byte ( -- addr ) any-cell 8 any + ;
create limits 0 , 1 , 7 , 8 , 24 , 32 , -1 , -8 , 1 31 lshift , 1 48 lshift , 1 48 lshift 1- ,
  1 61 lshift , 1 61 lshift 1+ , 1 61 lshift 3 - , 1 63 lshift ,
here limits - cell / constant #limits
: bit-turned ( -- ) any-byte 1 8 any lshift over c@ xor swap c! ;
: byte-changed ( -- ) 256 any any-byte c! ;
: kind-changed ( -- ) 243 13 any + any-cell 7 + c! ;   \ (the last byte of a header)
: pointer-moved ( -- ) 33 any 16 - any-cell +! ;
: cell-copied ( -- ) any-cell @ any-cell ! ;
: limit-put ( -- ) #limits any cells limits + @ any-cell ! ;
: file-cut ( -- )
  objects-start cell+  image# @ over - 1+ any +  image# ! ;
create alterations ' bit-turned , ' byte-changed , ' kind-changed , ' pointer-moved ,
  ' cell-copied , ' limit-put , ' file-cut ,
here alterations - cell / constant #alterations
: altered ( -- )
  part 2@ dup image# !  image swap move
  3 any 1+ 0 do #alterations any cells alterations + perform loop ;

\ ---- Both forms on it
: reading-made ( -- rd )
  0 part-deps @ new-reading  image# @ over rd-size !  buffer-it
  image over rd-buffer @ image# @ move  views-it walk-set ;
: walked ( xt -- rd code )
  reading-made {: xt rd :}  rd xt catch nip  rd swap ;
: stopped-at ( rd -- offset ) dup walk-next @ swap rd-buffer @ - ;
: same-memory? ( rd1 rd2 -- flag ) 2dup buffers-differ 0= -rot maps-same? and ;
create ends 12 cells allot   ends 12 cells erase   \ how many ended with each refusal; 11: taken
: end-told ( code -- ) dup if refusal else drop 11 then cells ends + 1 swap +! ;
: compared ( -- same? )
  ['] read-walk walked ['] region-walk walked {: a a-code b b-code :}
  a-code b-code = a stopped-at b stopped-at = and
  a-code 0= if a b same-memory? and then
  a-code end-told  a discard b discard ;
variable unlike   \ how many files were not walked alike
: file-tried ( -- )
  seed @ {: from :}  altered compared if exit then
  1 unlike +!  unlike @ 6 < if ." not walked alike: seed " from . cr then ;
: part-tried ( c-addr u deps -- )
  part-deps !  slurp-file part 2!  10000 0 do file-tried loop ;

T{ main-path no-deps part-tried  server-path one-dep part-tried
   private-path two-deps part-tried  unlike @ -> 0 }T
\ Files of every end that an alteration can lead to: taken, and each refusal of an object.
: ended ( k -- n ) cells ends + @ ;
: all-ended ( -- n ) 0 12 0 do i ended + loop ;
T{ 11 ended 2000 >  0 ended 2000 >  1 ended 2000 >  -> true true true }T
T{ 2 ended 50 >  3 ended 50 >  4 ended 50 >  5 ended 50 >  10 ended 50 >
   -> true true true true true }T
T{ all-ended -> 30000 }T
.( src/rt/region.fs, altered files both ways: all tests passed) cr bye
