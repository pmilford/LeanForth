\ Module files mapped at the address they were saved for (src/rt/region-map.fs, ADR 0038):
\ when one is, and when it is read instead; what becomes of one that is written over,
\ replaced or cut short on the disk while it is mapped, which must never go unseen. Run
\ through scripts/with-scratch.sh. (tests/rt/region-all-mapped.fs has the malformed files.)
include ../support/tester.fs
include ../support/checks.fs
require ../../src/lib/dates.fs
\ The clock ahead by some seconds, so that a file just made is old enough, or not ahead.
variable ahead   10 ahead !
lf-lib order+ lf-lib set-current
: epoch-seconds ( -- u ) epoch-seconds ahead @ + ;
forth-wordlist set-current
require ../../src/rt/region.fs
include ../support/scratch.fs
lf-rt order+ lf-rt-private order+

process-copies? 0= [if]
\ A host that maps nothing says so, and every file is the one it was.
T{ true regions-map maps? regions-same? 0 map-bits 0 map-end -> false true 0 false }T
.( src/rt/region-map.fs: nothing is mapped on this host; all tests passed) cr bye
[then]

s" tests/rt/fixtures/RegionFixture.olean" slurp-file 2constant main-part
s" mapped.olean" scratch-file 2constant one
s" mapped-2.olean" scratch-file 2constant two
: put-file ( c-addr u name u' -- )
  w/o create-file throw >r r@ write-file throw r> close-file throw ;
: part-put ( name u -- ) main-part 2swap put-file ;
: base-of ( -- base ) main-part drop hdr-base @ ;
: read-of ( name u -- r ) mk-string mk-empty-array compacted-region-read ;
: region-in ( r -- region ) io-result-take-value dup 1 ctor-get dup inc swap dec ;
: part-of ( name u -- region ) read-of region-in ;
: at-base? ( region -- flag ) region-buffer base-of = ;
: gone ( region -- ) compacted-region-free drop ;
: maps-new ( -- ) maps-free maps /maps erase true regions-map ;

\ ---- When a file is mapped
one part-put  two part-put
T{ maps? -> false }T                       \ nobody asked for it yet
T{ one part-of dup at-base? swap gone -> false }T
T{ true regions-map maps? -> true }T
: mapped-flag ( region -- u ) 5 cells ctor-get-uint8 ;
0 value a   0 value b
T{ one part-of to a  a at-base? a mapped-flag base-of map-bits 0<> -> true 1 true }T
\ The address is taken: a second file of the same address is read, the first one stays.
T{ two part-of to b  b at-base? b mapped-flag b region-buffer map-bits -> false 0 0 }T
T{ b gone a at-base? regions-same? a gone base-of map-bits regions-same? -> true true 0 true }T
\ Its address is free then; and one that memory of another kind has is left alone.
T{ two part-of dup at-base? swap gone -> true }T
create page 4096 allot
: file-at ( addr name u -- flag )
  r/o open-file throw {: addr fid :}  addr 4096 fid file-mapped  fid close-file throw ;
T{ page 4095 + -4096 and one file-at -> false }T

\ The base address that a file names: Lean's are multiples of 64 KiB, not 0 and below
\ 0x7f0000000000. (A file of another base is refused by its pointers, mapped or not.)
T{ region-align leans-base? region-top region-align - leans-base? -> true true }T
T{ 0 leans-base? region-top leans-base? region-align 4096 + leans-base? -1 leans-base?
   -> false false false false }T
create h olean-header allot
: header-new ( -- ) main-part drop h olean-header move ;
T{ header-new h map-base base-of = -> true }T
T{ header-new 0 h c! h map-base  header-new 3 h hdr-version c! h map-base
   header-new 0 h hdr-githash c! h map-base -> 0 0 0 }T

\ A file changed in the last two seconds could be changed again with the same time.
T{ one part-put 0 ahead ! one part-of 10 ahead ! dup at-base? swap gone -> false }T
\ One whose size is not the one that was asked for a moment before.
: made-of ( u -- flag )
  one mk-string one r/o open-file throw {: u fname fid :}
  fname fid u base-of map-made  fid close-file throw  fname dec ;
T{ main-part nip 8 + made-of base-of map-bits -> false 0 }T
\ One whose address was taken by a file that no table knows of.
one part-put  two part-put
T{ base-of two file-at  main-part nip made-of  base-of map-bits  base-of 4096 file-unmapped
   main-part nip made-of  base-of map-end -> true false 0 true true }T

\ ---- What becomes of a mapped file on the disk
\ What a run writes in its memory never reaches the file.
: file-whole? ( name u -- flag ) slurp-file 2dup main-part compare 0= -rot drop free throw ;
T{ one part-of to a  -1 base-of !  one file-whole? regions-same? a gone -> true true }T
\ Written over in place, with the very same bytes even: seen.
: over-put ( c-addr u name u' -- )
  r/w open-file throw >r r@ write-file throw r> close-file throw ;
T{ one part-of to a  regions-same? main-part one over-put regions-same? -> true false }T
\ Let go, it stays seen, whatever is asked later.
T{ a gone regions-same?  two part-of gone regions-same? -> false false }T
T{ maps-new regions-same? -> true }T
\ While anybody has the file open for writing it is read, not mapped: the bytes of one slow
\ write can come long after the time that it gave the file. So it is for a program that has
\ the file mapped for writing: of its next write to a page no time tells.
: maps-one? ( -- flag )   \ whether it is mapped now
  maps-new  one part-of dup at-base? swap gone ;
0 value writing
T{ one r/w open-file throw to writing  maps-one?  writing close-file throw  maps-one? -> false true }T
lf-lib-private order+
: shared-at ( name u -- addr )
  r/w open-file throw >r  0 4096 3 1 r@ fileno 0 nr-mmap system-call
  r> close-file throw  dup 0< abort" no shared mapping" ;
: written-by ( writer -- ) 100 + dup c@ swap c!  30 sleep-ms ;
T{ one shared-at dup written-by  maps-one? swap 4096 file-unmapped  maps-one? -> false true }T
\ One that comes later is seen when it writes.
T{ maps-new one part-of to a  one shared-at  regions-same? over written-by regions-same?
   a at-base? a gone 3 roll 4096 file-unmapped -> true false true }T
order-
\ On another file system than ext4 (here one in memory) a file is read.
: shm-name ( -- c-addr u ) s" /dev/shm/leanforth-region-mapped-" steady-us 0 <# #s #> s+ ;
: on-other ( name u -- flag )   \ whether the file is mapped there
  {: a u :}  a u part-put  a u part-of dup at-base? swap gone  a u delete-file throw ;
: noted-on ( name u -- flag )
  r/o open-file throw >r r@ pad file-noted r> close-file throw ;
T{ s" /proc/self/status" noted-on one noted-on -> false true }T
T{ maps-new s" /dev/shm" file-status nip 0= [if] shm-name on-other [else] false [then]
   -> false }T
T{ maps-new one part-of dup at-base? swap gone regions-same? -> true true }T
\ An address that was let go is anybody's: it is not unmapped once more, nor asked for.
T{ base-of map-end base-of map-bits -> false 0 }T
\ Reached through a symbolic link, as whole folders of module files can be: the same file as
\ long as the one it leads to is; seen when that one changes.
s" link.olean" scratch-file 2constant link-name
: linked ( -- ) s" ln -s '" one s+ s" ' '" s+ link-name s+ s" '" s+ system $? throw ;
T{ linked link-name part-of to a  a at-base? regions-same?  main-part one over-put regions-same?
   a gone maps-new -> true true false }T
\ Another context knows nothing of the files that this one mapped (so nobody may ask there),
\ and its end lets go of its own.
lf-context @ constant home   context-new throw constant other
one part-put
: there ( -- flag )   \ mapped there; and at home changed, or not
  other context-use  maps-new  one part-of at-base?  home context-use ;
T{ there base-of map-bits regions-same? -> true 0 true }T
T{ main-part one over-put regions-same?  other context-use regions-same? home context-use
   -> true false }T
T{ other context-free base-of ' @ catch nip 0<> -> 0 true }T
\ Changed, and let go before anybody asked: seen as well.
T{ one part-of to a  main-part one over-put  a gone regions-same? -> false }T
\ Of two files, at two addresses, either can be the one that changed.
s" tests/rt/fixtures/RegionFixture.olean.private" slurp-file 2constant private-part
create own-part 8192 allot   private-part own-part swap move
base-of region-align 4 * + own-part hdr-base !
: two-mapped ( -- )   \ (the second one's pointers do not matter here: it is not walked)
  maps-new  one part-put  own-part private-part nip two put-file  one part-of to a
  two mk-string two r/o open-file throw {: fname fid :}
  fname fid private-part nip own-part hdr-base @ map-made 0= abort" not mapped"
  fid close-file throw  fname dec ;
: two-gone ( -- ) a gone  own-part hdr-base @ map-end drop ;
T{ two-mapped regions-same?  main-part one over-put regions-same?  two-gone -> true false }T
T{ two-mapped regions-same?  own-part private-part nip two over-put regions-same?  two-gone -> true false }T
\ Replaced by another file of its name, as Lean and Lake do; gone; another name for it.
one part-put  two part-put
T{ maps-new one part-of to a  two one rename-file throw  regions-same? a gone -> false }T
T{ maps-new one part-of to a  one delete-file throw  regions-same? a gone -> false }T
\ Cut short: a page past its end cannot be read, which is a THROW, not a wrong value; and
\ the change is seen in any case.
create big-part 12288 allot   big-part 12288 erase   main-part big-part swap move
: big-mapped ( -- flag )
  big-part 12288 one put-file  one mk-string one r/o open-file throw {: fname fid :}
  fname fid 12288 base-of map-made  fid close-file throw  fname dec ;
: cut-to ( u name u' -- )
  r/w open-file throw >r 0 r@ resize-file throw r> close-file throw ;
T{ maps-new big-mapped base-of 8192 + @ -> true 0 }T
T{ 4096 one cut-to  base-of 8192 + ' @ catch nip 0<> regions-same? base-of map-end
   -> true false true }T
T{ maps-new one delete-file -> 0 }T

\ ---- What an earlier run found good (ADR 0039). Here the one who is asked says what is
\ in answer: 0, not known, or 1 + how many of the numbers at cells-known are those of the
\ part read over numbered others (the parts before it have none).
0 value answer   0 value numbered   0 value asks   0 value tells   0 value anew-from
create cells-known 64 4 * allot
create cells-told 64 4 * allot   0 value told#
: known ( n -- ) 1+ to answer ;
: ask ( deps buffer -- a-addr n true | false )
  drop array-size  asks 1+ to asks  answer 0= if drop false exit then
  cells-known answer 1-  rot numbered = and true ;
: told ( deps buffer a-addr n -- )
  dup to told#  4 * cells-told swap move  2drop  tells 1+ to tells ;
: to-anew ( k -- ) to anew-from ;
: asking ( -- )
  0 to answer  0 to numbered  0 to asks  0 to tells  0 to told#
  ['] ask ['] told ['] to-anew known-good! ;
: nobody ( -- ) 0 0 0 known-good! ;
: beside-one ( c-addr u -- name u' ) s" mapped.olean" 2swap s+ scratch-file ;
s" .server" beside-one 2constant one-server   s" .private" beside-one 2constant one-private
one part-put  private-part one-private put-file
s" tests/rt/fixtures/RegionFixture.olean.server" slurp-file one-server put-file
: size-of ( region -- u ) 2 ctor-get-usize ;
: held-by ( region -- c-addr u ) dup region-buffer swap size-of ;   \ its bytes in memory

\ Nobody to ask: walked. Somebody, who does not know it: walked, and told of it.
T{ maps-new asking nobody one part-of to a  asks tells regions-believed# a gone -> 0 0 0 }T
T{ asking one part-of to a  asks tells regions-believed# base-of map-believed? a gone
   -> 1 1 0 false }T
\ A whole module: the fixture's big number is in its private part.
0 value main   0 value server   0 value private
: read-one ( deps name u -- region )   \ deps consumed
  mk-string swap {: s deps :}  s deps compacted-region-read  s dec  deps dec  region-in ;
: over-main ( -- deps ) mk-empty-array main dup inc array-push ;
: over-both ( -- deps ) over-main server dup inc array-push ;
: main-in ( -- ) one part-of to main ;
: server-in ( -- ) over-main one-server read-one to server ;
: private-in ( -- ) over-both one-private read-one to private ;
: all-in ( -- ) main-in server-in private-in ;
: all-gone ( -- ) private gone server gone main gone ;
: all-held ( -- c-addr u ) main held-by server held-by s+ private held-by s+ ;
T{ asking all-in  asks tells regions-believed# -> 3 3 0 }T
all-held 2constant walked
: number-at ( k -- tag )
  4 * cells-told + u32-le@ cells private region-buffer + ptr-tag ;
: all-numbers? ( -- flag ) told# 0<>  told# 0 ?do i number-at tag-mpz = and loop ;
T{ all-numbers? -> true }T
create cells-right 64 4 * allot
cells-told cells-right 64 4 * move   told# constant numbers#
: right ( -- )   \ the private part known by its own numbers
  cells-right cells-known 64 4 * move  2 to numbered  numbers# known ;
\ Believed: the very same bytes in memory, and what was believed is told again.
: all-believed? ( -- flag )
  main region-buffer map-believed?  server region-buffer map-believed? and
  private region-buffer map-believed? and ;
T{ all-believed? all-gone  asking right all-in
   all-held walked compare  all-believed? regions-believed# told# numbers# = regions-same?
   -> false 0 true 3 true true }T
\ Its object map was not made: it has marks for the big numbers alone.
: byte-marks ( x -- n ) 0 swap begin ?dup while dup 1 and rot + swap 1 rshift repeat ;
: marks ( region -- n )
  dup region-buffer map-bits swap size-of map-bytes bounds
  0 -rot ?do i c@ byte-marks + loop ;
T{ main marks private marks -> 0 numbers# }T
T{ all-gone base-of map-believed? base-of map-bits -> false 0 }T
\ The mark goes with the file: the next one there is walked, and is not taken for believed.
T{ asking main-in base-of map-believed? main marks 0<> main gone -> false true }T
\ A file that is read, not mapped, is asked about by nobody.
T{ asking 0 known false regions-map main-in  true regions-map  asks tells main gone
   -> 0 0 }T

\ A list that does not fit the file: refused, nothing left mapped, nobody told.
lf-rt-hooks order+
: user-error ( s -- e ) 18 ctor-1 ;   \ Lean's constructor of an IO error's text
' user-error is mk-io-user-error
: refused? ( -- flag )
  one read-of dup io-result-is-ok 0= swap dec  base-of map-bits 0= and  tells 0= and ;
: with-number ( u -- flag ) asking  cells-known u32-le!  1 known  refused? ;
main-part nip 3 rshift constant file-cells
T{ file-cells with-number  file-cells 1- with-number  $ffffffff with-number  0 with-number
   objects-start 3 rshift 1- with-number  objects-start 3 rshift with-number
   -> true true true true true true }T
\ The root's saved address: at a cell, in the file.
: with-root ( x -- flag )
  main-part s" " s+ {: x at u :}  x at olean-header + !  at u one put-file
  asking 0 known refused?  one part-put ;
T{ base-of 4 + olean-header + with-root  0 with-root  base-of main-part nip + with-root
   base-of 8 - with-root -> true true true true }T

\ ---- A part read over one that was believed must be believed too: walked, it would ask an
\ object map that was never made.
T{ asking 0 known main-in  0 to answer  ' server-in catch main gone
   -> region-unlooked }T
T{ asking 0 known main-in server-in  0 to answer  ' private-in catch server gone main gone
   -> region-unlooked }T
\ The other way, a believed part over walked ones, is as good as any.
T{ asking main-in server-in  regions-believed# right private-in  regions-believed# swap -
   all-held walked compare all-gone -> 1 0 }T

\ The root of a believed part may lie in one before it, as that of Init's .server does.
: main-root ( -- x ) main-part drop olean-header + @ ;   \ its saved address
: server-rooted ( x -- )
  one-server slurp-file {: x a u :}
  x a olean-header + !  a u one-server put-file  a free throw ;
one-server slurp-file 2constant server-part
T{ main-root server-rooted  regions-believed# asking 0 known main-in server-in
   regions-believed# swap -  server region-root@ main region-root@ =  server gone main gone
   -> 2 true }T
server-part one-server put-file

\ ---- Let go though it is kept: the next read of its path reads the file.
: kept-one ( -- region | 0 ) one mk-string dup region-kept swap dec ;
T{ asking true regions-keep main-in one part-of main = asks -> true 1 }T
T{ main dec main region-let-go  kept-one base-of map-bits -> 0 0 }T
T{ main-in  asks main at-base? kept-one main = -> 2 true true }T
T{ main region-let-go false regions-keep  kept-one base-of map-bits -> 0 0 }T
T{ main-in main region-let-go base-of map-bits -> 0 }T
\ Whoever reads files again says from which on; without anybody to be told it is nothing.
T{ 7 regions-anew anew-from  nobody 9 regions-anew anew-from -> 7 7 }T

\ ---- The object maps lie in large pieces, and no two have the same bytes.
T{ maps-new 24 bits-new 24 + 8 bits-new = -> true }T
T{ maps maps-room @ 8 + bits-new drop  maps maps-room @ maps-piece 8 - < -> true }T
T{ maps-piece 64 + bits-new maps-piece + 56 + @ maps maps-room @ -> 0 0 }T
\ More than the system has: Lean's panic, and nothing noted.
T{ maps-new 1 50 lshift ' bits-new catch nip  maps maps-pieces @ -> rt-internal-panic 0 }T
\ What was taken for a file that could not be mapped is taken again.
T{ maps-new 24 bits-new drop  64 bits-new dup bits-back  64 bits-new = -> true }T
\ (The address is taken by a file that no table knows of. Memory from zero-pages would not
\ do: the system puts it above region-top now and then, and nothing is tried there.)
one part-put  two part-put
T{ maps-new 8 bits-new 8 +  base-of two file-at  main-part nip made-of  8 bits-new 3 roll =
   base-of 4096 file-unmapped -> true false true }T
\ The end of a context gives every piece back.
: no-more? ( a-addr -- flag ) ['] @ catch nip 0<> ;
T{ maps-new 24 bits-new maps-piece bits-new maps-free  no-more? swap no-more?
   maps maps-pieces @ maps maps-room @ -> true true 0 0 }T
.( src/rt/region-map.fs: all tests passed) cr bye
