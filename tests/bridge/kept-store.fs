\ Unit tests of src/bridge/kept-store.fs (ADR 0029 K11 to K16): rows written and read again;
\ every kind of file that must give none, and says why; two writers; the limit; the folder.
\ Run by scripts/with-scratch.sh.
include support.fs
require ../../src/bridge/kept-store.fs
include kept-world.fs
: scratch ( -- c-addr u )
  s" LF_TEST_SCRATCH" getenv dup 0= if ." run it by scripts/with-scratch.sh" cr abort then ;
: path ( -- c-addr u ) scratch s" /k.bin" s+ ;
create me sha-digest-bytes allot   s" this LeanForth" me forth-sha256
create other sha-digest-bytes allot   s" another" other forth-sha256
: write ( -- why-addr why-u ) path me 0 kept-write ;
: read ( -- why-addr why-u ) path me kept-read ;
: silent? ( c-addr u -- flag ) nip 0= ;
: same$ ( c-addr u c-addr' u' -- flag ) compare 0= ;
: gone ( -- ) path delete-file drop ;

\ X has idT; Y imports it and has useT; L is alone and has two theorems.
: X-module ( -- ) 0 imports-of base s" idT" proof1 by array-push  s" X" module ;
: Y-module ( -- ) s" X" nm 1 imports-of s" useT" s" idT" by-name 1 exprs s" Y" module ;
: L-module ( e -- ) >r 0 imports-of s" p" r> by s" q" proof1 by 2 exprs s" L" module ;
: XY ( -- ) index-begun X-module Y-module index-ended drop ;
: X-L ( e -- ) index-begun X-module L-module index-ended drop ;
\ Rows given by hand: the k-th constant of module m. (X's idT is its last.)
: a-row ( day -- row ) 5 swap row-of-day ;
: idT# ( -- k ) 0 module-rows# 1- ;
: XY-rows ( -- ) XY  idT# 0 20 a-row row-put drop  0 1 21 a-row row-put drop ;
: idT-row ( -- row ) idT# 0 kept-row@ ;   : useT-row ( -- row ) 0 1 kept-row@ ;

T{ gone XY read silent? kept-any? -> true false }T            \ no file: no word about it
T{ XY-rows write silent?  XY kept-any?  read silent? idT-row useT-row
   -> true false true 20 a-row 21 a-row }T
T{ XY-rows write 2drop XY-rows write 2drop  XY read silent? idT-row -> true 20 a-row }T
\ A module that has no key is passed by.
T{ XY-rows write 2drop  index-begun X-module s" H" nm 0 mp-known index-ended drop
   read silent? idT-row 1 kept-key -> true 20 a-row 0 }T
\ Only of modules with the same key: over another X, only X's row does not come back.
: X-other ( -- ) 0 imports-of base s" idT" proof1 by array-push  s" X'" module ;
T{ index-begun X-other index-ended drop  read silent? kept-any? -> true false }T
\ Rows of other modules stay in the file when this run writes its own.
T{ XY-rows write 2drop  proof1 X-L  0 1 30 a-row row-put drop  write silent?
   XY read silent? idT-row useT-row  proof1 X-L read 2drop 0 1 kept-row@ 1 1 kept-row@
   -> true true 20 a-row 21 a-row 30 a-row 0 }T
\ A row that is there is not taken from the file: today's day stays.
T{ XY-rows write 2drop  XY idT# 0 40 a-row row-put drop  read silent? idT-row useT-row
   -> true 40 a-row 21 a-row }T
\ What another run has written meanwhile is joined.
T{ gone XY 0 1 21 a-row row-put drop write 2drop  XY idT# 0 20 a-row row-put drop write 2drop
   XY read silent? idT-row useT-row -> true 20 a-row 21 a-row }T
\ But this run does not believe what it finds there when it writes: a file's code may have
\ written it. The file has both, the row of this run before one of another day.
T{ XY-rows write 2drop  XY  idT# 0 40 a-row row-put drop  write silent?  idT-row useT-row
   XY read silent? idT-row useT-row -> true 40 a-row 0 true 40 a-row 21 a-row }T
T{ XY-rows write 2drop  XY write silent? kept-any?  XY read silent? idT-row useT-row
   -> true false true 20 a-row 21 a-row }T

\ ---- Files that give nothing.
: of-other? ( c-addr u -- flag ) s" another LeanForth, or other seeds, wrote its file" same$ ;
: none? ( c-addr u -- flag ) nip 0<> kept-any? 0= and ;
T{ XY path other kept-read of-other? kept-any? -> true false }T
variable text  variable text#
: whole ( -- ) path slurp-file text# ! text ! ;
: put ( c-addr u -- )
  path w/o create-file throw {: f :} f write-file throw f close-file throw ;
: restored ( -- ) text @ text# @ put ;
whole
\ Cut off anywhere: none, and the run goes on.
: cuts-refused? ( -- flag )
  true text# @ 0 ?do XY text @ i put read none? and 7 +loop ;
T{ cuts-refused? -> true }T
\ Any one byte changed: none; but for the zeros that fill a section's last page, which no
\ row is read from.
: filling? ( i -- flag )
  4096 /mod dup 0> if case 1 of sha-digest-bytes endof 2 of /stored 2* endof
    drop idT# 2 + /row * 0 endcase < 0= else 2drop false then ;
: byte-refused? ( i -- flag )
  dup filling? if drop true exit then
  text @ + dup c@ {: a c :}  c 1 xor a c!  restored  XY read none?  c a c! ;
: bytes-refused? ( -- flag ) true text# @ 0 ?do i byte-refused? and 3 +loop ;
T{ bytes-refused?  restored XY read silent? -> true true }T
T{ text @ text# @ s" x" s+ put  XY read none? -> true }T    \ longer
T{ s" " put XY read none?  s" no store at all, but a text of some length" put XY read none? -> true true }T
restored
\ A folder in its place, and a file that nobody may read (root may): none, and no throw.
T{ XY scratch me kept-read none? -> true }T
\ In two steps, the first before there are keys. What counts is the file at the first: one
\ that is gone by the second is believed, one that came between is not, nor is one that is
\ not sound by the keys made then.
: fetched ( -- ) index-begun path me kept-fetch ;
T{ fetched  gone XY kept-taken silent? idT-row useT-row -> true 20 a-row 21 a-row }T
T{ fetched  restored XY kept-taken silent? kept-any? -> true false }T
T{ index-begun path other kept-fetch  XY kept-taken of-other? kept-any? -> true false }T
: one-row-less ( -- ) ksf st-rows slab-data nip /row - ksf st-rows slab-cut ;
T{ fetched one-row-less  XY kept-taken none? -> true }T
restored

\ Sound to sections.fs and yet wrong: made with this store's own words, one thing changed.
defer change
: file-filled' ( -- )
  ksf st-file sections-init  kept-format 0 ksf st-file sections-field! drop
  me sha-digest-bytes dup owner-kind section+ drop
  ksf st-modules-out slab-data /stored modules-kind section+ drop
  ksf st-rows-out slab-data /row rows-kind section+ drop
  good-filled drop ;
: read-changed ( xt -- why-addr why-u )   \ XY's file with a change, read
  is change  XY-rows keys-known all-out  file-filled' change
  path ksf st-file sections-write drop  st-free  XY read ;
: out-row ( i -- a ) /row * ksf st-rows-out slab-at ;
: out-count ( k -- a ) /stored * ksf st-modules-out slab-at sha-digest-bytes chars + ;
: format-2 ( -- ) 2 0 ksf st-file sections-field! drop ;   \ whose rows could lack axioms
: format-7 ( -- ) 7 0 ksf st-file sections-field! drop ;
: row-unsound ( -- ) 9 idT# out-row u32-le! ;
: more-rows ( -- ) idT# 2 + 0 out-count u32-le! ;
: moved-rows ( -- ) idT# 2 + 0 out-count u32-le!  0 1 out-count u32-le! ;
: huge-count ( -- ) -1 0 out-count u32-le! ;
T{ ' noop read-changed silent? kept-any? -> true true }T
T{ ' format-7 read-changed s" its file is of another format" same$ kept-any? -> true false }T
T{ ' format-2 read-changed s" its file is of another format" same$ kept-any? -> true false }T
T{ ' row-unsound read-changed none? ' more-rows read-changed none? ' moved-rows read-changed none? ' huge-count read-changed none?
   -> true true true true }T
\ A module whose key only begins as X's does is another; an owner's number of another length,
\ sections of another kind, one that is missing, a file without a format.
: twin-key ( -- ) 0 ksf st-modules-out slab-at 20 + dup c@ 1 xor swap c! ;
T{ ' twin-key read-changed silent? idT-row useT-row -> true 0 21 a-row }T
: of-kinds ( owner-u kind n -- )   \ n sections, the second of that kind
  {: u kind n :}  ksf st-file sections-init  kept-format 0 ksf st-file sections-field! drop
  me u dup owner-kind section+ drop
  ksf st-modules-out slab-data /stored kind section+ drop
  n 3 = if ksf st-rows-out slab-data /row rows-kind section+ drop  good-filled drop then ;
: short-owner ( -- ) 16 modules-kind 3 of-kinds ;
: other-kind ( -- ) sha-digest-bytes rows-kind 3 of-kinds ;
: two-only ( -- ) sha-digest-bytes modules-kind 2 of-kinds ;
: damaged? ( c-addr u -- flag ) damaged same$ kept-any? 0= and ;
T{ ' short-owner read-changed damaged? ' other-kind read-changed damaged? ' two-only read-changed damaged?
   -> true true true }T
: two-owners ( -- )
  sha-digest-bytes 2* allocate throw {: a :}  me a sha-digest-bytes move
  ksf st-file sections-init  kept-format 0 ksf st-file sections-field! drop
  a sha-digest-bytes 2* sha-digest-bytes owner-kind section+ drop
  ksf st-modules-out slab-data /stored modules-kind section+ drop
  ksf st-rows-out slab-data /row rows-kind section+ drop
  good-filled drop ;
T{ ' two-owners read-changed of-other? kept-any? -> true false }T
\ A file of a later sections.fs, whole and with the right sum of its head.
get-order lf-lib-private order+
0 head-version constant head-version'   0 head-sum constant head-sum'
set-order
: later-head ( -- )
  whole  text @ {: a :}  9 a head-version' + u32-le!  a head-sum' 2dup + forth-sha256  restored ;
T{ XY-rows write 2drop  later-head  XY read s" its file is of another format" same$
   -> true }T
\ The rows of a file that cannot be used are not joined to this run's either, which would
\ give them out as this LeanForth's: the next run finds a sound file, with this run's alone.
: mine-over ( -- )  XY idT# 0 40 a-row row-put drop  write 2drop ;
: next-run ( -- flag idT-row useT-row ) XY read silent? idT-row useT-row ;
: of-another ( -- ) gone  XY-rows path other 0 kept-write 2drop ;
: byte-turned ( offset -- )   \ one byte of a sound file with both rows
  gone  XY-rows write 2drop
  path slurp-file {: at a u :}  a at + dup c@ 1 xor swap c!  a u put  a free throw ;
T{ of-another mine-over next-run -> true 40 a-row 0 }T
T{ 4096 byte-turned mine-over next-run  8192 byte-turned mine-over next-run
   12288 byte-turned mine-over next-run
   -> true 40 a-row 0 true 40 a-row 0 true 40 a-row 0 }T
gone
\ (k.bin/x is no folder that can be made: the file k.bin is in the way, and it stays. Gforth's
\ mkdir-parents would delete it.)
\ ---- Writing. Nothing kept writes no file; a folder is made, for the user alone; what cannot
\ be written says so, and leaves the old file and no unfinished one.
T{ gone XY write silent? path file-status nip 0= -> true false }T
\ A reading that had no memory once does not stop a later writing.
T{ true ksf st-short !  XY-rows write silent?  gone -> true }T
: deep ( -- c-addr u ) scratch s" /a/b/k.bin" s+ ;
T{ XY-rows deep me 0 kept-write silent?  XY deep me kept-read silent? kept-any? -> true true true }T
: for-me-alone? ( -- flag )
  s\" test \"$(stat -c %a \"" scratch s+ s\" /a/b\")\" = 700" s+ system $? 0= ;
T{ for-me-alone? -> true }T
: no-place ( -- c-addr u ) scratch s" /k.bin/x/k.bin" s+ ;
T{ XY-rows write 2drop  no-place me 0 kept-write s" its file could not be written" same$
   XY read silent? kept-any? -> true true true }T
T{ XY-rows s" /dev/full/k.bin" me 0 kept-write nip 0<> -> true }T
: files# ( -- n )   \ in the scratch folder, those of the store's name
  scratch open-dir throw 0 {: d n :}
  begin pad 200 d read-dir throw while pad swap s" k.bin" string-prefix? if n 1+ to n then
  repeat drop d close-dir throw n ;
T{ files# -> 1 }T
\ The limit: this run's rows always, another module's only while there is room.
T{ gone XY-rows write 2drop  100 kept-most!  proof1 X-L 0 1 30 a-row row-put drop write silent?
   XY read silent? idT-row useT-row  proof1 X-L read silent? 0 1 kept-row@ -> true true 20 a-row 0 true 30 a-row }T
\ A folder of the file's name is in the way: it stays, and no unfinished file is left.
: taken-place ( -- c-addr u ) scratch s" /a" s+ ;
T{ XY-rows taken-place me 0 kept-write nip 0<>  deep file-status nip 0=
   taken-place s" .partial" s+ file-status nip 0= -> true true false }T
\ (A folder that comes there only after the question what is in the place: the same.)
T{ XY-rows keys-known all-out  taken-place me put-mine ok?  st-free
   taken-place s" .partial" s+ file-status nip 0= -> false false }T

\ ---- The parts of module files found good (ADR 0039), in the same file.
create gd /good allot   gd /good erase
create part-a sha-digest-bytes allot   s" part a" part-a forth-sha256
create part-b sha-digest-bytes allot   s" part b" part-b forth-sha256
create two-cells 2 4 * allot   401 two-cells u32-le!  970 two-cells 4 + u32-le!
: a-part ( key day n -- ) two-cells swap gd good-put ;
: write-parts ( -- why-addr why-u ) path me gd kept-write  gd good-free ;
: day-found ( key -- day | -1 ) kept-part dup if row-found else drop -1 then ;
: fetch ( -- ) path me kept-fetch ;
\ Without one row of a proof; asked before the modules are known, and not after.
T{ gone XY part-a 20 2 a-part part-b 21 0 a-part  write-parts silent?
   index-begun fetch  part-a day-found part-b day-found
   part-a kept-part kept-numbers 4 * two-cells 8 compare 0=
   -> true 20 21 true }T
T{ XY kept-taken silent? kept-any?  part-a kept-part -> true false 0 }T
\ Nothing to write at all: no file.
T{ gone XY write silent? path file-status nip 0= -> true false }T
\ Joined: another run's stay, this run's day goes before theirs; so with the proofs' rows.
T{ XY-rows part-a 20 2 a-part part-b 21 0 a-part  write-parts 2drop
   XY part-a 30 2 a-part write-parts silent?  fetch part-a day-found part-b day-found
   XY kept-taken silent? idT-row -> true 30 21 true 20 a-row }T
\ A run that has none keeps the file's.
T{ XY write silent?  fetch part-a day-found kept-dropped -> true 30 }T
\ Another LeanForth's file, or one that is not there, knows no part.
T{ path other kept-fetch part-a kept-part kept-dropped -> 0 }T
T{ s" /nowhere/k.bin" me kept-fetch part-a kept-part kept-dropped -> 0 }T
\ The limit: this run's parts and its modules' rows always; then others' rows of proofs;
\ then others' parts. (A part is 40 bytes, 48 with two numbers.)
: beside-L ( u -- )   \ X's and L's run writes with that limit, and one part of its own
  gone XY-rows part-a 20 2 a-part write-parts 2drop
  kept-most!  proof1 X-L 0 1 30 a-row row-put drop  part-b 31 0 a-part write-parts 2drop ;
: found-both ( -- a-day b-day ) fetch part-a day-found part-b day-found kept-dropped ;
: Y-there? ( -- flag ) XY read 2drop useT-row 0<> ;
: all-bytes ( -- u )   \ of all four parts of the file, when there is room
  1000000 beside-L  fetch
  ksf st-modules slab-count ksf st-rows slab-count + 40 + 48 +  kept-dropped ;
T{ 1 beside-L found-both Y-there? -> -1 31 false }T
all-bytes constant whole-u
T{ whole-u beside-L found-both Y-there?  whole-u 1- beside-L found-both Y-there?
   -> 20 31 true -1 31 true }T
T{ whole-u 48 - beside-L found-both Y-there? -> -1 31 true }T
T{ whole-u 49 - beside-L found-both Y-there? -> -1 31 false }T
\ What cannot be used is not joined to this run's own either, and the next run reads a
\ sound file: one of another LeanForth, and one with a byte turned in each section.
: then-mine ( -- )   \ this LeanForth writes part-b over what is there
  XY part-b 31 0 a-part  write-parts 2drop ;
: next-parts ( -- a-day b-day flag )   \ flag: a proof of the file is believed
  XY fetch  part-a day-found part-b day-found  kept-taken 2drop kept-any? ;
: of-another-parts ( -- )
  gone XY-rows part-a 20 2 a-part  path other gd kept-write 2drop  gd good-free ;
T{ of-another-parts then-mine next-parts -> -1 31 false }T
: part-byte-turned ( offset -- )
  gone XY-rows part-a 20 2 a-part write-parts 2drop
  path slurp-file {: at a u :}  a at + dup c@ 1 xor swap c!  a u put  a free throw ;
: after-byte ( offset -- a-day b-day flag ) part-byte-turned then-mine next-parts ;
T{ 4096 after-byte 8192 after-byte 12288 after-byte 16384 after-byte 20480 after-byte
   -> -1 31 false -1 31 false -1 31 false -1 31 false -1 31 false }T
\ One of its two sections unsound: nothing of the file is used, no proof either.
: parts-changed ( xt -- why-addr why-u )
  is change  gone XY-rows keys-known  part-a 20 2 a-part  gd ksf st-mine !  all-out
  file-filled' change  path ksf st-file sections-write drop  st-free  gd good-free
  XY read ;
: more-cells ( -- ) 3 0 ksf st-good-out good-rows slab-at good-count u32-le! ;
: down-cells ( -- ) 971 0 ksf st-good-out good-cells slab-at u32-le! ;
T{ ' noop parts-changed silent? kept-any? -> true true }T
T{ ' more-cells parts-changed damaged? ' down-cells parts-changed damaged? -> true true }T
T{ fetch part-a kept-part kept-dropped -> 0 }T
: with-kinds ( rows-kind numbers-kind -- )
  {: r n :}  ksf st-file sections-init  kept-format 0 ksf st-file sections-field! drop
  me sha-digest-bytes dup owner-kind section+ drop
  ksf st-modules-out slab-data /stored modules-kind section+ drop
  ksf st-rows-out slab-data /row rows-kind section+ drop
  ksf st-good-out good-rows slab-data /good-row * /good-row r section+ drop
  ksf st-good-out good-cells slab-data 4 * 4 n section+ drop ;
T{ [: parts-kind numbers-kind with-kinds ;] parts-changed silent?
   [: numbers-kind numbers-kind with-kinds ;] parts-changed damaged?
   [: parts-kind parts-kind with-kinds ;] parts-changed damaged? -> true true true }T
gone

\ No memory: for a section that is read, for one that is written.
gone XY-rows write 2drop whole
\ No descriptor stays open after a reading, whatever the file is.
include ../support/open-files.fs
: reads-alike? ( -- flag )
  open#  XY read 2drop  text @ text# @ 2 / put XY read 2drop  text @ 5000 put XY read 2drop
  restored  open# = ;
T{ reads-alike? -> true }T

\ ---- What is in the place: nothing, or such a file, damaged or not; else it stays.
: sh ( c-addr u c-addr' u' -- ) 2>r path s+ 2r> s+ system $? throw ;   \ before and after the path
: place? ( -- flag ) path kept-place? ;
: holding ( u -- flag ) text @ swap put place? ;
T{ place?  32 holding 40 holding text# @ 2 / holding 0 holding  restored -> true true true true true }T
T{ 31 holding  gone place? -> false true }T
: other-file ( -- c-addr u ) s" theorem mine : True := trivial    -- and more, so that 32 bytes are there" ;
T{ other-file put place?  XY-rows write s" there is another file in its place" same$
   path slurp-file other-file same$ -> false true true }T
\ One that this user may not read (root may) is left alone too.
restored  s" chmod 000 '" s" '" sh
T{ place?  process-user 0= = -> true }T
\ So does a text that comes there after the question, while the file is made.
T{ gone place?  XY-rows keys-known all-out  other-file put  path me put-mine ok?  st-free
   path slurp-file other-file same$  path s" .partial" s+ file-status nip 0= -> true false true false }T
\ A link is not written through, neither in the place (also when it leads to a store, or
\ to nothing) nor at the unfinished file's name; it and what it leads to stay.
: precious ( -- c-addr u ) scratch s" /precious.txt" s+ ;
: link ( c-addr u -- )   \ at that path, to it
  s" ln -s '" precious s+ s" ' '" s+ 2swap s+ s" '" s+ system $? throw ;
: link? ( c-addr u -- flag ) pad false name-stat 0= pad stat-mode stat-link? and ;
: written-at ( c-addr u c-addr' u' -- ) w/o create-file throw >r r@ write-file throw r> close-file throw ;
process-copies? [if]
T{ gone  text @ text# @ precious written-at  path link  place?  XY-rows write nip 0<>
   path link?  precious slurp-file text @ text# @ same$ -> false true true true }T
T{ precious delete-file  place?  XY-rows write nip 0<>  path link?  precious file-status nip 0=
   -> 0 false true true false }T
T{ gone  s" mine" precious written-at  path s" .partial" s+ link  XY-rows write silent?
   path link?  XY read silent?  path s" .partial" s+ link?  precious slurp-file s" mine" same$
   -> true false true true true }T
path s" .partial" s+ delete-file throw  precious delete-file throw
[then]
\ A folder, and a pipe, for which nobody waits.
T{ scratch s" /a" s+ kept-place? -> false }T
gone  s" mkfifo '" s" '" sh
T{ place?  XY read none?  XY-rows write nip 0<>  place? -> false true true false }T
gone
\ Only a file of this user's that nobody else can write is read; at a writing its rows are
\ not taken over either, and the new file is this user's alone whatever the umask is.
restored  s" chmod 622 '" s" '" sh
: others'? ( c-addr u -- flag ) s" its file is another user's, or others can write it" same$ ;
T{ place?  XY read others'?  kept-any? -> true true false }T
: rights ( -- mode ) path pad true name-stat drop pad stat-mode 511 and ;
T{ 0 file-rights!  XY 0 1 21 a-row row-put drop write silent?  swap file-rights!  rights
   XY read silent? idT-row useT-row -> true 0 384 true 0 21 a-row }T
restored  s" chmod 620 '" s" '" sh
T{ XY read others'? -> true }T
create a-stat /stat allot
T{ path a-stat true name-stat 0=  a-stat stat-owner process-user =  a-stat mine-alone? -> true true false }T
restored  s" chmod 600 '" s" '" sh
[defined] replace-word [if]
\ Another user's: nothing of it. (This process is not root, so it can make none.)
variable another   another on
: this-user ( -- u ) a-stat stat-owner another @ + ;
' this-user ' process-user replace-word
T{ XY read others'? kept-any?  another off  XY read silent? kept-any? -> true false true true }T
: no-section ( addr u unit kind -- outcome ) 2drop 2drop outcome-exhausted ;
' no-section ' section+ replace-word
T{ gone XY-rows write s" its file could not be written" same$  path file-status nip 0= -> true false }T
: section-refused? ( -- outcome flag )   \ the file is right, a section of it is not taken
  ksf st-file sections-init  path ksf st-file sections-open
  0 owner-kind sha-digest-bytes ksf st-owner section-taken 0=  ksf st-file sections-close drop ;
: no-slab ( unit limit slab -- outcome ) 2drop drop outcome-exhausted ;
XY  ' no-slab ' slab-init replace-word
T{ 8 1 ksf st-rows section-room -> outcome-exhausted }T
restored
T{ section-refused? -> 0 true }T
\ That is no damage: the reason says so, and the file, which may have others' rows, stays.
\ (Nor is there memory for the keys of the modules, which throws; then only for those.)
T{ read s" its file could not be read" same$  write s" its file could not be written" same$ -> true true }T
: no-keys ( -- ) ;
' no-keys ' keys-known replace-word
T{ read s" there is no memory to read its file" same$ kept-any? -> true false }T
T{ write s" its file could not be written" same$  path slurp-file text @ text# @ same$ -> true true }T
\ What throws while the file is read or written is one more reason, but for Ctrl-C; and
\ what was open is closed.
: throws ( -- ) -59 throw ;
: interrupts ( -- ) -28 throw ;
' throws ' sections-taken replace-word
variable were-open   open# were-open !
T{ read s" its file could not be read" same$ kept-any?
   write s" its file could not be written" same$  open# were-open @ - -> true false true 0 }T
' interrupts ' may-read replace-word
T{ path me ' kept-read catch nip nip nip -> -28 }T
[then]
gone library-close
cr .( tests/bridge/kept-store.fs: all tests passed) cr bye
