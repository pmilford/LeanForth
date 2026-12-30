\ Unit tests of the index beside the seeds (ADR 0036; src/il/{seed-index,index-make,
\ load-indexed}.fs): the cases of seed-index-cases.fs by the index, as
\ seed-index-whole.fs has them without; each index that cannot be used leaves the loader
\ as it was and says why; what the maker refuses; a seed changed after the index was made.
include ../support/heap-watch.fs
get-current heap-watch set-current
: slurp-file ( c-addr u -- c-addr' u' ) slurp-file 1 live-blocks +! ;   \ (a block too)
set-current
include ./seed-index-cases.fs
lf-lib order+  lf-il order+  lf-il-private order+

\ ---- The maker.
: slurped ( c-addr u -- c-addr' u' ) slurp-file ;
T{ make mk mk-rows slab-count -> outcome-ok 15 }T
index-name slurped 2constant right-index
: same-index? ( -- flag ) index-name slurped right-index compare 0= ;
T{ make same-index? -> outcome-ok true }T               \ the same seeds, the same bytes
\ A seed that it refuses: the index that is there stays.
: a-body ( -- ) s" V 1 tobj num 7" l+ s" R 1" l+ ;
: a-seed ( -- ) 0 seed-name }seed ;
T{ seed{ s" M Ix.A 0" l+ s" F Ix.k tobj 0" l+ a-body s" F Ix.k tobj 0" l+ a-body
   s" end 1 2 0" l+ a-seed make same-index? -> outcome-invalid true }T
T{ seed{ s" M Ix.A 0" l+ s" N init Ix.k %" l+ s" F Ix.k tobj 0" l+ a-body s" end 1 1 0" l+ a-seed
   make same-index? -> outcome-invalid true }T
T{ seed{ s" M Ix.A 0" l+ s" F Ix.k tobj 0" l+ a-body s" N init Ix.k %" l+ s" N init Ix.k %" l+
   s" end 1 1 0" l+ a-seed make same-index? -> outcome-invalid true }T
T{ seed{ s" M Ix.A 0" l+ s" F Ix.k tobj 0" l+ s" V 1 tobj num 7" l+ s" end 1 1 0" l+ a-seed
   make same-index? -> outcome-invalid true }T
: no-folder ( -- outcome ) ['] seed-name s" /nowhere/seeds.index" index-make ;
seed-a
T{ no-folder make same-index? -> outcome-invalid outcome-ok true }T
\ No room, for each block in turn that the maker asks for: refused, and the index stays.
: made-short ( k -- outcome refused? )
  heap-refusals ! make  heap-refusals @ 0=  0 heap-refusals ! ;
: makes ( -- refusals bad )
  0 0 begin over 1+ made-short while
    outcome-full = same-index? and 0= if 1+ then swap 1+ swap repeat drop ;
T{ makes swap 20 > -> 0 true }T
\ The command of make-seeds.sh: the folder's three seeds; what was made, or why not.
: folder-seed ( k -- c-addr u ) case 0 of s" init.seed" endof 1 of s" std.seed" endof
    2 of s" lean.seed" endof drop s" seeds.index" 0 endcase scratch-file ;
: seeds-in-folder ( -- ) 3 0 do i seed-name slurped i folder-seed spit loop ;
: folder ( -- c-addr u ) s" x" scratch-file 2 - ;
: commanded ( c-addr u -- status c-addr' u' ) ['] index-command >string-execute ;
seeds-in-folder
: made$ ( -- c-addr u ) s\" seeds.index: 15 functions and constants\n" ;
\ (Of seeds that LeanForth does not know: said, with what it would have to know.)
create right-digest sha-digest-bytes allot   right-index drop 4096 right-digest span-sha256
create right-hex 64 allot   right-digest right-hex sha256-hex
T{ folder commanded 2dup made$ string-prefix? -rot s" not the index that LeanForth knows" search nip nip
   3 folder-seed slurped right-index compare -> 0 true true 0 }T
T{ folder commanded right-hex 64 search nip nip -> 0 true }T
\ (A seed that is not the known one: its name and hash too, and nothing of the others.)
create std-hex 64 allot   1 seed-pin std-hex sha256-hex
: std-said ( -- status f1 f2 f3 )
  folder commanded 2dup s" std.seed is not the known one; its SHA-256: " search nip nip -rot
  2dup std-hex 64 search nip nip -rot  s" init.seed" search nip nip ;
T{ std-said 1 ' std-said strangely -> 0 false false false 0 true true false }T
create pinned-before sha-digest-bytes allot   index-pinned pinned-before sha-digest-bytes move
pin
T{ folder commanded made$ compare -> 0 0 }T
pinned-before index-pinned sha-digest-bytes move
s" lfseed" 0 folder-seed spit
T{ folder commanded s" seeds.index not made: " string-prefix?
   3 folder-seed slurped right-index compare -> 1 true 0 }T
T{ 0 0 commanded s" usage: " string-prefix? -> 4 true }T
\ A name of the same hash as another: told by the row, whatever the names are.
T{ s" Ix.k" name-key s" Ix.k" name-key = s" Ix.k" name-key s" Ix.K" name-key = -> true false }T

\ ---- An index that cannot be used: why, and the loader as it was.
\ (First whole, right for these seeds, and not the one that LeanForth knows.)
: untouched? ( -- flag )
  ld ld-sources @ 0=  ld ld-indexed @ 0= and  image image-index @ 0= and ;
: refused ( -- why outcome untouched? ) indexed untouched? ;
: with-index ( addr u -- ) index-name spit ;
: changed ( offset -- )   \ one byte of the right index
  right-index dup allocate throw {: at a u b :}  a b u move
  b at + dup c@ 1 xor swap c!  b u with-index  b free throw ;
: tried-at ( offset -- why ) changed refused true <> swap outcome-ok <> or if drop 99 then ;
T{ refused -> why-unknown outcome-ok true }T
pin
: last-flipped ( -- ) index-pinned 31 + dup c@ 1 xor swap c! ;
T{ last-flipped refused last-flipped -> why-unknown outcome-ok true }T   \ (each byte counts)
index-name delete-file throw
T{ refused -> why-missing outcome-ok true }T
T{ s" " with-index refused -> why-damaged outcome-ok true }T
: cut-to ( u -- why ) right-index drop swap with-index refused 2drop ;
T{ 4095 cut-to 4096 cut-to 8192 cut-to right-index nip 1- cut-to
   -> why-damaged why-damaged why-damaged why-damaged }T
T{ right-index 2dup + 0 swap c! 1+ with-index refused -> why-damaged outcome-ok true }T
\ A byte of the magic, of the header, and of each section.
T{ 0 tried-at 100 tried-at 4096 tried-at 8192 tried-at 12288 tried-at 16384 tried-at 20480 tried-at
   -> why-damaged why-damaged why-damaged why-damaged why-damaged why-damaged why-damaged }T
\ Whole, but of another version, or other parts.
create sf /sections allot
: parts{ ( version -- ) sf sections-init  0 sf sections-field! drop ;
: }parts ( -- ) index-name sf sections-write drop ;
create nothing 200 allot  nothing 200 erase
: small-sections ( marks rows-unit -- )
  {: marks unit :}  nothing /seed-mark marks 1 sf sections-add drop
  nothing unit 1 2 sf sections-add drop  3 0 do nothing 1 5 3 i + sf sections-add drop loop ;
: small-parts ( marks rows-unit -- ) small-sections }parts ;
\ (Its header is asked for first: unknown, unless it were the known one.)
T{ 2 parts{ 3 /index-row small-parts refused -> why-unknown outcome-ok true }T
: if-known ( -- why outcome untouched? ) pin refused right-digest index-pinned sha-digest-bytes move ;
T{ if-known -> why-other-form outcome-ok true }T
T{ 1 parts{ 2 /index-row small-parts if-known -> why-other-form outcome-ok true }T
T{ 1 parts{ 3 8 small-parts if-known -> why-other-form outcome-ok true }T
T{ 1 parts{ }parts if-known -> why-other-form outcome-ok true }T
: one-more ( -- ) nothing 1 1 9 sf sections-add drop ;
T{ 1 parts{ 3 /index-row small-sections one-more }parts if-known -> why-other-form outcome-ok true }T
\ (Of the right form: a forged one, whose SHA-256s are right.)
T{ 1 parts{ 3 /index-row small-parts refused -> why-unknown outcome-ok true }T
\ A folder and a pipe of that name: refused at once (where the system can be asked).
: sh ( c-addr u -- ) s"  '" s+ index-name s+ s" '" s+ system ;
process-copies? [if]
index-name delete-file throw
T{ s" mkfifo" sh refused s" rm" sh -> why-no-file outcome-ok true }T
[then]
\ Of other seeds: another size; the same size, which a hash of the bytes tells, made by a
\ listener or here.
: digest-told ( name-addr name-u c-addr u -- ) pad span-sha256 pad bytes-sum! 2drop ;
: hashing ( xt -- ) ['] digest-told bytes-used! execute 0 bytes-used! ;
\ (The known index, and a seed that is not the known one: each of the three counts.)
right-index with-index
: refused-with ( k -- why outcome untouched? ) ['] refused strangely ;
T{ 0 refused-with 1 refused-with 2 refused-with
   -> why-other-seeds outcome-ok true why-other-seeds outcome-ok true why-other-seeds outcome-ok true }T
T{ s" 15" seed-c refused -> why-other-seeds outcome-ok true }T
T{ s" 6" seed-c ' refused hashing  refused -> why-other-seeds outcome-ok true why-other-seeds outcome-ok true }T
s" 5" seed-c
: seed-gone ( -- why outcome untouched? ) 1 seed-name delete-file throw refused seed-b ;
T{ seed-gone -> why-other-seeds outcome-ok true }T
\ No room, for each block in turn that it asks for before it reads a record: said so, and
\ nothing is left held.
: opened-once ( -- why )
  by-new 0= if why-no-room exit then {: by :}
  ['] seed-name index-name by ld opened  ld sources-free  by by-free ;
: room-refused ( k -- why held refused? )
  live-blocks @ {: blocks :}  heap-refusals ! opened-once  live-blocks @ blocks -
  heap-refusals @ 0=  0 heap-refusals ! ;
: rooms ( -- refusals bad )
  0 0 begin over 1+ room-refused while
    0= swap why-no-room = and 0= if 1+ then swap 1+ swap repeat 2drop ;
\ (Where the system makes the hashes: sha256.fs THROWs when it has no room for its record.)
s" a" pad system-sha256 [if]
\ (All but one: whether the name is a pipe cannot be asked then, and the file is opened.)
T{ rooms swap 12 > -> 1 true }T
[then]
T{ opened-once untouched? -> 0 true }T
\ Nor for the first block of all; nor for the start list of a loader (load.fs's start+).
T{ :noname 1 heap-refusals ! refused 0 heap-refusals ! ; execute -> why-no-room outcome-ok true }T
: start-refused ( -- outcome )
  true ld ld-indexed !  1 heap-refusals !  0 ld ['] start+ catch  0 heap-refusals !
  false ld ld-indexed !  nip nip seed-caught ;
T{ start-refused untouched? -> outcome-full true }T
T{ outcome-full outcome-why outcome-unsupported outcome-why -> why-no-room why-other-form }T
\ An index alone: a refused one holds nothing; a name behind the last row has none.
create ix /seed-index allot
: ix-open ( -- why | 0 ) index-name index-pinned ix index-open ;
: blocks-after ( -- why n ) live-blocks @ ix-open live-blocks @ rot - ;
T{ 20480 changed blocks-after  right-index with-index -> why-damaged 0 }T
: row-number ( row -- n ) 1 ix ix-part @ - /index-row / ;
T{ ix-open  s" Ix.k" ix index-row dup 0<> swap row-number ix ix-rows# !
   s" Ix.k" ix index-row  ix index-free -> 0 true 0 }T
\ (A name that has no row, with rows after it: each of ten.)
: strangers ( -- n ) 0 s" abcdefghij" bounds do i 1 ix index-row 0<> - loop ;
T{ ix-open strangers ix index-free -> 0 0 }T
\ A seed's sum: each of its 32 bytes counts.
create a-sum sha-digest-bytes allot
: sum-of-a ( -- digest ) name-a slurped a-sum span-sha256 a-sum ;
: last-changed ( digest -- digest ) dup 31 + dup c@ 1 xor swap c! ;
T{ ix-open  sum-of-a 0 ix index-sum?  sum-of-a last-changed 0 ix index-sum?  ix index-free
   -> 0 true false }T
\ ---- By the index.
: open# ( -- n ) fds-open dup >r 0 ?do drop loop r> ;
hasher-shut  open# constant open-before
\ (A listener is told the three seeds and not the index: a run with it and one without keep
\ their proofs in one file.)
variable told-index  variable told#
: index-seen ( name-addr name-u c-addr u -- )
  2drop 1 told# +!  s" index" search nip nip if true told-index ! then ;
T{ ' index-seen bytes-used! indexed 0 bytes-used! told# @ told-index @ -> 0 outcome-ok 3 0 }T
T{ open# open-before = -> true }T                       \ no file, no socket is left open
T{ s" Ix.sum" lean-decls search-wordlist -> 0 }T        \ not asked for yet
\ A constant whose computing fails: its heartbeats are put back all the same.
: failing ( -- code beats )
  heartbeats@  77 work-fails !  [: s" Ix.worked" value-of drop ;] catch  0 work-fails !
  swap heartbeats@ swap - ;
T{ failing failing -> 77 0 77 0 }T
cases
T{ ld load-inits -> 3 0 }T
T{ ld ' load-free catch nip 0<> -> true }T
lean-code-seal
T{ image image-index @ indexed rot image image-index @ = -> 0 outcome-invalid true }T
cr .( tests/il/seed-index.fs: all tests passed) cr
bye
