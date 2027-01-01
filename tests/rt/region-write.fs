\ Unit tests of src/rt/region-write.fs (group 10 of the runtime): module files as Lean writes
\ them. The three parts of tests/rt/fixtures/RegionFixture.lean (pinned Lean's) read and
\ written again, byte for byte; made objects of every kind, their bytes in the file; what is
\ single in the file and what not; Lean's texts of the refusals; saves held back; each
\ allocation refused in turn. That pinned Lean writes the same for every kind is
\ tests/elab/elab_output.py's. Run through scripts/with-scratch.sh (tests/support/scratch.fs).
include ../support/tester.fs
include ../support/checks.fs
\ The k-th allocation refused (refuse-at), by ALLOCATE or RESIZE; a rename refused; how
\ many blocks live.
variable allocs  variable refuse-at  variable no-rename  variable live
create renamed-from 256 allot   \ the last partial that was renamed
: refused-now? ( -- flag ) 1 allocs +!  allocs @ refuse-at @ = ;
: allocate ( u -- addr ior )
  refused-now? if drop 0 -1 else allocate dup 0= if 1 live +! then then ;
: free ( addr -- ior ) dup if -1 live +! then free ;
: resize ( addr u -- addr' ior ) refused-now? if drop -1 else resize then ;
: rename-file ( c-addr u c-addr2 u2 -- ior )
  2over renamed-from place
  no-rename @ if 2drop 2drop -513 1- else rename-file then ;
require ../../src/rt/region-write.fs
require ../../src/rt/nat.fs
include ../support/scratch.fs
lf-rt order+ lf-rt-private order+ lf-rt-hooks order+
: user-error ( s -- e ) 18 ctor-1 ;
' user-error is mk-io-user-error

\ ---- Files and answers
s" rt-write.olean" scratch-file 2constant out
create partial-of-out /partial allot   partial-of-out partial-init
out partial-of-out partial-named drop
partial-of-out partial-name 2constant out-partial
s" rt-write-b.olean" scratch-file 2constant out-b
s" rt-write-none/x.olean" scratch-file 2constant out-none
: gone? ( c-addr u -- flag ) r/o open-file if drop true else close-file drop false then ;
: file-bytes ( c-addr u -- c-addr' u' ) slurp-file ;
: same-bytes? ( c-addr u c-addr2 u2 -- flag ) file-bytes 2swap file-bytes compare 0= ;
: a-name ( c-addr u -- name ) 0 box -rot mk-string name-mk-str ;
s" A" a-name constant key-a
: none ( -- opt ) 0 box ;
\ Saved with no dependency, not after another part; the data is let go.
: save-as ( x prev c-addr u -- r )
  mk-string mk-empty-array {: x prev fname deps :}
  fname key-a x deps prev 0 compacted-region-save  x dec fname dec deps dec ;
: save ( x -- r ) none out save-as ;
: value ( r -- x ) dup io-result-is-ok 0= abort" an error" io-result-take-value ;
\ An error's text without the file's name, which must be `failed to write 'F': `.
: why ( r -- c-addr u )
  dup io-result-is-ok if drop s" ok" exit then
  io-result-get-error 0 ctor-get string-text
  s" ': " search 0= if s" no colon" exit then 3 /string ;
: saved ( x -- ) save value dec ;
: size ( x -- n ) saved out file-bytes nip ;
objects-start constant start
: back ( -- x )   \ the file read again, its root
  out mk-string mk-empty-array compacted-region-read value 0 ctor-get ;
: str ( c-addr u -- s ) mk-string ;
: pair ( x y -- p ) 0 ctor-2 ;

\ ---- The fixture's three parts
s" tests/rt/fixtures/RegionFixture.olean" 2constant main-path
s" tests/rt/fixtures/RegionFixture.olean.server" 2constant server-path
s" tests/rt/fixtures/RegionFixture.olean.private" 2constant private-path
: part-read ( deps c-addr u -- deps' root )
  mk-string over compacted-region-read value
  dup 1 ctor-get dup inc rot swap array-push swap 0 ctor-get ;
mk-empty-array main-path part-read constant main-root
server-path part-read constant server-root
private-path part-read constant private-root  drop
s" RegionFixture" a-name constant key-f
: part-save ( root prev c-addr u -- opt )
  mk-string mk-empty-array {: x prev fname deps :}
  fname key-f x deps prev 0 compacted-region-save value option-some ;
s" rt-write-1" scratch-file 2constant out-1
s" rt-write-2" scratch-file 2constant out-2
s" rt-write-3" scratch-file 2constant out-3
T{ main-root none out-1 part-save  server-root swap out-2 part-save
   private-root swap out-3 part-save dec -> }T
T{ out-1 main-path same-bytes? out-2 server-path same-bytes? out-3 private-path same-bytes?
   -> true true true }T
\ An earlier part's objects are pointed to, not written again: the main root once more.
T{ main-root none out-1 part-save  main-root swap out-2 part-save dec
   out-2 file-bytes nip -> start }T

\ Data let go between two parts: a new object at its address is written all the same.
: two-parts ( -- n )
  s" first" str none out-1 save-as value option-some  s" other" str swap out-2 save-as value dec
  out-2 file-bytes nip ;
T{ two-parts -> start 32 6 + aligned + }T

\ ---- The header, the root, a scalar root
T{ s" hi" str saved out file-bytes drop hdr-base @ key-a name-hash region-base = -> true }T
T{ out file-bytes drop dup hdr-version c@ swap hdr-flags c@ -> olean-version olean-flags }T
T{ out file-bytes drop olean-header + @ out file-bytes drop hdr-base @ - -> start }T
T{ 5 box saved out file-bytes swap olean-header + @ -> start 5 box }T

\ ---- What is single: equal contents once; the order children first, first child first.
: hi ( -- s ) s" hi" str ;
40 constant hi#   24 constant pair#   \ (32 + 3 bytes, aligned; two fields)
T{ hi hi pair size -> start hi# + pair# + }T
T{ s" a" str s" b" str pair size -> start hi# 2* + pair# + }T
T{ hi 1 box pair hi 1 box pair pair size -> start hi# + pair# 2* + }T
: at-out ( offset -- addr ) out file-bytes drop + ;
T{ s" a" str s" b" str pair saved start /string-object + at-out c@ start hi# + /string-object + at-out c@
   -> char a char b }T
\ The same object twice, by its address.
: twice ( x -- p ) dup inc dup pair ;
T{ hi twice size -> start hi# + pair# + }T

\ ---- Every kind's bytes: written size and capacity, count 0.
: kept-array ( -- a ) 100 box mk-empty-array-with-capacity hi array-push 7 box array-push ;
T{ kept-array size -> start hi# + /array + 2 cells + }T
T{ back dup array-m-size @ swap dup array-m-capacity @ swap rc@ -> 2 2 0 }T
T{ back dup 0 array-get-core string-text s" hi" compare swap 1 array-get-core -> 0 7 box }T
: bytes3 ( -- a ) 1 3 100 alloc-sarray s" zzz" 2 pick sarray-cptr swap move ;
T{ bytes3 size -> start /sarray + 3 + aligned }T
T{ back dup sarray-m-size @ over sarray-m-capacity @ rot sarray-cptr 3 s" zzz" compare -> 3 3 0 }T
T{ hi s" !!!!!!!!!!!!!!!!!!!!" str string-append s" x" str pair size
   -> start 32 23 + aligned + hi# + pair# + }T
T{ back 0 ctor-get dup string-m-size @ swap string-m-capacity @ -> 23 23 }T
: scalars ( -- x ) 1 1 9 alloc-ctor dup 0 hi ctor-set dup 8 77 ctor-set-uint64 dup 16 5 ctor-set-uint8 ;
T{ scalars size -> start hi# + 8 + 8 + 16 + }T
T{ back dup 8 ctor-get-uint64 swap 16 ctor-get-uint8 -> 77 5 }T
\ Big numbers: GMP's layout; two equal ones stay two, one in memory is one, and so is what
\ holds them.
: huge ( -- n ) s" 1267650600228229401496703205376" cstr-to-nat ;   \ 2^100: two limbs
/mpz 16 + constant huge#
T{ huge size -> start huge# + }T
T{ out file-bytes drop start + dup mpz-sign @ 32 rshift swap /mpz + 2@ -> 2 68719476736 0 }T
T{ huge huge pair size -> start huge# 2* + pair# + }T
T{ huge twice size -> start huge# + pair# + }T
T{ huge 0 ctor-1 huge 0 ctor-1 pair size -> start huge# 16 + 2* + pair# + }T
T{ huge saved back huge nat-eq -> true }T
\ References and thunks and tasks: run or waited for, their code not written.
: ref-of ( x -- r ) st-mk-ref ;
T{ hi ref-of size -> start hi# + 16 + }T
T{ hi ref-of hi ref-of pair size -> start hi# + 16 2* + pair# + }T
T{ hi ref-of twice size -> start hi# + 16 + pair# + }T
variable runs   : lazy ( u -- s ) drop 1 runs +! hi ;
: lazy-thunk ( -- t ) ['] lazy 1 0 alloc-closure mk-thunk ;
T{ runs off lazy-thunk twice size runs @ -> start hi# + 24 + pair# + 1 }T
T{ back 0 ctor-get dup thunk-m-value @ string-text s" hi" compare swap thunk-m-closure @ -> 0 0 }T
T{ hi task-pure size -> start hi# + 24 + }T
T{ back dup task-m-value @ string-text s" hi" compare swap task-m-imp @ -> 0 0 }T
\ A task that has not begun is waited for: it runs once.
init-task-manager
T{ runs off  ' lazy 1 0 alloc-closure 0 box task-spawn  runs @ swap saved  runs @ -> 0 1 }T
T{ back dup task-m-value @ string-text s" hi" compare swap task-m-imp @ -> 0 0 }T
finalize-task-manager

\ ---- A list of 100,000: no recursion.
: long-list ( n -- list ) 0 box swap 0 ?do i box swap list-cons loop ;
T{ 100000 long-list size -> start 100000 24 * + }T
T{ back list-length -> 100000 }T

\ ---- Cut at each 8 bytes, a file of ours is refused by our reader.
s" [" str hi ref-of pair lazy-thunk pair saved  out file-bytes 2constant whole-file
: cut-read ( n -- ok? )
  whole-file drop swap out-b w/o create-file throw {: a n fid :}
  a n fid write-file throw fid close-file throw
  out-b mk-string mk-empty-array compacted-region-read io-result-is-ok ;
: cuts-read ( -- n ) 0 whole-file nip 0 do i cut-read if 1+ then 8 +loop ;
T{ cuts-read whole-file nip cut-read -> 0 true }T

\ ---- Refused: Lean's texts; no file, no partial, an old one as it was.
hi saved  out file-bytes 2constant old
: refused? ( x c-addr u -- flag )
  2>r save why 2r> compare 0=  out file-bytes old compare 0= and  out-partial gone? and ;
: closure-text ( -- c-addr u ) 0 write-refusals texts-at ;
T{ ' lazy 1 0 alloc-closure closure-text refused? -> true }T
T{ hi ' lazy 1 0 alloc-closure pair closure-text refused? -> true }T
create a-class ' drop , ' drop ,
T{ a-class 0 alloc-external s" external objects cannot be compacted" refused? -> true }T
\ (A reference that holds itself; it is never let go.)
: itself ( -- r ) 0 box ref-of dup dup ref-m-value ! dup inc dup inc ;
T{ itself s" an object that holds itself cannot be compacted" refused?
   -> true }T
\ The name of the file is told as one that will be written (io-asks!), also when that fails.
variable told-how   2variable told-name
: told ( c-addr u how -- ) told-how !  save-mem told-name 2! ;
' told io-asks!
T{ hi saved  told-how @  told-name 2@ out compare  0 told-how ! -> asks-act 0 }T
T{ hi none s" /nonexistent/x.olean" save-as io-result-is-ok  told-how @  told-name 2@ s" /nonexistent/x.olean" compare
   -> false asks-act 0 }T
0 io-asks!
\ A Compactor goes on after a refusal as if that part had not been: what was begun for it
\ is forgotten, its bytes are Lean's, and the same object is refused again, not pointed to.
: next-part ( x cp -- r ) dup inc option-some out-2 save-as ;
: first-part ( -- cp ) hi none out-1 save-as value ;
: bad-pair ( -- x ) ['] lazy 1 0 alloc-closure s" late" str pair ;
: nested ( -- x ) s" early" str bad-pair pair ;
: third-size ( cp -- n ) s" late" str s" third" str pair over next-part value dec dec out-2 file-bytes nip ;
T{ first-part third-size -> start hi# 2* + pair# + }T
T{ first-part nested over next-part why closure-text compare swap third-size -> 0 start hi# 2* + pair# + }T
: refused-twice ( -- n1 n2 )
  first-part nested {: cp x :}  x inc  x cp next-part why closure-text compare
  x cp next-part why closure-text compare  cp dec ;
T{ refused-twice -> 0 0 }T
\ allowClosures: refused, and noted.
T{ io-refused-clear out mk-string key-a 0 box mk-empty-array none 1 compacted-region-save io-result-is-ok
   io-refused-mask@ -> false 1 asked-closures lshift }T
T{ io-refused-clear hi none out-none save-as why s" failed to create file" compare -> 0 }T
\ Kinds that no module file holds.
: kind-saved ( tag -- c-addr u ) 0 16 alloc-small save why ;
T{ tag-struct-array kind-saved tag-reserved kind-saved 2over compare -rot s" an object of a kind no module file holds" compare
   -> 0 0 }T
T{ hi saved  renamed-from count out-partial compare -> 0 }T
T{ true no-rename ! hi save why false no-rename ! s" 2 No such file or directory" compare out-partial gone?
   -> 0 true }T

\ ---- Dependencies: what lives in a region read before is pointed to.
hi saved
: with-dep ( -- size )
  out mk-string mk-empty-array compacted-region-read value {: got :}
  got 1 ctor-get {: region :}  region inc  mk-empty-array region array-push {: deps :}
  got 0 ctor-get dup inc hi pair {: x :}
  out-b mk-string s" B" a-name x deps none 0 compacted-region-save value dec
  out-b file-bytes nip ;
T{ with-dep -> start hi# + pair# + }T
\ The region that holds it is asked for among all; in none, the object is written again.
: region-of ( c-addr u -- x region )
  mk-string mk-empty-array compacted-region-read value {: got :}
  got 0 ctor-get dup inc  got 1 ctor-get dup inc ;
: with-regions ( n -- size )   \ the first n of: another region, that of the object
  {: n :}  s" other" str none out-b save-as value dec
  out region-of out-b region-of nip {: x r other :}
  mk-empty-array other array-push  n 1 > if r array-push then {: deps :}
  out-b mk-string s" B" a-name  x 0 box pair  deps none 0 compacted-region-save value dec
  out-b file-bytes nip ;
T{ 2 with-regions 1 with-regions -> start pair# +  dup hi# + }T
T{ with-dep -> start hi# + pair# + }T
T{ out-b file-bytes drop start hi# + cell+ + @ out file-bytes drop hdr-base @ start + = -> true }T

\ ---- Held back: nothing on the disk; the last of a name; others are written.
out-b delete-file throw
: b? ( c-addr u -- flag ) out-b compare 0= ;
: told ( fname c-addr u -- u' flag ) nip swap string-text out-b compare 0= ;
: save-b ( x -- r ) none out-b save-as ;
T{ ' b? saves-held! hi save-b value dec out-b gone? saves-held# -> true 1 }T
T{ ' told saves-held-each -> start hi# + true }T
T{ saves-held-twice? -> false }T
T{ hi hi pair save-b value dec saves-held# ' told saves-held-each -> 1 start hi# + pair# + true }T
T{ saves-held-twice?  ' b? saves-held! saves-held-twice?  hi hi pair save-b value dec -> true false }T
T{ s" new" str saved out file-bytes old compare 0= saves-held# -> false 1 }T
: same-bytes ( fname c-addr u -- flag ) rot drop out file-bytes compare 0= ;
T{ hi hi pair saved ' same-bytes saves-held-each -> true }T
\ Two parts of one module in one buffer: each has its own bytes.
T{ saves-held-failed? ' lazy 1 0 alloc-closure save-b io-result-is-ok saves-held-failed? -> false false true }T
T{ ' b? saves-held! saves-held-failed? -> false }T
T{ 0 saves-held! hi save-b value dec out-b gone? -> false }T
held-free

\ ---- Lean code run by a thunk that saves another file meanwhile: both whole.
: saves-too ( u -- s ) drop s" inner" str save-b value dec hi ;
T{ hi ' saves-too 1 0 alloc-closure mk-thunk pair size -> start hi# + 24 + pair# + }T
T{ out-b file-bytes nip -> start 32 6 + aligned + }T

\ ---- Nothing is left behind: 150 saves more of each kind, and no block more.
: written-1 ( -- ) hi hi pair save dec ;
: refused-1 ( -- ) nested save dec ;
: no-file-1 ( -- ) hi none out-none save-as dec ;
: allowed-1 ( -- )
  first-part option-some {: prev :}  out mk-string mk-empty-array {: fname deps :}
  fname key-a 0 box deps prev 1 compacted-region-save dec  fname dec deps dec ;
: chained-1 ( -- ) nested first-part option-some out-2 save-as dec ;
: held-1 ( -- ) ['] b? saves-held!  hi save-b dec  hi save-b dec  held-free 0 saves-held! ;
: times ( xt n -- ) 0 ?do dup execute loop drop ;
: blocks-more ( xt -- n ) dup 50 times  live @ swap 150 times  live @ swap - ;
T{ ' written-1 blocks-more ' refused-1 blocks-more ' no-file-1 blocks-more -> 0 0 0 }T
T{ ' allowed-1 blocks-more ' chained-1 blocks-more ' held-1 blocks-more -> 0 0 0 }T

\ ---- Memory: each allocation refused ends in Lean's panic, and the old file stays.
s" old" str saved  out file-bytes 2constant old2
: big-save ( -- ) 3000 long-list save drop ;
: tried ( k -- code ) allocs off refuse-at ! ['] big-save catch refuse-at off ;
variable sweep-bad
: whole? ( -- flag ) out file-bytes old2 compare 0= ;
: ?bad ( code -- ) rt-internal-panic <> whole? 0= or if 1 sweep-bad +! then ;
: sweep ( -- k ) sweep-bad off  0 begin 1+ dup tried ?dup while ?bad repeat ;
.( the INTERNAL PANIC lines that follow on stderr are expected) cr
T{ sweep 5 > sweep-bad @ -> true 0 }T
out delete-file drop  out-b delete-file drop  out-1 delete-file drop  out-2 delete-file drop
cr .( src/rt/region-write.fs: all tests passed) cr
bye
