\ Unit tests of src/rt/region.fs (group 10 of the runtime): module files read as Lean reads them.
\ Pinned Lean's answers to an empty file, a cut header and a wrong marker, version, flags or
\ githash (tests/rt/region-lean.fs, made by tests/rt/region_fixture.py), its three parts of
\ tests/rt/fixtures/RegionFixture.lean read whole (the module's base address and the parts'
\ spacing checked, a big number turned back to GMP's layout byte for byte), and LeanForth's own
\ refusals where Lean's reader has undefined behaviour: made regions of every kind, each
\ malformed in one way. Run through scripts/with-scratch.sh (tests/support/scratch.fs).
include ../support/tester.fs
include ../support/checks.fs
\ Test ALLOCATE and FILE-SIZE: the k-th allocation refused (refuse-at), memory handed back
\ as an earlier use left it (dirty: every byte its low one, true $FF), a stat refused or larger than the file.
variable allocs  variable refuse-at  variable dirty
: soiled ( u addr ior -- addr ior ) dup 0= dirty @ 0<> and if >r tuck swap dirty @ 255 and fill r> exit then
  rot drop ;
: allocate ( u -- addr ior ) 1 allocs +! allocs @ refuse-at @ = if drop 0 -1 exit then
  dup allocate soiled ;
variable stat-refused  variable stat-more
: file-size ( fid -- ud ior ) stat-refused @ if drop 0 0 -514 exit then file-size
  rot stat-more @ + -rot ;
require ../../src/rt/region.fs
require ../../src/lib/span-sha256.fs
include ../support/scratch.fs
lf-rt order+ lf-rt-private order+ lf-rt-hooks order+
include ./region-forms.fs

\ IO.userError (constructor 18 of IO.Error), as a seed's export sets the hook.
: user-error ( s -- e ) 18 ctor-1 ;
' user-error is mk-io-user-error

\ ---- Files: a scratch file written, the path read, the answer as Lean's text
s" rt-region.olean" scratch-file 2constant scratch-a
s" rt-region-none.olean" scratch-file 2constant scratch-none
2variable path
: put-file ( c-addr u name u' -- ) w/o create-file throw >r r@ write-file throw r> close-file throw ;
: put ( c-addr u -- ) scratch-a put-file scratch-a path 2! ;
: read-with ( c-addr u deps -- r ) >r mk-string dup r> compacted-region-read swap dec ;
: read-alone ( c-addr u -- r ) mk-empty-array dup >r read-with r> dec ;
\ The text of an error's userError; "ok" for a result read (its region freed).
: region-done ( r -- ) io-result-take-value dup 1 ctor-get dup inc swap dec
  compacted-region-free drop ;
create pat 512 allot  variable pat#  create said 1024 allot  variable said#
: pattern ( c-addr u -- ) [char] ' pat c! tuck pat 1+ swap move 1+ [char] ' over pat + c!
  1+ pat# ! ;
: said+ ( c-addr u -- ) tuck said said# @ + swap move said# +! ;
\ The file's path in a text written F, as region-lean.fs writes Lean's.
: with-f ( c-addr u -- c-addr' u' ) 0 said# ! 2dup pat pat# @ search 0= if 2drop exit then
  2swap drop 2 pick over - said+ s" 'F'" said+ pat# @ /string said+ said said# @ ;
: answer ( r -- c-addr u ) dup io-result-is-ok if region-done s" ok" exit then
  io-result-get-error 0 ctor-get string-text with-f ;
variable reader   \ ( -- r ) the read of the variant made
: path-read ( -- r ) path 2@ read-alone ;
' path-read reader !
\ Gforth 0.7.3's READ-FILE gives a folder's error as -37, without its errno: LeanForth then says
\ C's text of EIO, which is what is checked there.
: errno-lost? ( -- flag )
  scratch-folder r/o open-file throw >r pad 1 r@ read-file nip r> close-file drop -37 = ;
: this-host ( c-addr u -- c-addr' u' ) path 2@ scratch-folder compare if exit then
  errno-lost? if 2drop s" failed to read file 'F': Input/output error" then ;
: lean-says ( c-addr u -- ) this-host path 2@ pattern reader @ execute answer 2swap 2over compare
  if type s" : LeanForth's answer, not pinned Lean's: " lf-test-fail then 2drop
  ['] path-read reader ! ;

\ ---- The variants of tests/rt/region-lean.fs, made of the fixture's main part
s" tests/rt/fixtures/RegionFixture.olean" slurp-file 2constant main-part
s" tests/rt/fixtures/RegionFixture.olean.server" slurp-file 2constant server-part
s" tests/rt/fixtures/RegionFixture.olean.private" slurp-file 2constant private-part
create copy 8192 allot
: truncated ( n -- ) main-part drop swap put ;
: patched ( off byte -- ) main-part copy swap move swap copy + c! copy main-part nip put ;
: missing ( -- ) scratch-none 2dup delete-file drop path 2! ;
: folder ( -- ) scratch-folder path 2! ;
\ The three parts as readModuleDataPartsOfMod reads them: each with the earlier ones as its
\ dependencies; the private part's result.
s" tests/rt/fixtures/RegionFixture.olean" 2constant main-path
s" tests/rt/fixtures/RegionFixture.olean.server" 2constant server-path
s" tests/rt/fixtures/RegionFixture.olean.private" 2constant private-path
: region-of ( r -- region ) io-result-get-value 1 ctor-get ;
: deps+ ( deps r -- deps' ) region-of dup inc array-push ;
: read-whole ( -- r ) main-path read-alone mk-empty-array swap deps+
  server-path 2 pick read-with deps+ private-path rot read-with ;
: whole ( -- ) main-path path 2! ['] read-whole reader ! ;
include ./region-lean.fs

\ ---- The real parts: the module's base address, the parts' spacing, the root
: header-base ( c-addr u -- base ) drop hdr-base @ ;
T{ 0 box s" RegionFixture" mk-string name-mk-str name-hash region-base main-part header-base = -> true }T
T{ main-part header-base main-part nip part-base server-part header-base = -> true }T
T{ server-part header-base server-part nip part-base private-part header-base = -> true }T
T{ main-part header-base region-align 1- and -> 0 }T
\ The main part read: a pair of its root and the region (constructor 0, five fields' worth).
: main-read ( -- r ) main-path read-alone ;
T{ main-read dup io-result-is-ok swap io-result-get-value dup ptr-tag swap 0 ctor-get ptr-tag
   -> true 0 0 }T
T{ main-read region-of dup 2 ctor-get-usize swap 3 ctor-get-usize -> main-part nip main-part
   header-base }T
\ bufferOffset: the root's offset in the file (its saved address less the base).
T{ main-read region-of 4 ctor-get-usize main-part drop olean-header + @ main-part header-base -
   = -> true }T
T{ main-read region-of 5 cells ctor-get-uint8 -> 0 }T
\ The server part alone: its root is in the main part, a dependency it was not given.
T{ server-path read-alone answer 1 refusals texts-at search nip nip -> true }T
\ The whole module read, then freed: the region's root made a scalar.
T{ read-whole io-result-is-ok -> true }T

\ ---- The walk with another action: each object counted; over the private part's bytes, as
\ the file holds them, each big number turned to the runtime's layout and back to GMP's, and
\ compared with the file's bytes (the private part holds the definitions' values, the big
\ literal among them).
create a-walk /walk allot
variable objects  variable bigs  variable bigs-same  variable walk-buffer  2variable walk-file
: count-field ( w addr -- w ) drop ;
: file-bytes ( o -- c-addr ) walk-buffer @ - walk-file 2@ drop + ;
: saved-limbs ( o -- p ) walk-buffer @ - walk-file 2@ header-base + /mpz + ;
: gmp-same ( o -- ) dup mpz-from-gmp dup saved-limbs over mpz-to-gmp dup dup region-span
  over file-bytes over compare 0= 1 and bigs-same +! drop ;
: count-object ( w o -- w ) 1 objects +! dup ptr-tag tag-mpz = if 1 bigs +! gmp-same else drop
  then ;
: walk-prepare ( buffer -- ) dup walk-buffer ! a-walk /walk erase
  dup objects-start + a-walk walk-next ! walk-file 2@ nip + a-walk walk-end !
  ['] count-field a-walk walk-field-xt ! ['] count-object a-walk walk-object-xt !
  0 objects ! 0 bigs ! 0 bigs-same ! ;
: walked-to-end? ( w -- flag ) dup walk-next @ swap walk-end @ = ;
\ The main part read (its pointers relocated), walked.
T{ main-part walk-file 2! main-read region-of region-buffer walk-prepare a-walk region-walk
   walked-to-end? objects @ 50 > bigs @ -> true true 0 }T
\ The private part's bytes, as the file holds them, walked in a copy.
T{ private-part copy swap move private-part walk-file 2! copy walk-prepare a-walk region-walk
   walked-to-end? bigs @ 0> bigs @ bigs-same @ = -> true true true }T

\ ---- The reader's walk (read-walk) against the general one with the same actions
\ (region-walk), on the real parts: every cell of the two buffers the same, or an address in
\ the one and the same place in the other; the two object maps the same.
: reading-of ( c-addr u deps xt -- rd ) >r >r mk-string r> new-reading
  file-it views-it walk-set r> execute root-it ;
: both-ways ( c-addr u deps -- cells-that-differ maps-same? ) {: name len deps :}
  name len deps ['] read-walk reading-of name len deps ['] region-walk reading-of
  2dup buffers-differ -rot maps-same? ;
: earlier-parts ( -- deps ) main-path read-alone mk-empty-array swap deps+
  server-path 2 pick read-with deps+ ;
T{ main-path mk-empty-array both-ways -> 0 true }T
T{ private-path earlier-parts both-ways -> 0 true }T

\ ---- Made regions: a header, the root's slot, then objects, each at a saved address
$3c8b3000000 constant img-base
create img 4096 allot  variable img#
: img-reset ( -- ) img 4096 erase objects-start img# ! s" olean" img swap move
  olean-version img hdr-version c! olean-flags img hdr-flags c!
  lean-githash img hdr-githash swap move img-base img hdr-base ! ;
: saved ( -- p ) img hdr-base @ img# @ + ;
: cell, ( x -- ) img img# @ + ! cell img# +! ;
: root! ( p -- ) img olean-header + ! ;
: hdr ( tag other cs -- x ) 32 lshift swap 48 lshift or swap 56 lshift or ;
: obj ( tag other cs -- p ) saved >r hdr cell, r> ;
: raw, ( c-addr u extra -- ) >r tuck img img# @ + swap move r> + img# +!
  img# @ aligned img# ! ;
: leaf, ( -- p ) 0 0 8 obj ;
: ctor-start ( tag n -- p ) dup cells cell+ obj ;
: str-obj, ( c-addr u -- p ) tag-string 0 1 obj >r dup 1+ dup cell, cell, dup cell, 1 raw, r> ;
: sbytes, ( c-addr u -- p ) tag-sarray 1 1 obj >r dup cell, dup cell, 0 raw, r> ;
: array, ( p1 p2 -- p ) tag-array 0 1 obj >r 2 cell, 2 cell, swap cell, cell, r> ;
: gmp-cell ( alloc size -- x ) $ffffffff and 32 lshift swap $ffffffff and or ;
: big, ( l0 l1 size -- p ) tag-mpz 0 1 obj >r 2 swap gmp-cell cell, r@ /mpz + cell,
  swap cell, cell, r> ;
: one-field, ( p tag -- p' ) 0 1 obj >r cell, r> ;
: thunk, ( p -- p' ) tag-thunk 0 1 obj >r cell, 0 cell, r> ;
: task, ( p -- p' ) tag-task 0 1 obj >r cell, 0 cell, r> ;
: img-read ( -- r ) img img# @ put path-read ;
\ A made region's root: the read's value's field 0.
: img-root ( -- o ) img-read io-result-get-value 0 ctor-get ;
\ LeanForth's refusal k: the answer is "failed to read 'F': " and refusal k's text.
create want 512 allot  variable want#
: want+ ( c-addr u -- ) tuck want want# @ + swap move want# +! ;
: refused-with ( k -- c-addr u ) 0 want# ! s" failed to read 'F': " want+ refusals texts-at
  want+ want want# @ ;
: answer-refused? ( r k -- flag ) >r answer r> refused-with compare 0= ;
: refused? ( k -- flag ) img-read swap answer-refused? ;
scratch-a pattern

\ Every kind a version 2 file holds, relocated: a root of nine fields.
0 value s1  0 value b1  0 value n1  0 value n2  0 value t1  0 value task1  0 value r1  0 value p1
0 value a1
: all-kinds ( -- ) img-reset s" hi" str-obj, to s1  s" abc" sbytes, to b1  5 7 2 big, to n1
  9 1 -2 big, to n2  leaf, thunk, to t1  leaf, task, to task1  leaf, tag-ref one-field, to r1
  leaf, tag-promise one-field, to p1  s1 b1 array, to a1
  3 9 ctor-start root!  s1 cell, b1 cell, n1 cell, n2 cell, t1 cell, task1 cell, r1 cell, p1 cell,
  a1 cell, ;
: field# ( i -- x ) img-root swap ctor-get ;
T{ all-kinds img-root dup ptr-tag swap ctor-num-objs -> 3 9 }T
T{ all-kinds 0 field# string-text s" hi" compare -> 0 }T
T{ all-kinds 1 field# dup sarray-elem-size swap sarray-cptr 3 s" abc" compare -> 1 0 }T
T{ all-kinds 2 field# dup mpz-sign @ over mpz-count @ rot /mpz + 2@ -> 1 2 7 5 }T
T{ all-kinds 3 field# dup mpz-sign @ swap mpz-count @ -> -1 2 }T
T{ all-kinds 4 field# dup thunk-m-value @ ptr-tag swap thunk-m-closure @ -> 0 0 }T
T{ all-kinds 5 field# task-m-value @ ptr-tag -> 0 }T
T{ all-kinds 6 field# ref-m-value @ ptr-tag -> 0 }T
T{ all-kinds 7 field# promise-m-result @ ptr-tag -> 0 }T
T{ all-kinds 8 field# dup array-size swap 0 array-get-core string-text s" hi" compare -> 2 0 }T
\ The pointers are the objects' addresses in the buffer read; the region's offsets saved.
: read-pair ( -- pair region ) img-read io-result-get-value dup 1 ctor-get ;
T{ all-kinds read-pair region-buffer swap 0 ctor-get 0 ctor-get swap - s1 img-base - = -> true }T
T{ all-kinds img-read region-of 2 ctor-get-usize -> img# @ }T

\ Kinds no module file holds, and code: refused.
\ An object of a refused kind, with room for its fixed part: the kind is what is refused.
: lone ( tag other cs -- ) img-reset obj root! 0 cell, 0 cell, 0 cell, 0 cell, ;
T{ tag-closure 0 1 lone 4 refused? -> true }T
T{ tag-external 0 1 lone 2 refused? -> true }T
T{ tag-struct-array 0 1 lone 2 refused? -> true }T
T{ tag-reserved 0 1 lone 2 refused? -> true }T
\ The same kinds with a constructor's size in the header: the kind is still what is refused.
T{ tag-closure 0 8 lone 4 refused? tag-external 0 8 lone 2 refused? -> true true }T
T{ tag-struct-array 0 8 lone 2 refused? tag-reserved 0 8 lone 2 refused? -> true true }T
T{ img-reset tag-thunk 0 1 obj root! 1 cell, 8 cell, 4 refused? -> true }T
T{ img-reset tag-task 0 1 obj root! 1 cell, 8 cell, 4 refused? -> true }T
\ Sizes that do not hold their fields.
T{ img-reset 0 2 8 obj root! 3 refused? -> true }T
T{ img-reset tag-array 0 1 obj root! 3 cell, 2 cell, 1 cell, 1 cell, 3 refused? -> true }T
T{ img-reset tag-sarray 0 1 obj root! 1 cell, 1 cell, 0 cell, 3 refused? -> true }T
T{ img-reset tag-string 0 1 obj root! 2 cell, 2 cell, 2 cell, s" hi" 0 raw, 3 refused? -> true }T
T{ img-reset tag-string 0 1 obj root! 0 cell, 0 cell, 0 cell, 3 refused? -> true }T
\ Big numbers not in GMP's layout: no limbs, the limbs elsewhere, a top limb 0.
T{ img-reset 5 7 0 big, root! 5 refused? -> true }T
T{ img-reset tag-mpz 0 1 obj root! 1 1 gmp-cell cell, img-base cell, 5 cell, 5 refused? -> true }T
T{ img-reset 5 0 2 big, root! 5 refused? -> true }T
\ A constructor whose size is no multiple of 8: the next object is at the next cell. One
\ that points to a constructor and to a scalar: the one's address, the scalar as it was.
: after-odd-size ( -- ) img-reset 0 0 12 obj drop 0 cell, leaf, 0 2 ctor-start root!
  cell, 7 cell, ;
T{ after-odd-size img-root dup 0 ctor-get ptr-tag swap 1 ctor-get -> 0 7 }T
\ Pointers out of place: forward, into an object, not aligned, one past the end, outside.
: points ( p -- ) 0 1 ctor-start root! cell, ;
T{ img-reset saved 16 + points leaf, drop 1 refused? -> true }T
T{ img-reset s" hi" str-obj, 8 + points 1 refused? -> true }T
T{ img-reset leaf, 4 + points 1 refused? -> true }T
T{ img-reset saved 16 + points 1 refused? -> true }T
T{ img-reset img-base 8 - points 1 refused? -> true }T
\ The root: a scalar, or not at an object; a file that ends after the root's slot.
T{ img-reset 1 root! leaf, drop 6 refused? -> true }T
T{ img-reset leaf, 8 + root! 1 refused? -> true }T
T{ img-reset olean-header 2 + img# ! 6 refused? -> true }T
\ An object cut by the file's end: its header, its fields; a count past every file.
T{ img-reset 0 0 64 obj root! 0 refused? -> true }T
T{ img-reset 4 img# +! 0 refused? -> true }T
T{ img-reset 0 2 ctor-start root! 7 cell, 0 refused? -> true }T   \ one cell short
\ The fixed part of each kind with more than a header, cut after its header: refused before
\ a cell of it is read (a big number's second cell, a scalar array's capacity).
: headed ( tag -- ) img-reset 0 1 obj root! ;
T{ 256 dirty ! img-reset 4 img# +! 0 refused? false dirty ! -> true }T   \ (over zeros)
T{ tag-array headed 0 refused? tag-sarray headed 0 refused? tag-string headed 0 refused?
   -> true true true }T
T{ tag-mpz headed 0 refused? tag-thunk headed 0 refused? tag-task headed 0 refused?
   -> true true true }T
T{ tag-ref headed 0 refused? tag-promise headed 0 refused? -> true true }T
T{ tag-sarray headed 1 cell, 0 refused? tag-mpz headed 1 1 gmp-cell cell, 0 refused? -> true true }T
T{ img-reset tag-array 0 1 obj root! 1 cell, 1 48 lshift cell, 0 refused? -> true }T
\ Capacities whose bytes wrap a cell (2^61 cells, 2^64-1 bytes, 2^61 8-byte elements):
\ refused before the product is formed, never read as a small object (review tr-5a M1).
T{ img-reset tag-array 0 1 obj root! 0 cell, 1 61 lshift cell, 0 refused? -> true }T
T{ img-reset tag-array 0 1 obj root! 0 cell, 1 61 lshift 1+ cell, 0 refused? -> true }T
T{ img-reset tag-string 0 1 obj root! 1 cell, -1 cell, 1 cell, 0 refused? -> true }T
T{ img-reset tag-sarray 8 1 obj root! 0 cell, 1 61 lshift cell, 0 refused? -> true }T
T{ img-reset tag-sarray 127 1 obj root! 0 cell, 1 48 lshift 1- cell, 0 refused? -> true }T
\ m_other 128: the linear mark's bit alone (externs.fs), an element size of 0.
T{ img-reset tag-sarray 128 1 obj root! 1 cell, 1 cell, 3 refused? -> true }T
\ The review's other probes: a scalar array's size above its capacity, constructor sizes
\ below their fields, a big number of size -2^31 and one whose limb is 0, a string whose
\ NUL the file's end cuts, a thunk of the pointer 0.
T{ img-reset tag-sarray 1 1 obj root! 2 cell, 1 cell, 0 cell, 3 refused? -> true }T
T{ img-reset 0 1 4 obj root! 0 cell, 3 refused? -> true }T
T{ img-reset 0 1 9 obj root! 0 cell, 3 refused? -> true }T
T{ img-reset 0 255 8 obj root! 3 refused? -> true }T
T{ img-reset 1 1 -2147483648 big, root! 0 refused? -> true }T
T{ img-reset 0 0 -1 big, root! 5 refused? -> true }T
T{ img-reset s" hi" str-obj, root! img# @ 6 - img# ! 0 refused? -> true }T
T{ img-reset 0 thunk, root! 1 refused? -> true }T
\ Pointers to the header (offsets 0 and 80), to the root's slot, and to the object itself
\ (a cycle: its fields are relocated before it is marked).
T{ img-reset img-base points 1 refused? -> true }T
T{ img-reset img-base 80 + points 1 refused? -> true }T
T{ img-reset img-base olean-header + points 1 refused? -> true }T
T{ img-reset 0 1 ctor-start dup root! cell, 1 refused? -> true }T
\ A reference count (review tr-5a H1): Lean's compactor writes every object persistent
\ (count 0); a counted one, read, would be freed inside the buffer when released.
: counted ( p rc -- p ) over img hdr-base @ - img + +! ;
T{ img-reset leaf, 1 counted root! 10 refused? -> true }T
T{ img-reset leaf, $ffffffff counted root! 10 refused? -> true }T
T{ img-reset leaf, 1 counted points 10 refused? -> true }T
T{ img-reset s" hi" str-obj, 2 counted root! 10 refused? -> true }T
\ Memory handed back dirty (review tr-5a M2): the object map is cleared before the walk, so a
\ pointer into an object is still refused, and a well-formed region still reads.
T{ true dirty ! img-reset s" hi" str-obj, 8 + points 1 refused? false dirty ! -> true }T
T{ true dirty ! all-kinds img-root ptr-tag false dirty ! -> 3 }T
\ Version 3 (closures as code addresses): refused, as LeanForth's runtime holds no code pointer.
T{ img-reset leaf, root! 3 img hdr-version c! 9 refused? -> true }T
\ The fixture with another base address (64 KiB on): every pointer outside its range.
T{ 82 main-part drop 82 + c@ 1+ patched path-read 1 answer-refused? -> true }T

\ A base address that is not at a cell (review tr-walk F2): with an odd one a scalar would
\ pass for an object. Lean writes multiples of 64 KiB, and so has every file of its library
\ and of Mathlib.
T{ img-reset img-base 1+ img hdr-base ! leaf, root! 11 refused? -> true }T
T{ img-reset img-base 4 + img hdr-base ! leaf, root! 11 refused? -> true }T
T{ img-reset img-base 8 + img hdr-base ! leaf, root! path-read drop img-read io-result-is-ok
   -> true }T

\ ---- Dependencies: a second part pointing into the first, as a server part does
s" rt-region-b.olean" scratch-file 2constant scratch-b
0 value leaf-a
: part-a ( -- r ) img-reset leaf, dup to leaf-a root! img img# @ scratch-b put-file
  scratch-b read-alone ;
: part-b ( img-base -- ) img-reset img hdr-base ! ;
: read-b ( r-a -- r ) mk-empty-array swap deps+ img img# @ put path 2@ rot read-with ;
T{ part-a img-base img# @ part-base part-b leaf-a points read-b dup io-result-is-ok swap
   io-result-get-value 0 ctor-get 0 ctor-get ptr-tag -> true 0 }T
T{ part-a img-base img# @ part-base part-b leaf-a 8 + points read-b 1 answer-refused? -> true }T
\ Into the middle of the first part's object, at a cell and between two.
: part-s ( -- r ) img-reset s" hi" str-obj, dup to leaf-a root! img img# @ scratch-b put-file
  scratch-b read-alone ;
T{ part-s img-base img# @ part-base part-b leaf-a points read-b io-result-is-ok -> true }T
T{ part-s img-base img# @ part-base part-b leaf-a 8 + points read-b 1 answer-refused? -> true }T
T{ part-s img-base img# @ part-base part-b leaf-a 4 + points read-b 1 answer-refused? -> true }T
\ Every even address of a part, of a word more at each end, as a pointer: taken at the eight
\ strings of five cells, which start at each cell of the object map's bytes, and nowhere
\ else. In the file itself, and from the next part into the first.
: strings, ( -- ) 8 0 do s" hi" str-obj, drop loop ;
: string-at? ( off -- flag ) objects-start - 40 /mod 8 u< swap 0= and ;
: taken-alike? ( r off -- flag ) string-at? swap dup io-result-is-ok swap dec = ;
: own-taken ( off -- r ) img-reset strings, img-base + points img-read ;
0 value strings-part
: strings-read ( -- ) img-reset saved root! strings,
  img img# @ scratch-b put-file  scratch-b read-alone to strings-part ;
: part-taken ( off -- r )
  img-base 4096 part-base part-b img-base + points strings-part dup inc read-b ;
: all-alike? ( xt -- flag ) {: xt :}
  true  objects-start 328 + objects-start 8 - do i xt execute i taken-alike? and 2 +loop ;
T{ strings-read ' own-taken all-alike? ' part-taken all-alike? -> true true }T
\ The reviewer's file: an odd base and the root in the earlier part, where it is found; a
\ constructor of the own part has an odd field, a scalar.
T{ part-a img-base img# @ part-base 1+ part-b leaf-a root! 0 1 ctor-start drop saved 1- cell,
   read-b 11 answer-refused? -> true }T

\ ---- The object map asked without the walk (review tr-walk F1, the reviewer's test): each
\ cell of a part of size bytes marked alone, then every offset around the part asked, past
\ its first 4 KiB and at the offset equal to its size too. Wrong answers are counted.
create one-view /view allot   variable wrong
: ?right ( flag -- ) 0= if 1 wrong +! then ;
: object-there? ( off -- flag ) one-view view-base @ + one-view view-object 0<> ;
: one-marked ( size off -- ) {: size off :}
  one-view view-begin @ off + one-view mark
  size 9 + -9 do i object-there?  i off = = ?right loop
  one-view view-bits @ size map-bytes erase ;
: size-asked ( size -- ) {: size :}
  size region-memory  one-view /view erase
  dup size $7f0000000000 one-view view!
  one-view size inside? nip nip 0= ?right
  size 0 ?do size i one-marked cell +loop  free throw ;
T{ 1 size-asked 64 size-asked 65 size-asked 512 size-asked 513 size-asked 4680 size-asked
   wrong @ -> 0 }T

\ A part whose range is its dependency's: Lean's two overlap texts.
T{ part-a img-base part-b leaf-a points read-b 8 answer-refused? -> true }T
: two-a ( -- deps ) part-a part-a mk-empty-array swap deps+ swap deps+ ;
T{ two-a img-reset img-base 2 * img hdr-base ! leaf, root! img img# @ put path 2@ rot read-with
   7 answer-refused? -> true }T

\ ---- Regions kept: one path one region, whatever becomes of the file; freed, still there.
: root-of ( r -- root ) dup io-result-is-ok 0= abort" not read" io-result-get-value 0 ctor-get ;
: region-in ( r -- region ) io-result-get-value 1 ctor-get dup inc ;
: path$ ( -- s ) path 2@ mk-string ;
img-reset s" kept" str-obj, root!  img img# @ put
T{ path$ region-kept false regions-keep path-read root-of path-read root-of = path$ region-kept
   -> 0 false 0 }T
T{ true regions-keep path-read root-of path-read root-of = -> true }T
0 value kept-root   path-read root-of to kept-root
img-reset s" other" str-obj, root!  img img# @ put
T{ false regions-keep path-read root-of kept-root = kept-root string-text s" kept" compare -> true 0 }T
T{ path-read region-in compacted-region-free io-result-is-ok kept-root string-text s" kept" compare
   path-read root-of kept-root = -> true 0 true }T
\ Another path is read as before; so is one whose hash is a kept one's.
T{ main-path mk-string region-kept main-path read-alone main-path read-alone root-of swap root-of =
   -> 0 false }T
T{ path$ region-kept main-path mk-string string-hash 0 kept kept-regions memo! main-path mk-string region-kept
   main-path read-alone root-of kept-root = -> outcome-ok 0 false }T
\ That other one read while regions are kept does not take the first one's place.
T{ true regions-keep main-path read-alone root-of kept-root = main-path mk-string region-kept
   path-read root-of kept-root = false regions-keep -> false 0 true }T
\ One that could not be read is not kept.
T{ true regions-keep s" no-such.olean" read-alone io-result-is-ok s" no-such.olean" mk-string region-kept
   false regions-keep -> false 0 }T

\ Another word is asked first, with the path and the parts before; what it gives is the
\ answer, and is kept as one read here is. What it has not is read.
variable asks   0 value ready-one
: asked ( fname deps -- r | 0 )
  array-size asks +! string-text path 2@ compare if 0 exit then
  1 asks +!  ready-one dup if dup inc read-kept then ;
context-new throw context-use
T{ path-read region-in to ready-one  regions-kept# -> 0 }T   ' asked regions-asked!
T{ path-read region-in ready-one =  asks @  main-path read-alone io-result-is-ok  asks @
   regions-kept# -> true 1 true 1 0 }T
T{ true regions-keep path-read region-in ready-one = regions-kept#  path-read region-in ready-one = asks @
   -> true 1 true 2 }T
context-new throw context-use   ' asked regions-asked!   0 regions-asked!
T{ path-read region-in ready-one =  asks @ -> false 2 }T
context-main context-use

variable to-free
\ In a context of its own: once only the regions kept may be read, another is refused.
: only-kept ( -- kept? text$ )
  true regions-keep path-read drop regions-only-kept
  path-read io-result-is-ok main-path pattern main-path read-alone answer ;
T{ context-new throw constant apart apart context-use only-kept
   s" failed to read file 'F': it was not there when this run began to read" compare
   context-main context-use apart context-free -> true 0 0 }T
\ Also when it was made elsewhere: nobody is asked for it.
: only-kept-asked ( -- ok? asked )
  ['] asked regions-asked!  regions-only-kept  asks @ path-read io-result-is-ok asks @ rot - ;
T{ context-new throw to-free !  to-free @ context-use only-kept-asked
   context-main context-use to-free @ context-free -> false 0 0 }T

\ ---- A file's bytes given from memory (region-from): read as from the disk, the file not
\ looked at, the bytes not changed; kept only when all are, in one act.
s" rt-region-given.olean" scratch-file 2constant given-a   \ (neither is ever made)
s" rt-region-two.olean" scratch-file 2constant given-b
\ What the program says is there under a name (io.fs) holds for reading a module too, a kept one also.
variable said-there
: says ( c-addr u -- n ) path 2@ compare 0= if said-there @ else 0 then ;
: read-when ( answer -- ok? ) said-there !  path-read io-result-is-ok ;
true regions-keep  ' says io-answers!
T{ answer-disk read-when  answer-file read-when -> true true }T
T{ answer-none read-when  answer-folder read-when  answer-refused read-when -> false false false }T
regions-only-kept
T{ answer-file read-when  answer-none read-when -> true false }T
false kept kept-only !  0 io-answers!  false regions-keep
2variable given
img-reset s" given" str-obj, root!  img img# @ put   path 2@ slurp-file given 2!
: given-as ( name-addr name-u -- r )
  mk-string mk-empty-array {: name none :}
  name none given 2@ region-from  name dec none dec ;
: name-kept ( c-addr u -- region | 0 ) mk-string dup region-kept swap dec ;
: kept-as? ( r c-addr u -- flag ) name-kept dup 0<> -rot swap region-in = and ;
: regions2 ( r1 r2 -- regions )
  mk-empty-array rot region-in array-push swap region-in array-push ;
: by-itself ( xt -- ... )   \ run in a context of its own, with nothing kept
  context-new throw {: xt own :}  own context-use  xt execute  context-main context-use
  own context-free throw ;
: alike ( -- text? changed kept )
  given 2@ save-mem {: a u :}  true regions-keep
  given-a given-as root-of string-text s" given" compare
  given 2@ a u compare  given-a name-kept  a free throw ;
T{ ' alike by-itself -> 0 0 0 }T
\ Both are under their names in one act, and are what is read by these from then on.
: one-act ( -- flags )
  given-a given-as given-b given-as {: r1 r2 :}
  r1 r2 regions2 regions-kept-all  r1 given-a kept-as?  r2 given-b kept-as?
  regions-only-kept  given-a read-alone root-of r1 root-of = ;
T{ ' one-act by-itself -> true true true true }T
\ With one name taken neither is, and the one that has it stays.
: name-taken ( -- flags )
  given-a given-as {: r1 :}  mk-empty-array r1 region-in array-push regions-kept-all
  given-b given-as given-a given-as regions2 regions-kept-all
  given-b name-kept  r1 given-a kept-as? ;
T{ ' name-taken by-itself -> true false 0 true }T
\ Bytes that are no module file: the error names the file as if it were there.
: cut-short ( -- c-addr u kept )
  given 2@ 2dup 8 min given 2!  given-a pattern given-a given-as answer 2swap given 2!
  given-a name-kept ;
T{ cut-short -rot s" failed to read file 'F', invalid header" compare -> 0 0 }T
given 2@ drop free throw

\ ---- The file's system errors: a stat refused; an allocation refused, each in turn.
T{ main-path pattern true stat-refused ! main-path read-alone answer false stat-refused !
   s" failed to stat file 'F': No such file or directory" compare -> 0 }T
\ A file that is shorter than its stat said when read (it shrank): Lean's short read.
T{ main-path pattern 8 stat-more ! main-path read-alone answer 0 stat-more !
   s" failed to read file 'F'" compare -> 0 }T
: sweep-read ( k -- code ) 0 allocs ! refuse-at ! ['] main-read catch dup 0= if nip then
  0 refuse-at ! ;
variable sweep-bad
\ The first allocation that may go ahead; each refused before it ended in Lean's panic.
: sweep ( -- k ) 0 sweep-bad ! 0 begin 1+ dup sweep-read ?dup while
  rt-internal-panic <> 1 and sweep-bad +! repeat ;
.( the INTERNAL PANIC lines that follow on stderr are expected) cr
T{ sweep 3 > sweep-bad @ -> true 0 }T
\ The same of a region that is kept, with nothing kept before.
: main-read ( -- r ) kept-free true regions-keep main-path read-alone ;
: sweep-read ( k -- code ) 0 allocs ! refuse-at ! ['] main-read catch dup 0= if nip then
  0 refuse-at ! ;
: sweep ( -- k ) 0 sweep-bad ! 0 begin 1+ dup sweep-read ?dup while
  rt-internal-panic <> 1 and sweep-bad +! repeat ;
T{ sweep 5 > sweep-bad @ -> true 0 }T
kept-free
\ ---- What the reader tells of a file: its path and its bytes as they are on the disk,
\ before a pointer in them is changed; nothing of one that is refused.
create told-hash 32 allot  create disk-hash 32 allot  variable tellings
: told ( name-addr name-u c-addr u -- ) told-hash span-sha256 2drop 1 tellings +! ;
: on-disk ( c-addr u -- ) slurp-file 2dup disk-hash span-sha256 drop free throw ;
lf-lib order+
' told bytes-used!
T{ main-read drop kept-free  main-path on-disk
   told-hash 32 disk-hash 32 compare tellings @ -> 0 1 }T
T{ s" cut" put path 2@ read-alone io-result-is-ok tellings @ -> false 1 }T
\ The fixed part of a constructor is its header; of an array, its count and room too.
T{ 0 box 7 ctor-1 dup region-head swap dec  mk-empty-array dup region-head swap dec
   -> /ctor /array }T
0 bytes-used!
cr .( src/rt/region.fs: all tests passed) cr
bye
