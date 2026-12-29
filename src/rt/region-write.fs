\ The writer of Lean's module files (`.olean`), the other half of region.fs, group
\ 10 of the runtime (docs/development/RUNTIME.md; MODULE_FILES.md, "The writer").
\ Lean 4.35.0: src/runtime/compact.cpp 150-470 (object_compactor), src/library/module.cpp
\ 300-430 (lean_compacted_region_save), Lean/CompactedRegion.lean. Untrusted: what it
\ writes is data, and whoever imports it checks it again.
\
\ compacted-region-save ( fname key data deps prev allow -- r ) writes the file fname (a
\ String, borrowed): the object data (borrowed) and all it reaches, as
\ compacted-region-read reads it, byte for byte as Lean writes it. key (a Name, borrowed)
\ gives the address the file is to be mapped at. prev (consumed), an Option: the Compactor
\ that an earlier call gave, for the next part of one module: what the earlier parts hold
\ is pointed to and not written again. deps (borrowed), an Array of CompactedRegion:
\ objects in those regions are pointed to as well (asked only when prev is none). The
\ result: ok of the Compactor, or a userError with Lean's text ("failed to write 'F':
\ Closures cannot be compacted ...").
\ allow (allowClosures, Lean's version 3, only for `lean --incr-save`) true is refused,
\ and noted as an operation that the runtime does not have (io.fs).
\
\ The method (compact.cpp's, whose order the bytes show). One buffer holds the parts of a
\ module one after another, each at the next 64 KiB: its header, the root's saved address,
\ then the objects, every child before its parent, the first child's tree first. Two
\ tables keep objects single: places, by the address in memory, and contents, by the bytes
\ just written: a copy equal to an earlier one is taken back and the earlier one used (not
\ big numbers and references, so not what holds them either). C++ recurses; here a stack
\ on the heap holds what is left to do, an object twice, to be opened and, once its
\ children have places, to be written: a list of a million elements needs no more than its
\ entries. A thunk or a task that is reached is run or waited for, as Lean does: Lean code
\ runs inside this word, and can save another module meanwhile (all state is the
\ Compactor's). Each part's data is held until the Compactor goes: an object made at the
\ address of one that was let go would be taken for it (C++ leaves that to its caller).
\ An object that holds itself (only through a reference) is refused, where C++ recurses
\ until its stack ends.
\
\ The file: FNAME.PID.partial, flushed and renamed (lib/partial.fs); Lean's is
\ FNAME.tmp.PID.
\ Saves held back, for a caller that must know more before a file may exist
\ (cli/elab-output.fs):
\   saves-held! ( xt | 0 -- )  xt ( c-addr u -- flag ): from now on, in this context, a
\       save to a name of which that is true writes nothing; its bytes stay in memory.
\       What an earlier saves-held! held is let go
\   saves-held-twice? ( -- flag )  a name was saved to again: Lean's writeModule saves
\       each once, so code of the file did
\   saves-held-each ( i*x xt -- j*x )  xt ( i*x fname c-addr u -- j*x ) on the bytes of
\       each name, those last saved under it
\   saves-held# ( -- n )  how many
\   saves-held-failed? ( -- flag )  one of them could not be made (a closure in it)
\
\ A Compactor is an external object (a Lean value of a type of its own), whose data is the
\ /compactor record, freed with it.
\
\ State: one context record, saves. Requires region.fs, tasks.fs, externs.fs, slab.fs,
\ memo.fs, htab.fs, hash64.fs, texts.fs and partial.fs. Example (with the hook
\ mk-io-user-error set):
\   s" x.olean" mk-string  0 box  s" hi" mk-string  mk-empty-array  0 box  0
\   compacted-region-save io-result-is-ok .
\   s" x.olean" mk-string mk-empty-array compacted-region-read
\   io-result-get-value 0 ctor-get string-text type   \ prints: -1 hi

base @ decimal
require ./region.fs
require ./tasks.fs
require ./externs.fs
require ../lib/slab.fs
require ../lib/memo.fs
require ../lib/htab.fs
require ../lib/hash64.fs
require ../lib/texts.fs
require ../lib/partial.fs

rt-open
lf-rt-private set-current
begin-structure /compactor
  /htab +field cp-contents   \ first (its hooks are given it): objects, by their bytes
  /slab +field cp-out        \ the bytes of all parts
  /memo +field cp-places     \ an object's address -> its saved address, or being-written
  /slab +field cp-todo       \ what is left to do: objects to open, or (odd) to write
  /htab-hooks +field cp-hooks  \ those of cp-contents
  2 cells +field cp-class    \ the external object's: how it is let go
  field: cp-base             \ the saved address of the first part's first byte
  field: cp-deps             \ the dependencies, an Array of CompactedRegion, held
  field: cp-roots            \ each part's data, an Array, held
end-structure
2 constant being-written     \ no saved address: those are cell aligned

\ ---- Refusals: THROW write-throw - k, for the text k
-4350 constant write-throw
texts-begin
  s" Closures cannot be compacted (unless explicitly calling `CompactedRegion.save "
  s" (allowClosures := true)`). One possible cause of this error is trying to store a " s+
  s" function in a persistent environment extension." s+ text,
  s" external objects cannot be compacted" text,
  s" an object of a kind no module file holds" text,
  s" an object that holds itself cannot be compacted" text,
texts-end constant write-refusals
4 constant #write-refusals
: ?unwritable ( flag k -- ) write-throw ?code ;
: closure-refused ( o -- ) drop true 0 ?unwritable ;
: external-refused ( o -- ) drop true 1 ?unwritable ;
: kind-refused ( o -- ) drop true 2 ?unwritable ;

\ ---- The buffer. Offsets, not addresses: it moves when it grows.
: at ( offset cp -- addr ) cp-out slab-at ;
: written# ( cp -- u ) cp-out slab-count ;
\ u more bytes, all 0.
: claim ( u cp -- offset )
  {: u cp :}  u cp cp-out slab-claim ?room  dup cp at u erase ;
: saved-at ( offset cp -- p ) cp-base @ + ;

\ ---- The objects written, by their bytes: entry n is the one at offset 8n.
: bytes-hash ( offset cp -- h ) at dup object-byte-size aligned 17 murmur64a ;
: entry-hash ( n cp -- h ) swap cells swap bytes-hash ;
\ (The object at offset k is the last, so its bytes end with the buffer; and its size is
\ in them, so one with the same bytes is no longer.)
: entry-same? ( n k cp -- flag )
  {: n k cp :}  cp written# k - {: u :}  n cells cp at u  k cp at u  compare 0= ;
\ The object just written at offset k, or, taken back, an earlier one with its bytes.
: single ( k cp -- offset )
  {: k cp :}  cp cp-contents htab-ready ?room
  k  k cp bytes-hash  cp cp-contents htab-find
  if cells  k cp cp-out slab-cut else k cell / swap cp cp-contents htab-put  k then ;

\ ---- An object's copy
: array-used ( o -- u ) array-m-size @ cells /array + ;
: sarray-used ( o -- u ) sarray-bytes /sarray + ;
: string-used ( o -- u ) string-m-size @ /string-object + ;
\ The bytes to write: the elements of an array, not its capacity; of the kinds whose size
\ is fixed, that.
: write-bytes ( o -- u )
  dup big? 0= if object-byte-size exit then  dup ptr-tag case
    tag-array of array-used endof    tag-sarray of sarray-used endof
    tag-string of string-used endof  tag-mpz of mpz-byte-size endof
    drop region-head 0 endcase ;
\ lean_set_non_heap_header (count 0) and its twin for arrays, scalar arrays and strings
\ (m_cs_sz 1, no linear mark).
: header-for ( u o -- x )
  {: u o :}  o ptr-tag o ptr-other
  o sized-by-kind? if 127 and 1 else u $ffff and then
  object-header rc-mask invert and ;
\ What a kind's copy has otherwise than the object: ( p o -- ), p its saved address. (A
\ thunk that was run holds no closure any more, a finished task no state: made-ready.)
: filled ( p o -- ) nip dup array-m-size @ swap array-m-capacity ! ;
: limbs-after ( p o -- ) swap /mpz + swap mpz-to-gmp ;
: big-changed ( p o -- )
  dup ptr-tag case
    tag-array of filled endof  tag-sarray of filled endof  tag-string of filled endof
    tag-mpz of limbs-after endof  nip nip endcase ;
: changed ( p o -- ) dup big? if big-changed else 2drop then ;

\ ---- Places
: placed ( x cp -- p ) over scalar? if drop exit then 0 swap cp-places memo-or-0 ;
: placed! ( p o cp -- ) 0 swap cp-places memo! ?room ;
: relocate-fields ( addr n cp -- )
  {: cp :} cells bounds ?do i @ cp placed i ! cell +loop ;
\ An object that lives in a dependency: its saved address (to_offset; one with a count is
\ in none).
: dep-place ( o r -- p | 0 )
  tuck region-buffer -
  2dup swap region-size@ u< if swap region-base@ + else 2drop 0 then ;
: in-deps ( o cp -- p | 0 )
  over rc@ if 2drop 0 exit then
  cp-deps @ {: o deps :}
  deps array-size 0 ?do
    o deps i array-get-core dep-place ?dup if unloop exit then loop 0 ;

\ ---- Writing one object, its children placed
: copied ( o cp -- offset )
  {: o cp :}  o write-bytes {: u :}  u aligned cp claim {: k :}
  o k cp at u move  u o header-for k cp at !  k ;
: shared-kind? ( o -- flag ) ptr-tag dup tag-mpz <> swap tag-ref <> and ;
: write-object ( o cp -- )
  {: o cp :}  o cp copied {: k :}
  k cp saved-at k cp at changed  k cp at region-fields cp relocate-fields
  o shared-kind? if k cp single else k then  cp saved-at o cp placed! ;

\ ---- Opening one: its value made (a thunk's, a task's), its children to be done first
: thunk-run ( t -- ) thunk-get drop ;
: task-waited ( t -- ) task-get drop ;
: ref-waited ( r -- ) ref-cell drop ;
: big-ready ( o -- )
  dup ptr-tag case  tag-closure of closure-refused endof
    tag-external of external-refused endof  tag-struct-array of kind-refused endof
    tag-reserved of kind-refused endof  tag-thunk of thunk-run endof
    tag-task of task-waited endof  tag-ref of ref-waited endof  nip endcase ;
: made-ready ( o -- ) dup big? if big-ready else drop then ;
: todo+ ( x cp -- ) cp-todo slab-push ?room ;
: child+ ( x cp -- ) over scalar? if 2drop else todo+ then ;
\ (The last first: the first is then the next to be done.)
: children+ ( o cp -- )
  {: cp :} region-fields {: a n :} n 0 ?do a n 1- i - cells + @ cp child+ loop ;
: opened ( o cp -- )
  {: o cp :}  o made-ready  being-written o cp placed!  o 1 or cp todo+  o cp children+ ;
: open-object ( o cp -- )
  {: o cp :}  o 0 cp cp-places memo-claim ?room {: place :}
  place @ if place @ being-written = 3 ?unwritable exit then
  o cp in-deps ?dup if place ! exit then
  o cp opened ;
: do-next ( cp -- )
  dup cp-todo slab-pop dup 1 and if 1- swap write-object else swap open-object then ;
\ The saved address of x, written now with all it reaches (a scalar: itself).
: write-tree ( x cp -- p )
  2dup child+  begin dup cp-todo slab-count while dup do-next repeat placed ;
\ After a refusal: what was opened and is not written has no place, as in C++'s table, so
\ that the next part of this Compactor is Lean's again.
: todo-forgotten ( x cp -- ) over 1 and if 0 -rot swap 1- swap placed! else 2drop then ;
: begun-forgotten ( cp -- )
  begin dup cp-todo slab-count while
    dup cp-todo slab-pop over todo-forgotten repeat drop ;

\ ---- One part: to the next 64 KiB, the header, the root's place, the objects
: padded ( cp -- ) dup written# negate region-align 1- and swap claim drop ;
: header-texts! ( buffer -- )
  {: buf :}  olean-marker buf hdr-marker swap move
  lean-version-text buf hdr-lean-version swap move
  lean-githash buf hdr-githash swap move ;
: header! ( base buffer -- )
  tuck hdr-base !  olean-version over hdr-version c!  olean-flags over hdr-flags c!
  header-texts! ;
: part ( data cp -- start )
  {: data cp :}  data dup inc cp cp-roots held+
  cp padded  objects-start cp claim {: start :}
  data cp write-tree  start olean-header + cp at !
  start cp saved-at start cp at header!  start ;
: part-text ( start cp -- c-addr u ) {: start cp :} start cp at  cp written# start - ;

\ ---- The Compactor
: compactor-free ( cp -- )
  dup cp-contents htab-free  dup cp-out slab-free  dup cp-places memo-free
  dup cp-todo slab-free  dup cp-deps held-go  dup cp-roots held-go  free throw ;
20 constant buffer-log2        \ the first buffer, 1 MiB as Lean's
: compactor-tables ( cp -- )
  {: cp :}  ['] entry-hash ['] entry-same? cp cp-hooks htab-hooks!
  12 cp cp-hooks cp cp-contents htab-init ?room  1 1 cp cp-places memo-init ?room ;
\ (An external object's class is read before its finalizer runs, so it may go with it.)
: compactor-object ( cp -- o )
  dup cp-class ['] compactor-free over !  ['] drop over cell+ !  swap alloc-external ;
: compactor-slabs ( cp -- )
  1 over cp-out slab-open ?room
  1 buffer-log2 lshift over cp-out slab-reserve ?room
  cell swap cp-todo slab-open ?room ;
: new-compactor ( key deps -- o )
  {: key deps :}  /compactor allocated {: cp :}  cp /compactor erase
  cp compactor-object
  key name-hash region-base cp cp-base !  deps dup inc cp cp-deps !
  mk-empty-array cp cp-roots !  cp compactor-tables  cp compactor-slabs ;
: compactor ( key deps prev -- o )
  option-take ?dup if nip nip else new-compactor then ;

\ ---- Saves held back
begin-structure /held-save
  field: hs-name   \ a String, held
  field: hs-by     \ the Compactor, held
  field: hs-start  \ the part's place in its buffer
  field: hs-size
end-structure
begin-structure /saves
  field: hold-xt            \ ( c-addr u -- flag ), or 0
  /slab +field held-parts   \ of /held-save
  /partial +field save-file \ the file being written
  field: save-failed        \ true: one to be held back could not be made
  field: save-again         \ true: a name was saved to twice
end-structure
/saves context-record: saves
: held-save-go ( hs -- ) dup hs-name held-go hs-by held-go ;
: held-free ( -- ) ['] held-save-go saves held-parts slab-free-each ;
' held-free context-teardown
: hold? ( fname -- flag )
  saves hold-xt @ ?dup if swap string-text rot execute else drop false then ;
: held-name? ( fname hs -- flag ) hs-name @ string-text rot string-text compare 0= ;
\ The record of a name: the one it has, let go, or a new one.
\ (Saved again: Lean's writer saves a name once, so it was code of the file.)
: record-again ( hs -- hs ) dup held-save-go  true saves save-again ! ;
: held-record ( fname -- hs )
  saves held-parts {: fname parts :}
  parts slab-count 0 ?do
    fname i parts slab-at held-name? if i parts slab-at record-again unloop exit then
  loop  parts slab-claim-one ?room ;
: held-back ( fname o start -- )
  {: fname o start :}  fname held-record {: hs :}
  fname dup inc hs hs-name !  o dup inc hs hs-by !
  start hs hs-start !  o get-external-data written# start - hs hs-size ! ;
: held-text ( hs -- c-addr u )
  dup hs-start @ over hs-by @ get-external-data at swap hs-size @ ;
lf-rt set-current
: saves-held! ( xt | 0 -- )
  held-free  saves hold-xt !  false saves save-failed !  false saves save-again !
  /held-save saves held-parts slab-open ?room ;
: saves-held# ( -- n ) saves held-parts slab-count ;
: saves-held-failed? ( -- flag ) saves save-failed @ ;
: saves-held-twice? ( -- flag ) saves save-again @ ;
: saves-held-each ( i*x xt -- j*x )
  saves held-parts {: xt parts :}
  parts slab-count 0 ?do
    i parts slab-at dup hs-name @ swap held-text xt execute loop ;
lf-rt-private set-current

\ ---- The file, and Lean's texts
: unwritten ( fname c-addr u -- r )   \ "failed to write 'F': " and why
  {: fname a u :}
  s" failed to write '" mk-string fname string-append s" ': " push-chars a u push-chars
  mk-io-user-error io-result-mk-error ;
\ (Lean says no more of the first; a rename's errno and its text, of the second.)
: not-made ( fname -- r ) s" failed to create file" unwritten ;
: not-placed ( fname ior -- r )
  {: fname ior :}  ior ior-errno n>decimal mk-string s"  " push-chars
  ior ior-errno strerror push-capital {: why :}
  fname why string-text unwritten  why dec ;
\ (A name that the file's code may not write, io.fs's io-closed?, is such a one.)
: part-filled ( c-addr u fname -- flag )   \ false: the file being written is not made
  io-own-name {: own :}  own string-text io-closed? if 2drop own dec false exit then
  own string-text saves save-file partial-filled 0=  own dec ;
: part-written ( fname c-addr u -- r | 0 )
  {: fname a u :}
  a u fname part-filled 0= if fname not-made exit then
  saves save-file partial-place ?dup if fname swap not-placed else 0 then ;
: kept-or-written ( fname o start -- r | 0 )
  {: fname o start :}
  fname hold? if fname o start held-back 0 exit then
  fname start o get-external-data part-text part-written ;
: write-refusal ( code -- k|-1 ) write-throw #write-refusals code-index ;
\ An object that cannot be written: Lean's error; any other THROW goes on.
: not-saved ( fname o code -- r )
  {: fname o code :}  o get-external-data begun-forgotten  o dec
  code write-refusal dup 0< if code throw then
  fname hold? if true saves save-failed ! then
  fname swap write-refusals texts-at unwritten ;
: save-part ( fname o data -- r )
  {: fname o data :}
  data o get-external-data ['] part catch ?dup if nip nip fname o rot not-saved exit then
  fname o rot kept-or-written ?dup if o dec exit then
  o io-result-mk-ok ;
lf-rt set-current
\ lean_compacted_region_save
: compacted-region-save ( fname key data deps prev allow -- r )
  {: fname key data deps prev allow :}
  allow if prev dec asked-closures op-refused exit then
  fname  key deps prev compactor  data save-part ;
rt-close
base !
