\ Lean's compacted regions, the memory image of a module file (`.olean`): group 10 of the
\ runtime (docs/development/RUNTIME.md; the format, its checks and limits in
\ docs/development/MODULE_FILES.md). Lean 4.35.0: src/runtime/compact.cpp 472-686
\ (region_reader), src/library/module.cpp 106-145 (olean_header), 176-206 and 440-660
\ (lean_compacted_region_read and _free), Lean/CompactedRegion.lean. Untrusted: a module
\ file feeds the elaborator only; nothing here is evidence for a proof.
\
\ compacted-region-read ( fname deps -- r ) reads the file fname (a String, borrowed)
\ whose pointers may also point into the regions of deps (an Array of CompactedRegion,
\ borrowed: readModuleDataPartsOfMod passes a module's main part, then its server part)
\ and gives an IO result: ok of the pair (root, region), or a userError with Lean's text
\ ("failed to read file 'F', invalid header", "... incompatible header", "failed to open
\ file 'F': ..."). compacted-region-free ( region -- r ) frees a region read so
\ (consumed): IO Unit. The region's objects are persistent (count 0): no inc or dec
\ reaches them, and none may be used after the free (Lean's rule).
\
\ The file (version 2): the header (olean-header, 88 bytes), the saved address of the
\ root, then the objects one after another, each cell aligned, every child before its
\ parents (the compactor's order); a pointer is a saved address: the file's base address
\ (the header's) plus the object's offset in the file, or an address in a dependency's
\ range. In a run that asks for it (region-map.fs's regions-map) the file is mapped at its
\ base address, if that is free; else it is read into memory of its own. One walk
\ (read-walk) over the objects rewrites each pointer to the object's address in memory,
\ where that is another one, and each big number from GMP's layout to the runtime's
\ (reversibly: mpz-from-gmp, mpz-to-gmp). A malformed file is a userError
\ ("failed to read 'F': malformed region: ..."), never a crash or a
\ wrong object: every object inside the file and of a kind a module file holds (closures,
\ external objects, struct arrays refused), its size holding
\ its fields, every pointer to the start of an object read before it or of a dependency's
\ object, a string ending in its NUL, a big number in GMP's layout with its limbs after
\ it, a reference count of 0 (persistent, as Lean's compactor writes every object). Values
\ are trusted as Lean trusts them (a String's length, a Name's cached hash). Each
\ dependency is a CompactedRegion that compacted-region-read made: Lean.CompactedRegion
\ is a public structure, and one built by hand (unsafe, undefined behaviour in Lean's C++
\ too) would make the reader read its object map at an arbitrary address.
\
\ The format's facts a writer needs too are here once: the header's fields (olean-header),
\ the base address of a module (region-base) and of its next part (part-base), each kind's
\ fixed part, size and pointer fields (region-head, region-span, region-fields) and the
\ walk that runs a caller's actions on them (region-walk, on a /walk record). read-walk
\ does the same with the reader's actions, faster; the tests compare the two.
\
\ The region object (module.cpp 176-206): constructor 0, fields filePath and root, usize
\ size, baseAddr, bufferOffset, a uint8 isMemoryMapped. Its buffer: the file's bytes, then
\ its object map (one bit a cell, set at each object's start; that of a mapped file is
\ elsewhere, region-map.fs's map-bits), read when the region
\ is a later file's dependency.
\
\ Regions kept (ADR 0025 D10): regions-keep ( flag -- ), true: each region read from now
\ on is kept for its path, until the context ends. A later read of a path that has one
\ gives that region, its objects at the same addresses, and does not look at the file; and
\ freeing it frees nothing. region-kept ( fname -- region | 0 ) (both borrowed) is the one
\ of a path.
\ regions-only-kept ( -- ): from now on any other path is refused, the file not looked at.
\ region-from ( fname deps c-addr u -- r ): compacted-region-read of u bytes in memory
\ (not changed: a copy is read) in the place of the file fname, which is not looked at.
\ Such a region is not kept, whatever regions-keep said, until regions-kept-all
\ ( regions -- flag ) keeps an Array of them (borrowed) in one act: false, and none of
\ them is, when one of their paths has a region already.
\ For one run over many files: what a copy of the process (lib/process.fs) reads by a path
\ that the process has read is the same object in all of them.
\
\ State: one context record, kept; else none (a record per read, freed at its end).
\ Requires io.fs, externs.fs (the build's githash), bits.fs, texts.fs, u32.fs and
\ bytes-used.fs (who wants the bytes read gets them). Example (Lean's userError hook set,
\ as a seed's IO.userError sets it):
\   s" Init/Prelude.olean" mk-string mk-empty-array compacted-region-read
\   dup io-result-is-ok .  io-result-get-value 1 ctor-get compacted-region-free drop
\   \ prints -1 (the file read and freed)

base @ decimal
require ./io.fs
require ./externs.fs
require ./region-map.fs
require ../lib/bits.fs
require ../lib/memo.fs
require ../lib/slab.fs
require ../lib/texts.fs
require ../lib/u32.fs
require ../lib/bytes-used.fs

rt-open
lf-rt set-current
\ ---- The format's facts (module.cpp 106-145 and 300-330)
begin-structure olean-header
  5 +field hdr-marker  cfield: hdr-version  cfield: hdr-flags
  33 +field hdr-lean-version  40 +field hdr-githash  field: hdr-base
end-structure
olean-header 88 <> [if] .( region.fs: the header is not 88 bytes) cr abort [then]
2 constant olean-version   1 constant olean-flags   \ flags bit 0: GMP's big numbers
\ The base address of a module of a Name's hash (lean_compacted_region_save), and of the
\ part after one of size bytes at base: at the next 64 KiB of the compactor's buffer.
: region-base ( hash -- base )
  0 region-top um/mod drop region-align negate and ;
: part-base ( base size -- base' ) + region-align 1- + region-align negate and ;
\ The first object's offset, after the header and the root's saved address.
olean-header cell+ constant objects-start
: olean-marker ( -- c-addr u ) s" olean" ;   \ what a module file begins with
lf-rt-private set-current
: olean? ( buf -- flag ) hdr-marker olean-marker tuck compare 0= ;
: githash? ( buf -- flag ) hdr-githash 40 lean-githash compare 0= ;
: compatible? ( buf -- flag )
  dup hdr-version c@ 2 4 within over hdr-flags c@ olean-flags = and swap githash? and ;

\ ---- Refusals: THROW region-throw - k, for the text k of refusals
-4320 constant region-throw
texts-begin
  s" malformed region: an object runs past the end of the file" text,
  s" malformed region: a pointer to no object of the region or its dependencies" text,
  s" malformed region: an object of a kind no module file holds" text,
  s" malformed region: an object whose size does not hold its fields" text,
  s" malformed region: a closure or a task's code (a version 2 file holds none)" text,
  s" malformed region: a big number not in GMP's layout" text,
  s" malformed region: no root object" text,
  s" region_reader: dep regions have overlapping `base_addr` ranges" text,
  s" region_reader: own region overlaps a dep region's `base_addr` range" text,
  s" version 3 (closures) is not supported by the LeanForth runtime" text,
  s" malformed region: an object with a reference count (a module file's are persistent)"
  text,
  s" malformed region: a base address that is not at a cell" text,
texts-end constant refusals
12 constant #refusals
: refuse ( k -- ) region-throw swap - throw ;
\ THROW base - k when flag is true.
: ?code ( flag k base -- ) swap - swap if throw then drop ;
macro: ?refuse ( flag k -- ) swap if refuse else drop then ;macro
\ The index of a THROW code among n codes from base down (base - code), else -1.
: code-index ( code base n -- k|-1 ) >r swap - dup r> u< 0= if drop -1 then ;
: refusal ( code -- k|-1 ) region-throw #refusals code-index ;

\ ---- Views: a region's memory, its saved base, its size and object map (region_view)
begin-structure /view
  field: view-begin  field: view-base  field: view-size  field: view-bits
  64 +field view-marks   \ an offset's bit in its byte of the map, by the last six bits
end-structure
\ The object map has a byte for 64 bytes of the file, a bit for each cell. An offset at no
\ cell has the mark 0: so no object starts there, whatever the map holds.
macro: cell-mark ( off -- x ) 3 rshift 7 and 1 swap lshift ;macro   \ off: at a cell
: marks! ( view -- ) 64 0 do i cell-mark over view-marks i + c! cell +loop drop ;
: bits-of ( buffer size -- a-addr ) over map-bits ?dup if nip nip else aligned + then ;
: view! ( buffer size base view -- )
  dup marks!  tuck view-base ! tuck view-size !
  2dup view-begin !  tuck view-size @ bits-of swap view-bits ! ;
macro: view-offset ( p view -- view off ) tuck view-base @ - ;macro
macro: mark-of ( view off -- x ) 63 and + view-marks c@ ;macro
macro: map-byte ( view off -- c-addr ) 6 rshift swap view-bits @ + ;macro
macro: marked? ( view off -- x ) 2dup mark-of -rot map-byte c@ and ;macro   \ 0: not
macro: mark ( addr view -- )
  tuck view-begin @ - tuck map-byte swap cell-mark over c@ or swap c! ;macro
macro: view-address ( view off -- addr ) swap view-begin @ + ;macro
macro: inside? ( view off -- view off flag ) 2dup swap view-size @ u< ;macro
\ The memory address of the object at saved address p, when one starts there, else 0.
macro: view-object ( p view -- addr|0 )
  view-offset inside? if 2dup marked? if view-address else 2drop 0 then
  else 2drop 0 then ;macro
\ A range as compact.cpp compares them: a dependency's whole file, the own data section.
: span ( view -- lo hi ) dup view-base @ swap view-size @ over + ;
: data-span ( view -- lo hi ) span swap olean-header + swap ;
: overlap? ( lo1 hi1 lo2 hi2 -- flag ) >r u> swap r> u< and ;
\ True when lo..hi overlaps one of the n views from addr.
: overlaps? ( lo hi addr n -- flag ) 0 ?do >r 2dup r@ span overlap? r> swap
  if drop 2drop true unloop exit then /view + loop drop 2drop false ;

lf-rt set-current
\ ---- The walk record: views (the walked file's own first), the next object, the actions
begin-structure /walk
  field: walk-views  field: walk-#views  field: walk-next  field: walk-end
  field: walk-field-xt    \ ( w addr -- w ) on each pointer field's cell
  field: walk-object-xt   \ ( w o -- w ) on each object, after its fields
  field: walk-there       \ true: the file lies at the address it was saved for
end-structure
lf-rt-private set-current
macro: at-obj ( w -- w o ) dup walk-next @ ;macro
macro: own ( w -- view ) walk-views @ ;macro
macro: view-at ( w i -- view ) /view * swap own + ;macro
macro: remaining ( w -- u ) dup walk-end @ swap walk-next @ - ;macro
\ The next object's first bytes inside the file, else refused.
macro: room ( w bytes -- w bytes ) over remaining over u< 0 ?refuse ;macro
macro: head ( w bytes -- w ) room drop ;macro
\ A fixed part and n elements of unit bytes (an n of past-any-file or more passes every
\ file's end: refused before the product could wrap).
1 48 lshift constant past-any-file   \ more bytes, and more elements, than a file has
macro: elements ( fixed n unit -- bytes ) over past-any-file u< 0= 0 ?refuse * + ;macro

\ ---- Each kind in a region (compact.cpp region_reader::read and its moves)
\ An array's, a scalar array's or a string's capacity (the same two cells after the header
\ in each), its size not above it.
macro: capacity ( o -- cap )
  dup array-m-size @ swap array-m-capacity @ tuck u> 3 ?refuse ;macro
macro: ctor-span ( o -- bytes )
  dup cs-sz swap ctor-num-objs cells /ctor + over u> 3 ?refuse ;macro
: array-span ( o -- bytes ) capacity /array swap cell elements ;
: elem-size ( o -- n ) sarray-elem-size dup 0= 3 ?refuse ;
: scalar-array-span ( o -- bytes ) >r /sarray r@ capacity r> elem-size elements ;
: string-span ( o -- bytes ) capacity /string-object swap 1 elements ;
\ A big number in a module file: lean.h's mpz_object under GMP, the header then GMP's
\ __mpz_struct (int32 _mp_alloc, int32 _mp_size: the limbs, signed as the number, and the
\ limbs' address); the same size as the runtime's fixed part.
begin-structure /gmp-mpz
  field: gmp-header  4 +field gmp-alloc  4 +field gmp-size-field  field: gmp-limbs
end-structure
/gmp-mpz /mpz <> [if] .( region.fs: GMP's mpz_object is not /mpz) cr abort [then]
: gmp-size ( o -- n ) gmp-size-field s32-le@ ;
: mpz-span ( o -- bytes ) gmp-size abs dup 0= 5 ?refuse /mpz swap cell elements ;
: refused-kind ( o -- bytes ) drop 2 refuse ;
: refused-code ( o -- bytes ) drop 4 refuse ;
: promise-span ( o -- bytes ) drop /promise ;
: thunk-span ( o -- bytes ) thunk-m-closure @ 0<> 4 ?refuse /thunk ;
: task-span ( o -- bytes ) task-m-imp @ 0<> 4 ?refuse /task ;
: ref-span ( o -- bytes ) drop /ref ;
\ Each kind's fixed part, its span and its pointer fields, from tag-promise to
\ tag-reserved (a thunk's value only: its closure is 0).
create kind-heads /promise , /closure , /array , /array , /sarray , /string-object ,
  /mpz , /thunk , /task , /ref , /external , cell ,
create kind-spans ' promise-span , ' refused-code , ' array-span , ' refused-kind ,
  ' scalar-array-span , ' string-span , ' mpz-span , ' thunk-span , ' task-span ,
  ' ref-span , ' refused-kind , ' refused-kind ,
create kind-pointers ' value-field , ' closure-fields , ' array-fields , ' no-fields ,
  ' no-fields , ' no-fields , ' no-fields , ' value-field , ' value-field ,
  ' value-field , ' no-fields , ' no-fields ,
macro: big? ( o -- flag ) ptr-tag max-ctor-tag > ;macro
macro: kind-cell ( o table -- x ) swap ptr-tag tag-promise - cells + @ ;macro
lf-rt set-current
\ A region's object o: the bytes of its fixed part (its header read); its bytes, unaligned
\ (its fixed part in memory), refused (THROW) for a kind no module file holds or a size
\ that does not hold its fields; its pointer fields.
macro: region-head ( o -- bytes )
  dup big? if kind-heads kind-cell else drop /ctor then ;macro
: region-span ( o -- bytes ) dup big? if kind-spans by-kind else ctor-span then ;
macro: region-fields ( o -- addr n )
  dup big? if kind-pointers by-kind else ctor-fields then ;macro
lf-rt-private set-current
: fields-each ( w addr n -- w )
  cells bounds ?do i over walk-field-xt @ execute cell +loop ;
\ The next object's bytes, every part of it inside the file: its header, the fixed part of
\ one that has more than a header, all of it.
: fixed-head ( w -- w ) cell head at-obj dup big? if region-head head else drop then ;
macro: object-span ( w -- w bytes ) fixed-head at-obj region-span room ;macro
: object-step ( w -- w ) object-span >r at-obj region-fields fields-each
  at-obj over walk-object-xt @ execute r> aligned over walk-next +! ;
lf-rt set-current
\ Run w's actions on each object from w's next to its end: the field action on each
\ pointer field, then the object action; refused (THROW) at an object not inside the
\ range.
: region-walk ( w -- w ) begin at-obj over walk-end @ u< while object-step repeat ;

\ ---- Big numbers: GMP's layout in a module file (header, int32 alloc, int32 signed size,
\ the limbs' address, the limbs) and the runtime's (header, sign cell, count cell, the
\ limbs), in place; mpz-to-gmp gives the limbs the saved address addr (a writer's).
: mpz-from-gmp ( o -- ) dup gmp-size 2dup abs swap mpz-count ! 0< 2* 1+ swap mpz-sign ! ;
lf-rt-private set-current
: gmp! ( alloc size o -- ) tuck gmp-size-field u32-le! gmp-alloc u32-le! ;
lf-rt set-current
: mpz-to-gmp ( addr o -- )
  >r r@ mpz-count @ dup r@ mpz-sign @ * r@ gmp! r> gmp-limbs ! ;

lf-rt-private set-current
\ ---- The reader's actions: each pointer relocated, each object checked and marked
: own-address ( p w -- addr ) own dup view-begin @ swap view-base @ - + ;
\ The memory address of the object at saved address p: in a dependency; there or in the
\ file; else refused.
: relocated-far ( p w -- addr )   \ after the last view there is one of size 0
  own begin /view + dup view-size @ while
    2dup view-object ?dup if nip nip exit then repeat  2drop 1 refuse ;
: relocated ( p w -- addr )
  2dup own view-object dup if nip nip else drop relocated-far then ;
\ (Written only where it changes: a page of a mapped file that nobody writes to is the
\ system's one copy.)
macro: moved! ( x a -- ) 2dup @ = if 2drop else ! then ;macro
: relocate ( w addr -- w )
  dup @ 1 and if drop exit then  2dup @ swap relocated swap moved! ;
: terminated? ( s -- flag )
  dup string-m-size @ ?dup if 1- swap string-cptr + c@ 0= else drop false then ;
: top-limb ( o -- u ) dup gmp-size abs 1- cells /mpz + + @ ;
\ ---- What an earlier run found good (ADR 0039; region-map.fs's map-believed!). This file
\ knows no list and no switch: it asks, when it was given somebody to ask. Only
\ cli/parts-known.fs may give that (tests/core/check_believing.py).
begin-structure /knowing
  field: kn-ask   field: kn-told   field: kn-anew
  field: kn-believed        \ how many files were believed in this process
  /slab +field kn-numbers   \ of the file being read: the cells where a big number begins
end-structure
/knowing context-record: kn
: knowing-free ( -- ) kn kn-numbers slab-free ;
' knowing-free context-teardown
lf-rt set-current
\ From now on these three, or nobody (0 0 0):
\   ask ( deps buffer -- a-addr n true | false )  the file at buffer, mapped and told to
\       bytes-used!, read over the regions deps: is it known to be good? Then the n cells
\       of the file, 32 bits each (u32-le@), at which a big number begins
\   told ( deps buffer a-addr n -- )  it was read to its end, walked or believed, and has
\       these big numbers
\   anew ( k -- )  the files from the k-th on are let go, to be read and walked again
: known-good! ( ask told anew -- )
  kn kn-anew !  kn kn-told !  kn kn-ask !
  kn kn-numbers slab-live? ?exit
  1 u32s kn kn-numbers slab-open ok? 0= if out-of-memory then ;
: regions-believed# ( -- n ) kn kn-believed @ ;
: regions-anew ( k -- ) kn kn-anew @ ?dup if execute else drop then ;
lf-rt-private set-current
: number-noted ( w o -- w o )
  kn kn-told @ 0= if exit then  2dup swap own view-begin @ - 3 rshift
  kn kn-numbers slab-claim-one ok? 0= if out-of-memory then u32-le! ;
\ GMP's limbs pointer of o (a saved address) is its own limbs', and the top limb is not 0.
: limbs-here? ( w o -- w o flag ) 2dup gmp-limbs @ swap own-address over /mpz + = ;
: gmp? ( w o -- w o flag ) limbs-here? over top-limb 0<> and ;
: settle-string ( o -- o ) dup terminated? 0= 3 ?refuse ;
: settle-mpz ( w o -- w o ) gmp? 0= 5 ?refuse number-noted dup mpz-from-gmp ;
\ Each object persistent (count 0: released, a counted one would be freed inside the
\ buffer), a string ended, a big number in the runtime's layout, then marked.
macro: persistent ( o -- o ) dup rc@ 10 ?refuse ;macro
: settle-big ( w o -- w o ) dup ptr-tag tag-string = if settle-string then
  dup ptr-tag tag-mpz = if settle-mpz then ;
macro: settle ( w o -- w ) persistent dup big? if settle-big then over own mark ;macro

\ ---- The same walk, written for speed: a module file is nearly all constructors, and
\ most pointers go to an object read before in the same file. Constructors, arrays and
\ strings that are plainly in order are taken here, each condition a branch of its own (no
\ flag is made: in machine code that is half the work). It refuses nothing itself:
\ whatever is not plainly in order (another kind, a count, sizes that do not fit, a string
\ without its end) is left to object-step, to take or to refuse, and a pointer to no
\ object read before in the file to relocated-far. (With an odd base address a scalar
\ would pass for an object: based-it refuses such a file.)
\ docs/development/MODULE_FILES.md, "The walk, and its fast form", says why both refuse
\ the same files.
\ What the field at a becomes when it points to no object read before in the file.
: far-field ( w a -- w a x ) 2dup @ dup 1 and if nip exit then swap relocated-far ;
macro: field-moved ( w a -- w a' )
  2dup @ swap own view-offset
  inside? if 2dup marked? if view-address else 2drop far-field then
  else 2drop far-field then  over ! cell+ ;macro
\ The same in a file that lies at its base address: only a pointer to a part read before,
\ which may lie elsewhere, can need a change.
: far-moved ( w a -- w a ) far-field over moved! ;
macro: field-there ( w a -- w a' )
  2dup @ swap own view-offset
  inside? if marked? 0= if far-moved then else 2drop far-moved then  cell+ ;macro
\ (The end stays under the others, 2 pick: kept on the return stack it needs a word of its
\ own, and import Mathlib was 4 % dearer, as machine code and as plain Forth, 2026-12-29.)
macro: fields-moved ( end w a -- w )
  begin 2 pick over u> while field-moved repeat drop nip ;macro
macro: fields-there ( end w a -- w )
  begin 2 pick over u> while field-there repeat drop nip ;macro
macro: fields-done ( end w a -- w )
  over walk-there @ if fields-there else fields-moved then ;macro
macro: step-over ( w bytes -- w )
  over at-obj swap own mark aligned over walk-next +! ;macro
macro: too-long? ( w bytes -- w flag ) over remaining u> ;macro
\ An array's or a string's capacity, or past-any-file when it is that or below the size.
macro: plain-capacity ( o -- n )
  dup array-m-size @ swap array-m-capacity @ tuck u> if drop past-any-file then
  past-any-file umin ;macro
: array-bytes ( o -- bytes ) plain-capacity cells /array + ;
: string-bytes ( o -- bytes ) plain-capacity /string-object + ;
: array-step ( w -- w )
  at-obj array-bytes too-long? if object-step exit then
  at-obj array-fields cells + swap at-obj array-cptr fields-done
  at-obj array-bytes step-over ;
: string-step ( w -- w )
  at-obj string-bytes too-long? if object-step exit then
  at-obj terminated? if at-obj string-bytes step-over else object-step then ;
\ Any object but a plain constructor. (One with a count, or with less than an array's or a
\ string's fixed part left in the file: the definition's.)
: other-step ( w -- w )
  at-obj rc@ 0<> over remaining /string-object u< or if object-step exit then
  at-obj ptr-tag dup tag-array = if drop array-step exit then
  tag-string = if string-step else object-step then ;
\ A constructor is taken when it ends in the file, and its fields end in it. (Its fields
\ begin a cell after it, ctor-obj-cptr: by that name import Mathlib was 0.4 % dearer.)
macro: ctor-end ( o -- end ) dup cs-sz + ;macro
macro: ctor-fields-end ( o -- end ) dup ctor-num-objs 1+ cells + ;macro
macro: ctor-taken ( w fields-end -- w )
  swap dup walk-next @ cell+ fields-done
  at-obj cs-sz step-over ;macro
macro: ctor-step ( w -- w )
  at-obj ctor-end 2dup swap walk-end @ u> if drop other-step else
  over walk-next @ ctor-fields-end tuck u< if drop other-step else
  ctor-taken then then ;macro
: read-walk ( w -- w )
  begin at-obj over walk-end @ u< while
    at-obj rc@ if other-step else  at-obj big? if other-step else ctor-step then then
  repeat ;

\ ---- One read: its walk, then its file's name, the file, its buffer and the root
begin-structure /reading
  /walk +field rd-walk   \ first: a reading is its walk record
  field: rd-name  field: rd-deps  field: rd-fid  field: rd-ior  field: rd-size
  field: rd-got  field: rd-buffer  field: rd-root
  field: rd-from             \ the bytes in memory to read instead of the file, or 0
end-structure
\ Failures of the file's reading: THROW io-throw - k, for the message word k of
\ io-failures.
-4340 constant io-throw
io-throw region-throw #refusals - < 0=
[if] .( region.fs: THROW codes overlap) cr abort [then]
: ?io-fail ( flag k -- ) io-throw ?code ;
: ?ior ( rd ior k -- rd ) over if >r over rd-ior ! r> io-throw swap - throw then 2drop ;
\ ?ior on a step's result x and ior, x kept.
: ?ior-x ( rd x ior k -- rd x ) rot >r ?ior r> ;
: region-memory ( size -- buf )
  dup aligned swap map-bytes {: whole bits :}
  whole bits + allocated  dup whole + bits erase ;
: open-it ( rd -- rd )
  dup rd-name @ string-text 2dup bytes-wanted open-read 0 ?ior-x over rd-fid ! ;
: size-it ( rd -- rd ) dup rd-fid @ file-size nip 1 ?ior-x over rd-size ! ;
: buffer-it ( rd -- rd ) dup rd-size @ region-memory over rd-buffer ! ;
: file-of ( rd -- addr u fid ) >r r@ rd-buffer @ r@ rd-size @ r> rd-fid @ ;
: read-it ( rd -- rd ) dup file-of read-file 2 ?ior-x over rd-got ! ;
\ The base address in a header that a file mapped there must have, else 0: Lean's, of this
\ build and of version 2. (Of any other file header-it says what is wrong, once read.)
: mappable? ( header -- flag )
  dup olean? 0= if drop false exit then
  dup compatible? swap hdr-version c@ olean-version = and ;
: map-base ( header -- base | 0 ) dup mappable? if hdr-base @ else drop 0 then ;
: base-read ( rd -- base | 0 )
  {: rd | h[ olean-header ] :}
  h[ olean-header rd rd-fid @ read-file 0= swap olean-header = and
  if h[ map-base else 0 then ;
: from-start ( rd -- ) rd-fid @ >r 0 0 r> reposition-file drop ;
\ The file mapped at its base address (region-map.fs), or false: it is to be read.
: mapped-it? ( rd -- rd flag )
  maps? 0= if false exit then  dup base-read {: rd base :}
  rd rd-name @ rd rd-fid @ rd rd-size @ base map-made
  if base rd rd-buffer !  rd rd-size @ rd rd-got !  rd true
  else rd from-start  rd false then ;
: close-it ( rd -- rd ) dup rd-fid cell-take ?dup if close-fid then ;
\ The header checked, in module.cpp's order and with its texts; module.cpp reads the
\ header's 88 bytes first, file-it reads the whole file first (a large file that is no
\ module file is read whole before it is refused).
: header-it ( rd -- rd ) dup rd-got @ olean-header u< 3 ?io-fail
  dup rd-buffer @ dup olean? 0= 3 ?io-fail compatible? 0= 4 ?io-fail ;
: told-it ( rd -- rd )   \ its bytes as they were read: no pointer is changed yet
  {: rd :} rd rd-name @ string-text rd rd-buffer @ rd rd-size @ bytes-used  rd ;
: complete-it ( rd -- rd ) dup rd-got @ over rd-size @ u< 5 ?io-fail
  dup rd-buffer @ hdr-version c@ olean-version <> 9 ?refuse  told-it ;
: bytes-got ( rd -- rd ) mapped-it? ?exit  buffer-it read-it ;
: file-it ( rd -- rd ) open-it size-it bytes-got close-it header-it complete-it ;
\ CompactedRegion (module.cpp 176-206): fields filePath and root, the usize slots size,
\ baseAddr and bufferOffset, the uint8 isMemoryMapped after them.
0 constant cr-path  1 constant cr-root  2 constant cr-size  3 constant cr-base
4 constant cr-offset  5 cells constant cr-mmap  3 cells 1+ constant cr-scalars
: region-root@ ( r -- o ) cr-root ctor-get ;
: region-size@ ( r -- u ) cr-size ctor-get-usize ;
: region-base@ ( r -- u ) cr-base ctor-get-usize ;
lf-rt set-current
: region-buffer ( r -- addr ) dup region-root@ swap cr-offset ctor-get-usize - ;
\ THROWn by the reading of a file that must be walked over one that was believed, whose
\ object map was never made.
-4361 constant region-unlooked
lf-rt-private set-current
\ The views: the file's own, then each dependency's.
: region-view ( r view -- )
  >r dup region-buffer over region-size@ rot region-base@ r> view! ;
: #deps ( rd -- n ) rd-deps @ array-size ;
: views-zeroed ( n -- addr ) /view * zeroed ;
\ One view more than there are parts: its size 0 ends the search (relocated-far).
: views-alloc ( rd -- rd )
  dup #deps 1+ 2dup swap walk-#views !  1+ views-zeroed over walk-views ! ;
: own-view ( rd -- rd )
  dup >r rd-buffer @ dup r@ rd-size @ rot hdr-base @ r@ own view! r> ;
: dep-views ( rd -- rd )
  dup #deps 0 ?do dup rd-deps @ i array-get-core over i 1+ view-at region-view loop ;
\ Lean's checks of the ranges (sort_and_validate_dep_regions).
: dep-clash? ( rd i -- flag ) 2dup view-at span 2swap swap 1 view-at swap 1- overlaps? ;
: deps-clash? ( rd -- flag )
  false over walk-#views @ 2 max 2 ?do over i dep-clash? or loop nip ;
: own-clash? ( rd -- flag ) dup own data-span rot dup 1 view-at swap walk-#views @ 1-
  overlaps? ;
: views-it ( rd -- rd ) views-alloc own-view dep-views
  dup deps-clash? 7 ?refuse dup own-clash? 8 ?refuse ;
: walk-range ( rd -- rd ) dup rd-buffer @ objects-start + over walk-next !
  dup rd-buffer @ over rd-size @ + over walk-end !
  dup own dup view-begin @ swap view-base @ = over walk-there ! ;
: walk-actions ( w -- w )
  ['] relocate over walk-field-xt ! ['] settle over walk-object-xt ! ;
: based-it ( rd -- rd ) dup own view-base @ 7 and 0<> 11 ?refuse ;
: walk-set ( rd -- rd )
  based-it dup rd-size @ objects-start u< 6 ?refuse walk-range walk-actions ;
: root-it ( rd -- rd ) dup rd-buffer @ olean-header + @ dup 1 and 0<> 6 ?refuse
  over relocated over rd-root ! ;
: from-memory ( rd -- rd )
  buffer-it  {: rd :}  rd rd-from @ rd rd-buffer @ rd rd-size @ move
  rd rd-size @ rd rd-got !  rd header-it complete-it ;
\ A file is walked, or its earlier walk is believed: then its big numbers alone are
\ changed, each by the walk's own step for it (which sees that the bytes look like one,
\ and no more), and its root is only seen to lie in one of the files.
: deps-walked? ( rd -- flag )
  true swap rd-deps @ [: ( flag r -- flag' ) region-buffer map-believed? 0= and ;]
  array-each ;
: walked-it ( rd -- rd )
  dup deps-walked? 0= if region-unlooked throw then  read-walk root-it ;
: in-file? ( rd addr -- flag )
  {: rd addr :}  rd rd-buffer @ {: buffer :}
  addr  buffer objects-start +  buffer rd rd-size @ +  within ;
: number-step ( rd c-addr -- rd )
  u32-le@ cells over rd-buffer @ +  2dup in-file? 0= 0 ?refuse  over walk-next !
  at-obj ptr-tag tag-mpz <> 5 ?refuse  object-step ;
\ (The root may be an object of a part before, as that of Init's .server is.)
: root-seen ( p w -- addr )
  own begin dup view-size @ while
    2dup view-offset inside? if view-address nip nip exit then  2drop /view + repeat
  6 refuse ;
: root-there ( rd -- rd )
  dup rd-buffer @ olean-header + @  dup 7 and 0<> 6 ?refuse
  over root-seen over rd-root ! ;
: believed-it ( rd a-addr n -- rd )
  u32s bounds ?do i number-step 1 u32s +loop  root-there
  dup rd-buffer @ map-believed!  1 kn kn-believed +! ;
\ (A part taken from memory, as build gives its modules, has no such map: it is walked
\ whatever a list says, and never told as good.)
: placed? ( rd -- flag ) rd-buffer @ map-bits 0<> ;
: known? ( rd -- rd a-addr n true | rd false )
  kn kn-ask @ 0= over placed? 0= or if false exit then
  dup rd-deps @ over rd-buffer @ kn kn-ask @ execute ;
: told-good ( rd -- rd )
  kn kn-told @ 0= over placed? 0= or if exit then
  dup rd-deps @ over rd-buffer @ kn kn-numbers slab-data kn kn-told @ execute ;
: looked-at ( rd -- rd ) known? if believed-it else walked-it then ;
: read-parts ( rd -- rd )
  dup rd-from @ if from-memory else file-it then  views-it walk-set
  kn kn-told @ if kn kn-numbers slab-clear then
  looked-at told-good ;

\ ---- The result: the pair (root, region), or Lean's userError
: slot! ( u o i -- o ) over >r rot ctor-set-usize r> ;
: region-head! ( rd -- rd r ) 0 2 cr-scalars alloc-ctor
  over rd-name @ dup inc swap cr-path field! over rd-root @ swap cr-root field! ;
: root-offset ( rd -- u ) dup rd-root @ swap rd-buffer @ - ;
: region-slots ( rd r -- rd r )
  over rd-size @ swap cr-size slot! over own view-base @ swap cr-base slot! ;
: region-mapped ( r -- u8 ) region-buffer map-bits 0<> 1 and ;
: region-object ( rd -- r ) region-head! region-slots
  over root-offset swap cr-offset slot!
  dup cr-mmap over region-mapped ctor-set-uint8  nip ;
: forget ( rd -- ) dup walk-views @ ?dup if free throw then free throw ;
: buffer-gone ( addr -- ) dup map-end if drop else free throw then ;
: discard ( rd -- ) close-it dup rd-buffer @ ?dup if buffer-gone then forget ;
: succeeded ( rd -- r ) dup rd-root @ over region-object 0 ctor-2 io-result-mk-ok
  swap forget ;
\ Lean's texts: "failed to read file 'F'" and the like, C's strerror of the errno (io.fs).
: quoted ( rd addr u -- s ) mk-string swap rd-name @ string-append s" '" push-chars ;
: push-capital ( s addr u -- s' )
  dup if over c@ toupper >r 1 /string rot r> string-push -rot then push-chars ;
: errno+ ( s rd -- s' )
  swap s" : " push-chars swap rd-ior @ ior-errno strerror push-capital ;
: open-failed ( rd -- s ) dup s" failed to open file '" quoted swap errno+ ;
: stat-failed ( rd -- s ) dup s" failed to stat file '" quoted swap errno+ ;
\ Lean's text of a short read, and the start of the other read failures'.
: read-file-text ( rd -- s ) s" failed to read file '" quoted ;
: read-failed ( rd -- s ) dup read-file-text swap errno+ ;
: header-invalid ( rd -- s ) read-file-text s" , invalid header" push-chars ;
: header-incompatible ( rd -- s ) read-file-text s" , incompatible header" push-chars ;
create io-failures ' open-failed , ' stat-failed , ' read-failed , ' header-invalid ,
  ' header-incompatible , ' read-file-text ,
6 constant #io-failures
: io-failure ( code -- k|-1 ) io-throw #io-failures code-index ;
: refused ( rd k -- s ) >r s" failed to read '" quoted s" : " push-chars
  r> refusals texts-at push-chars ;
: failure-text ( rd code -- s ) dup refusal dup 0< 0= if nip refused exit then drop
  io-failure cells io-failures + @ execute ;
: ours? ( code -- flag ) dup refusal 0< 0= swap io-failure 0< 0= or ;
: failed ( rd code -- r ) over swap failure-text mk-io-user-error io-result-mk-error
  swap discard ;
: new-reading ( fname deps -- rd )
  /reading zeroed tuck rd-deps ! tuck rd-name ! ;

\ ---- Regions kept, by the hash of the path; of two paths of one hash the first is kept.
begin-structure /kept
  /memo +field kept-regions
  field: kept-more          \ true: a region read is kept
  field: kept-only          \ true: no other is read
end-structure
/kept context-record: kept
: kept-free ( -- ) kept kept-regions memo-free ;
' kept-free context-teardown
: of-path? ( fname region -- flag )
  {: fname region :}
  region cr-path ctor-get string-text  fname string-text compare 0= ;
: kept-ready ( -- ) 1 1 kept kept-regions memo-once ok? 0= if out-of-memory then ;
lf-rt set-current
: region-kept ( fname -- region | 0 )
  dup string-hash 0 kept kept-regions memo-or-0 dup 0= if nip exit then
  tuck of-path? 0= if drop 0 then ;
: regions-only-kept ( -- ) true kept kept-only ! ;
: regions-keep ( flag -- ) kept-ready  kept kept-more ! ;
lf-rt-private set-current
: kept? ( region -- flag ) dup cr-path ctor-get region-kept = ;
: keep ( region -- )
  dup cr-path ctor-get string-hash {: region hash :}
  hash 0 kept kept-regions memo-or-0 if exit then
  region dup inc hash 0 kept kept-regions memo! ok? 0= if out-of-memory then ;
: ?keep ( r -- r )
  kept kept-more @ if
    dup io-result-is-ok if dup io-result-get-value 1 ctor-get keep then then ;
: read-kept ( region -- r )
  dup inc dup region-root@ swap 0 ctor-2 io-result-mk-ok ;
: read-made ( rd -- r ) dup ['] read-parts catch
  ?dup 0= if drop succeeded exit then
  nip dup ours? if failed exit then swap discard throw ;
: read-new ( fname deps -- r ) new-reading read-made ;
: hash-taken ( region -- region | 0 )
  dup cr-path ctor-get string-hash 0 kept kept-regions memo@ if drop else drop 0 then ;
: not-kept ( fname -- r )
  s" failed to read file '" mk-string swap string-append
  s" ': it was not there when this run began to read" push-chars
  mk-io-user-error io-result-mk-error ;
lf-rt set-current
\ lean_compacted_region_read (fname and deps borrowed): IO (root × CompactedRegion).
: compacted-region-read ( fname deps -- r )
  over region-kept ?dup if nip nip read-kept exit then
  kept kept-only @ if drop not-kept else read-new ?keep then ;
: region-from ( fname deps c-addr u -- r )
  {: a u :}  new-reading {: rd :}  a rd rd-from !  u rd rd-size !  rd read-made ;
: regions-kept-all ( regions -- flag )
  dup ['] hash-taken array-first if drop false exit then
  kept-ready  ['] keep array-each true ;
\ lean_compacted_region_free (region consumed): its root made a scalar, the region let go,
\ its buffer freed; IO Unit. Nothing of a region that is kept.
: compacted-region-free ( region -- r )
  dup kept? if dec io-ok-unit exit then
  dup region-buffer swap dup cr-root 0 box ctor-set dec buffer-gone io-ok-unit ;
\ The same of one that is kept too: a later read of its path reads the file.
: region-let-go ( region -- )   \ consumed
  dup kept? if
    0 over cr-path ctor-get string-hash 0 kept kept-regions memo! drop  dup dec then
  compacted-region-free dec ;
rt-close
base !
