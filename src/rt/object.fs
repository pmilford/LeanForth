\ Lean's objects (lean.h of Lean 4.35.0, lines 130-330 and 440-800; src/runtime/object.cpp
\ 214-470 and 567-640): values, the header, allocation by size class with Lean's
\ heartbeat, reference counts, freeing by a worklist, persistent objects. Group 1 of part
\ P1 of docs/design/TRANSLATION_ROUTE.md; docs/development/RUNTIME.md describes the word
\ set. Untrusted.
\
\ Values. A value is one cell: a boxed scalar n*2+1 (lean_box) or the address of an object
\ (always cell aligned, so even). The runtime assumes 64-bit cells, as Lean's object
\ layout and UInt64 do; it refuses to load on another host.
\
\ The header, one cell with lean.h's bits (lean_object, as a little-endian 64-bit word
\ reads it): the count m_rc in bits 0-31, m_cs_sz 32-47, m_other 48-55, m_tag 56-63. A
\ count above 0 is the number of owners; 0 marks a persistent object, never counted or
\ freed (lean_is_persistent); the negative counts of objects shared between threads come
\ with the job pool (part P6), and until then a count never reaches 2^31, so the sticky
\ range of lean.h 455-510 is not needed. Tags as lean.h 101-113: constructors 0-243, then
\ promise 244, closure 245, array 246, struct array 247, scalar array 248, string 249, mpz
\ 250, thunk 251, task 252, ref 253, external 254, reserved 255. m_other is a
\ constructor's count of object fields or a scalar array's element size; m_cs_sz the byte
\ size of a small object, 0 for one made by alloc-object.
\
\ Allocation (lean.h 486-560, mimalloc.cpp 39-52, object.cpp 348-360). Small objects, up
\ to 4,096 bytes, come from a free list per size class of 8 bytes, refilled from 64 KiB
\ pages carved from 4 MiB chunks of ALLOCATE; a page's first cell holds its slot size, so
\ a freed object's size is found from its address, as mimalloc finds it, and the header's
\ low 48 bits are free to link the worklist. Larger objects (arrays, strings) come from
\ ALLOCATE. Lean's heartbeat (maxHeartbeats) counts one per small-object allocation
\ (lean_alloc_small_object: constructors, thunks, refs, tasks, big numbers), none for
\ alloc-object (closures, arrays, strings), as Lean counts.
\
\ Counts (lean.h 720-790, object.cpp 334-470): inc and dec, with Lean's fast paths; a
\ count reaching 0 frees the object and, through a worklist linked in the headers, every
\ child that reaches 0 with it, never by recursion (lean_del_core); a task and a promise
\ are let go by their own files' words (kind-del!: tasks.fs, sync.fs). is-exclusive is
\ lean_is_exclusive; is-shared is IR's isShared, its negation (0 or 1, as IR's u8).
\ mark-persistent sets the count 0 on everything an object reaches (lean_mark_persistent),
\ on a slab stack.
\
\ The checking variant (src/rt/words.fs): every counted word first checks that the object
\ is live, its tag not 255 and its count below 2^31 (rt-dead-object, rt-bad-count); a
\ freed object is poisoned (every byte $FF, so tag 255) and never reused.
\
\ State: the size classes' free lists and bump pointers, the chunk being carved, the
\ heartbeat count and the persistent marker's stack, fields of the current task's record
\ (heap.fs), set up here for each context. Requires words.fs, heap.fs, slab.fs,
\ outcome.fs and xt-table.fs. Example: a constructor of two fields, one of them shared,
\ freed through the worklist.
\   0 1 3 cells alloc-small constant inner   7 box inner 1 cells + !
\   1 2 4 cells alloc-small constant outer
\   inner outer 1 cells + !  inner outer 2 cells + !
\   inner inc  outer rc@ . inner rc@ .  outer dec  heartbeats@ .   \ prints: 1 2 2

base @ decimal
require ./words.fs
require ./heap.fs
require ../lib/slab.fs
require ../lib/outcome.fs
require ../lib/bounds.fs
require ../lib/xt-table.fs

1 cells 8 <> [if] .( src/rt needs 64-bit cells) cr abort [then]
\ and a little-endian host: the header's bytes, the scalar fields and Float32's bits are
\ read and written by byte offset as lean.h does on x86-64 and AArch64 (review L4).
: little-endian? ( -- flag ) 1 sp@ c@ nip 0<> ;
little-endian? 0= [if] .( src/rt needs a little-endian host) cr abort [then]

rt-open

lf-rt set-current
\ ---- Values (lean.h lean_is_scalar, lean_box, lean_unbox)
macro: scalar? ( x -- flag ) 1 and 0<> ;macro
macro: box ( n -- x ) 2* 1+ ;macro
macro: unbox ( x -- n ) 1 rshift ;macro

\ ---- The header
243 constant max-ctor-tag
244 constant tag-promise     245 constant tag-closure   246 constant tag-array
247 constant tag-struct-array  248 constant tag-sarray  249 constant tag-string
250 constant tag-mpz         251 constant tag-thunk     252 constant tag-task
253 constant tag-ref         254 constant tag-external  255 constant tag-reserved
1 32 lshift 1- constant rc-mask
\ The header of a new object, count 1.
: object-header ( tag other size -- header )
  32 lshift 1 or swap 48 lshift or swap 56 lshift or ;
macro: ptr-tag ( o -- tag ) @ 56 rshift ;macro
macro: ptr-other ( o -- u ) @ 48 rshift 255 and ;macro
macro: rc@ ( o -- rc ) @ rc-mask and ;macro
\ lean_obj_tag: a scalar's value, else the object's tag.
: obj-tag ( x -- tag ) dup 1 and if 1 rshift else @ 56 rshift then ;
: cs-sz ( o -- u ) @ 32 rshift 65535 and ;

\ ---- Checks of the checking variant (THROW codes)
-4301 constant rt-dead-object   \ a freed (poisoned) object, or a tag 255
-4302 constant rt-bad-count     \ a count of 2^31 or more
-4303 constant rt-bad-tag       \ an object of another kind than the word needs
-4304 constant rt-bad-index     \ an index outside the object's fields or elements
-4305 constant rt-bad-size      \ an object size of 0
-4308 constant rt-no-room       \ a write past an object's capacity
-4310 constant rt-internal-panic
-4317 constant rt-deadlock      \ a wait that the one thread can never end
-4318 constant rt-many-waits    \ more waiting tasks than there is room for
lf-rt-private set-current
\ A text on standard error (array.fs's panics use it too).
: err-type ( addr u -- ) stderr write-file throw ;
lf-rt set-current
\ A message on stderr as lean_internal_panic writes it, then a THROW no Lean code catches.
lf-rt-private set-current
: panic-said ( addr u -- ) s" INTERNAL PANIC: " err-type err-type s\" \n" err-type ;
\ Lean's threads would go on, or sleep for ever: a code of its own (tasks.fs, sync.fs).
: deadlocked ( addr u -- ) panic-said rt-deadlock throw ;
: no-wait-room ( -- )
  s" no room for the stacks of one more waiting task" panic-said rt-many-waits throw ;
lf-rt set-current
: internal-panic ( addr u -- ) panic-said rt-internal-panic throw ;
\ lean_internal_panic_out_of_memory, as Lean meets a failed malloc or a size too large.
: out-of-memory ( -- ) s" out of memory" internal-panic ;
\ The bytes of an object of a header and n elements of size bytes each, or out of memory
\ when they pass a cell's signed range (lean_alloc_array's and lean_alloc_sarray's size).
: object-bytes ( n size header -- bytes )
  >r 2dup -1 1 rshift r@ - swap / u> if out-of-memory then * r> + ;
: ck-live ( o -- o )
  dup ptr-tag tag-reserved = rt-dead-object and throw
  dup rc@ 1 31 lshift u< 0= rt-bad-count and throw ;
: ck-size ( bytes -- bytes ) dup 0= rt-bad-size and throw ;

\ ---- Object layouts (lean.h 190-330); every kind starts with its header cell
begin-structure /ctor field: ctor-header end-structure
begin-structure /closure
  field: closure-header field: closure-fun field: closure-shape   \ arity | fixed << 16
end-structure
begin-structure /array
  field: array-header field: array-m-size field: array-m-capacity
end-structure
begin-structure /sarray
  field: sarray-header field: sarray-m-size field: sarray-m-capacity
end-structure
begin-structure /string-object  \ not /string, the standard word
  field: string-header field: string-m-size field: string-m-capacity
  field: string-m-length
end-structure
begin-structure /mpz field: mpz-header field: mpz-sign field: mpz-count end-structure
begin-structure /thunk
  field: thunk-header field: thunk-m-value field: thunk-m-closure
end-structure
begin-structure /ref field: ref-header field: ref-m-value end-structure
begin-structure /task
  field: task-header field: task-m-value field: task-m-imp
end-structure
begin-structure /promise field: promise-header field: promise-m-result end-structure
begin-structure /external   \ lean_external_object; a class is ( finalize-xt foreach-xt )
  field: external-header field: external-m-class field: external-m-data
end-structure

\ Fields of the kinds the allocator and the worklist need.
macro: ctor-num-objs ( o -- n ) @ 48 rshift 255 and ;macro
macro: ctor-obj-cptr ( o -- addr ) /ctor + ;macro
macro: closure-arity ( o -- n ) closure-shape @ 65535 and ;macro
macro: closure-num-fixed ( o -- n ) closure-shape @ 16 rshift 65535 and ;macro
macro: closure-arg-cptr ( o -- addr ) /closure + ;macro
macro: array-cptr ( o -- addr ) /array + ;macro
macro: sarray-cptr ( o -- addr ) /sarray + ;macro
macro: string-cptr ( o -- addr ) /string-object + ;macro
: sarray-elem-size ( o -- n ) ptr-other 127 and ;
\ Byte sizes (lean_array_byte_size and the others): the fixed part and the data.
: closure-byte-size ( o -- n ) closure-num-fixed cells /closure + ;
: array-byte-size ( o -- n ) array-m-capacity @ cells /array + ;
: sarray-byte-size ( o -- n ) dup sarray-elem-size swap sarray-m-capacity @ * /sarray + ;
: string-byte-size ( o -- n ) string-m-capacity @ /string-object + ;
: mpz-byte-size ( o -- n ) mpz-count @ cells /mpz + ;

lf-rt-private set-current
\ ---- Allocation by size class (the classes, page-next, page-limit: heap.fs)
65536 constant page-bytes
page-bytes negate constant page-mask
64 constant chunk-pages
: class-at ( i -- class ) /class * classes + ;
\ A context's classes: empty, each knowing its slot size (the record is zeroed).
: classes-init ( -- )
  classes #classes 0 do i 1+ cells over class-size ! /class + loop drop ;
' classes-init context-setup
\ ALLOCATE's memory, or out of memory as lean_alloc_object's malloc.
: allocated ( u -- addr ) allocate if drop out-of-memory then ;
: new-chunk ( -- )
  chunk-pages 1+ page-bytes * allocated page-bytes + page-mask and
  dup page-next ! chunk-pages page-bytes * + page-limit ! ;
: take-page ( -- page )
  page-next @ page-limit @ u< 0= if new-chunk then page-next @ page-bytes page-next +! ;
: new-page ( class -- )
  take-page 2dup swap class-size @ swap ! dup cell+ 2 pick class-bump !
  page-bytes + swap class-end ! ;
: room? ( class -- flag ) dup class-bump @ over class-size @ + swap class-end @ u> 0= ;
: bump ( class -- o )
  dup room? 0= if dup new-page then
  dup class-bump @ swap dup class-size @ swap class-bump +! ;
\ The class of a size in bytes, a whole number of cells: its offset, bytes cell / 1-
\ /class *, without the division.
/class cell / constant class-scale
macro: size-offset ( bytes -- offset ) class-scale * /class - ;macro
macro: size-class ( bytes -- class ) size-offset classes + ;macro
macro: class-alloc ( class -- o )
  dup class-free @ ?dup if tuck @ swap class-free ! else bump then ;macro
macro: page-of ( o -- page ) page-mask and ;macro
\ Memory for an object of bytes (cell aligned): a slot of its class, or ALLOCATE above
\ 4,096.
: obtain ( bytes -- o )
  dup small-max u> if allocated else size-class class-alloc then ;
: poison ( o bytes -- ) 255 fill ;

lf-rt set-current
\ A small constructor whose tag, fields and scalar bytes are known when its call is
\ compiled: known-ctor gives its header and its class's offset, for alloc-known, which is
\ alloc-ctor (ctor.fs) without the sums; known-ctor? whether it has that form (small, no
\ padding to zero).
: known-ctor? ( num-objs scalar-sz -- flag )
  dup aligned over = >r swap cells + /ctor + small-max u> 0= r> and ;
: known-ctor ( tag num-objs scalar-sz -- header offset )
  over cells + /ctor + dup >r object-header r> size-offset ;
: alloc-known ( header offset -- o ) 1 heartbeat +! classes + class-alloc tuck ! ;
\ Lean's heartbeat count (IO.getNumHeartbeats), and set and add (lean_set_heartbeats ...).
: heartbeats@ ( -- u ) heartbeat @ ;
: heartbeats! ( u -- ) heartbeat ! ;
: add-heartbeats ( u -- ) heartbeat +! ;
\ lean_alloc_small_object with the header set (lean_set_st_header): count 1, m_cs_sz the
\ size rounded up to cells; one heartbeat. A size above 4,096 comes from ALLOCATE (still
\ counted).
: alloc-small ( tag other bytes -- o )
  ?ck ck-size 1 heartbeat +! aligned dup obtain >r
  dup small-max u> if drop 0 then object-header r@ ! r> ;
\ lean_alloc_object with the header set: m_cs_sz 0, no heartbeat.
: alloc-object ( tag other bytes -- o )
  ?ck ck-size aligned obtain >r 0 object-header r@ ! r> ;
\ lean_free_small_object, and lean_dealloc (by size). The checking variant poisons
\ instead.
rt-checking [if]
: free-small ( o -- ) dup page-of @ poison ;
[else]
: free-small ( o -- ) dup page-of @ size-class 2dup class-free @ swap ! class-free ! ;
[then]
: dealloc ( o bytes -- )
  rt-checking if poison exit then
  aligned small-max u> if free throw else free-small then ;
\ lean_object_byte_size for an object whose m_cs_sz is 0, by its kind.
: page-size ( o -- n ) page-of @ ;   \ a small object's size class, from its page
create kind-sizes ( tag-promise .. tag-reserved )
  ' page-size , ' closure-byte-size , ' array-byte-size , ' page-size ,
  ' sarray-byte-size , ' string-byte-size , ' mpz-byte-size , ' page-size ,
  ' page-size , ' page-size , ' page-size , ' page-size ,
\ The word of a kind table (one per tag from tag-promise) run on o.
: by-kind ( o table -- i*x ) over ptr-tag tag-promise - cells + @ execute ;
: kind-byte-size ( o -- n ) kind-sizes by-kind ;
\ Arrays, scalar arrays, strings and closures go by their kind always (object.cpp
\ 214-236): a module file's have m_cs_sz 1 (lean_set_non_heap_header_for_big).
: sized-by-kind? ( o -- flag )
  ptr-tag dup tag-closure tag-array 1+ within swap tag-sarray tag-string 1+ within or ;
\ lean_object_byte_size: those by their kind, another object by its m_cs_sz, by its kind
\ when that is 0.
: object-byte-size ( o -- n )
  dup sized-by-kind? 0= if dup cs-sz ?dup if nip exit then then kind-byte-size ;
\ lean_free_object: give back an object's memory, its children untouched.
: free-object ( o -- )
  dup ptr-tag max-ctor-tag > if dup kind-byte-size dealloc else free-small then ;

lf-rt-private set-current
\ ---- The worklist of objects to free (object.cpp 281-335): linked through the header's
\ low 48 bits, keeping m_other and m_tag.
1 48 lshift 1- constant link-mask
macro: link! ( next o -- ) dup @ link-mask invert and rot or swap ! ;macro
macro: link@ ( o -- next ) @ link-mask and ;macro
\ dec of a child of a dying object: the child joins the worklist when its count reaches 0.
: dec-child ( todo x -- todo' )
  dup scalar? if drop exit then ?ck ck-live
  dup rc@ dup 1 > if drop -1 swap +! exit then
  if tuck link! else drop then ;
: dec-child? ( todo x -- todo' ) ?dup if dec-child then ;
: dec-fields ( todo addr n -- todo' ) ['] dec-child cells-each ;
: dec-fields? ( todo addr n -- todo' ) ['] dec-child? cells-each ;
\ The pointer fields of an object other than a constructor; thunk and ref fields may be 0.
: no-fields ( o -- addr 0 ) 0 ;
: closure-fields ( o -- addr n ) dup closure-arg-cptr swap closure-num-fixed ;
: array-fields ( o -- addr n ) dup array-cptr swap array-m-size @ ;
: thunk-fields ( o -- addr n ) thunk-m-value 2 ;
: value-field ( o -- addr n ) cell+ 1 ;
create kind-fields ( tag-promise .. tag-reserved )
  ' value-field , ' closure-fields , ' array-fields , ' no-fields ,
  ' no-fields , ' no-fields , ' no-fields , ' thunk-fields ,
  ' value-field , ' value-field , ' no-fields , ' no-fields ,
: other-fields ( o -- addr n ) kind-fields by-kind ;
macro: ctor-fields ( o -- addr n ) dup ctor-obj-cptr swap ctor-num-objs ;macro
\ lean_del_core: the children's counts down, then the object's memory back.
: del-ctor ( todo o -- todo' )
  dup >r ctor-fields cells bounds ?do i @ dec-child cell +loop r> free-small ;
\ An external object's finalizer ( data -- ), the first cell of its class, runs first.
: finalize ( o -- o )
  dup ptr-tag tag-external = if
  dup external-m-data @ over external-m-class @ @ execute then ;
: del-other ( todo o -- todo' ) dup >r other-fields dec-fields? r> finalize free-object ;
\ The del of each kind from tag-promise on, del-other unless the file of the kind sets
\ its own while it loads (kind-del!): tasks.fs a task's (lean's deactivate_task), sync.fs
\ a promise's (deactivate_promise).
tag-reserved tag-promise - 1+ ' del-other xt-table: kind-dels
: kind-del! ( xt tag -- ) context-sealed? abort" object.fs: kind-del! after context-new"
  tag-promise - kind-dels xt-table! ;
: del-kind ( todo o -- todo' ) dup ptr-tag tag-promise - kind-dels xt-table@ execute ;
: del-core ( todo o -- todo' )
  dup ptr-tag max-ctor-tag > if del-kind else del-ctor then ;

lf-rt set-current
\ Free an object whose count reached 0 and every child that reaches 0 with it.
: obj-del ( o -- ) 0 swap begin del-core dup while dup link@ swap repeat drop ;
\ ---- Counts (lean.h 700-760)
: inc-ref ( o -- ) ?ck ck-live dup rc@ if 1 swap +! exit then drop ;
: inc-ref-n ( o n -- ) over ?ck ck-live rc@ if swap +! else 2drop then ;
lf-rt-private set-current
: dec-last ( o -- ) dup rc@ if obj-del exit then drop ;   \ a count of 1 or 0
lf-rt set-current
: dec-ref ( o -- ) ?ck ck-live dup rc@ 1 u> if -1 swap +! exit then dec-last ;
: inc ( x -- )
  dup 1 and if drop exit then ?ck ck-live dup rc@ if 1 swap +! exit then drop ;
lf-rt-private set-current
\ Count up each of n objects (a closure's fixed arguments, an array's elements).
: inc-cells ( addr n -- ) ['] inc cells-each ;
lf-rt set-current
: inc-n ( x n -- ) over 1 and if 2drop exit then inc-ref-n ;
: dec ( x -- )
  dup 1 and if drop exit then ?ck ck-live dup rc@ 1 u> if -1 swap +! exit then dec-last ;
\ lean_is_exclusive (count 1), and IR's isShared, its negation; 1 or 0.
macro: is-exclusive ( o -- u8 ) @ rc-mask and 1 = 1 and ;macro
macro: is-shared ( o -- u8 ) @ rc-mask and 1 <> 1 and ;macro
: is-persistent ( o -- flag ) rc@ 0= ;
lf-rt-private set-current
\ An object made exclusive (lean_ensure_exclusive_*): o itself when it is, else the copy
\ copy-xt ( o -- r ) makes of it.
: ensure-exclusive ( o copy-xt -- r ) over is-exclusive if drop exit then execute ;

\ ---- Persistent objects (object.cpp 567-640), on a stack of cells that grows as needed
\ (marking, heap.fs): empty in each context, its block freed with it.
: marking-init ( -- ) 1 cells dup slab-limit-max marking slab-init drop ;
' marking-init context-setup
: marking-free ( -- ) marking slab-free ;
' marking-free context-teardown
: mark-push ( o -- ) marking slab-push ok? 0= abort" mark-persistent: no room" ;
: persist ( o -- ) dup @ rc-mask invert and swap ! ;
\ Whether x still needs a mark: an object (not 0, the empty field of a thunk or ref) with a
\ count. What is marked already, a module file's objects among it, is never pushed.
: unmarked? ( x|0 -- flag ) dup 1 and if drop false exit then dup if rc@ 0<> then ;
: mark-new ( x|0 -- ) dup unmarked? if dup mark-push persist exit then drop ;
: all-fields ( o -- addr n ) dup ptr-tag max-ctor-tag > if other-fields exit then ctor-fields ;
: mark-fields ( o -- ) all-fields cells bounds ?do i @ mark-new cell +loop ;
lf-rt set-current
\ lean_mark_persistent: count 0 on x and on every object it reaches.
: mark-persistent ( x -- )
  mark-new begin marking slab-count while marking slab-pop mark-fields repeat ;
\ lean_sharecommon_quick, ShareCommon.shareCommon' (Init/ShareCommon.lean: `def
\ shareCommon' (a : @& α) : α := a`): a itself, a new reference to the borrowed a. Lean's
\ C++ also makes equal sub-objects one object (sharecommon.cpp), which only pointer
\ equality (ptrEq, ptrAddrUnsafe) and the memory used can see.
: sharecommon-quick ( a -- a ) dup inc ;

rt-close
base !
