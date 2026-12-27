\ Lean's constructor objects (lean.h of Lean 4.35.0, lines 836-950) and the boxing of
\ scalars (3095-3155): group 2 of the runtime (docs/development/RUNTIME.md). Untrusted.
\
\ A constructor is its header (tag, count of object fields in m_other), its object fields,
\ then its usize fields and its scalar bytes, as lean.h lays them out: the IR's offsets of
\ sset and uset (EmitC's sizeof(void*)*n + offset) are byte offsets from the first object
\ field, and the words here take them unchanged. Arguments come in the order of Lean's C
\ functions: lean_ctor_set(o, i, v) is ctor-set ( o i v -- ). Object fields are borrowed
\ by ctor-get and consumed by ctor-set, as in lean.h. Scalar fields are read with the
\ width they were written with (8, 16, 32 and 64 bits; a Float is its 64-bit pattern, a
\ Float32 its 32-bit pattern, both kept in a cell), so their byte order never shows. The
\ words of il-speed-kept/rt.fs (proj, set-field, obj-alloc, obj-nf, free-obj,
\ persistent-ctor) are kept with their stack effects for the emitter (design, amendment
\ 2).
\
\ The checking variant checks that the object is a live constructor and the field inside
\ it (rt-bad-tag, rt-bad-index). State: none. Requires object.fs and u32.fs. Example: a
\ pair (tag 1) of a shared value and a boxed 5, with a byte flag after the fields.
\   0 0 0 alloc-ctor constant leaf
\   1 2 1 alloc-ctor constant p  p 0 leaf ctor-set  leaf inc  p 1 5 box ctor-set
\   p 16 1 ctor-set-uint8  p 1 ctor-get unbox .  p 16 ctor-get-uint8 .  p dec  leaf rc@ .
\   \ prints: 5 1 1

base @ decimal
require ./object.fs
require ../lib/u32.fs

rt-open

\ The scalar area's address at a byte offset from the first object field.
: scalar-addr ( o offset -- addr ) /ctor + + ;
\ Zero the last cell of a constructor whose size is not a whole number of cells
\ (lean_alloc_ctor_memory), so that its padding is never uninitialised.
: pad-zero ( o bytes -- o ) dup aligned tuck <> if over + cell - 0 swap ! else drop then ;
: ctor-bytes ( num-objs scalar-sz -- bytes ) swap cells + /ctor + ;

lf-rt set-current
\ Checks of the checking variant: a live constructor; an object field i; a scalar field of
\ u bytes at offset inside the object.
: ck-ctor ( o -- o ) ck-live dup ptr-tag max-ctor-tag > rt-bad-tag and throw ;
: ck-field ( o i -- o i ) over ck-ctor ctor-num-objs over u> 0= rt-bad-index and throw ;
: ck-scalar ( o offset u -- o offset )
  >r over ck-ctor object-byte-size /ctor - over r> + < rt-bad-index and throw ;
\ lean_alloc_ctor: count 1, one heartbeat; the fields are not set.
: alloc-ctor ( tag num-objs scalar-sz -- o )
  2dup ctor-bytes >r drop r@ alloc-small r> pad-zero ;
\ The same for a small constructor whose tag, fields and scalar bytes are known when its
\ call is compiled: known-ctor gives the header and its class's offset for alloc-known,
\ which is alloc-ctor without the sums; known-ctor? whether it may (small, no padding).
: known-ctor? ( num-objs scalar-sz -- flag )
  dup aligned over <> if 2drop false exit then ctor-bytes small-max u> 0= ;
: known-ctor ( tag num-objs scalar-sz -- header offset )
  over swap ctor-bytes {: bytes :} bytes object-header bytes size-offset ;
: alloc-known ( header offset -- o ) 1 heartbeat +! classes + class-alloc tuck ! ;
\ lean_ctor_get (borrowed) and lean_ctor_set (consumes v).
rt-macro: ctor-get ( o i -- x ) ?ck ck-field 1+ cells + @ ;macro
rt-macro: ctor-put ( v o i -- ) ?ck ck-field 1+ cells + ! ;macro
rt-macro: ctor-set ( o i v -- ) -rot ctor-put ;macro
\ lean_ctor_set_tag and lean_ctor_release (the field's count down, box 0 in its place).
: ctor-set-tag ( o tag -- )
  over ?ck ck-ctor @ [ 1 56 lshift 1- ] literal and swap 56 lshift or swap ! ;
: ctor-release ( o i -- ) ?ck ck-field 1+ cells + dup @ dec 1 swap ! ;
\ usize fields, by their index i counted from the first object field (lean.h's
\ ctor_get_usize).
: ctor-get-usize ( o i -- u ) cells ?ck 8 ?ck ck-scalar scalar-addr @ ;
: ctor-set-usize ( o i u -- ) >r cells ?ck 8 ?ck ck-scalar scalar-addr r> swap ! ;
\ Scalar fields at byte offsets: 8, 16, 32 and 64 bits, Float and Float32 as their bits.
rt-macro: ctor-get-uint8 ( o offset -- u ) ?ck 1 ?ck ck-scalar /ctor + + c@ ;macro
rt-macro: ctor-set-uint8 ( o offset u -- ) -rot ?ck 1 ?ck ck-scalar /ctor + + c! ;macro
: ctor-get-uint16 ( o offset -- u )
  ?ck 2 ?ck ck-scalar scalar-addr dup c@ swap 1+ c@ 8 lshift or ;
: ctor-set-uint16 ( o offset u -- )
  >r ?ck 2 ?ck ck-scalar scalar-addr r@ 255 and over c! r> 8 rshift 255 and swap 1+ c! ;
: ctor-get-uint32 ( o offset -- u ) ?ck 4 ?ck ck-scalar scalar-addr u32@ ;
: ctor-set-uint32 ( o offset u -- ) >r ?ck 4 ?ck ck-scalar scalar-addr r> swap u32! ;
rt-macro: ctor-get-uint64 ( o offset -- u ) ?ck 8 ?ck ck-scalar /ctor + + @ ;macro
rt-macro: ctor-set-uint64 ( o offset u -- ) -rot ?ck 8 ?ck ck-scalar /ctor + + ! ;macro
: ctor-get-float ( o offset -- bits ) ctor-get-uint64 ;
: ctor-set-float ( o offset bits -- ) ctor-set-uint64 ;
: ctor-get-float32 ( o offset -- bits ) ctor-get-uint32 ;
: ctor-set-float32 ( o offset bits -- ) ctor-set-uint32 ;
\ Boxing (lean.h 3095-3155): UInt8, UInt16 and UInt32 are scalars on 64-bit hosts; UInt64,
\ USize, Float and Float32 a constructor of tag 0 holding the value (one heartbeat).
\ Filling a new constructor (consumes x, keeps o): x as object field i, u as the scalar
\ field at byte offset of the scalar area.
: field! ( x o i -- o ) over >r rot ctor-set r> ;
: u32-field! ( u o offset -- o ) over >r rot ctor-set-uint32 r> ;
: u64-field! ( u o offset -- o ) over >r rot ctor-set-uint64 r> ;
: u8-field! ( u o offset -- o ) {: u o off :} o off u ctor-set-uint8 o ;
\ A constructor of tag with one or two object fields and no scalar area (consumes the x).
: ctor-1 ( x tag -- o ) 1 0 alloc-ctor 0 field! ;
: ctor-2 ( x0 x1 tag -- o ) 2 0 alloc-ctor 1 field! 0 field! ;
\ A constructor of tag of n object fields x0 .. xn-1 (consumed) and u scalar bytes, which
\ the caller sets.
: ctor-n ( x0 .. xn-1 tag n u -- o )
  over {: n :} alloc-ctor n 0 ?do n 1- i - field! loop ;
: ctor-3 ( x0 x1 x2 tag -- o ) 3 0 ctor-n ;
: box-uint32 ( u -- x ) box ;
: unbox-uint32 ( x -- u ) unbox ;
: box-uint64 ( u -- o ) 0 0 8 alloc-ctor 0 u64-field! ;
: unbox-uint64 ( o -- u ) 0 ctor-get-uint64 ;
\ A USize's box is a UInt64's (its usize field 0 is the scalar area's first cell).
: box-usize ( u -- o ) box-uint64 ;
: unbox-usize ( o -- u ) unbox-uint64 ;
: box-float ( bits -- o ) box-uint64 ;
: unbox-float ( o -- bits ) unbox-uint64 ;
: box-float32 ( bits -- o ) 0 0 4 alloc-ctor 0 u32-field! ;
: unbox-float32 ( o -- bits ) 0 ctor-get-uint32 ;
\ Lean's List.cons (tag 1: head, tail; List.nil is box 0) and Option.some (tag 1: the
\ value; none is box 0), the shapes the runtime's own words build (consume x and tail).
: list-cons ( x tail -- l ) 1 ctor-2 ;
\ The first nonzero answer of xt ( i*x elem -- i*x y | i*x 0 ) on elements of the List l
\ (borrowed), from its head on; 0 when every answer is 0. What the caller has below l is
\ xt's to read (a name sought). A walk of the cells, no recursion.
: list-first ( i*x l xt -- i*x y | i*x 0 ) {: l xt :} begin l scalar? 0= while
  l 0 ctor-get xt execute ?dup if exit then  l 1 ctor-get to l repeat 0 ;
\ xt ( i*x elem -- j*x ) on each element of the List l, borrowed, from its head on
\ (array.fs's array-each for a List); l is borrowed too.
: list-each ( i*x l xt -- j*x ) {: l xt :} begin l scalar? 0= while
  l 0 ctor-get xt execute l 1 ctor-get to l repeat ;
: option-some ( x -- o ) 1 ctor-1 ;
\ Field i of o with a count of its own, o given back.
: take-field ( o i -- x ) over swap ctor-get dup inc swap dec ;
\ An Option's value, counted, the Option given back; 0 for none (no object is 0).
: option-take ( opt -- x | 0 ) dup scalar? if drop 0 exit then 0 take-field ;
\ Lean's Except: error (tag 0) and ok (tag 1) of x (consumed).
: except-error ( x -- r ) 0 ctor-1 ;
: except-ok ( x -- r ) 1 ctor-1 ;

\ The words of il-speed-kept/rt.fs, with its stack effects.
: proj ( o i -- x ) ctor-get ;
: set-field ( x o i -- ) rot ctor-set ;
: obj-alloc ( tag n -- o ) 0 alloc-ctor ;
: obj-nf ( o -- n ) ctor-num-objs ;
: free-obj ( o -- ) free-object ;
lf-rt-private set-current
: fields, ( x1 .. xn n -- ) dup cells allot here swap 0 ?do cell - tuck ! loop drop ;
lf-rt set-current
\ A persistent constructor (count 0, never freed) of fields x1 .. xn laid down in the
\ dictionary, for a closed term built while loading; NAME gives its address.
: persistent-ctor ( x1 .. xn tag n "name" -- )
  align here >r tuck 0 object-header rc-mask invert and , fields, r> constant ;

rt-close
base !
