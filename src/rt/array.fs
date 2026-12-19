\ Lean's Array and ByteArray (lean.h of Lean 4.35.0, lines 1030-1330;
\ src/runtime/object.cpp 505-520, 2614-2818): group 6 of the runtime
\ (docs/development/RUNTIME.md). Untrusted.
\
\ An array object (tag 246) is its header, size, capacity and capacity cells of elements;
\ a ByteArray (tag 248, element size 1 in the header's other byte) the same with bytes.
\ Both are allocated by alloc-object: no heartbeat, as lean_alloc_array. The in-place
\ rule: an operation that changes an array changes it in place when it is exclusive (count
\ 1); a shared one is first copied (lean_ensure_exclusive_array: its elements counted up,
\ its own count down). array-push of an exclusive full array, or of a shared one, copies
\ to capacity (cap + 1) * 2 (lean_copy_expand_array; a shared one only when its capacity
\ is below 2 * size + 1), moving the elements of an exclusive one without counting. The u-
\ words take an unboxed index the caller has checked, the f- words a boxed one (Fin), the
\ plain ones a boxed Nat with Lean's bounds rule: out of bounds, array-get gives its
\ default and array-set its array unchanged, after Lean's message "Error: index out of
\ bounds" on stderr (lean_panic_fn; execution goes on, as Lean's does by default);
\ array-swap with an index out of bounds gives the array unchanged. Not here yet: Lean's
\ linear marks (lean_array_mark_linear), array-to-list and list-to-array, FloatArray,
\ ByteArray's copySlice, hash and toList.
\
\ State: none. Requires object.fs. Example: three pushes in place, then a shared copy.
\   mk-empty-array 1 box array-push 2 box array-push 3 box array-push
\   dup inc dup 0 9 box array-uset  array-size swap array-size . .   \ prints: 3 3

base @ decimal
require ./object.fs

lf-rt-private module-open
lf-rt set-current
\ Whether panics print their message (lean_set_panic_messages; on at start, as Lean's).
variable panic-messages  true panic-messages !
lf-rt-private set-current
: panic-line ( addr u -- ) stderr >r r@ write-file throw s\" \n" r> write-file throw ;
lf-rt set-current
\ lean_panic_fn with a message text: the message on stderr, the default returned.
: panic-text ( x addr u -- x ) panic-messages @ if panic-line else 2drop then ;
: index-panic ( x -- x ) s" Error: index out of bounds" panic-text ;

\ ---- Array lean_alloc_array: count 1, size and capacity set, the elements not.
: alloc-array ( size capacity -- a )
  dup cells /array + tag-array 0 rot alloc-object tuck array-m-capacity !
  tuck array-m-size ! ;
: array-size ( a -- n ) array-m-size @ ;
: array-capacity ( a -- n ) array-m-capacity @ ;
\ lean_array_get_size: the size as a Nat.
: array-get-size ( a -- x ) array-size box ;
: mk-empty-array ( -- a ) 0 0 alloc-array ;
: mk-empty-array-with-capacity ( x -- a ) unbox 0 swap alloc-array ;
lf-rt-private set-current
: slot ( a i -- addr ) cells swap array-cptr + ;
: exchange ( addr1 addr2 -- ) 2dup @ swap @ rot ! swap ! ;
: move-fields ( a r -- ) >r array-fields cells r> array-cptr swap move ;
\ The elements into the new array r; a freed (exclusive: moved) or counted down (shared).
: give-fields ( a r -- r )
  2dup move-fields over is-exclusive if swap free-object exit then
  over array-fields inc-cells swap dec ;
: new-capacity ( a expand? -- size cap )
  over array-size rot array-capacity rot if 1+ 2* then ;
: index? ( a i -- a i flag )
  dup scalar? if 2dup unbox swap array-size u< else false then ;
lf-rt set-current
\ lean_copy_expand_array (consumes a).
: copy-expand-array ( a expand? -- r ) over swap new-capacity alloc-array give-fields ;
: ensure-exclusive-array ( a -- r )
  dup is-exclusive if exit then false copy-expand-array ;
\ lean_copy_array (Array copy): a fresh array of the same size and capacity.
: copy-array ( a -- r ) false copy-expand-array ;
\ Reads: borrowed (get-core) and counted up (uget, fget, get).
: array-get-core ( a i -- x ) slot @ ;
: array-uget ( a i -- x ) array-get-core dup inc ;
: array-fget ( a i -- x ) unbox array-uget ;
: array-get ( def a i -- x )
  index? if array-fget nip exit then 2drop dup inc index-panic ;
\ Writes (consume a and v): in place when a is exclusive, the old element counted down.
: array-uset ( a i v -- r )
  >r swap ensure-exclusive-array tuck swap slot dup @ dec r> swap ! ;
: array-fset ( a i v -- r ) swap unbox swap array-uset ;
: array-set ( a i v -- r ) >r index? if r> array-fset exit then drop r> dec index-panic ;
lf-rt-private set-current
\ Room for one more: in place, or a copy as lean_array_push makes it.
: shared-grow? ( a -- a flag ) dup array-capacity over array-size 2* 1+ u< ;
: push-room ( a -- r )
  dup is-exclusive if dup array-capacity over array-size u> if exit then true
  else shared-grow? then copy-expand-array ;
: append ( v r -- r ) dup dup array-size slot rot swap ! 1 over array-m-size +! ;
lf-rt set-current
: array-push ( a v -- r ) swap push-room append ;
\ lean_array_pop: the last element counted down; an empty array unchanged.
: array-pop ( a -- r )
  ensure-exclusive-array dup array-size if -1 over array-m-size +!
  dup dup array-size array-get-core dec then ;
: array-uswap ( a i j -- r )
  rot ensure-exclusive-array tuck swap slot >r tuck swap slot r> exchange ;
: array-fswap ( a i j -- r ) unbox swap unbox swap array-uswap ;
\ Both indices boxed and in bounds, else a unchanged.
: array-swap ( a i j -- r )
  >r index? r> swap if swap >r index? r> swap if array-fswap exit then then 2drop ;
\ lean_mk_array (consumes n and v): n copies of v.
lf-rt-private set-current
: fill ( v a n -- v a ) 0 ?do 2dup i slot ! loop ;
lf-rt set-current
: mk-array ( n v -- a )
  swap unbox dup dup alloc-array swap dup >r fill swap r> ?dup if 1- inc-n else dec then ;

\ ---- ByteArray (lean_alloc_sarray with element size 1, lean_byte_array_*)
: alloc-sarray ( elem-size size capacity -- a )
  rot 2dup * /sarray + tag-sarray -rot alloc-object tuck sarray-m-capacity !
  tuck sarray-m-size ! ;
: mk-empty-byte-array ( x -- a ) 1 0 rot unbox alloc-sarray ;
: byte-array-size ( a -- n ) sarray-m-size @ ;
: byte-array-get-size ( a -- x ) byte-array-size box ;
: byte-array-capacity ( a -- n ) sarray-m-capacity @ ;
lf-rt-private set-current
: byte-slot ( a i -- addr ) swap sarray-cptr + ;
: sarray-bytes ( a -- n ) dup sarray-m-size @ swap sarray-elem-size * ;
: byte-index? ( a i -- a i flag )
  dup scalar? if 2dup unbox swap byte-array-size u< else false then ;
: copy-bytes ( a r -- a r )
  over sarray-cptr over sarray-cptr 3 pick sarray-bytes move ;
lf-rt set-current
\ lean_copy_sarray (consumes a): its elements in a new one of capacity cap.
: copy-sarray ( a cap -- r )
  over sarray-elem-size 2 pick byte-array-size rot alloc-sarray copy-bytes swap dec ;
: sarray-ensure-exclusive ( a -- r )
  dup is-exclusive if exit then dup byte-array-capacity copy-sarray ;
\ lean_sarray_ensure_capacity, not exact: a copy of twice min when the capacity is below.
: sarray-ensure-capacity ( a min -- r )
  2dup swap byte-array-capacity u> if 2* copy-sarray else drop then ;
: copy-byte-array ( a -- r ) dup byte-array-capacity copy-sarray ;
: byte-array-uget ( a i -- u ) byte-slot c@ ;
: byte-array-fget ( a i -- u ) unbox byte-array-uget ;
\ ByteArray.get!: out of bounds, 0 after Lean's message.
: byte-array-get ( a i -- u )
  byte-index? if byte-array-fget exit then 2drop 0 index-panic ;
: byte-array-uset ( a i u -- r )
  >r swap sarray-ensure-exclusive tuck swap byte-slot r> swap c! ;
: byte-array-fset ( a i u -- r ) swap unbox swap byte-array-uset ;
: byte-array-set ( a i u -- r )
  >r byte-index? if r> byte-array-fset exit then drop r> drop index-panic ;
\ lean_byte_array_push: room for one more (doubled), then exclusive.
: byte-array-push ( a u -- r )
  swap dup byte-array-size 1+ sarray-ensure-capacity sarray-ensure-exclusive
  tuck dup byte-array-size byte-slot c! 1 over sarray-m-size +! ;

module-close
base !
