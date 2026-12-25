\ Unit tests of src/rt/object.fs (group 1 of the runtime): values, headers, allocation by size
\ class and its heartbeat, counts, freeing by the worklist, persistent objects. T{ }T checks
\ results and depth; the checking variant's refusals are in tests/rt/checking.fs.
include ../support/tester.fs
include ../support/checks.fs
require ../../src/rt/object.fs
lf-rt order+ lf-rt-private order+

\ A constructor of tag t with n object fields, each set to box 0, and its fields.
: fld ( o i -- addr ) 1+ cells + ;
: fill-cells ( addr u x -- ) -rot bounds ?do dup i ! cell +loop drop ;
: ctor ( t n -- o ) dup >r dup 1+ cells alloc-small dup ctor-obj-cptr r> cells 1 box fill-cells ;

\ Values: boxed scalars and lean_obj_tag.
T{ 0 box 21 box unbox 1 box scalar? 8 scalar? -> 1 21 true false }T
T{ 5 box obj-tag max-n box unbox -> 5 max-n }T
\ The header holds lean.h's fields; a new object has count 1.
T{ 7 3 40 object-header 32 rshift 65535 and -> 40 }T
T{ 7 2 3 cells alloc-small dup ptr-tag over ptr-other rot rc@ -> 7 2 1 }T
T{ 9 0 2 cells alloc-small dup obj-tag swap cs-sz -> 9 16 }T
\ alloc-small rounds up to cells and counts one heartbeat; alloc-object counts none.
T{ heartbeats@ 0 0 13 alloc-small cs-sz heartbeats@ rot - -> 16 1 }T
T{ heartbeats@ tag-array 0 40 alloc-object cs-sz heartbeats@ rot - -> 0 0 }T
\ Above 4,096 bytes the memory comes from ALLOCATE: m_cs_sz is 0, the heartbeat still counts.
T{ heartbeats@ tag-mpz 0 5000 alloc-small cs-sz heartbeats@ rot - -> 0 1 }T
T{ heartbeats@ 100 + heartbeats! heartbeats@ 5 add-heartbeats heartbeats@ swap - -> 5 }T
\ A freed slot is the next one of its class; another class does not take it.
T{ 0 1 3 cells alloc-small dup free-object 0 1 3 cells alloc-small = -> true }T
T{ 0 1 3 cells alloc-small dup free-object 0 1 5 cells alloc-small = -> false }T
\ Sizes by kind (lean_object_byte_size), with their fixed parts.
: closure-of ( fixed -- o ) tag-closure 0 rot cells /closure + alloc-object ;
: shape! ( arity fixed o -- ) >r 16 lshift or r> closure-shape ! ;
T{ 3 closure-of 4 3 2 pick shape! object-byte-size -> 3 cells /closure + }T
T{ tag-array 0 /array 5 cells + alloc-object 5 over array-m-capacity ! object-byte-size
   -> /array 5 cells + }T
T{ tag-sarray 4 /sarray 12 + alloc-object 3 over sarray-m-capacity ! object-byte-size
   -> /sarray 12 + }T
T{ tag-string 0 /string-object 9 + alloc-object 9 over string-m-capacity ! object-byte-size
   -> /string-object 9 + }T
T{ tag-thunk 0 /thunk alloc-small object-byte-size -> /thunk }T
\ An object of no size-by-kind kind whose m_cs_sz is 0 (allocated big): by its kind too.
T{ tag-mpz 0 /mpz 3 cells + alloc-object 3 over mpz-count ! dup cs-sz swap object-byte-size
   -> 0 /mpz 3 cells + }T
\ inc and dec: scalars are left alone, persistent objects are never counted.
T{ 5 box inc 5 box dec 5 box 3 inc-n -> }T
T{ 0 0 ctor dup inc dup inc dup rc@ swap dup dec dup dec dec -> 3 }T
T{ 0 0 ctor dup 4 inc-n dup rc@ swap dec -> 5 }T
T{ 0 0 ctor dup mark-persistent dup inc dup dec dup dec rc@ -> 0 }T
\ Each word's own answer after one step, so that a free too early or too late shows: a
\ persistent object's header stays as it is, an owned one's count goes 1 2 3 2 1.
T{ 7 0 ctor dup mark-persistent dup @ over inc over @ = swap 5 over inc-n dup inc-ref rc@
   -> true 0 }T
T{ 7 0 ctor dup mark-persistent dup @ over dec over dec-ref swap @ = -> true }T
T{ 7 0 ctor dup inc dup rc@ swap dup inc dup rc@ swap dup dec dup rc@ swap
   dup dec dup rc@ swap ptr-tag -> 2 3 2 1 7 }T
T{ 7 0 ctor dup inc-ref dup rc@ swap dup dec-ref dup rc@ swap ptr-tag -> 2 1 7 }T
\ The last count: the object is freed, and the next one of its size gets its slot.
T{ 0 0 ctor dup dec 0 0 ctor = 0 0 ctor dup dec-ref 0 0 ctor = -> true true }T
T{ 9 box dup inc dup dec dup 3 inc-n -> 9 box }T
\ is-exclusive and IR's isShared: count 1, count 2, persistent.
T{ 0 0 ctor dup is-exclusive over is-shared rot dec -> 1 0 }T
T{ 0 0 ctor dup inc dup is-exclusive over is-shared rot dup dec dec -> 0 1 }T
T{ 0 0 ctor dup mark-persistent dup is-exclusive swap is-shared -> 0 1 }T
T{ 0 0 ctor dup is-persistent swap dup mark-persistent is-persistent -> false true }T
\ dec frees an object and the children that reach 0 with it; a shared child survives, one
\ count fewer, and is freed by its own last dec.
variable freed-slot
: pair ( a b -- o ) 0 2 ctor tuck 1 fld ! tuck 0 fld ! ;
T{ 0 0 ctor dup inc dup 3 box pair dup freed-slot ! dec dup rc@ swap dec -> 1 }T
T{ 0 2 3 cells alloc-small freed-slot @ = -> true }T
\ A chain of a million objects is freed by the worklist, not by recursion.
: chain ( n -- o ) 1 box swap 0 ?do 0 1 ctor tuck 0 fld ! loop ;
T{ 1000000 chain dec -> }T
\ A tree whose leaves are shared by two parents: the worklist frees each leaf once.
: leaves ( -- a b ) 0 0 ctor 0 0 ctor ;
: rs-case6 ( -- i*x ) leaves 2dup inc inc 2dup pair >r pair r> dec dec ;
T{ rs-case6 -> }T
\ The kinds the worklist reaches: closures' fixed arguments, arrays' elements, thunks' and
\ refs' values (0 skipped), tasks' values; scalar arrays and strings have no children.
: shared-leaf ( -- o ) 0 0 ctor dup inc ;
T{ shared-leaf 1 closure-of 2 1 2 pick shape! 2dup closure-arg-cptr ! dec dup rc@ swap dec
   -> 1 }T
: array-of ( x -- o ) tag-array 0 /array cell+ alloc-object tuck array-cptr !
  1 over array-m-size ! 1 over array-m-capacity ! ;
T{ shared-leaf dup array-of dec dup rc@ swap dec -> 1 }T
T{ shared-leaf tag-thunk 0 /thunk alloc-small 2dup thunk-m-value ! 0 over thunk-m-closure !
   dec dup rc@ swap dec -> 1 }T
T{ shared-leaf tag-ref 0 /ref alloc-small 2dup ref-m-value ! dec dup rc@ swap dec -> 1 }T
T{ shared-leaf tag-task 0 /task alloc-small 2dup task-m-value ! 0 over task-m-imp ! dec
   dup rc@ swap dec -> 1 }T
T{ tag-ref 0 /ref alloc-small 0 over ref-m-value ! dec -> }T
\ mark-persistent reaches every kind's children, and a DAG's shared node once.
: rs-case9 ( -- n )
  leaves 2dup inc inc 2dup pair >r pair r> pair dup mark-persistent 0 fld @ 1 fld @ rc@ ;
T{ rs-case9 -> 0 }T
T{ shared-leaf array-of dup mark-persistent array-cptr @ rc@ -> 0 }T
T{ 5 box mark-persistent -> }T
\ A persistent child of a freed parent stays as it was: count 0, its tag (review H4, F1: put
\ on the worklist, it would be freed and its header overwritten by the free list's link).
: persistent-leaf ( -- o ) 7 0 ctor dup mark-persistent ;
T{ persistent-leaf dup 0 1 ctor tuck 0 fld ! dec dup rc@ swap ptr-tag -> 0 7 }T
T{ persistent-leaf dup 0 1 ctor tuck 0 fld ! dup inc dup dec dec dup rc@ swap ptr-tag -> 0 7 }T
\ The worklist link keeps the tag and the fld count (lean.h's m_other, m_tag).
T{ 7 3 4 cells alloc-small 12345 over link! dup link@ over ptr-tag rot ptr-other -> 12345 7 3 }T
\ Malformed sizes: ALLOCATE refuses a size no host has, by THROW, and nothing is counted.
T{ heartbeats@ 0 0 max-n ' alloc-object catch nip nip nip 0<> heartbeats@ rot - -> true 0 }T
\ Interfaces: every public word above keeps the return stack balanced.
T{ 0 0 ctor ' dec rs-checked 0 1 ctor dup ' inc rs-checked dup ' dec rs-checked
   ' dec rs-checked -> }T
\ The free list hands out each freed object once: two frees, two different objects back.
T{ 0 0 cell alloc-small 0 0 cell alloc-small free-object free-object
   0 0 cell alloc-small 0 0 cell alloc-small = -> false }T
\ The host is little-endian, as the loader checks (review L4).
T{ little-endian? -> true }T
\ ---- Branch coverage round (S1c).
\ inc-n on a persistent object (count 0) changes nothing; on a live one adds n.
T{ 0 0 ctor dup mark-persistent dup 5 inc-ref-n rc@ 0 0 ctor dup 4 inc-ref-n dup rc@ swap dup dec dec
   -> 0 5 }T
\ mark-persistent when its stack of pending objects has no room: the abort, and the stack made again.
: no-room-marking ( -- ) marking slab-free 1 cells 0 marking slab-init drop ;
T{ no-room-marking 0 0 ctor dup ' mark-persistent catch nip swap rc@ marking-free marking-init -> -2 1 }T
T{ 0 0 ctor dup mark-persistent rc@ -> 0 }T
\ The same marks on the same objects as the plain walk of lean_mark_persistent, written here
\ by recursion: 200 random graphs of 40 objects, made twice; a node's fields are earlier
\ nodes, scalars, or 0 in a ref; some nodes are marked before the walk, which stops there
\ (their fields keep their counts); then every node's header is compared.
: plain-mark ( x -- ) dup 0= over 1 and or if drop exit then  dup rc@ 0= if drop exit then
  dup @ rc-mask invert and over !
  dup ptr-tag max-ctor-tag > if other-fields else ctor-fields then
  cells bounds ?do i @ recurse cell +loop ;
40 constant #graph   create graph1 #graph cells allot   create graph2 #graph cells allot
variable graph-seed   variable graph
: graph-rnd ( n -- u ) graph-seed @ 1103515245 * 12345 + $7fffffff and dup graph-seed !
  8 rshift swap mod ;
: graph-node ( i -- o ) cells graph @ + @ ;
: field-of ( i -- x ) dup if 4 graph-rnd if graph-rnd graph-node dup inc exit then then drop 9 box ;
: ref-of ( x -- o ) tag-ref 0 /ref alloc-small tuck ref-m-value ! ;
: fixed-of ( x -- o ) 1 closure-of 2 1 2 pick shape! tuck closure-arg-cptr ! ;
: make-node ( i -- o ) 5 graph-rnd
  dup 0 = if drop dup field-of swap field-of 0 2 ctor tuck 1 fld ! tuck 0 fld ! exit then
  dup 1 = if drop field-of array-of exit then
  dup 2 = if drop field-of fixed-of exit then
  3 = if field-of ref-of exit then drop 0 ref-of ;
: make-graph ( seed addr -- ) graph ! graph-seed !
  #graph 0 do i make-node graph @ i cells + ! loop
  #graph 0 do 9 graph-rnd 0= if i graph-node dup @ rc-mask invert and swap ! then loop ;
: header-of ( addr i -- u ) cells + @ @ ;
: same-headers? ( -- flag )
  true #graph 0 do graph1 i header-of graph2 i header-of = and loop ;
: marked# ( -- n ) 0 #graph 0 do graph2 i header-of rc-mask and 0= 1 and + loop ;
: graph-trial ( seed -- flag ) dup graph1 make-graph graph2 make-graph
  graph1 #graph 1- cells + @ plain-mark graph2 #graph 1- cells + @ mark-persistent
  same-headers? ;
: graph-trials ( -- flag n ) true 0 200 0 do i 7919 * 1+ graph-trial rot and swap marked# + loop ;
T{ graph-trials 200 #graph * over > swap 1000 > -> true true true }T
\ A cycle through a ref (made as ST.Ref.set makes one): the walk ends, both marked.
: ref-cycle ( -- o r ) 0 ref-of dup inc dup 0 1 ctor tuck 0 fld ! tuck over ref-m-value ! ;
T{ ref-cycle over mark-persistent rc@ swap rc@ -> 0 0 }T
\ No room half way (room for two): the root and its first two children are marked, the
\ third is not, and the abort is told.
: room-for-two ( -- ) marking slab-free 1 cells 2 marking slab-init drop ;
: three ( -- o ) 0 3 ctor 3 0 do 0 0 ctor over i fld ! loop ;
T{ room-for-two three dup ' mark-persistent catch nip marking-free marking-init
   swap dup rc@ over 0 fld @ rc@ rot dup 1 fld @ rc@ swap 2 fld @ rc@ -> -2 0 0 0 1 }T
\ sharecommon-quick: the object itself (Lean's shareCommon' is a := a), a new reference to
\ the borrowed argument.
T{ 0 0 ctor dup sharecommon-quick 2dup = swap rc@ rot dup dec dec -> true 2 }T
T{ 7 box sharecommon-quick -> 7 box }T
cr .( src/rt/object.fs: all tests passed) cr
bye
