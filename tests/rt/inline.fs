\ Every entry of the runtime's inline table (src/rt/words.fs) against its reference
\ definition: the inline form compiled into a word and the reference run on the same
\ arguments, 64 trials an entry, with the same results. Arguments by the entry's name: random
\ cells, one in four an edge value, for the fixed widths, Bool, Float and boxing; Nats or Ints
\ (scalars at the edges and mpz objects) for Nat's words and the conversions from them; one
\ object for the words that read a header or a shape; fresh objects for the others, checked by
\ hand below. An entry no rule covers fails the run. Then what makes a body safe to compile
\ in place: the refusal of each word that would act on the word around it, and that on Gforth
\ 1.0 COMPILE, itself compiles the body.
include ../support/tester.fs
require ../../src/load/rt.fs
lf-rt order+ lf-rt-private order+
wordlist dup order+ set-current   \ this test's names before the runtime's private ones

variable trial-seed  88172645463325252 trial-seed !
: trial-rnd ( -- u )
  trial-seed @ dup 13 lshift xor dup 7 rshift xor dup 17 lshift xor dup trial-seed ! ;
\ The edges of the widths and of the scalars, and random cells.
create edges 0 , 1 , 2 , -1 , -2 , 63 , 64 , 127 , 128 , 255 , 256 , 32767 , 32768 , 65535 ,
  65536 , max-small , max-small 1+ , int-bias 1- , int-bias , int-bias 2* 1- , int-bias 2* ,
here edges - 1 cells / constant #edges
: trial-cell ( -- u )
  trial-rnd dup 3 and if exit then 2 rshift 0 #edges um/mod drop cells edges + @ ;
\ Nats and Ints, scalars and mpz objects, counted up for every use (some words consume).
create nats 0 box , 7 box , max-small box , 1 box , max-small 1- box , s" 18446744073709551616" cstr-to-nat ,
  s" 1267650600228229401496703205376" cstr-to-nat ,
create ints 0 box , -5 cell-to-int , int-bias negate cell-to-int , s" -18446744073709551617" cstr-to-int ,
  s" 99999999999999999999" cstr-to-int ,
: pick-of ( table n -- x ) trial-rnd 0 rot um/mod drop cells + @ dup inc dup inc ;

\ ---- The rules: an argument maker and a comparison of results, by the entry's name.
: name-is? ( entry addr u -- flag ) rot macro-name compare 0= ;
: starts? ( entry addr u -- flag ) rot macro-name 2over nip min 2swap compare 0= ;
: ends? ( entry addr u -- flag ) rot macro-name dup 3 pick - 0 max /string compare 0= ;
\ The entries checked by hand below: they take objects.
texts-begin
texts+ ctor-get ctor-set ctor-put ctor-get-uint8 ctor-set-uint8 ctor-get-uint64
texts+ ctor-set-uint64 array-get-core array-uget array-fget byte-array-uget closure-get
texts+ closure-set closure-put class-alloc link! array-uget-borrowed array-fget-borrowed
texts-end constant by-hand-names
\ The entries that read one object, by the kind they read.
texts-begin
texts+ is-exclusive is-shared ptr-tag ptr-other rc@ ctor-num-objs name-hash-ptr ctor-obj-cptr
texts+ ctor-fields link@
texts-end constant ctor-reads
texts-begin
texts+ closure-arity closure-num-fixed closure-arg-cptr closure-fun@ closure-missing
texts-end constant closure-reads
texts-begin texts+ array-size array-get-size array-cptr
texts-end constant array-reads
texts-begin texts+ sarray-size sarray-cptr string-cptr string-size
texts-end constant sarray-reads
\ The entries that only compute with cells, besides the fixed widths and Float.
texts-begin texts+ box unbox scalar? both-small? unbox2 page-of size-offset size-class
texts-end constant cell-names
: listed? ( entry table -- flag ) ['] name-is? swap texts-find 0<> ;
: object-entry? ( entry -- flag ) by-hand-names listed? ;
: cell-entry? ( entry -- flag )
  dup s" uint" starts? over s" int8" starts? or over s" int16" starts? or
  over s" int32" starts? or over s" int64" starts? or over s" usize" starts? or
  over s" isize" starts? or over s" bool-to-" starts? or over s" float" starts? or
  swap cell-names listed? or ;
\ One object of each kind, made once: the reads change none.
0 value a-ctor  0 value a-closure  0 value an-array  0 value an-sarray
: ctor-maker ( -- o ) a-ctor ;   : closure-maker ( -- o ) a-closure ;
: array-maker ( -- o ) an-array ;   : sarray-maker ( -- o ) an-sarray ;
: object-rule ( entry -- entry maker | entry 0 )
  dup ctor-reads listed? if ['] ctor-maker exit then
  dup closure-reads listed? if ['] closure-maker exit then
  dup array-reads listed? if ['] array-maker exit then
  dup sarray-reads listed? if ['] sarray-maker exit then 0 ;
\ The argument maker xt ( -- x ) and the equality xt ( x y -- flag ) of an entry, or 0 0.
: nat-maker ( -- x ) nats 7 pick-of ;
: int-maker ( -- x ) ints 5 pick-of ;
: rule ( entry -- maker equal | 0 0 )
  object-rule ?dup if nip ['] = exit then
  dup s" -of-int" ends? if drop ['] int-maker ['] = exit then
  dup s" -of-nat" ends? over s" -of-nat-mk" ends? or if drop ['] nat-maker ['] = exit then
  dup s" -to-nat" ends? if drop ['] trial-cell ['] nat-eq exit then
  dup s" -to-int" ends? if drop ['] trial-cell ['] int-eq exit then
  dup s" nat-add" name-is? over s" nat-sub" name-is? or if drop ['] nat-maker ['] nat-eq exit then
  dup s" nat-" starts? if drop ['] nat-maker ['] = exit then
  cell-entry? if ['] trial-cell ['] = else 0 0 then ;

\ ---- The two forms of an entry: the reference from lf-rt, the inline form compiled.
create text 160 chars allot
: text+ ( n addr u -- n' ) rot 2dup + >r chars text + swap move r> ;
: inline-xt ( entry -- xt )
  >r 0 s" :noname " text+ r> macro-name text+ s"  ;" text+ text swap
  lf-rt-inline order+ evaluate order- ;
: reference-xt ( entry -- xt ) macro-name 2dup lf-rt search-wordlist if nip nip exit then
  lf-rt-private search-wordlist 0= abort" no reference" ;

\ ---- One trial: the same arguments to both forms, the results compared one by one.
create args 8 cells allot   create res1 8 cells allot   create res2 8 cells allot
variable maker   variable equal   variable ins   variable outs   variable bad
: make-args ( -- ) ins @ 0 ?do maker @ execute args i cells + ! loop ;
: push-args ( -- i*x ) ins @ 0 ?do args i cells + @ loop ;
: keep ( j*x buf -- ) outs @ 0 ?do tuck outs @ 1- i - cells + ! loop drop ;
: run-into ( xt buf -- ) >r >r push-args r> execute r> keep ;
: agree? ( -- flag )
  true outs @ 0 ?do res1 i cells + @ res2 i cells + @ equal @ execute and loop ;
: trial ( ref inl -- ) make-args swap res1 run-into res2 run-into agree? 0= 1 and bad +! ;
: entry-check ( entry -- )
  dup rule over 0= if 2drop ." no generator for " macro-name type cr 1 bad +! exit then
  equal ! maker ! dup macro-arity outs ! ins ! dup reference-xt swap inline-xt
  64 0 do 2dup trial loop 2drop ;

\ ---- The object entries by hand: fresh objects for each form, counts and fields compared.
: obj ( -- o ) 0 2 0 alloc-ctor dup 0 1 box ctor-set dup 1 2 box ctor-set dup inc ;
: obj-same? ( o1 o2 -- flag ) 2dup rc@ swap rc@ = >r 2dup 0 ctor-get swap 0 ctor-get = >r
  1 ctor-get swap 1 ctor-get = r> and r> and ;
: by-hand ( -- flag )
  obj dup 1 ctor-get swap 1 [ lf-rt-inline order+ ] ctor-get [ order- ] =
  obj obj 2dup 0 9 box ctor-set 0 9 box [ lf-rt-inline order+ ] ctor-set [ order- ] obj-same?
  and obj obj 2dup 8 box swap 1 ctor-put 8 box swap 1
  [ lf-rt-inline order+ ] ctor-put [ order- ] obj-same? and ;
\ A slot of a class, two at once: both of its page; a worklist link that keeps the tag.
: by-hand-memory ( -- flag )
  24 size-class dup class-alloc swap [ lf-rt-inline order+ ] class-alloc [ order- ]
  2dup <> >r page-of @ swap page-of @ over = swap 24 = and r> and
  obj obj {: a b :} b a link! b b [ lf-rt-inline order+ ] link! [ order- ] 
  a link@ b = b link@ b = and a ptr-tag b ptr-tag = and and ;

: arr ( -- a ) mk-empty-array obj array-push 5 box array-push ;
: bytes2 ( -- b ) 0 box mk-empty-byte-array 7 byte-array-push 9 byte-array-push ;
: clo ( -- c ) ['] dup 3 2 alloc-closure dup 0 obj closure-set dup 1 4 box closure-set ;
: scal ( -- o ) 0 0 16 alloc-ctor dup 0 200 ctor-set-uint8 dup 8 -7 ctor-set-uint64 ;
: by-hand-arrays ( -- flag )
  arr dup 1 array-get-core swap 1 [ lf-rt-inline order+ ] array-get-core [ order- ] =
  arr dup 0 array-uget rc@ swap drop arr 0 [ lf-rt-inline order+ ] array-uget [ order- ] rc@
  = and arr 0 box array-fget rc@ arr 0 box [ lf-rt-inline order+ ] array-fget [ order- ] rc@
  = and arr dup 1 array-uget-borrowed swap 1 [ lf-rt-inline order+ ] array-uget-borrowed [ order- ] = and
  arr dup 0 array-get-core rc@ over 0 box [ lf-rt-inline order+ ] array-fget-borrowed [ order- ]
  rc@ = nip and
  bytes2 dup 1 byte-array-uget swap 1 [ lf-rt-inline order+ ] byte-array-uget [ order- ] = and ;
: by-hand-fields ( -- flag )
  clo dup 1 closure-get swap 1 [ lf-rt-inline order+ ] closure-get [ order- ] =
  clo dup 1 6 box closure-set 1 closure-get clo dup 1 6 box
  [ lf-rt-inline order+ ] closure-set [ order- ] 1 closure-get = and
  5 box clo dup >r 1 closure-put r> 1 closure-get 5 box clo dup >r 1
  [ lf-rt-inline order+ ] closure-put [ order- ] r> 1 closure-get = and
  scal dup 0 ctor-get-uint8 swap 0 [ lf-rt-inline order+ ] ctor-get-uint8 [ order- ] = and
  scal dup 8 ctor-get-uint64 swap 8 [ lf-rt-inline order+ ] ctor-get-uint64 [ order- ] = and ;
: by-hand-sets ( -- flag )
  scal dup 1 5 ctor-set-uint8 1 ctor-get-uint8 scal dup 1 5
  [ lf-rt-inline order+ ] ctor-set-uint8 [ order- ] 1 ctor-get-uint8 =
  scal dup 8 99 ctor-set-uint64 8 ctor-get-uint64 scal dup 8 99
  [ lf-rt-inline order+ ] ctor-set-uint64 [ order- ] 8 ctor-get-uint64 = and ;

: all-entries ( -- n )
  0 rt-macros begin ?dup while dup object-entry? 0= if dup entry-check then swap 1+ swap
  macro-next repeat ;
1 2 8 alloc-ctor to a-ctor  a-ctor 16 77 ctor-set-uint64  a-ctor 0 5 box ctor-set  a-ctor 1 6 box ctor-set
clo to a-closure  arr to an-array  bytes2 to an-sarray
T{ all-entries 0> bad @ -> true 0 }T
T{ by-hand by-hand-memory -> true true }T
T{ by-hand-arrays by-hand-fields by-hand-sets -> true true true }T
\ An inline use compiles the code macro: resolved, whatever the search order where it is
\ used (review M2): a word list of other and, +, rshift, unbox and both-small? first.
wordlist constant hostile
get-current hostile set-current
: and ( a b -- c ) 2drop 0 ;  : + ( a b -- c ) 2drop 0 ;  : rshift ( a n -- b ) 2drop 0 ;
: unbox ( x -- n ) drop 0 ;  : both-small? ( x y -- x y flag ) false ;
set-current
: hostile-uses ( -- a b c d )
  [ hostile >order lf-rt-inline order+ ] 200 100 uint8-add 7 box 8 box nat-add
  5 box unbox 3 box 4 box nat-dec-lt [ order- previous ] ;
T{ hostile-uses -> 44 15 box 5 1 }T
\ A body that would act on the word it is compiled into is refused, each way it could.
: refused ( i*x xt -- code ) catch >r depth 0 ?do drop loop r> ;
T{ s" macro: zz-1 ( x -- x ) dup if exit then ;macro" ' evaluate refused -> rt-macro-unsafe }T
T{ s" macro: zz-2 ( x y -- y x ) >r ;macro" ' evaluate refused -> rt-macro-unsafe }T
T{ s" macro: zz-3 ( -- x ) r@ ;macro" ' evaluate refused -> rt-macro-unsafe }T
T{ s" macro: zz-4 ( -- n ) i ;macro" ' evaluate refused -> rt-macro-unsafe }T
T{ s" macro: zz-5 ( x -- x ) {: x :} x ;macro" ' evaluate refused -> rt-macro-unsafe }T
T{ s" macro: zz-6 ( -- ) recurse ;macro" ' evaluate refused -> rt-macro-unsafe }T
T{ s" macro: zz-7 ( x -- ) ; ;macro" ' evaluate refused -> rt-macro-unsafe }T
\ In capitals too, as Gforth finds names (review of tr-speed, L1), and the rarer four.
T{ s" macro: zz-9 ( x -- x ) DUP IF EXIT THEN ;macro" ' evaluate refused -> rt-macro-unsafe }T
T{ s" macro: zz-10 ( x -- x ) >R R> ;macro" ' evaluate refused -> rt-macro-unsafe }T
T{ s" macro: zz-11 ( -- n ) k ;macro" ' evaluate refused -> rt-macro-unsafe }T
T{ s" macro: zz-12 ( -- n ) i' ;macro" ' evaluate refused -> rt-macro-unsafe }T
T{ s" macro: zz-13 ( x n -- ) n>r ;macro" ' evaluate refused -> rt-macro-unsafe }T
T{ s" macro: zz-14 ( -- x n ) nr> ;macro" ' evaluate refused -> rt-macro-unsafe }T
\ COMPILE, compiles a body in place on Gforth 1.0 (one cell more than an empty word, and no
\ call: the word it meets is not entered), and its xt still runs it.
T{ 7 ' box execute 7 :noname box ; execute -> 15 15 }T
[defined] opt: [if]
macro: zz-depth ( -- n ) rp@ ;macro
: zz-around ( -- n n ) rp@ zz-depth ;
T{ zz-around = -> true }T
[then]
cr .( src/rt: every inline form agrees with its reference) cr
bye
