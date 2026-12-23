\ Every entry of the runtime's inline table (src/rt/words.fs) against its reference
\ definition: the inline form compiled into a word and the reference run on the same random
\ arguments, 64 trials an entry, with the same results. Arguments by the entry's name: random
\ cells for the fixed widths, Bool, Float and boxing; Nats or Ints (scalars and mpz objects)
\ for Nat's words and the conversions from them; fresh objects for the counts and fields,
\ checked by hand below. An entry no rule covers fails the run.
include ../support/tester.fs
require ../../src/load/rt.fs
lf-rt order+ lf-rt-private order+
wordlist dup order+ set-current   \ this test's names before the runtime's private ones

variable trial-seed  88172645463325252 trial-seed !
: trial-rnd ( -- u )
  trial-seed @ dup 13 lshift xor dup 7 rshift xor dup 17 lshift xor dup trial-seed ! ;
\ Nats and Ints, scalars and mpz objects, counted up for every use (some words consume).
create nats 0 box , 7 box , max-small box , s" 18446744073709551616" cstr-to-nat ,
  s" 1267650600228229401496703205376" cstr-to-nat ,
create ints 0 box , -5 cell-to-int , int-bias negate cell-to-int , s" -18446744073709551617" cstr-to-int ,
  s" 99999999999999999999" cstr-to-int ,
: pick-of ( table -- x ) trial-rnd 0 5 um/mod drop cells + @ dup inc dup inc ;

\ ---- The rules: an argument maker and a comparison of results, by the entry's name.
: name-is? ( entry addr u -- flag ) rot macro-name compare 0= ;
: starts? ( entry addr u -- flag ) rot macro-name 2over nip min 2swap compare 0= ;
: ends? ( entry addr u -- flag ) rot macro-name dup 3 pick - 0 max /string compare 0= ;
\ The entries checked by hand below: they take objects.
texts-begin
texts+ inc dec inc-n is-exclusive is-shared ctor-get ctor-set ptr-tag ptr-other rc@ obj-tag
texts+ ctor-num-objs ctor-get-uint8 ctor-set-uint8 ctor-get-uint64 ctor-set-uint64
texts+ array-size array-get-size array-get-core array-uget array-fget sarray-size
texts+ byte-array-uget closure-get closure-set closure-fun@
texts-end constant by-hand-names
: object-entry? ( entry -- flag ) ['] name-is? by-hand-names texts-find 0<> ;
: cell-entry? ( entry -- flag )
  dup s" uint" starts? over s" int8" starts? or over s" int16" starts? or
  over s" int32" starts? or over s" int64" starts? or over s" usize" starts? or
  over s" isize" starts? or over s" bool-to-" starts? or over s" float" starts? or
  over s" box" name-is? or over s" unbox" name-is? or swap s" scalar?" name-is? or ;
\ The argument maker xt ( -- x ) and the equality xt ( x y -- flag ) of an entry, or 0 0.
: nat-maker ( -- x ) nats pick-of ;
: int-maker ( -- x ) ints pick-of ;
: rule ( entry -- maker equal | 0 0 )
  dup s" -of-int" ends? if drop ['] int-maker ['] = exit then
  dup s" -of-nat" ends? over s" -of-nat-mk" ends? or if drop ['] nat-maker ['] = exit then
  dup s" -to-nat" ends? if drop ['] trial-rnd ['] nat-eq exit then
  dup s" -to-int" ends? if drop ['] trial-rnd ['] int-eq exit then
  dup s" nat-add" name-is? over s" nat-sub" name-is? or if drop ['] nat-maker ['] nat-eq exit then
  dup s" nat-" starts? if drop ['] nat-maker ['] = exit then
  cell-entry? if ['] trial-rnd ['] = else 0 0 then ;

\ ---- The two forms of an entry: the reference from lf-rt, the inline form compiled.
create text 160 chars allot
: text+ ( n addr u -- n' ) rot 2dup + >r chars text + swap move r> ;
: inline-xt ( entry -- xt )
  >r 0 s" :noname " text+ r> macro-name text+ s"  ;" text+ text swap
  lf-rt-inline order+ evaluate order- ;
: reference-xt ( entry -- xt ) macro-name lf-rt search-wordlist 0= abort" no reference" ;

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
  obj obj 2dup inc [ lf-rt-inline order+ ] inc [ order- ] obj-same?
  obj obj 2dup dec [ lf-rt-inline order+ ] dec [ order- ] obj-same? and
  obj obj 2dup 3 inc-n 3 [ lf-rt-inline order+ ] inc-n [ order- ] obj-same? and
  obj dup is-exclusive swap [ lf-rt-inline order+ ] is-exclusive [ order- ] = and
  obj dup is-shared swap [ lf-rt-inline order+ ] is-shared [ order- ] = and
  obj dup 1 ctor-get swap 1 [ lf-rt-inline order+ ] ctor-get [ order- ] = and
  obj obj 2dup 0 9 box ctor-set 0 9 box [ lf-rt-inline order+ ] ctor-set [ order- ] obj-same?
  and ;
: by-hand-reads ( -- flag )
  obj dup ptr-tag swap [ lf-rt-inline order+ ] ptr-tag [ order- ] =
  obj dup ptr-other swap [ lf-rt-inline order+ ] ptr-other [ order- ] = and
  obj dup rc@ swap [ lf-rt-inline order+ ] rc@ [ order- ] = and
  obj dup obj-tag swap [ lf-rt-inline order+ ] obj-tag [ order- ] = and
  obj dup ctor-num-objs swap [ lf-rt-inline order+ ] ctor-num-objs [ order- ] = and ;

: arr ( -- a ) mk-empty-array obj array-push 5 box array-push ;
: bytes2 ( -- b ) 0 box mk-empty-byte-array 7 byte-array-push 9 byte-array-push ;
: clo ( -- c ) ['] dup 3 2 alloc-closure dup 0 obj closure-set dup 1 4 box closure-set ;
: scal ( -- o ) 0 0 16 alloc-ctor dup 0 200 ctor-set-uint8 dup 8 -7 ctor-set-uint64 ;
: by-hand-arrays ( -- flag )
  arr dup array-size swap [ lf-rt-inline order+ ] array-size [ order- ] =
  arr dup array-get-size swap [ lf-rt-inline order+ ] array-get-size [ order- ] = and
  arr dup 1 array-get-core swap 1 [ lf-rt-inline order+ ] array-get-core [ order- ] = and
  arr dup 0 array-uget rc@ swap drop arr 0 [ lf-rt-inline order+ ] array-uget [ order- ] rc@
  = and arr 0 box array-fget rc@ arr 0 box [ lf-rt-inline order+ ] array-fget [ order- ] rc@
  = and bytes2 dup sarray-size swap [ lf-rt-inline order+ ] sarray-size [ order- ] = and
  bytes2 dup 1 byte-array-uget swap 1 [ lf-rt-inline order+ ] byte-array-uget [ order- ] = and ;
: by-hand-fields ( -- flag )
  clo dup 1 closure-get swap 1 [ lf-rt-inline order+ ] closure-get [ order- ] =
  clo dup closure-fun@ swap [ lf-rt-inline order+ ] closure-fun@ [ order- ] = and
  clo dup 1 6 box closure-set 1 closure-get clo dup 1 6 box
  [ lf-rt-inline order+ ] closure-set [ order- ] 1 closure-get = and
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
T{ all-entries 0> bad @ -> true 0 }T
T{ by-hand by-hand-reads -> true true }T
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
cr .( src/rt: every inline form agrees with its reference) cr
bye
