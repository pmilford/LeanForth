\ Every entry of the runtime's inline table (src/rt/words.fs) against its reference
\ definition: the inline form compiled into a word and the reference run on the same random
\ arguments, 64 trials an entry, with the same results. Arguments by the entry's name: random
\ cells for the fixed widths, Bool, Float and boxing; Nats or Ints (scalars and mpz objects)
\ for Nat's words and the conversions from them; fresh objects for the counts and fields,
\ checked by hand below. An entry no rule covers fails the run.
include ../support/tester.fs
require ../../src/rt/float.fs
require ../../src/rt/array.fs
require ../../src/rt/ctor.fs
require ../../src/rt/closure.fs
lf-rt-private order+

variable trial-seed  88172645463325252 trial-seed !
: trial-rnd ( -- u )
  trial-seed @ dup 13 lshift xor dup 7 rshift xor dup 17 lshift xor dup trial-seed ! ;
\ Nats and Ints, scalars and mpz objects, counted up for every use (some words consume).
create nats 0 box , 7 box , max-small box , s" 18446744073709551616" cstr-to-nat ,
  s" 1267650600228229401496703205376" cstr-to-nat ,
create ints 0 box , -5 cell-to-int , int-bias negate cell-to-int , s" -18446744073709551617" cstr-to-int ,
  s" 99999999999999999999" cstr-to-int ,
: pick-of ( table -- x ) trial-rnd 5 umod cells + @ dup inc dup inc ;

\ ---- The rules: an argument maker and a comparison of results, by the entry's name.
: name-is? ( entry addr u -- flag ) rot macro-name compare 0= ;
: starts? ( entry addr u -- flag ) rot macro-name 2over nip min 2swap compare 0= ;
: ends? ( entry addr u -- flag ) rot macro-name dup 3 pick - 0 max /string compare 0= ;
: object-entry? ( entry -- flag )
  dup s" inc" name-is? over s" dec" name-is? or over s" inc-n" name-is? or
  over s" is-exclusive" name-is? or over s" is-shared" name-is? or
  over s" ctor-get" name-is? or over s" ctor-set" name-is? or over s" ptr-tag" name-is? or
  over s" ptr-other" name-is? or over s" rc@" name-is? or over s" obj-tag" name-is? or
  swap s" ctor-num-objs" name-is? or ;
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

: all-entries ( -- n )
  0 rt-macros begin ?dup while dup object-entry? 0= if dup entry-check then swap 1+ swap
  macro-next repeat ;
T{ all-entries 0> bad @ -> true 0 }T
T{ by-hand by-hand-reads -> true true }T
cr .( src/rt: every inline form agrees with its reference) cr
bye
