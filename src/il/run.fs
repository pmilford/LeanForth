\ bin/leanforth run: a Lean function from a seed, compiled to Forth and
\ run on arguments from the command line, its result printed as Lean's
\ #eval prints it (docs/user/RUN.md). The entry of the command
\ (scripts/leanforth-run.sh loads the runtime word set first, then this
\ file, and calls il-run-main). Untrusted: a run is a program run, never
\ evidence for a proof.
\
\   run [--seed FILE]... [--no-init] [--stats] [--verbose] NAME ARG...
\
\ The seeds are loaded in the order given (docs/development/SEED.md). The
\ function's Lean signature is its Y record: its argument and result
\ types are among Nat Int Bool String Char UInt8 UInt16 UInt32 UInt64
\ USize Unit and List, Array, Option and Prod of them; a type argument
\ (`type`) is passed erased, with no ARG. An ARG is written as Lean
\ writes the value (`[1, 2]`, `#[1]`, `some 3`, `(1, true)`, `'a'`),
\ but a String at the top is its own text, unquoted. Exit status: 0 the
\ result printed (or, with no NAME, the seeds loaded), 2 a type or value
\ run cannot read or print, 3 a resource limit (the heap, the
\ dictionary), 4 a malformed command line, seed or ARG, or a NAME with no
\ signature, 5 the run THROWs (a runtime word not written yet, a panic).
\
\ Example (docs/user/RUN.md):
\   bin/leanforth run --seed tests/il/fixtures/ex.seed sumTo 10   \ prints 55
\
\ State: a run record for the one run of a process.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/module.fs
require ../lib/outcome.fs
require ../lib/bytes.fs
require ../lib/fields.fs
require ../lib/decimal.fs
require ../lib/xt-table.fs
require ./il.fs
require ./decls.fs
require ./load.fs

lf-il-private module-open
rt: r-tag obj-tag        rt: r-get ctor-get           rt: r-alloc alloc-ctor
rt: r-set ctor-set       rt: r-string mk-string-unchecked
rt: r-cstr string-cstr   rt: r-ssize string-size      rt: r-asize array-get-size
rt: r-aget array-fget    rt: r-anew mk-empty-array-with-capacity
rt: r-apush array-push   rt: r-dec dec
rt: r-box64 box-uint64   rt: r-unbox64 unbox-uint64   rt: r-boxsz box-usize
rt: r-unboxsz unbox-usize
rt: r-box box   rt: r-unbox unbox   rt: r-scalar? scalar?
-1 1 rshift constant small-max   \ LEAN_MAX_SMALL_NAT
-4340 constant run-throw-base
\ THROW the exit status n of a run that cannot go on, with a message.
: run-fail ( c-addr u n -- ) >r ." leanforth run: " type cr run-throw-base r> - throw ;
: bad-arg ( -- ) s" an argument does not fit its type" 4 run-fail ;

\ ---- types: the prefix-notation text of a Y record
create lean-types s" Nat" counted, s" Int" counted, s" Bool" counted, s" String" counted,
  s" Char" counted, s" UInt8" counted, s" UInt16" counted, s" UInt32" counted,
  s" UInt64" counted, s" USize" counted, s" Float" counted, s" Unit" counted,
  s" List" counted, s" Array" counted, s" Option" counted, s" IO" counted, s" Prod" counted,
  s" type" counted, 0 c, align
0 constant t-nat  1 constant t-int  2 constant t-bool  3 constant t-string  4 constant t-char
5 constant t-u8  6 constant t-u16  7 constant t-u32  8 constant t-u64  9 constant t-usize
10 constant t-float  11 constant t-unit  12 constant t-list  13 constant t-array  14 constant t-option  15 constant t-io
16 constant t-prod  17 constant t-type  18 constant /types
\ A type's kind and the text of its first argument type.
: ty-kind ( t u -- k ) field-next 2swap 2drop lean-types counted-index 0= if t-float then ;
: ty-arg ( t u -- t' u' ) field-next 2drop ;
: ty-arity ( k -- n ) dup t-prod = if drop 2 exit then t-list t-io 1+ within 1 and ;
\ The text after one whole type.
: ty-skip ( t u -- t' u' ) 2dup ty-kind ty-arity >r ty-arg r> 0 ?do recurse loop ;
\ The types passed raw (not boxed) as a function's own argument or result.
: raw? ( k -- flag ) dup t-bool = over t-char = or swap t-u8 t-usize 1+ within or ;

\ ---- arguments: an item of a list, an array or a pair, split at a comma at depth 0
: trim ( c-addr u -- c-addr' u' )
  begin dup while over c@ bl = while 1 /string repeat then
  begin dup while 2dup + 1- c@ bl = while 1- repeat then ;
: depth+ ( d c -- d' ) dup [char] [ = over [char] ( = or if drop 1+ exit then
  dup [char] ] = swap [char] ) = or if 1- then ;
\ The index of the first comma at depth 0, or u.
: comma-at {: a u -- k :}
  0 u 0 ?do a i + c@ dup [char] , = 2 pick 0= and if 2drop i unloop exit then depth+ loop drop u ;
\ The text before that comma, and the rest after it.
: item-next ( c-addr u -- rest-addr rest-u item-addr item-u )
  2dup comma-at {: a u k :} a k + u k - dup if 1 /string then a k ;
\ The inside of text that starts with open and ends with the character close.
: enclosed {: a u o ou close -- a' u' :}
  u ou < if bad-arg then a ou o ou compare if bad-arg then
  u ou = if bad-arg then a u + 1- c@ close <> if bad-arg then a ou + u ou - 1- trim ;
: strip ( c-addr u -- c-addr' u' )
  trim dup if over c@ [char] ( = if s" (" [char] ) enclosed then then ;

defer parse ( c-addr u t tu -- x )   \ the value, boxed
: digits ( c-addr u -- u ) trim field-number 0= if bad-arg then ;
: below ( u max -- u ) over u< if bad-arg then ;
: ctor2 ( a b tag -- o ) 2 0 r-alloc dup >r 1 rot r-set r@ 0 rot r-set r> ;
: some ( x -- o ) 1 1 0 r-alloc tuck 0 rot r-set ;
: p-nat ( c-addr u t tu -- x ) 2drop digits small-max below r-box ;
: p-int ( c-addr u t tu -- x ) 2drop trim over c@ [char] - = dup >r if 1 /string then
  digits 1 31 lshift below r> if negate then r-box ;
: p-bool ( c-addr u t tu -- x ) 2drop trim 2dup s" true" compare 0= if 2drop 1 r-box exit then
  s" false" compare if bad-arg then 0 r-box ;
: text>string ( c-addr u -- s ) 2dup utf8-count r-string ;
: p-string ( c-addr u t tu -- x ) 2drop trim s\" \"" [char] " enclosed text>string ;
: p-char ( c-addr u t tu -- x ) 2drop trim s" '" [char] ' enclosed
  2dup utf8-length tuck <> over 0= or if bad-arg then utf8-decode r-box ;
: p-u8 ( c-addr u t tu -- x ) 2drop digits 255 below r-box ;
: p-u16 ( c-addr u t tu -- x ) 2drop digits 65535 below r-box ;
: p-u32 ( c-addr u t tu -- x ) 2drop digits 1 32 lshift 1- below r-box ;
: p-u64 ( c-addr u t tu -- x ) 2drop digits r-box64 ;
: p-usize ( c-addr u t tu -- x ) 2drop digits r-boxsz ;
: p-unit ( c-addr u t tu -- x ) 2drop trim s" ()" compare if bad-arg then 0 r-box ;
: p-items {: a u t tu -- list :}
  a u trim nip 0= if 0 r-box exit then
  a u item-next {: ra ru ia iu :} ia iu t tu parse ra ru t tu recurse 1 ctor2 ;
: p-list ( c-addr u t tu -- x ) ty-arg 2>r trim s" [" [char] ] enclosed 2r> p-items ;
: push-items ( arr c-addr u t tu -- arr )
  2>r begin trim dup while item-next 2r@ parse >r rot r> r-apush -rot repeat 2drop 2r> 2drop ;
: p-array ( c-addr u t tu -- x )
  ty-arg 2>r trim s" #[" [char] ] enclosed 0 r-box r-anew -rot 2r> push-items ;
: p-option ( c-addr u t tu -- x )
  ty-arg 2>r trim 2dup s" none" compare 0= if 2drop 2r> 2drop 0 r-box exit then
  2dup s" some " string-prefix? 0= if bad-arg then 5 /string strip 2r> parse some ;
: p-prod ( c-addr u t tu -- x )
  ty-arg 2>r strip item-next 2r@ parse -rot 2r> ty-skip parse 0 ctor2 ;
: p-other ( c-addr u t tu -- x ) 2drop 2drop s" a type run cannot read" 2 run-fail ;
/types ' p-other xt-table: parsers
' p-nat t-nat parsers xt-table!  ' p-int t-int parsers xt-table!  ' p-bool t-bool parsers xt-table!
' p-string t-string parsers xt-table!  ' p-char t-char parsers xt-table!
' p-u8 t-u8 parsers xt-table!  ' p-u16 t-u16 parsers xt-table!  ' p-u32 t-u32 parsers xt-table!
' p-u64 t-u64 parsers xt-table!  ' p-usize t-usize parsers xt-table!
' p-unit t-unit parsers xt-table!  ' p-list t-list parsers xt-table!
' p-array t-array parsers xt-table!  ' p-option t-option parsers xt-table!
' p-prod t-prod parsers xt-table!
:noname ( c-addr u t tu -- x ) 2dup ty-kind parsers xt-table@ execute ; is parse
\ A boxed value as a function takes or gives it, and back.
: unboxed ( x k -- x' ) dup t-u64 = if drop r-unbox64 exit then
  dup t-usize = if drop r-unboxsz exit then raw? if r-unbox then ;
: boxed ( x k -- x' ) dup t-u64 = if drop r-box64 exit then
  dup t-usize = if drop r-boxsz exit then raw? if r-box then ;
\ A function's own argument: a String is its text, unquoted.
: argument ( c-addr u t tu -- x )
  2dup ty-kind dup t-string = if drop 2drop text>string exit then >r parse r> unboxed ;

\ ---- printing, as Lean's Repr at precedence prec (0, or true: an argument)
defer show ( x t tu prec -- )    \ x boxed
: .u ( u -- ) 0 <# #s #> type ;
: s-nat ( x t tu prec -- ) 2drop drop dup r-scalar? 0= if s" a Nat beyond a cell" 2 run-fail then
  r-unbox .u ;
: .hex2 ( c -- ) pad hex-byte! pad 2 type ;
: escape? ( c q -- flag ) over = swap dup [char] " = swap [char] \ = or or ;
: escaped ( c q -- )
  over swap escape? if [char] \ emit emit exit then
  dup 10 = if drop ." \n" exit then dup 9 = if drop ." \t" exit then
  dup bl < over 127 = or if ." \x" .hex2 exit then emit ;
: .quoted ( c-addr u q -- ) dup emit -rot bounds ?do i c@ over escaped loop emit ;
: s-string ( x t tu prec -- ) 2drop drop dup r-cstr swap r-ssize 1- [char] " .quoted ;
: s-char ( x t tu prec -- ) 2drop drop r-unbox pad utf8-put pad swap [char] ' .quoted ;
: s-int ( x t tu prec -- ) nip nip swap 2/ dup 0< rot and if ." (" 0 .r ." )" else 0 .r then ;
: s-bool ( x t tu prec -- ) 2drop drop r-unbox if ." true" else ." false" then ;
: s-uint ( x t tu prec -- ) 2drop drop r-unbox .u ;
: s-u64 ( x t tu prec -- ) 2drop drop r-unbox64 .u ;
: s-usize ( x t tu prec -- ) 2drop drop r-unboxsz .u ;
: s-unit ( x t tu prec -- ) 2drop 2drop ." ()" ;
: comma ( n -- ) if ." , " then ;
: s-items {: x et etu -- :}
  0 x begin dup r-tag while over comma dup 0 r-get et etu 0 show 1 r-get swap 1+ swap repeat 2drop ;
: s-list ( x t tu prec -- ) drop ty-arg ." [" s-items ." ]" ;
: s-array ( x t tu prec -- ) drop ty-arg {: x et etu :}
  ." #[" x r-asize r-unbox 0 ?do i comma x i r-box r-aget dup et etu 0 show r-dec loop ." ]" ;
: s-option {: x t tu prec -- :} x r-tag 0= if ." none" exit then
  prec if ." (" then ." some " x 0 r-get t tu ty-arg true show prec if ." )" then ;
\ A pair's fields; a pair whose second type is a pair again goes on, as (a, b, c).
: s-fields ( x t tu -- )
  ty-arg {: x at atu :} x 0 r-get at atu 0 show ." , " x 1 r-get at atu ty-skip
  2dup ty-kind t-prod = if recurse exit then 0 show ;
: s-prod ( x t tu prec -- ) drop ." (" s-fields ." )" ;
: s-other ( x t tu prec -- ) 2drop 2drop s" a type run cannot print" 2 run-fail ;
/types ' s-other xt-table: showers
' s-nat t-nat showers xt-table!  ' s-int t-int showers xt-table!  ' s-bool t-bool showers xt-table!
' s-string t-string showers xt-table!  ' s-char t-char showers xt-table!
' s-uint t-u8 showers xt-table!  ' s-uint t-u16 showers xt-table!  ' s-uint t-u32 showers xt-table!
' s-u64 t-u64 showers xt-table!  ' s-usize t-usize showers xt-table!
' s-unit t-unit showers xt-table!  ' s-list t-list showers xt-table!
' s-array t-array showers xt-table!  ' s-option t-option showers xt-table!
' s-prod t-prod showers xt-table!
:noname ( x t tu prec -- ) >r 2dup ty-kind showers xt-table@ r> swap execute ; is show

\ ---- the command line
begin-structure /run
  field: rn-ld  field: rn-init  field: rn-stats  field: rn-seeds
end-structure
: usage ( -- ) s" usage: run [--seed FILE]... [--no-init] [--stats] [--verbose] NAME ARG..." 4 run-fail ;
: command-arg ( -- c-addr u ) next-arg dup 0= if usage then ;
: load-one ( rn c-addr u -- rn )
  2 pick rn-init @ 3 pick rn-ld @ load-seed dup ok? if drop 1 over rn-seeds +! exit then
  dup outcome-full = if drop s" no room for the seed" 3 run-fail then
  drop s" a seed file that cannot be read or is malformed" 4 run-fail ;
: option ( rn c-addr u -- rn flag )
  2dup s" --seed" compare 0= if 2drop command-arg load-one true exit then
  2dup s" --no-init" compare 0= if 2drop false over rn-init ! true exit then
  2dup s" --stats" compare 0= if 2drop true over rn-stats ! true exit then
  2dup s" --verbose" compare 0= if 2drop dup rn-ld @ load-verbose true exit then 2drop false ;
: .stats ( rn -- ) rn-ld @ dup load-emitter emit-stats ." bodies " 3 roll .u ."  statements "
  rot .u ."  largest frame " swap .u ."  control-flow depth " .u cr
  load-inits ." initialised " swap .u ."  failed " .u cr
  rt-missing ." runtime words missing " swap .u ."  uses " .u cr ;
\ The signature of NAME: its record and the types after the count.
: signature ( c-addr u -- info sig-addr sig-u )
  2dup info-find ?dup 0= if ." leanforth run: no declaration " type cr run-throw-base 4 - throw then
  nip nip
  dup info-sig @ dup 0= if drop s" the declaration has no signature run reads" 2 run-fail then
  dup cell+ swap @ field-next 2drop ;
: callable? ( info -- xt ) dup info-kind @ info-function = if info-xt @ exit then
  dup info-kind @ info-constant = if drop 0 exit then
  drop s" the declaration did not compile" 5 run-fail ;
\ The arguments, one for each type before the result; the result's type.
: arguments ( sig-addr sig-u -- i*x t tu )
  begin 2dup ty-skip dup while 2swap 2dup ty-kind t-type = if 2drop 0 r-box else
    command-arg 2swap argument then -rot repeat 2drop ;
: call ( info -- x ) dup callable? ?dup if nip execute exit then info-cell @ @ ;
: run-name ( c-addr u -- )
  signature rot >r arguments r> -rot 2>r call 2r> 2dup ty-kind >r rot r> boxed -rot 0 show cr ;
: run-cli ( -- )
  /run allocate throw dup /run erase true over rn-init !
  100000000 load-new ok? 0= if s" no room for the loader" 3 run-fail then over rn-ld !
  begin next-arg dup while 2dup s" --" string-prefix? while option 0= if usage then repeat
  2 pick rn-stats @ if 2 pick .stats then rot drop run-name exit then
  2drop dup rn-stats @ if .stats exit then rn-seeds @ 0= if usage then ;
: status ( code -- n ) dup run-throw-base swap - dup 1 6 within if nip exit then drop
  ." leanforth run: the run stopped with THROW " . cr 5 ;
lf-il set-current
\ The command's entry: run the command line, leave with 100 + the status.
: il-run-main ( -- ) ['] run-cli catch ?dup if status else 0 then 100 + (bye) ;
module-close
base !   \ the BASE this file was loaded with
