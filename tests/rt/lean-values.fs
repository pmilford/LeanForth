\ Replays tests/rt/lean-values.txt, pinned Lean 4.35.0's values of the runtime's words
\ (made by tests/rt/lean_values.py, make reference-rt): each line of it is Forth, a kind word
\ below, the runtime word, the arguments and Lean's result. A line whose result differs is
\ shown, and the run fails at the end.
require ../../src/rt/float.fs
require ../../src/rt/string.fs
require ../../src/rt/array.fs
require ../../src/rt/math.fs
require ../../src/lib/decimal.fs
lf-rt order+

variable failures
variable lines
\ The line shown when the result differs.
: check ( flag -- ) 1 lines +! 0= if 1 failures +! ." differs from Lean: " source type cr then ;
\ Arguments and results: a Nat or Int in decimal, a pattern or 0/1 in decimal.
: n# ( "digits" -- x ) parse-name cstr-to-nat ;
: i# ( "digits" -- x ) parse-name cstr-to-int ;
: u# ( "digits" -- u ) parse-name decimal>u ;
: nat= ( x "digits" -- flag ) nat>decimal parse-name compare 0= ;
: int= ( x "digits" -- flag ) int>decimal parse-name compare 0= ;
: w= ( u "digits" -- flag ) u# = ;
\ The kinds: n Nat, i Int, w a fixed-width pattern, f a Float pattern, b a 0/1 result.
: nn-n ( "word a b r" -- ) ' n# n# rot execute nat= check ;
: nn-b ( "word a b r" -- ) ' n# n# rot execute w= check ;
: n-n ( "word a r" -- ) ' n# swap execute nat= check ;
: ii-i ( "word a b r" -- ) ' i# i# rot execute int= check ;
: ii-b ( "word a b r" -- ) ' i# i# rot execute w= check ;
: i-i ( "word a r" -- ) ' i# swap execute int= check ;
: i-n ( "word a r" -- ) ' i# swap execute nat= check ;
: ww-w ( "word a b r" -- ) ' u# u# rot execute w= check ;
: ww-b ( "word a b r" -- ) ' u# u# rot execute w= check ;
: w-w ( "word a r" -- ) ' u# swap execute w= check ;
\ Conversions: Nat or Int to a fixed width, a width to Nat or Int, Nat to Int.
: n-w ( "word a r" -- ) ' n# swap execute w= check ;
: i-w ( "word a r" -- ) ' i# swap execute w= check ;
: w-n ( "word a r" -- ) ' u# swap execute nat= check ;
: w-i ( "word a r" -- ) ' u# swap execute int= check ;
: n-i ( "word a r" -- ) ' n# swap execute int= check ;
: ff-f ( "word a b r" -- ) ww-w ;
: f-w ( "word a r" -- ) w-w ;
\ Strings as the hex of their UTF-8 bytes ("-" for none), positions and chars in decimal.
create hex-bytes 4096 allot
: hex-digit ( c -- n ) dup [char] a < if [char] 0 - else [char] a - 10 + then ;
: hex-byte ( addr -- u ) dup c@ hex-digit 4 lshift swap char+ c@ hex-digit or ;
: hex>bytes ( addr u -- addr' u' )
  2dup s" -" compare 0= if 2drop hex-bytes 0 exit then
  2/ dup >r 0 ?do dup i 2* + hex-byte hex-bytes i + c! loop drop hex-bytes r> ;
: s# ( "hex" -- s ) parse-name hex>bytes mk-string-from-bytes-unchecked ;
: text= ( s "hex" -- flag ) dup string-text parse-name hex>bytes compare 0= swap dec ;
: s-n ( "word s r" -- ) ' s# dup rot execute swap dec nat= check ;
: s-w ( "word s r" -- ) ' s# dup rot execute swap dec w= check ;
: ss-s ( "word a b r" -- ) ' s# s# dup >r rot execute r> dec text= check ;
: sw-s ( "word s c r" -- ) ' s# u# rot execute text= check ;
: snw-s ( "word s i c r" -- ) ' s# u# box u# 3 roll execute text= check ;
: sn-w ( "word s i r" -- ) ' s# dup u# box 3 roll execute swap dec w= check ;
: sn-n ( "word s i r" -- ) ' s# dup u# box 3 roll execute swap dec nat= check ;
: snn-s ( "word s b e r" -- ) ' s# dup u# box u# box 4 roll execute swap dec text= check ;
: ss-w ( "word a b r" -- ) ' s# s# 2dup 2>r rot execute 2r> dec dec w= check ;
: n-s ( "word a r" -- ) ' n# swap execute text= check ;
\ A name of k parts, each "s HEX" or "n DIGITS", built from anonymous.
: part ( n "kind value" -- n' )
  parse-name s" s" compare if n# name-mk-num else s# name-mk-str then ;
: nm-w ( "word k parts r" -- ) ' 0 box u# 0 ?do part loop dup rot execute swap dec w= check ;

\ Arrays of small Nats as "n e1 .. en"; ByteArrays as hex. Out-of-bounds panics are quiet.
false panic-messages !
: a# ( "n e1 .. en" -- a ) mk-empty-array u# 0 ?do u# box array-push loop ;
: same-elems? ( a b -- flag )
  true over array-size 0 ?do 2 pick i array-get-core 2 pick i array-get-core = and loop nip nip ;
: same-array? ( a b -- flag )
  2dup array-size swap array-size = if same-elems? else 2drop false then ;
: array= ( a "n e1 .. en" -- flag ) a# 2dup same-array? -rot dec dec ;
: b# ( "hex" -- b ) parse-name hex>bytes 1 over dup alloc-sarray dup >r sarray-cptr swap move r> ;
: bytes= ( b "hex" -- flag )
  dup sarray-cptr over sarray-size parse-name hex>bytes compare 0= swap dec ;
: av-a ( "word a v r" -- ) ' a# u# box rot execute array= check ;
: a-a ( "word a r" -- ) ' a# swap execute array= check ;
: anv-a ( "word a i v r" -- ) ' a# u# box u# box 3 roll execute array= check ;
: ann-a ( "word a i j r" -- ) ' a# u# box u# box 3 roll execute array= check ;
: nv-a ( "word n v r" -- ) ' u# box u# box rot execute array= check ;
: an-n ( "word a i r" -- ) ' 0 box a# dup >r u# box 3 roll execute r> dec unbox w= check ;
: b-w ( "word b r" -- ) ' b# dup rot execute swap dec w= check ;
: bnbnnw-b ( "word src soff dest doff len exact r" -- )
  ' b# dup >r u# box b# u# box u# box u# 6 roll execute r> dec bytes= check ;

\ Number gaps: Float results compared as Float.toBits makes them (NaN canonical).
: f-s ( "word a r" -- ) ' u# swap execute text= check ;
: nnn-n ( "word b e m r" -- ) ' n# n# n# 3 roll execute nat= check ;
: f-fi ( "word a m e r" -- )
  ' u# swap execute dup 0 ctor-get unbox-float float-to-bits w= over 1 ctor-get int= and
  swap dec check ;
: fi-f ( "word a i r" -- ) ' u# i# rot execute float-to-bits w= check ;
: fm-f ( "word a r" -- ) ' u# swap execute float-to-bits w= check ;
\ Within one unit in the last place (patterns of one sign one apart); inexact ones counted.
variable inexact
: ulp-near ( u "digits" -- flag ) u# 2dup = if 2drop true exit then 1 inexact +! - abs 1 = ;
: fm1-f ( "word a r" -- ) ' u# swap execute float-to-bits ulp-near check ;
: fm32-f ( "word a r" -- ) ' u# swap execute float32-to-bits ulp-near check ;
: ffm-f ( "word a b r" -- ) ' u# u# rot execute float-to-bits w= check ;

include lean-values.txt
lines @ . .( values of pinned Lean replayed, ) failures @ . .( differ, ) inexact @ .
.( within one unit in the last place) cr
failures @ [if] 1 (bye) [then]
.( src/rt: pinned Lean's values agree) cr
bye
