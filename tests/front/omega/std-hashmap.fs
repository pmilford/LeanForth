\ Tests of Lean's hash map order (src/front/std-hashmap.fs), outside the
\ checker: the orders pinned Lean 4.35.0 gives for maps of 1, 12, 13, 14
\ and 40 keys, a set of 40, 40 keys inserted again and lists of length 0
\ to 4 (hm-order.golden, the output of `lean hm-order.lean`; this file
\ reads it, so a changed golden is compared again); Lean's hashes of
\ integers and lists (lean.h's mix_hash by hand); find, replace in place,
\ size and copy; and every refusal: insert and copy in arenas one cell
\ larger each time until they succeed, each smaller one refusing with
\ full and the map as it was. Every T{ }T checks the data stack's depth.
\ Run from the repository root (the golden's path).
include ../../support/tester.fs
require ../../../src/front/std-hashmap.fs

create ar /big-arena allot  1048576 allocate throw 1048576 ar big-arena-init
: made ( x o -- x ) ok? 0= abort" std-hashmap: not made" ;
: lst ( n1..nk k -- l ) ar il-cells made ;
: big ( n -- i ) ar n>bigint made ;

\ ---- The orders as text, no spaces, as the golden prints them.
create txt 8192 allot  variable #txt
: c>txt ( c -- ) txt #txt @ + c! 1 #txt +! ;
: s>txt ( c-addr u -- ) bounds ?do i c@ c>txt loop ;
: i>txt ( i -- ) ar bigint>decimal made s>txt ;
91 constant lbr  93 constant rbr  44 constant comma   \ [ ] , (as numbers: no bracket in the code)
: l>txt ( l -- ) lbr c>txt dup il-len 0 ?do i if comma c>txt then dup i il@ i>txt loop drop rbr c>txt ;
: k>txt ( first? key value -- first?' ) drop swap 0= if comma c>txt then l>txt false ;
: m>txt ( m -- ) lbr c>txt true swap ['] k>txt lhm-fold drop rbr c>txt ;
: new ( -- m ) ar lhm-intlists made ;
: ins ( m l -- m ) 0 lhm-insert made ;
: ks ( -- l1..l14 )
  1 1 lst  0 1 2 lst  1 -1 2 lst  2 1 lst  -3 4 2 lst  0 0 1 3 lst  5 1 lst  1 1 2 lst
  2 -1 2 lst  7 7 2 lst  0 -1 2 lst  3 1 lst  4 4 2 lst  -1 1 lst ;
create kss 14 cells allot
: kss! ( l1..l14 -- ) 0 13 do kss i cells + ! -1 +loop ;
ks kss!
: take ( k -- m ) new swap 0 ?do kss i cells + @ ins loop ;
\ gen i: [(7i mod 11) - 5, i - 20, i*i mod 5], as hm-order.lean's gen.
: gen ( i -- l ) dup 7 * 11 mod 5 - over 20 - rot dup * 5 mod 3 lst ;
: gens ( m n -- m ) 0 ?do i gen ins loop ;
: orders ( -- c-addr u )
  0 #txt !  1 take m>txt  12 take m>txt  13 take m>txt  14 take m>txt
  new 40 gens m>txt  new 40 gens m>txt  new 40 gens 10 gens m>txt
  new 0 lst ins 0 1 lst ins 0 0 2 lst ins 1 0 2 lst ins -7 3 0 2 4 lst ins m>txt
  txt #txt @ ;

\ The golden with every space and line end taken txt.
create gold 8192 allot  variable #gold
: keep ( c -- ) dup bl > if gold #gold @ + c! 1 #gold +! else drop then ;
: golden ( -- c-addr u )
  0 #gold !  s" tests/front/omega/hm-order.golden" slurp-file bounds ?do i c@ keep loop gold #gold @ ;
T{ orders golden compare -> 0 }T

\ ---- Hashes: lean-int-hash 2n, 2(-n-1)+1; lists foldl mixHash from 7.
T{ 5 big lean-int-hash -3 big lean-int-hash 0 big lean-int-hash -> 10 5 0 }T
T{ 0 lst lean-list-hash -> 7 }T
T{ 2 1 lst lean-list-hash 7 4 lean-mix-hash = -> true }T
\ A magnitude past a cell: only its low 64 bits count (UInt64.ofNat).
: 2^64+3 ( -- i ) 1 big 64 0 do 2 big ar bigint* made loop 3 big ar bigint+ made ;
T{ 2^64+3 lean-int-hash -> 6 }T

\ ---- Find, replace in place, size, copy.
: m3 ( -- m ) new 1 1 lst 10 lhm-insert made 2 1 lst 20 lhm-insert made ;
T{ m3 dup 1 1 lst lhm-find rot 3 1 lst lhm-find -> 10 true false }T
T{ m3 1 1 lst 11 lhm-insert made dup lhm-size swap 1 1 lst lhm-find -> 2 11 true }T
T{ m3 dup lhm-copy made 3 1 lst ins lhm-size swap lhm-size -> 3 2 }T
\ A set: any value; a key of other length is another key.
T{ new 1 1 lst ins 1 0 2 lst ins lhm-size -> 2 }T

\ ---- Refusals: a map of 12 keys gets a 13th (growing to 32 buckets) or
\ is copied, in an arena with 0, 1, 2 ... cells of room left; each too
\ small one refuses with full and -1, the map unchanged.
create small /big-arena allot  65536 allocate throw constant room
: m12 ( bytes -- m ) room swap small big-arena-init small lhm-intlists made 12 gens ;
: used ( -- bytes ) 65536 m12 drop small big-mark room - ;
: m-order ( m -- c-addr u ) 0 #txt ! m>txt txt #txt @ ;
create was 8192 allot
: unchanged? ( m -- flag )
  dup lhm-size 12 = swap m-order 65536 m12 m-order 2dup was swap move compare 0= and ;
: refused? ( m x o -- flag ) outcome-full = swap -1 = and swap unchanged? and ;
: try-insert ( m -- m x o ) dup 13 gen 0 lhm-insert ;
: try-copy ( m -- m x o ) dup lhm-copy ;
: sweep ( xt -- cells )
  >r used 0 begin 2dup cells + m12 r@ execute dup ok? 0= while
    refused? 0= abort" not refused" 1+ repeat 2drop drop nip r> drop ;
T{ ' try-insert sweep 0> ' try-copy sweep 0> -> true true }T
bye
