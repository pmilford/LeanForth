\ Runs the random programs that test_il_native.py writes one way: as emit.fs's Forth words, or
\ as machine code after `lean-functions-tried`; the script compares the two outputs.
\ The script's program: s" SEED" program   then   n runs   (and may plant a fault between).
\ Each run k calls R.run<k> on 0 three times and prints: k, the free slots of the size classes, what
\ the third call gave (the sum of its answer, which takes in every header and so every
\ reference count, and the heartbeats, or the THROW code), the free slots again, which must
\ be the same, and how much of the pages is used.
\ Not a test by itself.
require ../../../src/load/rt.fs
require ../../../src/il/load.fs
require ../../../src/il/native/compile.fs
include ./unused.fs

lf-il order+  lf-rt order+
4000000 constant arena-bytes   \ of one declaration and its maps
arena-bytes load-new throw constant ld
: program ( c-addr u -- ) true ld load-seed ?dup if ." seed not loaded: " . cr bye then
  ld load-inits if ." a constant was not made" cr then drop ;

variable sum
: mixed ( n -- ) sum @ 1000003 * xor sum ! ;
: bytes-mixed ( c-addr u -- ) dup mixed bounds ?do i c@ mixed loop ;
defer value-mixed ( x -- )
: fields-mixed ( o -- ) dup ctor-num-objs 0 ?do dup i ctor-get value-mixed loop drop ;
: row-mixed ( o -- )   \ the scalar fields of tag 2, without the byte that nothing writes
  dup 1 ctor-get-usize mixed  dup 16 ctor-get-uint64 mixed  24 cell+ + 7 bytes-mixed ;
: ctor-mixed ( o -- ) dup fields-mixed  dup ptr-tag 2 = if row-mixed else drop then ;
: closure-mixed ( c -- )
  dup closure-arity mixed  dup closure-num-fixed 0 ?do dup i closure-get value-mixed loop drop ;
: object-mixed ( o -- )
  dup @ mixed  dup ptr-tag case
    tag-closure of closure-mixed endof
    tag-string of string-text bytes-mixed endof
    tag-mpz of nat-repr dup string-text bytes-mixed dec endof
    drop ctor-mixed 0 endcase ;
:noname ( x -- ) dup scalar? if mixed else object-mixed then ; is value-mixed

lf-rt-private order+
: slots-in ( slot -- n ) 0 swap begin dup while @ swap 1+ swap repeat drop ;
: classes-mixed ( xt -- u ) \ xt ( class -- n )
  0 sum !  #classes 0 do i class-at over execute mixed loop drop sum @ ;
: free-slots ( -- u ) [: class-free @ slots-in ;] classes-mixed ;
: used-pages ( -- u ) [: class-bump @ page-bytes 1- and ;] classes-mixed ;
order-

create name-buffer 40 allot
: run-name ( k -- c-addr u )
  s" R.run" name-buffer swap move  0 <# #s #> {: digits n :}
  digits name-buffer 5 + n move  name-buffer n 5 + ;
: run-word ( k -- xt ) run-name il-find dup 0= abort" no such run" ;
: answered ( xt -- x 0 | code ) 0 box swap catch dup if nip then ;
variable beats
: called ( xt -- x 0 | code )
  heartbeats@ negate beats !  answered  heartbeats@ beats +! ;
: summed ( x -- u ) 0 sum !  dup value-mixed dec  sum @ ;
: outcome ( xt -- u beats 0 | code )
  called dup if exit then  drop summed beats @ 0 ;
: outcome-gone ( u beats 0 | code -- ) dup if drop else drop 2drop then ;
: shown ( u -- ) base @ swap hex u. base ! ;
: outcome-shown ( u beats 0 | code -- ) dup if ." THROW " . else drop swap shown . then ;
\ (The first call computes the constants that it reads, whose slots the second one misses.)
: run ( k -- )
  dup . run-word  2 0 do dup outcome outcome-gone loop  free-slots shown
  outcome outcome-shown  free-slots shown  used-pages shown cr ;
: runs ( n -- ) 0 ?do i run loop ;

\ How many of the run words are machine code.
native-host? [if] lf-il-native order+ [else] : native-entry? ( xt -- false ) drop false ; [then]
: native-runs# ( n -- n' ) 0 swap 0 ?do i run-word native-entry? - loop ;
: native-runs ( n -- ) native-runs# ." as machine code: " . cr ;
\ The same of any functions, and that none of them was given back to emit.fs.
variable native#
: native-counted ( xt -- ) native-entry? if 1 native# +! then ;
: natives ( -- ) ." as machine code: " native# @ bodies-refused @ - . cr ;
native-host? [if] order- [then]
