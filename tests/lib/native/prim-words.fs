\ Words with the primitives and the operands that the words of rules.fs do not have, for
\ its test: each ( a b -- n ), entered by word+. Not a test by itself.

\ ---- Shuffles, sums and offsets.
: mix4 ( a b c d -- n ) 3 * xor 5 * + 7 * xor ;
: shuffled ( a b -- n ) 2dup 1+ swap 2swap 2over mix4  dup fourth third mix4  tuck -rot mix4 ; word+
: sums ( a b -- n ) over 3 - over - >r  char+ swap cell+ -  5 over - swap r> - + ; word+
: spans ( a b -- n )   \ of numbers and of items
  2dup bounds - >r  2dup 100 -rot /string + + >r  7 3 bounds xor  r> + r> xor nip ; word+
: scaled ( a b -- n ) cells sfloats 2* 2/ aligned swap 0 cells + 5 cells - xor ; word+
: logic ( a b -- n ) 2dup or invert >r  2dup 5 or swap 6 xor and  r> + negate -rot 2drop ; word+
: times ( a b -- n ) 2dup * -rot 12 * swap -7 * + + ; word+
: shifted-by ( a b -- n ) 3 lshift 0 rshift 2 rshift 1 arshift + ; word+
: extremes ( a b -- n ) 2dup max >r 2dup min >r 2dup umax >r umin r> + r> xor r> + ; word+
: far-numbers ( a b -- n )   \ in items that a call sends to memory, too
  over 12345678901234 + rot 1+ rot  98765432109876 swap ['] negate execute  mix4 ; word+

\ ---- Conditions: each comparison, with items and numbers, as a flag, for IF, turned.
: flags ( a b -- n )
  2dup = >r 2dup <> 2* r> + >r 2dup >= 4 * r> + >r 2dup u> 8 * r> + >r u<= 16 * r> + ; word+
: against-0 ( a b -- n ) 0<> over 0>= 2* + over 0<= 4 * + over 0> 8 * + swap 0 = 16 * + ; word+
: turned ( a b -- n ) 2dup < 0= 0= if 1 else 2 then -rot  > 0<> 0= if 3 else 4 then 10 * + ; word+
: inside ( a b -- n ) 2dup -5 rot within if 1 else 2 then -rot  over 10 within if 3 + then + ; word+
: masked ( a b -- n ) 2dup and if 1 else 2 then -rot  and 0= if 10 + then ; word+
: maybe ( a b -- n ) ?dup if + else 1+ then  dup 7 and ?dup 0= if 9 then xor ; word+

\ Two ways that meet where a condition is the last step of the one and not its neighbour's.
: at-label ( a b -- n ) over if nip else drop 0= then 0= ; word+
: with-0 ( a b -- n ) 0 over drop u> if 1 else 2 then  swap 0 over drop = if 3 + then ; word+

\ ---- Memory, the user area, the return stack.
variable cell-1   variable cell-2
: narrow ( a b -- n )
  cell-1 off cell-2 off  cell-1 l!  dup cell-2 w!  cell-2 3 + c!
  cell-1 @ cell-2 @ xor cell-2 count + + cell-1 w@ + ; word+
: far-stored ( a b -- n ) 12345678901234 cell-1 ! 5 cell-2 ! + cell-1 @ + cell-2 @ - ; word+
: user-cells ( a b -- n ) base @ + swap base @ xor - >in @ xor >in @ xor ; word+
: prints-nothing ( a b -- n ) pad 0 type - pad 0 type ; word+
: two-aside ( a b -- n ) dup >r rdrop  2dup 2>r - 2r@ + xor 2r> * + ; word+
: by-3 ( a b -- n ) 31 0 do i xor 3 +loop - ; word+

: from-limit ( a b -- n )   \ start and limit are one: it goes on, all the way round
  + 0 swap dup do 1+ dup 9 = if leave then 7 +loop ; word+

\ ---- Locals: every place, changed; the locals' pointer moved by an item.
: nine ( a b -- n )
  2dup 2dup 2dup 2dup + 0 {: a b c d e f g h i j :}
  a 1+ to b b c + to c  d c xor to d  e d + to e  f e xor to f  g f + to g  h g xor to h
  i h + to i  j i xor to j  j a - ; word+
: pointer-moved ( a b -- n ) {: a b :}  a 0 and lp+!  a b - ; word+

\ ---- Registers: more items than there are, a ring at a label, offsets that are shared.
: 70-dups, ( -- ) 70 0 do postpone dup loop ; immediate
: 70-sums, ( -- ) 70 0 do postpone + loop ; immediate
: very-many ( a b -- n ) - 70-dups, 70-sums, ; word+
: turned-round ( a b -- n ) 1 -rot 5 0 do rot loop - xor 3 0 do 1+ loop ; word+
: offsets ( a b -- n ) dup 8 + over 16 + xor  rot dup 24 + xor + - ; word+
: many-kept ( a b -- n )   \ nine sums, each in a register of its own, over a label
  2dup + 2dup xor 2dup - 2dup and 2dup + 2dup xor 2dup - 2dup +
  dup 0< if 1+ then  + xor + xor + xor + xor + ; word+

: ring-above ( a b -- n ) over 1+ -rot 5 0 do swap loop - xor ; word+
: held-twice ( a b -- n ) dup dup 0< if 1+ then xor - ; word+
: held-below ( a b -- n )   \ the deepest two are held six times: one spilled frees nothing
  2dup 2dup  2dup + 2dup - 2dup xor 2dup and 2dup or 2dup + 2dup -
  xor + xor + xor + xor + xor + xor + ; word+
: number-copied ( a b -- n ) 10 swap over + xor swap 5 over drop - + ; word+
: all-held ( a b -- n )   \ a label with five sums over four locals: no register is free
  2dup + over 3 * {: a b c d :}
  a 1+ b 2 + c 3 + d 4 + a 5 + b 0< if 7 + then xor + xor + a b c d + + + + ; word+

: 70-steps, ( -- ) 70 0 do postpone dup 3 postpone literal postpone + loop ; immediate
: 70-parts, ( -- ) 70 0 do postpone 2* postpone - loop ; immediate
: all-unlike ( a b -- n ) - 70-steps, 70-parts, ; word+   \ (no two in the ring are equal)

\ ---- Short words spliced: with an EXIT, after an EXIT, more in one another than are taken.
: sign-of ( n -- s ) 0< if -1 exit then 1 ;
: signs ( a b -- n ) sign-of swap sign-of 3 * + ; word+
: larger ( a b -- n ) max ;
: nothing-after ( a b -- n ) dup 0< if + exit larger then - ; word+
: with-noop ( a b -- n ) - [ ' noop compile, ] ; word+
: in-1 ( n -- n' ) 1+ ;     : in-2 ( n -- n' ) in-1 2* ;  : in-3 ( n -- n' ) in-2 1+ ;
: over-a-cell ( a b -- n ) >r in-1 r> - ; word+   \ in place though a cell is held
: in-4 ( n -- n' ) in-3 2* ;  : in-5 ( n -- n' ) in-4 1+ ;  : in-6 ( n -- n' ) in-5 2* ;
: in-7 ( n -- n' ) in-6 1+ ;  : in-8 ( n -- n' ) in-7 2* ;  : in-9 ( n -- n' ) in-8 1+ ;
: ten-deep ( a b -- n ) in-9 - ; word+

\ ---- Translated only, never run: what runs in the engine, and what is refused.
: with-doubles ( -- ) um* um/mod sm/rem m* m+ d+ d- d= d< du< d2/ abs pick ;
: with-texts ( -- ) move compare fill scan toupper getenv strerror ;
: with-files ( -- )
  open-file close-file create-file read-file write-file flush-file file-size file-status
  file-position reposition-file resize-file delete-file rename-file open-dir close-dir
  stdout stderr =mkdir get-dir open-pipe close-pipe ;
: with-system ( -- ) utime ntime cputime pagesize (bye) ;
: with-remainders ( -- ) /modf modf modf-stage2m /modf-stage2m /f /f-stage2m ;
: with-number ( -- ) 1e fdrop ;
: leaves-one ( n -- ) >r ;
: loop-after-exit ( a b -- n ) dup 0< if + exit begin 1+ again then - ;
: loose-offset ( n -- addr ) lp+n ;
: loose-dup ( n -- n n | 0 ) ?dup ;
