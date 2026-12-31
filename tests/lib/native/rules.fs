\ Tests of src/lib/native/translate.fs: words written for one rule each, run as Forth, then
\ translated and run again; the random programs are test_native.py's. Results and refusals:
\ locals by address, loops left early, recursion, CATCH and THROW, deferred words set again
\ later, words made later, the three classes, a caller's return address (refused, its
\ callers too, and a message where it is reached by a deferred word), floating point, a body
\ too long; THROW codes of the system; replace-word refused. Where the engine is another
\ one the same words get code and nothing changes. T{ }T checks results and data-stack
\ depth.
include ../../support/tester.fs
include ../../support/checks.fs
require ../../../src/lib/native/noted.fs
native-host? 0= [if] .( native/rules.fs: no assembler on this Gforth) cr bye [then]

\ (No counters of make coverage in the words that are translated.)
[defined] coverage? [if] coverage? false to coverage? [else] false [then] constant counted?

\ ---- The words, each ( a b -- n ), run both ways by every-input.
require ../../../src/lib/portability.fs   \ max-n
create tried 200 cells allot   variable tried#
: word+ ( -- ) latestxt tried tried# @ cells + !  1 tried# +! ;

: by-address ( a b -- n ) {: a W^ b :}  5 b +!  a b @ -  3 b ! b @ * ; word+
: both-by-address ( a b -- n )
  {: W^ a W^ b :}  a @ b @ a ! b !  a @ 2* b @ + ; word+
: in-buffer ( a b -- n ) {: | c[ 24 ] :}  c[ 2! c[ cell+ @ c[ @ -  c[ c@ + ; word+
: beside-pointer ( a b -- n )   \ a local changed by its address, between two reads
  {: a b :}  a b -  12 lp@ !  34 lp@ cell+ !  a 3 * + b + ; word+
: in-scope ( a b -- n )   \ an inner local gone, then a jump, then the outer ones again
  {: a b :}  a b + scope {: c :} c 0< if 5 else 6 then c c * + endscope
  dup 1 and if a + b 3 * - else b xor a - then ; word+
: many-locals ( a b -- n )
  2dup 2dup + 2dup xor 2dup - 2dup and 2over {: a b c d e f g h i j :}
  a c - e g - * i + b d f h j max max xor xor + to a  a b + c d + xor ; word+
: by-pointer ( a b -- n ) lp- lp@ !  lp@ @ -  lp@ c@ + lp+ ; word+
: leaves-inner ( a b -- n )
  7 and 0 ?do 9 0 do i j + 6 = if j + leave then i + loop loop ; word+
: exits-inner ( a b -- n )
  8 0 do 5 0 do over i j * = if 2drop i j unloop unloop 100 * + exit then loop loop + ; word+
: down-by-7 ( a b -- n ) 40 mod 60 do i xor -7 +loop ; word+
: up-by-n ( a b -- n ) 15 and 1+ 100 0 do i rot + swap dup +loop drop ; word+
: whole-circle ( a b -- n ) drop max-n dup 5 - do i xor loop ; word+
: fib ( n -- n' ) dup 2 < if exit then dup 1- recurse swap 2 - recurse + ;
: calls-fib ( a b -- n ) 11 and fib swap 7 and fib - ; word+
defer odd-one
: even-one ( n -- flag ) dup 0= if drop true exit then 1- odd-one ;
: odd-one-1 ( n -- flag ) dup 0= if drop false exit then 1- even-one ;
' odd-one-1 is odd-one
: by-turns ( a b -- n ) 15 and even-one xor ; word+
: throws ( a b -- n ) over 3 and dup 3 = if drop else throw then + ;
: catches ( a b -- n ) ['] throws catch if 2drop 77 then ; word+
: catches-in-loop ( a b -- n )
  0 5 0 do i 2 = if >r 2dup ['] throws catch if 2drop 7 then r> + then i + loop
  nip nip ; word+
: catches-with-locals ( a b -- n )
  {: a b :}  a b ['] throws catch if 2drop 3 then a b xor + ; word+
\ An error of the system. The same codes come from machine code.
: bad-place ( a b -- n ) 2drop 16 @ ;
: zero-divided ( a b -- n ) drop 0 / ;
: endless ( a b -- n ) recurse 1+ ;
: code-of ( a b xt -- code ) catch nip nip ;
: bad-codes ( a b -- n ) 2dup ['] bad-place code-of  >r ['] zero-divided code-of r> 100 * + ; word+
: value-user ( a b -- n ) - ;   100 value stored
: two-values ( a b -- n ) to stored stored + stored 2* - ; word+
2variable pair
: doubles ( a b -- n ) pair 2! pair 2@ swap pair 2@ um* xor + + ; word+
: all-bytes ( a b -- n )
  pair 2!  0 pair 16 bounds do i c@ + loop  pair w@ + pair 4 + l@ + pair count + + ; word+
: far-constants ( a b -- n ) 12345678901234 + swap -98765432109876 xor and ; word+
: all-shifts ( a b -- n )
  63 and 2dup lshift >r 2dup arshift >r rshift r> xor r> + ; word+
: compares ( a b -- n )
  2dup u< 1 and >r 2dup > 2 and >r 2dup <= 4 and >r 2dup u>= 8 and >r = 16 and
  r> + r> + r> + r> + ; word+
: tick-user ( a b -- n ) ['] value-user execute  ['] negate execute ; word+
: many-items ( a b -- n )
  2dup + 2dup + 2dup + 2dup + 2dup + 2dup + 2dup + 2dup + 2dup + 2dup +
  dup 0< if 1+ then  - xor + - xor + - xor + - xor ; word+
: in-string ( a b -- n ) s" text" bounds do i c@ xor loop + ; word+
: noname-user ( a b -- n ) [: ( a b -- n ) 2* - ;] execute ; word+

: two-under ( a b -- n ) 2dup + over 3 xor 2nip - ; word+
: two-under-many ( a b -- n ) 2dup 2dup 2* swap 1+ 2nip - >r - r> xor ; word+
: two-returns ( a b -- n ) 2dup 2>r - dup 0< if 2rdrop 5 + exit then 2r> + xor ; word+
: turned-pairs ( a b -- n ) 2dup 1 2 2rot - >r + - * r> xor ; word+
: double-0 ( a b -- n ) 2dup 1 and swap 1 and d0= if + else - then ; word+

\ ---- What stays threaded, and still gives the same.
: to-caller ( a b -- a b | n )   \ leaves its caller when a is negative
  over 0< if r> drop 2drop -5 then ;
: asks-caller ( a b -- n ) to-caller - 1+ 1- 1+ 1- 1+ 1- ; word+   \ (not a short word)
: asks-by-token ( a b -- n ) asks-caller 2* ; word+
: asks-shortly ( a b -- n ) to-caller - ;       \ put in place of its call:
: asks-on ( a b -- n ) asks-shortly 2* ; word+  \ so this is a caller of to-caller too
: its-caller ( a b -- n ) r@ drop - ;
: unlike ( a b -- n ) over if >r 1 >r else >r then 9 throw r> drop ;
: gives-up ( a b -- n )   \ two ways that meet with unlike return stacks, as only a THROW may
  >r dup 3 and 3 = if r> drop 9 throw then r> + ;
: asks-one-who ( a b -- n ) ['] gives-up catch if 2drop 9 then ; word+
\ Reading reads-on stops at i', in none of the lists: that it leaves its caller is not seen.
: reads-on ( a b -- a b | n ) i' drop  over 0< if rdrop 2drop -5 then ;
: asks-reader ( a b -- n ) reads-on - 1+ 1- 1+ 1- 1+ 1- ; word+
: asks-it-on ( a b -- n ) asks-reader 2* ; word+
defer hook   ' noop is hook
: hooked ( a b -- n ) hook + ; word+
: with-float ( a b -- n ) + s>f fdup f+ f>s ; word+
: steps, ( -- ) 1500 0 do postpone over postpone + postpone 1+ loop ; immediate
: too-long ( a b -- n ) steps, + ; word+

\ ---- A word that another one replaced before all this: its notes are the old body's.
: replaced ( a b -- n ) - ;   : in-its-place ( a b -- n ) + 3 * ;
' in-its-place ' replaced replace-word
: asks-replaced ( a b -- n ) replaced 2* ; word+

\ ---- The classes: three words that are the same, a literal in each.
: the-threaded ( -- n ) 1000 ;  : the-inner ( -- n ) 1000 ;  : the-translated ( -- n ) 1000 ;
: threaded-asker ( a b -- n ) r@ drop - ;
: asks-threaded ( a b -- n ) the-threaded + + ; word+
: asks-inner ( a b -- n ) the-inner + + ; word+
: asks-translated ( a b -- n ) the-translated + + ; word+

include ./prim-words.fs

\ ---- Every word on every pair of these numbers.
create inputs 0 , 1 , -1 , 7 , -20 , 1000 , max-n invert , max-n , 4294967295 , 12 , -3 , 64 ,
12 constant inputs#
: nth-input ( i -- n ) cells inputs + @ ;
create before 200 144 * cells allot   create after 200 144 * cells allot
: on-pair ( xt k -- n )   \ also whether it leaves one item
  {: xt k :}  depth {: d :}  k 12 / nth-input  k 12 mod nth-input  xt execute
  depth d - 1000003 * xor ;
: on-all ( xt a-addr -- ) 144 0 do over i on-pair over i cells + ! loop 2drop ;
: every-word ( a-addr -- )
  tried# @ 0 ?do i cells tried + @ over i 144 * cells + on-all loop drop ;
before every-word

counted? [if] true to coverage? [then]
require ../../../src/lib/native/translate.fs
include ./unused.fs
counted? [if] false to coverage? [then]
: class-given ( addr -- class )
  dup ['] the-threaded >body = over ['] threaded-asker >body = or if
    drop threaded-word exit then
  ['] the-inner >body = if inner-word else translated-word then ;
native-engine? constant here?
\ Both a version that is known and the sum of its engine are asked for.
lf-native order+
T{ s" 1.0.0" engines-known @ known-build?  s" 1.0.2" engines-known @ known-build? -> false true }T
T{ s" 1.0.1" engines-known @ known-build?  s" 1.0.20" engines-known @ known-build?
   s" 1.0.2" engines-known @ 1+ known-build? -> false false false }T
previous
\ Short words are put in place of their calls, those with a jump or an EXIT, too.
lf-native order+  ' class-given is class-of  notes-indexed
: calls-left ( xt -- n )
  splice-most translated drop  calls slab-count  calls slab-clear ;
T{ ' signs ' calls-left with-codes  ' ten-deep ' calls-left with-codes
   ' over-a-cell ' calls-left with-codes -> 0 1 0 }T
wanted 0 step step-label !   create to-first-step 0 , 0 ,   \ a jump to where no code is
T{ to-first-step ' jump-landed catch nip -> native-unknown }T
T{ 0 nw w-items ! ' spill catch -> native-unknown }T
\ (A region with room for a few instructions only.)
: attempt-in-little ( xt -- code )
  code-end @ >r  code-here 64 + code-end !  best-attempt  r> code-end ! ;
T{ ' many-items ' attempt-in-little with-codes -> native-full }T
\ A word not read to its end may use its caller's address; not so one that was refused
\ then, nor one of Gforth's own, which has no notes.
: asked ( code xt -- flag )
  dup word-wanted  tuck word-found word-code !  may-use-caller? ;
T{ native-full ' many-items asked drop without-room  native-form ' many-items asked drop without-room -> 1 0 }T
T{ native-full ' many-items asked  native-form ' many-items asked  native-caller ' many-items asked
   native-refused ' many-items asked  code-here ' many-items asked -> true true true false false }T
\ (A small word that has no code ends the translation, with the reason.)
T{ small-wanted  native-form small-words @ word-found word-code !  ' small-made catch -> native-form }T
T{ native-form ' many-items asked ' many-items ' small-coded catch nip
   code-here ' many-items asked ' many-items small-coded -> true native-form false }T
T{ native-unknown ' place asked  native-caller ' place asked  ' many-kept may-use-caller?
   -> false true false }T
nothing-made
previous
' class-given translated-or-tried constant made
: made-later ( a b -- n ) 1+ value-user ;
\ The words' own first cells: all that have machine code lead to it now; before, none was made.
: leading# ( -- n ) 0 tried# @ 0 ?do i cells tried + @ leads-to-code? - loop ;
: native# ( -- n ) 0 tried# @ 0 ?do i cells tried + @ native-word? - loop ;
T{ leading#  native# 50 > -> here? native# and  true }T
after every-word

: differs? ( i -- flag )
  144 * cells dup before + swap after + 144 cells tuck compare 0<> ;
: .differs ( i -- ) cells tried + @ >name name>string type ."  differs when translated" cr ;
: compared ( -- ) tried# @ 0 ?do i differs? if i .differs -1 throw then loop ;
compared
T{ notes-count -> 0 }T
here? 0= [if]
  T{ made -> native-other }T
  T{ ' by-turns ' fib replace-word 3 1 fib -> 3 }T   \ (replace-word is as ever)
[else]
  T{ made 100 > -> true }T
[then]

\ ---- Small parts by themselves.
lf-native order+
T{ 0 ok-or-full  5 ' ok-or-full catch nip -> native-full }T
T{ s" no-such-word" ' primitive catch nip nip -> -2 }T
T{ a-colon ' caller-refused catch -> native-caller }T
T{ words-found slab-count small-changes 0> -> true }T
T{ ' inputs 9 spliced?  ' signs 0 spliced? -> false false }T
T{ -1 0 ' step-from catch nip nip -> native-unknown }T
create some-bytes 2 c, 3 c, 255 c, 224 c, 7 c,
T{ 1 some-bytes bytes-sum -> 1 16777619 * 2 xor 16777619 * 3 xor }T
previous

\ ---- Which have machine code, and why others have none.
: reason ( "name" -- n ) ' why-threaded ;
: all-coded ( end first -- flag )
  true -rot ?do i cells tried + @ native-word? and loop ;
: numbered ( xt -- i ) tried# @ 0 ?do dup i cells tried + @ = if drop i unloop exit then loop ;
T{ ' noname-user numbered 1+ 0 all-coded -> true }T
T{ reason to-caller reason asks-caller reason asks-on -> native-caller native-refused native-refused }T
T{ reason reads-on reason asks-reader reason asks-it-on -> native-unknown native-refused 0 }T
T{ reason asks-by-token -> 0 }T
T{ reason gives-up reason asks-one-who -> native-caller 0 }T
T{ reason its-caller reason unlike -> native-caller native-caller }T
T{ reason with-doubles reason with-texts reason with-files reason with-system -> 0 0 0 0 }T
T{ reason with-remainders reason leaves-one reason loop-after-exit -> 0 native-caller native-unknown }T
T{ reason with-number reason loose-offset reason loose-dup -> native-refused native-unknown native-unknown }T
T{ reason with-float reason hooked reason too-long -> native-refused 0 native-unknown }T
T{ reason the-threaded reason the-inner reason the-translated -> native-refused 0 0 }T
T{ reason threaded-asker -> native-caller }T
T{ reason replaced reason asks-replaced -> native-unknown native-refused }T
T{ ' the-inner native-word? ' the-translated native-word? -> false true }T
T{ reason made-later reason + -> native-unknown native-unknown }T
\ (The generator's test words call CATCH: its helper has code for them, and is unchanged for
\ others. Under make coverage it was loaded with counters, and has none.)
counted? 0= [if]
T{ reason returns-tried  ' returns-tried native-word? -> 0 false }T
[then]
lf-native order+
T{ ' returns-tried >body own-class  small-words @ >body own-class -> inner-word translated-word }T
order-

\ ---- Once in a process, and before a context is made: after that nothing writes its state.
: refused-again ( -- code ) ['] class-given ['] words-translated catch nip ;

here? 0= [if]
  \ Told that this is its engine, but with its tables given back: nothing is changed. And
  \ the last steps by themselves, with no change to make.
  lf-native order+  engine-sum engines-known !  previous
  T{ ' class-given words-translated 0< -> true }T
  lf-native order+
  T{ 0 ' noop ' made-and-tried catch nip nip -> native-none }T   \ (no word had code)
  2 cells 4 changes slab-init throw
  a-body 7 changes slab-2push throw
  T{ 0 ' noop made-and-tried a-body @ -> 1 7 }T  0 changes slab-cut
  small-inputs 2 changes slab-2push throw   \ the small words get another number: they differ
  T{ 1 ' noop ' made-and-tried catch nip nip  changes slab-count -> native-differs 1 }T  0 changes slab-cut
  T{ 1 ways cell+ !  refused-again  0 ways cell+ ! -> -2 }T   \ (as if done before)
  previous
  T{ ' + ' by-turns ' replace-word catch nip nip -> native-replace }T
  T{ context-new throw refused-again swap context-free -> -2 0 }T
  .( native/rules.fs: another engine, nothing changed; all tests passed) cr bye
[then]

\ ---- A definition's cell changed: who reaches the definition, and who the machine code?
: literal-of ( xt -- a-addr ) >body cell+ ;
: 7-put ( xt -- ) 7 swap literal-of ! ;
' the-threaded 7-put  ' the-inner 7-put  ' the-translated 7-put
T{ 0 0 asks-threaded 0 0 asks-inner 0 0 asks-translated -> 7 1000 1000 }T
T{ the-threaded the-inner the-translated -> 7 7 1000 }T

\ ---- A word made later, beside the translated ones; a deferred word set again.
T{ 5 9 made-later -> -5 }T
: odd-again ( n -- flag ) drop 5 ;
T{ ' odd-again is odd-one 1 4 by-turns 1 0 by-turns -> 4 -2 }T

\ ---- A word that uses its caller's return address: from Forth as ever; from machine code
\ by a deferred word or a token a message in place of a jump to nowhere.
: later-asks ( a b -- n ) to-caller + ;
T{ -3 4 later-asks 3 4 later-asks -> -5 7 }T
' to-caller is hook
T{ 3 4 ' hooked catch nip nip -> native-caller }T
T{ ' noop is hook 3 4 hooked -> 7 }T

\ ---- The same codes from the system, and the stacks are as before.
T{ 1 2 ' bad-place code-of 1 2 ' zero-divided code-of -> -9 -10 }T
T{ 1 2 ' endless code-of 0< -> true }T
T{ 1 2 bad-codes 1 2 bad-codes = -> true }T

T{ ' + ' odd-one-1 ' replace-word catch nip nip -> native-replace }T

T{ refused-again ' by-turns native-word? -> -2 true }T
.( native/rules.fs: all tests passed) cr bye
