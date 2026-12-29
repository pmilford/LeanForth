\ Machine code for finished colon words, by Gforth's own assembler. A general tool with no
\ Lean knowledge; untrusted. What it does and why: docs/design/MACHINE_CODE.md.
\
\ gforth-fast keeps a colon word as a row of cells and runs it cell by cell. This file makes
\ a second form of it, x86-64 code that keeps the stack in registers, calls by CALL and
\ holds short words in place of a call. The colon word stays the definition: its source,
\ its execution token and its cells but the first, which leads to the machine code.
\
\   words-translated ( xt -- n )  translates every colon word that a word list, a deferred
\       word or a translated word names, and gives how many have machine code now. xt
\       ( addr -- class ) says of a word, by the address of its body, what may become of it:
\       threaded-word    it stays as it is, and is called in the engine
\       inner-word       translated for calls from translated words; other callers, and its
\                        execution token, reach the definition
\       translated-word  every caller reaches the machine code
\   native-engine? ( -- flag )  whether this Gforth is the one that all this was made for:
\       the code of every primitive that is replaced, and of those that lay down what the
\       replacements rely on, gives the recorded sum. words-translated asks it, and then
\       runs some small words both ways, before it changes the first word; else it changes
\       nothing and gives 0.
\   native-word? ( xt -- flag )  whether the machine code is reached by xt
\   why-threaded ( xt -- n )  0 for a word with machine code, else the THROW code that ended
\       its translation: native-unknown, native-caller, native-form, native-full
\
\ Load noted.fs before every file whose words are to be translated, then this file, and
\ call words-translated once, when all is loaded. Words made later stay threaded, and run
\ beside the translated ones.
\
\ What stays threaded: a word with a primitive that prims.fs does not know, one longer
\ than steps-most, and one that uses its caller's return address (r> drop exit). A call of
\ such a one from a translated word would hand it an address it cannot read, so its callers
\ stay threaded too, and it THROWs native-caller when machine code reaches it by an
\ execution token.
\ replace-word and other changes of a finished body do not reach its machine code.
\
\ State: the region (asm.fs), written before the first translated word runs, and the list of
\ words. Single-threaded while it translates; the code itself may run in any task.
\ Example:
\   require lib/native/noted.fs
\   : larger ( a b -- n ) 2dup < if swap then drop ;
\   require lib/native/translate.fs
\   : every-word ( addr -- class ) drop translated-word ;
\   ' every-word words-translated drop
\   3 5 larger .   \ prints: 5

base @ decimal
require ./noted.fs

lf-lib-private module-open
lf-lib set-current
0 constant threaded-word   1 constant inner-word   2 constant translated-word
module-close

native-host? [if]
require ./prims.fs

lf-native module-open
\ ---- One word.
: work-begun ( -- )
  nw /native-work erase  only-r8  1 nw w-memory !
  labels slab-clear  jumps-open slab-clear  floors slab-clear ;
: shares-locals? ( -- flag )
  steps slab-count 0 ?do i step takes-address? if true unloop exit then loop false ;
: run-step ( step -- )
  dup step-op @ dup op-operands @ if swap step-operand @ swap else nip then
  op-run @ execute ;
\ After a jump only the bounds of spliced bodies count.
: dead-step ( step -- )
  step-op @ dup entered-op = if drop floor-raised exit then
  left-op = spliced-here? and if floor-lowered then ;
: step-coded ( i -- )
  dup label? if dup arrived then
  step nw w-dead @ if dead-step else run-step then ;
: steps-coded ( -- )
  0 begin dup steps slab-count < while
    dup op-number !  step-coded  op-number @ 1+ repeat drop ;
\ The machine code of a word, words of at most n cells in place of their calls.
: translated ( xt n -- addr )
  body-read work-begun  shares-locals? nw w-shared !  code-aligned
  steps-coded  nw w-dead @ 0= if unknown then  jumps-landed ;

\ ---- The words. word-code is an address, or the THROW code (negative) for none.
begin-structure /word
  field: word-xt
  field: word-code
  field: word-class
  field: word-calls    \ its first call in calls; the next word's is its end
end-structure
create words-found /slab allot   /word 1000000 words-found slab-init ok-or-full
create word-of /memo allot       1 1 word-of memo-init ok-or-full   \ xt to its number + 1
: found ( i -- word ) words-found slab-at ;
: word-found ( xt -- word | 0 ) 0 word-of memo-or-0 dup if 1- found then ;
: coded? ( word -- flag ) word-code @ 0> ;
\ Whether x is the xt of a colon word: any cell may be asked.
: colon-xt? ( x -- flag )
  dup 7 and if drop false exit then
  dup dup in-dictionary? swap code-field + in-dictionary? and
  if colon? else drop false then ;
defer class-of ( addr -- class )
: word-wanted ( x -- )
  dup colon-xt? 0= if drop exit then  dup word-found if drop exit then
  words-found slab-claim-one ok-or-full {: xt word :}
  words-found slab-count xt 0 word-of memo! ok-or-full
  xt word word-xt !  0 word word-code !  0 word word-calls !
  xt >body class-of word word-class ! ;
defer a-deferred
: deferred? ( xt -- flag ) >code-address ['] a-deferred >code-address = ;
: target-wanted ( xt -- ) dup deferred? if >body @ word-wanted else word-wanted then ;
: name-wanted ( nt -- true ) name>interpret ?dup if target-wanted then true ;
\ (Not this tool's own, which are done when the first translated word runs.)
: list-wanted ( wid -- )
  dup lf-native = over op-words = or if drop else
    ['] name-wanted swap traverse-wordlist then ;
: steps-wanted ( -- ) steps slab-count 0 ?do i step step-operand @ word-wanted loop ;

\ ---- All of them: first with short words in place, then without.
12 constant splice-most
: attempt ( xt n -- addr true | code false )
  code-here calls slab-count {: at calls-then :}
  ['] translated catch dup 0= if drop true exit then
  nip nip  at code-state !  calls-then calls slab-cut  false ;
: best-attempt ( xt -- addr | code )
  dup splice-most attempt if nip exit then
  native-full = if drop native-full exit then  0 attempt drop ;
\ A threaded word is only looked at: whether it uses its caller's return address.
: word-tried ( word -- )
  calls slab-count over word-calls !
  code-here calls slab-count {: word at n :}
  word word-xt @ best-attempt
  word word-class @ threaded-word = if
    at code-state !  n calls slab-cut  dup 0> if drop native-unknown then then
  word word-code ! ;
: all-tried ( -- )
  0 begin dup words-found slab-count < while
    dup found dup word-tried  word-class @ if steps-wanted then 1+ repeat drop ;

\ ---- Calls get their targets.
create engine-ways /memo allot   1 1 engine-ways memo-init ok-or-full   \ xt to engine-call,'s code
: engine-way ( xt -- addr )
  dup 0 engine-ways memo@ if nip exit then
  dup engine-call, tuck swap 0 engine-ways memo! ok-or-full ;
: calls-of ( i -- end first )
  dup 1+ dup words-found slab-count < if found word-calls @ else drop calls slab-count then
  swap found word-calls @ ;
: call-target ( k -- xt ) calls slab-at @ ;
: uses-caller? ( xt -- flag )
  word-found dup if word-code @ native-caller = then ;
\ A caller of a word that uses its caller's return address stays threaded.
: calls-user? ( i -- flag )
  calls-of ?do i call-target uses-caller? if true unloop exit then loop false ;
: users-callers-left ( -- )
  words-found slab-count 0 ?do
    i found coded? if i calls-user? if native-unknown i found word-code ! then then loop ;
: target-code ( xt -- addr )
  dup word-found dup if dup coded? if nip word-code @ exit then then drop engine-way ;
: call-directed ( k -- ) calls slab-at 2@ target-code swap lands-at ;
: calls-directed ( -- )
  words-found slab-count 0 ?do
    i found coded? if i calls-of ?do i call-directed loop then loop ;

\ ---- The first cells that will lead to machine code: a body's address, its new first cell.
create changes /slab allot   2 cells 1000000 changes slab-init ok-or-full
: change ( xt addr -- ) swap >body swap changes slab-2push ok-or-full ;
: way-in-made ( word -- )
  dup coded? 0= if drop exit then  dup word-class @ translated-word <> if drop exit then
  code-here 7 + -8 and code-here - code-allot
  dup word-code @ way-in,  swap word-xt @ swap change ;
: guarded ( word -- )
  dup word-code @ native-caller <> if drop exit then
  dup word-class @ threaded-word = if drop exit then
  word-xt @ dup >body @ guard, change ;
: each-word ( xt -- ) words-found slab-each ;
: ways-in-made ( -- )
  code-aligned ['] way-in-made each-word ways-end  ['] guarded each-word ;
\ Done twice it is undone.
: exchanged ( a-addr -- ) dup 2@ {: change body cell :}  body @  cell body !  change ! ;
: exchanged-from ( end first -- ) ?do i changes slab-at exchanged loop ;

\ ---- Whether this is the engine: the machine code of each primitive that is replaced, up
\ to its jump, and of those that other parts of the engine's layout can be read from.
create roles ' a-colon , ' a-deferred , ' lp! , ' rp! , ' sp! , ' fp! , ' up! , ' flit ,
  ' f+ , ' um* , ' throw ,
11 constant roles#
: jump-rax? ( addr -- flag ) dup c@ 255 =  swap 1+ c@ 224 =  and ;
: code-sum ( sum xt -- sum' )
  >code-address dup 200 + swap ?do
    i jump-rax? if unloop exit then  16777619 *  i c@ xor loop ;
: op-sum ( sum a-addr -- sum' )
  @ dup op-replaced @ if op-prim @ code-sum else drop then ;
: engine-sum ( -- sum )
  0  ['] op-sum ops memo-each
  roles# 0 do i cells roles + @ code-sum loop
  dup 32 rshift xor 4294967295 and ;
create engines-known 1244677284 ,   \ sums: Gforth 1.0.0, gforth-fast, GCC 13.3
1 constant engines#
lf-lib set-current
: native-engine? ( -- flag )
  engine-sum false engines# 0 do over i cells engines-known + @ = or loop nip ;
lf-native set-current

\ ---- Small words run both ways before any other is changed: each ( a b c -- n ).
variable t-cell
defer t-later
1 62 lshift constant t-large
: t-longer ( a b -- n ) 2dup < if swap then drop ;
: t-deep ( n -- n' ) dup 0> if 1- recurse 2 + then ;
: t-leaves ( a b c -- a ) >r >r r@ 1 and if 7 throw then 2r> 2drop ;
: t-stack ( a b c -- n ) 2dup + >r rot swap over - r> * + xor ;
: t-most ( a b c -- n ) t-longer t-longer ;
: t-recursion ( a b c -- n ) 7 and t-deep -rot 2drop ;
: t-sum ( a b c -- n ) 15 and 0 ?do i + swap 1+ swap loop - ;
: t-down ( a b c -- n ) drop 7 and -20 swap do i xor -3 +loop ;
: t-early ( a b c -- n ) 0 do i 9 = if drop i unloop exit then 1+ loop 5 * + ;
: t-ends ( a b c -- n ) 7 and 1+ t-early ;
: t-locals ( a b c -- n ) {: a b c :} a b and c or  b to a  a c - xor ;
: t-address ( a b c -- n ) {: a W^ b c :} a b +!  c b @ + ;
: t-gives ( a b c -- n ) 1 and ?dup if + else 1+ then xor ;
: t-gives-not ( a b c -- n ) 1 and ?dup 0= if 9 then - xor ;
: t-memory ( a b c -- n ) t-cell ! t-cell +! t-cell @ t-cell c@ + + ;
: t-token ( a b c -- n ) ['] t-longer execute swap ['] negate execute max ;
: t-defers ( a b c -- n ) t-later xor ;
: t-shifts ( a b c -- n ) 63 and lshift swap 2/ 3 rshift umin ;
: t-divides ( a b c -- n ) 1 or / + ;
: t-throws ( a b c -- n ) ['] t-leaves catch if 2drop drop 1 else 2 + then ;
: t-pairs ( a b c -- n ) 2>r 2r@ + r> r> - * + ;
: t-user ( a b c -- n ) base @ + within if 1 else 2 then ;
: t-loops ( a b c -- n ) 3 and 0 ?do 4 0 do i j * + loop loop xor ;
: t-far ( a b c -- n ) + t-large + 1+ < if 3 else 4 then ;
create small-words ' t-stack , ' t-most , ' t-recursion , ' t-sum , ' t-down , ' t-ends ,
  ' t-locals , ' t-address , ' t-gives , ' t-gives-not , ' t-memory , ' t-token ,
  ' t-defers , ' t-shifts , ' t-divides , ' t-throws , ' t-pairs , ' t-user , ' t-loops ,
  ' t-far ,
20 constant small-words#   ' t-longer is t-later
create inputs 0 , 1 , -1 , 7 , -20 , 65535 , max-n , 3 , 256 , -5 , 12 , 40 ,
: input ( k i -- x ) + 12 mod cells inputs + @ ;
: small-run ( k xt -- n )   \ (a missing or extra item changes the sum too)
  depth >r  over 0 input  2 pick 5 input  3 pick 10 input  3 roll execute
  depth r> - 1000 * + nip ;
: small-sum ( -- sum )
  0 small-words# 0 do 12 0 do
    16777619 *  i j cells small-words + @ small-run xor loop loop ;
: small-wanted ( -- )
  small-words# 0 do i cells small-words + @ word-wanted loop ;
: small? ( word -- flag )
  word-xt @ false small-words# 0 do over i cells small-words + @ = or loop nip ;
: own-class ( addr -- class ) drop translated-word ;
\ They are found first, so their changes are the first ones.
: small-changes ( words -- n )
  0 swap 0 ?do i found coded? if 1+ then loop ;
: both-ways-same? ( n -- flag )
  small-sum  over 0 exchanged-from  small-sum  rot 0 exchanged-from  = ;

\ ---- All together.
: all-made ( xt -- n )   \ how many of the changes are the small words'
  ['] own-class is class-of  small-wanted all-tried  words-found slab-count
  swap is class-of  ['] list-wanted map-vocs all-tried
  users-callers-left calls-directed ways-in-made  small-changes ;
: given-back ( -- )
  notes-forgotten  engine-ways memo-free  changes slab-free  calls slab-free
  steps slab-free  labels slab-free  jumps-open slab-free ;
: made-and-tried ( xt -- n )
  ['] all-made with-codes both-ways-same? if
    changes slab-count dup 0 exchanged-from else 0 then ;
lf-lib set-current
: words-translated ( xt -- n )
  native-engine? 0= if noted-end drop 0 exit then
  notes-indexed noted-end  ['] made-and-tried catch if drop 0 then  given-back ;
: why-threaded ( xt -- n )
  word-found dup 0= if drop native-unknown exit then
  word-code @ dup 0> if drop 0 then ;
: native-word? ( xt -- flag )
  dup why-threaded if drop false exit then  word-found word-class @ translated-word = ;
module-close
[else]
lf-lib-private module-open
lf-lib set-current
: words-translated ( xt -- 0 ) drop 0 ;
: native-engine? ( -- false ) false ;
: native-word? ( xt -- false ) drop false ;
module-close
[then]
base !
