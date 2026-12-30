\ Machine code for finished colon words, by Gforth's own assembler. A general tool with
\ no Lean knowledge; untrusted. What it does and why: docs/design/MACHINE_CODE.md.
\
\ gforth-fast keeps a colon word as a row of cells and runs it cell by cell. This file
\ makes a second form of it, x86-64 code that keeps the stack in registers, calls by
\ CALL and holds short words in place of a call. The colon word stays the definition:
\ its source, its execution token and its cells but the first, which leads to the
\ machine code.
\
\   words-translated ( xt -- n )  translates every colon word that a word list, a
\       deferred word or a translated word names, and gives how many have machine code
\       now, or, when nothing was changed, a THROW code (below). Once in a process, and
\       before the first context-new (lib/context.fs): its state is only read after that.
\       xt ( addr -- class ) says of a word, by the address of its body, what may become
\       of it: threaded-word    it stays as it is, and is called in the engine
\       inner-word       translated for calls from translated words; other callers, and
\                        its execution token, reach the definition
\       translated-word  every caller reaches the machine code
\   native-engine? ( -- flag )  whether this Gforth is the one that all this was made
\       for: the code of every primitive that is replaced, and of those that lay down
\       what the replacements rely on, gives the recorded sum. words-translated asks it,
\       and then runs some small words both ways, before it changes the first word.
\   native-word? ( xt -- flag )  whether the machine code is reached by xt
\   why-threaded ( xt -- n )  0 for a word with machine code, else the THROW code that
\       ended its translation: native-unknown, native-refused, native-caller, native-form,
\       native-full
\
\ Load noted.fs before every file whose words are to be translated, then this file, and
\ call words-translated once, when all is loaded. Words made later stay threaded, and
\ run beside the translated ones.
\
\ What stays threaded: a word with a primitive that is refused (native-refused: it was
\ read to its end), one that could not be read to its end, and one that uses its caller's
\ return address (r> drop exit). A call of such a one from a translated word would hand
\ it an address it cannot read, so its callers stay threaded too; so do those of a word
\ not read to its end, which may do the same. When machine code reaches it by an execution
\ token it THROWs native-caller; only a word of the class threaded-word has no such guard.
\ (Words compiled before noted.fs, Gforth's own, cannot be read; none that a word of ours
\ calls uses its caller's return address.)
\
\ THROW codes: native-refused (-4146). What words-translated gives when it changed
\ nothing: native-other (-4147), another Gforth than the one known; native-differs
\ (-4148), a small word gave another result as machine code; native-none (-4149), no
\ word was translated; or the code of a THROW that ended it, such as native-full.
\ A change of a finished body would not reach its machine code, so Gforth's replace-word
\ is refused afterwards (native-replace). A word that was replaced before stays threaded
\ (native-unknown): its notes are the old body's.
\
\ State: the region (asm.fs), written before the first translated word runs, and the
\ list of words. Single-threaded while it translates; the code itself may run in any
\ task. Example:
\   require lib/native/noted.fs
\   : larger ( a b -- n ) 2dup < if swap then drop ;
\   require lib/native/translate.fs
\   : every-word ( addr -- class ) drop translated-word ;
\   ' every-word words-translated drop
\   3 5 larger .   \ prints: 5

base @ decimal
require ./noted.fs
require ../context.fs

lf-lib-private module-open
lf-lib set-current
-4145 constant native-replace
-4146 constant native-refused   \ the word was read to its end, but stays threaded
-4147 constant native-other     -4148 constant native-differs
-4149 constant native-none
0 constant threaded-word   1 constant inner-word   2 constant translated-word
module-close

native-host? [if]
require ./prims.fs
require ./known-engine.fs
require ./small-words.fs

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
  steps-coded  nw w-dead @ 0= if unknown then
  nw w-refused @ if native-refused throw then  jumps-landed ;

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
: roomless? ( word -- flag )
  dup word-class @ translated-word = swap word-code @ native-full = and ;
\ Whether x is the xt of a colon word: any cell may be asked.
: colon-xt? ( x -- flag )
  dup 7 and if drop false exit then
  dup dup in-dictionary? swap code-field + in-dictionary? and
  if colon? else drop false then ;
defer class-of ( addr -- class )
:noname ( xt -- flag ) >body class-of threaded-word = ; is stays-called?
: word-entered ( xt -- )
  words-found slab-claim-one ok-or-full {: xt word :}
  words-found slab-count xt 0 word-of memo! ok-or-full
  xt word word-xt !  0 word word-code !  0 word word-calls !
  xt >body class-of word word-class ! ;
: word-wanted ( x -- )
  dup colon-xt? 0= if drop exit then
  dup word-found if drop else word-entered then ;
: deferred? ( xt -- flag ) >code-address ['] a-deferred >code-address = ;
\ A name's word, or the one that a deferred name runs now. (One of another class only when
\ a translated word calls it: steps-wanted.)
: name-word ( nt -- xt | 0 )
  name>interpret dup if dup deferred? if >body @ then then ;
: name-wanted ( nt -- true )
  name-word dup colon-xt? if
    dup >body class-of translated-word = if dup word-wanted then then drop true ;
\ (Not this tool's own, which are done when the first translated word runs.)
: list-wanted ( wid -- )
  dup lf-native = over op-words = or if drop else
    ['] name-wanted swap traverse-wordlist then ;
: steps-wanted ( -- ) steps slab-count 0 ?do i step step-operand @ word-wanted loop ;

\ ---- All of them: first with short words in place, then without.
9 constant splice-most   \ cells. Measured with elab: 6 to 12 give the same counts, 24
                         \ costs more at the start than it saves.
: attempt ( xt n -- addr true | code false )
  code-here calls slab-count {: at calls-then :}
  ['] translated catch dup 0= if drop true exit then
  nip nip  g-reset  at code-state !  calls-then calls slab-cut  false ;
: best-attempt ( xt -- addr | code )
  dup splice-most attempt if nip exit then
  native-full = if drop native-full exit then  0 attempt drop ;
\ A threaded word is only looked at: whether it uses its caller's return address.
: looked-at ( xt -- code )
  code-here calls slab-count 2>r  best-attempt
  2r> calls slab-cut code-state !  dup 0> if drop native-refused then ;
: word-tried ( word -- )
  calls slab-count over word-calls !
  dup word-xt @ over word-class @ threaded-word = if looked-at else best-attempt then
  swap word-code ! ;
: all-tried ( -- )
  0 begin dup words-found slab-count < while
    dup found dup word-tried  word-class @ if steps-wanted then 1+ repeat drop ;

\ ---- Calls get their targets.
create engine-ways /memo allot   \ an xt and its engine-call,
1 1 engine-ways memo-init ok-or-full
: engine-way ( xt -- addr )
  dup 0 engine-ways memo@ if nip exit then
  dup engine-call, tuck swap 0 engine-ways memo! ok-or-full ;
: first-call ( i -- k )
  dup words-found slab-count < if found word-calls @ else drop calls slab-count then ;
: calls-of ( i -- end first ) dup 1+ first-call swap first-call ;
: call-target ( k -- xt ) calls slab-at @ ;
: noted-word? ( xt -- flag ) >body 0 noted-ops memo-at 0<> ;
: may-use-caller? ( xt -- flag )
  dup word-found dup 0= if nip exit then
  word-code @ dup 0> over native-refused = or if 2drop false exit then
  native-caller = swap noted-word? or ;
\ A caller of a word that may use its caller's return address stays threaded.
: calls-user? ( i -- flag )
  calls-of ?do i call-target may-use-caller? if true unloop exit then loop false ;
: users-callers-left ( -- )
  words-found slab-count 0 ?do
    i found coded? if i calls-user? if native-refused i found word-code ! then then loop ;
: target-code ( xt -- addr )
  dup word-found dup if dup coded? if nip word-code @ exit then then drop engine-way ;
: call-directed ( k -- ) calls slab-at 2@ target-code swap lands-at ;
: calls-directed ( -- )
  words-found slab-count 0 ?do
    i found coded? if i calls-of ?do i call-directed loop then loop ;

\ ---- The first cells that will lead to machine code: a body's address, its new first
\ cell.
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

\ ---- The small words (small-words.fs), run both ways.
: each-small ( xt -- )   \ xt ( xt' -- )
  {: xt :}  small-words# 0 do i cells small-words + @ xt execute loop ;
: small-wanted ( -- ) ['] word-wanted each-small ;
\ Without machine code of each, running them both ways would show less than it says, or
\ nothing. The reason why one has none ends it all.
: small-coded ( xt -- ) word-found word-code @ 0 min throw ;
: small-made ( -- ) ['] small-coded each-small ;
\ What they call, such as CATCH and its helper, gets code for their calls alone: a
\ threaded word, the checker's too, goes on to run the definition.
: its-file# ( addr -- n ) addr>view view>filename# ;
: own-class ( addr -- class )
  its-file#  small-words @ >body its-file# =
  if translated-word else inner-word then ;
\ They are found first, so their changes are the first ones.
: small-changes ( words -- n )
  0 swap 0 ?do i found coded? if 1+ then loop ;
: both-ways-same? ( n -- flag )
  small-sum  over 0 exchanged-from  small-sum  rot 0 exchanged-from  = ;

\ ---- All together. Machine code of words fills half of the region at most: when that is
\ full the rest stays threaded, and calls and ways in still have room.
: all-coded ( xt -- words )   \ how many of the words are small-words.fs's
  ['] own-class is class-of  small-wanted all-tried  words-found slab-count
  swap is class-of  ['] list-wanted map-vocs all-tried ;
: all-made ( xt -- n )   \ how many of the changes are theirs
  code-end @ >r  code-here r@ + 2/ code-end !  all-coded  r> code-end !
  users-callers-left  calls-directed ways-in-made  small-changes ;
: made-for-use ( xt -- n ) all-made small-made ;
: nothing-made ( -- ) words-found slab-clear  word-of memo-clear ;
: given-back ( -- )
  notes-forgotten  changes slab-free  calls slab-free
  steps slab-free  labels slab-free  jumps-open slab-free ;
: no-replacing ( xt xt -- ) native-replace throw ;
: all-changed ( -- n )
  changes slab-count 0= if native-none throw then
  ['] no-replacing ['] replace-word replace-word
  changes slab-count dup 0 exchanged-from ;
\ making is made-for-use ( x -- n ) but in a test. (After a THROW in both-ways-same? the
\ small words may stay changed: nothing but this test runs them.)
: made-and-tried ( x making -- n )
  with-codes both-ways-same? if all-changed else native-differs throw then ;
: open? ( -- )   \ the state is still ours to write
  context-sealed? abort" translate.fs: words-translated after context-new"
  ways cell+ @ abort" translate.fs: words-translated twice" ;
lf-lib set-current
: words-translated ( xt -- n )
  open?  native-engine? 0= if noted-end drop native-other exit then
  notes-indexed noted-end
  ['] made-for-use ['] made-and-tried catch dup if nip nip nothing-made else drop then
  given-back ;
: why-threaded ( xt -- n )
  word-found dup 0= if drop native-unknown exit then
  word-code @ dup 0> if drop 0 then ;
: without-room ( -- n )
  0 words-found slab-count 0 ?do i found roomless? - loop ;
: native-word? ( xt -- flag )
  dup why-threaded if drop false exit then  word-found word-class @ translated-word = ;
module-close
[else]
lf-lib-private module-open
lf-lib set-current
: words-translated ( xt -- n ) drop native-other ;
: native-engine? ( -- false ) false ;
: native-word? ( xt -- false ) drop false ;
: without-room ( -- 0 ) 0 ;
module-close
[then]
base !
