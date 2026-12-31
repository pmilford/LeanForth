\ Gforth's own x86-64 assembler (arch/amd64/asm.fs), writing into a region of ours, its
\ instructions under names that end in a comma. A general tool with no Lean knowledge;
\ untrusted. Loaded only where native-host? is true (noted.fs).
\
\ Gforth's assembler writes every byte of an instruction. This file adds three things.
\ (1) Names of our own in the word list lf-native: the assembler's (AND, IF, HERE) hide
\ Forth's, so its word list is searched only while this file loads. (2) Its writing
\ words go through a table, >codes; with-codes puts ours in, which writes to the region
\ and stops at its end. (3) Repairs. Of the forms that Gforth 1.0 gets wrong
\ (docs/development/gforth-report/) these would be met here:
\   movzx               a prefix in the wrong place: another instruction
\   sil and bpl         the encodings of dl and cl; the low byte of si is .b with si
\   DI) with r8 to r15  as the index: its high bit is lost
\   rel) call, jmpif     one byte too far
\   R#)                 takes the distance and not the address
\   r12 as a base       another address: refused here (native-form)
\   bp or r13 as a base without an offset: ours always has one, also when it is 0
\ Of two registers imul into ax means another instruction, so imul, takes the opcode's
\ own word. No jump keeps four bytes for a target not known yet: see jump-later,.
\ The processor has no form with rsp as an index: refused here too.
\
\ Registers are numbers, rax = 0 to r15 = 15; reg ( n -- r ) is the assembler's operand.
\ Operands come in the assembler's order, source before destination; a cell of memory is
\ disp base. Offsets and immediate numbers have 32 bits (n32? asks).
\
\ An instruction waits in the assembler's variables until its last word writes it, and a
\ THROW between leaves a remnant that would change the next one, in silence. So with-codes
\ begins with the assembler's reset, and whoever catches a THROW inside it calls g-reset
\ before the next instruction.
\
\ Each form is written once: the assembler runs some hundred words for an instruction,
\ and the same few thousand forms come again and again. So the bytes that an instruction
\ word laid down for its operands are kept in a table (forms) and copied the next time.
\ What depends on the place or is one of many numbers (a distance, a constant) is a hole
\ in such a form, filled in after the copy. The bytes are the assembler's own either way.
\ (No memo.fs: the table never grows, as it is written while code is made, and the last
\ form of a place stays, so that nothing is ever to be taken out.)
\
\ THROW codes: native-full (-4140), the region has no room; native-far (-4141), a target
\ out of reach; native-form (-4142), an operand that has no right encoding, or a size said
\ before a number (lit,).
\ State: the region and its one pointer; the assembler's variables; the table of forms.
\ Single-threaded.
\ Example:
\   lf-native order+
\   : three, ( -- addr ) code-aligned 3 r8 lit, ret, ;
\   ' three, with-codes code-used . order-   \ prints: 7

base @ decimal
require ./noted.fs
require ../portability.fs
require ../bounds.fs
require ../hash32.fs

lf-lib-private module-open
lf-lib set-current
-4140 constant native-full
-4141 constant native-far
-4142 constant native-form
wordlist constant lf-native
module-close

lf-native module-open
\ ---- The region: 256 MB, or a quarter of a smaller dictionary. LeanForth's words fill
\ 2.7 MB of it, all functions of Lean would fill 126; what stays empty costs none. (So
\ it is a section of Gforth's of its own: for each cell allotted in the dictionary Gforth
\ writes down a place in the source, which took as much memory again, and 0.15 seconds.)
\ Where the system gives no such stretch of addresses, a page: nothing finds room in it,
\ so that all stays Forth, and the run goes on.
: region-of ( u -- ) s" in-region" ['] extra-section execute-parsing ;
: region-got ( u -- u' )
  dup 4096 + ['] region-of catch if 2drop 4096 8192 region-of then ;
268435456 unused 4 / umin region-got constant code-size
: region-made ( -- addr ) here 4095 + -4096 and dup code-size + here - allot ;
' region-made in-region constant code-base
create code-state code-base , code-base code-size + ,   \ the next free byte, the end
: code-here ( -- addr ) code-state @ ;
: code-end ( -- a-addr ) code-state cell+ ;
: code-used ( -- n ) code-here code-base - ;
: code-allot ( n -- )
  code-here + dup code-end @ u> if native-full throw then code-state ! ;
: code-byte ( c -- ) code-here 1 code-allot c! ;
: code-cell ( x -- ) code-here cell code-allot ! ;
: code-aligned ( -- addr ) code-here negate 15 and code-allot code-here ;
: far-throw ( flag -- ) if native-far throw then ;

\ ---- Gforth's words that are used, under names of our own.
also assembler context @ previous constant asm-words
: asm: ( "theirs" "ours" -- )
  parse-name asm-words find-name-in dup 0= abort" not in Gforth's assembler"
  name>interpret alias ;
asm: mov g-mov  asm: lea g-lea  asm: xchg g-xchg  asm: test g-test  asm: test# g-test#
asm: add g-add  asm: sub g-sub  asm: and g-and  asm: or g-or  asm: xor g-xor
asm: cmp g-cmp  asm: shl g-shl  asm: shr g-shr  asm: sar g-sar
asm: not g-not  asm: neg g-neg
asm: push g-push  asm: pop g-pop  asm: ret ret,  asm: imul g-imul  asm: call g-call
asm: jmp g-jmp  asm: jmpif g-jmpif  asm: setif g-setif  asm: d) g-d) 
asm: i) g-i)  asm: disp g-disp  asm: disp# g-disp#  asm: r#) g-r#)  asm: rel) g-rel)
asm: # g-#  asm: l# g-l#  asm: .d long  asm: .w short  asm: .b byte  asm: -rex g-plain
asm: modf, g-modf  asm: mod0f two-byte  asm: cmovif g-cmovif  asm: >codes g->codes
asm: .amd64 g-reset  asm: .64now g-64now  asm: byte? g-byte?
: ours+rel ( -- ) ;
create our-codes ' code-byte , ' code-here , ' code-allot , ' c! , ' ours+rel ,
\ Run xt with the assembler writing to the region.
: with-codes ( i*x xt -- j*x )
  g->codes @ >r  our-codes g->codes !  g-reset  catch  g-reset  r> g->codes !  throw ;

\ ---- Operands.
0 constant rax  1 constant rcx  2 constant rdx  3 constant rbx  4 constant rsp
5 constant rbp  6 constant rsi  7 constant rdi  8 constant r8   9 constant r9
10 constant r10  11 constant r11  13 constant r13  14 constant r14  15 constant r15
\ The assembler's own number: mode 3, the low three bits twice, the high bit apart.
: its-number ( n -- r ) dup 7 and 9 * 192 + swap 8 and 13 lshift or ;
: numbers, ( n -- ) 0 ?do i its-number , loop ;
create reg-table 16 numbers,
: reg ( n -- r ) cells reg-table + @ ;
1 31 lshift constant 2^31
: n32? ( n -- flag ) 2^31 negate 2^31 within ;
: usable ( n32 -- n32 ) dup n32? 0= if native-form throw then ;
: mem ( disp base -- m ) dup 12 = if native-form throw then swap usable swap reg g-d) ;
\ base + index, with an offset 0 of one byte.
: mem+index ( base index -- m )
  dup rsp = if native-form throw then  swap reg swap reg g-i)
  0 g-disp !  1 g-disp# !  64 or ;
: from-to ( src dst -- r-dst r-src ) reg swap reg ;

\ ---- Instructions kept: the word, its operands (0 for each that it does not take) and
\ the bytes it laid down, at most 16. One place for a hash: the last one stays.
begin-structure /form   \ 64 bytes: a line of the processor's cache
  field: form-word   3 cells +field form-operands
  field: form-size   2 cells +field form-bytes
  field: form-spare
end-structure
8192 constant forms#
create forms forms# /form * allot   forms forms# /form * erase
: form-at ( a b c xt -- form )
  {: a b c xt :}  a b hash-cell c hash-cell xt hash-cell   \ (their order counts)
  hash-folded forms# 1- and /form * forms + ;
: form-of? ( a b c xt form -- flag )
  {: a b c xt f :}  f form-word @ xt = if
    f form-operands dup @ a = if cell+ dup @ b = if cell+ @ c = exit then then drop then
  false ;
\ (Sixteen bytes are written, whatever the size; so the region must have room for them.)
: form-fits? ( -- flag ) code-here 16 + code-end @ u<= ;
: form-copied ( form -- ) dup form-bytes 2@ code-here 2!  form-size @ code-allot ;
: form-kept ( a b c xt from form -- )
  {: a b c xt from f :}  code-here from - dup 16 u> if drop exit then  f form-size !
  from 2@ f form-bytes 2!  f form-operands {: to :}
  a to !  b to cell+ !  c to 2 cells + !  xt f form-word ! ;
\ long, short or byte was said and waits for its instruction, which is another one then.
: prefixed? ( -- flag ) g-64now @ 0= g-byte? @ or ;
\ What xt lays down for a b c, which it takes: copied, or made and kept.
: laid-down ( a b c xt -- )
  prefixed? if execute exit then
  {: a b c xt :}  a b c xt form-at {: f :}
  a b c xt f form-of? form-fits? and if f form-copied exit then
  code-here {: from :}  a b c xt execute  a b c xt from f form-kept ;
\ n kept: NAMES... defines each of these instruction words of n operands again, as one
\ that goes through the table. What was defined before goes on with the old one.
: dropping ( xt n -- xt' )   \ xt behind n cells that it does not know of
  {: xt n :}  :noname  n 0 ?do postpone drop loop  xt compile,  postpone ; ;
: kept-again ( c-addr u n -- )   \ : mov, 0 [: drop mov, ;] laid-down ;
  3 swap - {: a u n :}  a u get-current find-name-in name>interpret n dropping {: xt :}
  a u get-current ['] : named-in  n 0 ?do 0 postpone literal loop
  xt postpone literal  postpone laid-down  postpone ; ;
: kept: ( n "names"... -- )
  warnings @ {: n told :}  warnings off
  begin parse-name dup while n kept-again repeat 2drop  told warnings ! ;

\ ---- Between memory and registers: 8 bytes, or fewer with zeros above.
: ld, ( disp base reg -- ) >r mem r> reg g-mov ;
: ld32, ( disp base reg -- ) long ld, ;
: ld8, ( disp base reg -- ) long >r mem r> reg 182 two-byte ;
: ld16, ( disp base reg -- ) long >r mem r> reg 183 two-byte ;
: st, ( reg disp base -- ) mem swap reg swap g-mov ;
: st32, ( reg disp base -- ) long st, ;
: st16, ( reg disp base -- ) short st, ;
: st8, ( reg disp base -- ) byte st, ;
: st#, ( n32 disp base -- ) mem swap usable g-l# g-mov ;
: lea, ( disp base reg -- ) >r mem r> reg g-lea ;
: lea+, ( base index reg -- ) >r mem+index r> reg g-lea ;
: add-to, ( reg disp base -- ) mem swap reg swap g-add ;
: mem-with# ( n32 disp base -- m n ) mem swap usable g-# ;
: add#-to, ( n32 disp base -- ) mem-with# g-add ;
: add#-to32, ( n32 disp base -- ) long add#-to, ;
: cmp#-with32, ( n32 disp base -- ) long mem-with# g-cmp ;
: cmp-with, ( disp base reg -- ) >r mem r> reg g-cmp ;
3 kept: ld, ld32, ld8, ld16, st, st32, st16, st8, st#, lea, lea+,
3 kept: add-to, add#-to, add#-to32, cmp#-with32, cmp-with,

\ ---- Registers.
: mov, ( src dst -- ) 2dup = if 2drop exit then from-to swap g-mov ;
: add, ( src dst -- ) from-to swap g-add ;   : sub, ( src dst -- ) from-to swap g-sub ;
: and, ( src dst -- ) from-to swap g-and ;   : or, ( src dst -- ) from-to swap g-or ;
: xor, ( src dst -- ) from-to swap g-xor ;   : cmp, ( src dst -- ) from-to swap g-cmp ;
: tested ( reg -- ) reg dup g-test ;         : test, ( src dst -- ) from-to swap g-test ;
: with# ( n32 reg -- r ) reg swap usable g-# ;
: add#, ( n32 reg -- ) with# g-add ;
: and#, ( n32 reg -- ) with# g-and ;         : or#, ( n32 reg -- ) with# g-or ;
: xor#, ( n32 reg -- ) with# g-xor ;         : cmp#, ( n32 reg -- ) with# g-cmp ;
: test#, ( n32 reg -- ) reg swap usable g-l# g-test# ;
: bit0-tested, ( reg -- ) reg 1 g-# byte g-test ;
: sub#, ( n32 reg -- ) with# g-sub ;         : sub32#, ( n32 reg -- ) long sub#, ;
: low32, ( src dst -- ) long from-to swap g-mov ;   \ zeros above
: low8, ( src dst -- ) from-to swap 182 two-byte ;  \ zeros above
: shl#, ( n reg -- ) with# g-shl ;           : shl-cl, ( reg -- ) reg g-shl ;
: shr#, ( n reg -- ) with# g-shr ;           : shr-cl, ( reg -- ) reg g-shr ;
: sar#, ( n reg -- ) with# g-sar ;           : sar-cl, ( reg -- ) reg g-sar ;
: not, ( reg -- ) reg g-not ;                : neg, ( reg -- ) reg g-neg ;
: push, ( reg -- ) reg g-push ;               : pop, ( reg -- ) reg g-pop ;
: xchg, ( reg reg -- ) from-to g-xchg ;
: imul, ( src dst -- ) from-to swap 175 two-byte ;
: imul#, ( src n32 dst -- ) rot reg swap reg rot usable g-l# g-imul ;
\ A number: 0 by xor, which changes the flags; keep-lit, never does. Three forms: 4 bytes
\ with zeros above, 4 with their sign above, 8. In each the number is a hole at the end.
: 0..u32? ( n -- flag ) 32 rshift 0= ;
: zero, ( reg -- ) dup long xor, ;
: u32-lit, ( reg -- ) reg long 1 g-l# g-mov ;
: n32-lit, ( reg -- ) reg -1 g-l# 0 199 g-modf ;
: cell-lit, ( reg -- ) reg 1 63 lshift g-# g-mov ;
3 kept: imul#,
2 kept: mov, add, sub, and, or, xor, cmp, test, add#, and#, or#, xor#, cmp#, test#, sub#,
2 kept: sub32#, low32, low8, shl#, shr#, sar#, xchg, imul,
1 kept: bit0-tested, shl-cl, shr-cl, sar-cl, not, neg, push, pop,
1 kept: zero, u32-lit, n32-lit, cell-lit,
\ (A size said before would change where the hole is.)
: ?no-prefix ( -- ) prefixed? if native-form throw then ;
: keep-lit, ( n reg -- )
  ?no-prefix
  over 0..u32? if u32-lit, code-here 4 - l! exit then
  over n32? if n32-lit, code-here 4 - l! exit then  cell-lit, code-here cell - ! ;
: lit, ( n reg -- ) ?no-prefix  over if keep-lit, else nip zero, then ;

\ ---- Conditions: the processor's codes; the opposite one is 1 xor.
2 constant cc-u<   3 constant cc-u>=   4 constant cc-=    5 constant cc-<>
6 constant cc-u<=  7 constant cc-u>    8 constant cc-0<   9 constant cc-0>=
12 constant cc-<   13 constant cc->=   14 constant cc-<=  15 constant cc->
: cmov, ( src dst cc -- ) >r from-to swap r> g-cmovif ;
\ From a condition 1 or 0, or a Forth flag, which loses the flags.
: bool, ( cc reg -- ) tuck reg swap g-setif  dup low8, ;
: flag, ( cc reg -- ) tuck bool, neg, ;
3 kept: cmov,
2 kept: bool, flag,

\ ---- Jumps and calls. The distance is a hole of four bytes: a forward one is laid down
\ with the hole's place kept, and lands says where it goes. A jump over less than 128
\ bytes whose target is known is Gforth's short form. (near measures from the start of the
\ instruction, so the last few bytes of the 2 GB ahead are refused as well.)
: near ( addr -- addr ) dup code-here - n32? 0= far-throw ;
: later ( -- addr ) code-here 1048576 + ;
: call-far, ( -- ) later g-rel) g-plain g-call ;
: jump-far, ( -- ) later g-rel) g-jmp ;
: jump-far-if, ( cc -- ) later g-plain swap g-jmpif ;
0 kept: call-far, jump-far,
1 kept: jump-far-if,
: its-place ( -- at ) code-here 4 - ;
: call-later, ( -- at ) call-far, its-place ;
: jump-later, ( -- at ) jump-far, its-place ;
: jump-if-later, ( cc -- at ) jump-far-if, its-place ;
: lands-at ( addr at -- ) tuck 4 + - dup n32? 0= far-throw swap l! ;
: lands ( at -- ) code-here swap lands-at ;
: soon? ( addr -- flag ) code-here 2 + - -128 128 within ;
: call, ( addr -- ) near call-later, lands-at ;
: jump, ( addr -- )
  near dup soon? if g-rel) g-jmp else jump-later, lands-at then ;
: jump-if, ( addr cc -- )
  over near soon? if g-plain g-jmpif else jump-if-later, lands-at then ;
\ The same in two bytes, over at most 127.
: hop, ( -- ) code-here 2 + g-rel) g-jmp ;
: hop-if, ( cc -- ) code-here 2 + swap g-jmpif ;
0 kept: hop,
1 kept: hop-if,
: soon-place ( -- at ) code-here 1- ;
: jump-soon, ( -- at ) hop, soon-place ;
: jump-if-soon, ( cc -- at ) hop-if, soon-place ;
: lands-soon ( at -- )
  code-here over 1+ - dup -128 128 within 0= far-throw swap c! ;
: jump-reg, ( reg -- ) reg g-jmp ;
: jump-by, ( disp base -- ) mem g-jmp ;      \ to the address that the cell holds
: call-by, ( disp base -- ) mem g-call ;
1 kept: jump-reg,
2 kept: jump-by, call-by,

\ ---- An address of the dictionary or of the region, held by its distance: a hole, too.
: distant ( n -- m ) later code-here - swap - g-r#) ;   \ n: the size of the instruction
: lea-far, ( reg -- ) reg 7 distant swap g-lea ;
: ld-far, ( reg -- ) reg 7 distant swap g-mov ;
: call-by-far, ( -- ) 6 distant g-call ;
1 kept: lea-far, ld-far,
0 kept: call-by-far,
: lea-later, ( reg -- at ) lea-far, its-place ;
: lea-abs, ( addr reg -- ) swap near swap lea-later, lands-at ;
: ld-abs, ( a-addr reg -- ) swap near swap ld-far, its-place lands-at ;
: call-abs, ( a-addr -- ) near call-by-far, its-place lands-at ;   \ to what it holds
module-close
base !
