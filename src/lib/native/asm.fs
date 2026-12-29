\ Gforth's own x86-64 assembler (arch/amd64/asm.fs), writing into a region of ours, its
\ instructions under names that end in a comma. A general tool with no Lean knowledge;
\ untrusted. Loaded only where native-host? is true (noted.fs).
\
\ Gforth's assembler writes every byte of an instruction. This file adds three things.
\ (1) Names of our own in the word list lf-native: the assembler's (AND, IF, HERE) hide
\ Forth's, so its word list is searched only while this file loads. (2) Its writing
\ words go through a table, >codes; with-codes puts ours in, which writes to the region
\ and stops at its end. (3) Repairs. Of the forms that Gforth 1.0.0 gets wrong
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
\ THROW codes: native-full (-4140), the region has no room; native-far (-4141), a target
\ out of reach; native-form (-4142), an operand that has no right encoding.
\ State: the region and its one pointer; the assembler's variables. Single-threaded.
\ Example:
\   lf-native order+
\   : three, ( -- addr ) code-aligned 3 r8 lit, ret, ;
\   ' three, with-codes code-used . order-   \ prints: 7

base @ decimal
require ./noted.fs
require ../portability.fs
require ../bounds.fs

lf-lib-private module-open
lf-lib set-current
-4140 constant native-full
-4141 constant native-far
-4142 constant native-form
wordlist constant lf-native
module-close

lf-native module-open
\ ---- The region: 256 MB, or a quarter of a smaller dictionary. LeanForth's words fill
\ 2 MB of it, all functions of Lean would fill 126; what stays empty costs no memory. (So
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
asm: .amd64 g-reset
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
\ A number: 0 by xor, which changes the flags; keep-lit, never does.
: 0..u32? ( n -- flag ) 32 rshift 0= ;
: keep-lit, ( n reg -- )
  reg over 0..u32? if long swap g-l# g-mov exit then
  over n32? if swap g-l# 0 199 g-modf exit then  swap g-# g-mov ;
: lit, ( n reg -- ) over if keep-lit, else nip dup long xor, then ;

\ ---- Conditions: the processor's codes; the opposite one is 1 xor.
2 constant cc-u<   3 constant cc-u>=   4 constant cc-=    5 constant cc-<>
6 constant cc-u<=  7 constant cc-u>    8 constant cc-0<   9 constant cc-0>=
12 constant cc-<   13 constant cc->=   14 constant cc-<=  15 constant cc->
: cmov, ( src dst cc -- ) >r from-to swap r> g-cmovif ;
\ From a condition 1 or 0, or a Forth flag, which loses the flags.
: bool, ( cc reg -- ) tuck reg swap g-setif  dup low8, ;
: flag, ( cc reg -- ) tuck bool, neg, ;

\ ---- Jumps and calls. A forward one is laid down with a target too far for the short
\ form; its place (of four bytes) is kept, and lands says where it goes.
: near ( addr -- addr ) dup code-here - n32? 0= far-throw ;
: call, ( addr -- ) near g-rel) g-plain g-call ;
: jump, ( addr -- ) near g-rel) g-jmp ;
: jump-if, ( addr cc -- ) >r near g-plain r> g-jmpif ;
: later ( -- addr ) code-here 1048576 + ;
: its-place ( -- at ) code-here 4 - ;
: call-later, ( -- at ) later call, its-place ;
: jump-later, ( -- at ) later jump, its-place ;
: jump-if-later, ( cc -- at ) later swap jump-if, its-place ;
: lands-at ( addr at -- ) tuck 4 + - dup n32? 0= far-throw swap l! ;
: lands ( at -- ) code-here swap lands-at ;
\ The same in two bytes, over at most 127.
: soon-place ( -- at ) code-here 1- ;
: jump-soon, ( -- at ) code-here 2 + jump, soon-place ;
: jump-if-soon, ( cc -- at ) code-here 2 + swap g-jmpif soon-place ;
: lands-soon ( at -- )
  code-here over 1+ - dup -128 128 within 0= far-throw swap c! ;
: jump-reg, ( reg -- ) reg g-jmp ;
: jump-by, ( disp base -- ) mem g-jmp ;      \ to the address that the cell holds
: call-by, ( disp base -- ) mem g-call ;

\ ---- An address of the dictionary or of the region, held by its distance.
7 constant lea-size
: distance ( addr n -- m )   \ n: the size of the instruction
  code-here + - dup n32? 0= far-throw g-r#) ;
: lea-abs, ( addr reg -- ) >r lea-size distance r> reg g-lea ;
: ld-abs, ( a-addr reg -- ) >r lea-size distance r> reg g-mov ;
: call-abs, ( a-addr -- ) 6 distance g-call ;   \ to the address that the cell holds
: lea-later, ( reg -- at ) later swap lea-abs, its-place ;
module-close
base !
