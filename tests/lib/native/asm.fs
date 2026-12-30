\ Tests of src/lib/native/noted.fs, and of asm.fs, Gforth's assembler with its repairs.
\ Each is laid down twice: written by the assembler, then copied from the table of forms.
\ Notes: each primitive of a word with its place. Instructions: every form, over registers,
\ offsets and numbers, has the bytes that GNU objdump read back as the instruction meant
\ (asm-bytes.txt, made by make_asm_bytes.py); every pair of registers too, as most faults of
\ Gforth's assembler show with some registers only. Refusals: an operand without an encoding, a
\ target out of reach, a full region; and nothing left over from a THROW in the middle of
\ an instruction. On a host without the hook or the assembler only that it says so.
\ T{ }T checks results and data-stack depth.
include ../../support/tester.fs
include ../../support/checks.fs
hex require ../../../src/lib/native/noted.fs base @ decimal constant base-after-load

T{ base-after-load -> 16 }T
native-host? 0= [if] .( native/asm.fs: no assembler on this Gforth) cr bye [then]

\ ---- noted.fs: (+ lit 7 xor ;s, five cells, and none of make coverage's counters)
[defined] coverage? [if] coverage? false to coverage? [then]
: noted-one ( a b -- n ) + 7 xor ;
[defined] coverage? [if] to coverage? [then]
create kept 16 cells allot   variable kept#
: keep ( x -- ) kept kept# @ cells + !  1 kept# +! ;
: cell-of ( addr -- i ) ['] noted-one >body - cell / ;
: one-note ( prim addr -- ) cell-of dup 0 5 within if keep keep else 2drop then ;
: one-kept ( i -- place prim ) 2* cells kept + 2@ swap ;
' one-note noted-each
T{ kept# @ -> 8 }T
T{ 0 one-kept 1 one-kept -> 0 ' + 1 ' lit }T
T{ 2 one-kept 3 one-kept -> 3 ' xor 4 ' ;s }T
T{ notes-count 1000 > -> false }T

require ../../../src/lib/native/asm.fs
lf-native order+

\ ---- Bytes as text.
: hex-byte ( c -- ) 0 <# # # #> type ;
: .bytes ( end addr -- ) base @ >r hex ?do i c@ hex-byte loop r> base ! ;
: laid ( c-addr u -- c-addr' u' )   \ the bytes that a piece of Forth lays down
  code-here >r  ['] evaluate with-codes
  code-here r> ['] .bytes >string-execute ;

\ ---- Every form against objdump's reading: a line each, in the file's order.
include ./to-each.fs
512 constant line-size
create line-buffer line-size allot
variable pieces
: right? ( bytes n c-addr u -- ) laid compare 0= ;
: piece ( c-addr u -- )   \ "BYTES FORTH"
  2dup bl scan 1 /string {: a u text n :}
  code-here 2 0 do dup code-state !  a u n - 1- text n right? 0= if   \ (both at one place)
    ." not as objdump read it: " a u type cr -1 throw then loop drop
  1 pieces +! ;
: all-pieces ( fid -- )
  begin line-buffer line-size 2 pick read-line throw while
    line-buffer swap piece repeat 2drop ;
s" ./asm-bytes.txt" open-fpath-file throw 2drop all-pieces
T{ pieces @ 5000 > -> true }T

\ ---- Every instruction word of asm.fs has a line there, so that a new form without one is
\ seen. The two jumps of two bytes are tested below; numbers, makes a table; those whose
\ number or distance is a hole are laid down by lit, and the jumps, which have lines.
s" ./asm-bytes.txt" open-fpath-file throw 2drop slurp-fid 2constant all-lines
: ours-too? ( c-addr u -- flag )
  s"  " 2swap s+ s"  " s+ {: a u :}
  s"  jump-soon, jump-if-soon, hop, hop-if, numbers, zero, u32-lit, n32-lit, cell-lit, "
  s" call-far, jump-far, jump-far-if, lea-far, ld-far, call-by-far, " s+ a u search nip nip ;
: in-a-line? ( c-addr u -- flag )
  s"  " 2swap s+ {: a u :} all-lines a u search nip nip  a free throw ;
: instruction? ( c-addr u -- flag ) dup 1 > -rot + 1- c@ [char] , = and ;
variable without
: looked-at ( nt -- true )
  name>string 2dup instruction? if
    2dup ours-too? if 2drop else
      2dup in-a-line? if 2drop else type ."  has no line" cr 1 without +! then then
  else 2drop then true ;
' looked-at lf-native traverse-wordlist
T{ without @ -> 0 }T

\ ---- The place of a jump that is patched: forward, both signs.
: skips ( -- ) jump-later, 5 rax lit, lands ;
T{ s" skips" laid nip -> 20 }T
T{ s" skips" laid drop 10 s" E905000000" compare -> 0 }T
\ The same in two bytes: at most 127 of them are skipped.
: hops ( -- ) jump-soon, 5 rax lit, lands-soon ;
: hops-if ( -- ) cc-u< jump-if-soon, 5 rax lit, lands-soon ;
T{ s" hops" laid s" EB05B805000000" compare s" hops-if" laid s" 7205B805000000" compare -> 0 0 }T
: hop-over ( n -- ) jump-soon, swap 0 ?do ret, loop lands-soon ;
T{ s" 127 hop-over" laid drop 4 s" EB7F" compare -> 0 }T

\ A jump to a place that is known: two bytes when it is at most 128 back or 127 ahead of the
\ jump's end, whatever the condition.
: opcode-of ( c-addr u -- c-addr 2 ) drop 2 ;
T{ s" code-here 126 - jump," laid s" EB80" compare  s" code-here 127 - jump," laid opcode-of s" E9" compare
   s" code-here 129 + jump," laid s" EB7F" compare  s" code-here 130 + jump," laid opcode-of s" E9" compare
   -> 0 0 0 0 }T
T{ s" code-here 126 - cc-= jump-if," laid s" 7480" compare
   s" code-here 127 - cc-= jump-if," laid opcode-of s" 0F" compare
   s" code-here 129 + cc-= jump-if," laid s" 747F" compare -> 0 0 0 }T

\ ---- What has no right encoding or is out of reach is refused; nothing is laid down.
: refused ( c-addr u -- code n )   \ and by how much the region grew
  code-here >r  ['] evaluate ['] with-codes catch >r  2drop drop
  r> code-here r> - ;
T{ s" 0 12 rax ld," refused -> native-form 0 }T
T{ s" 2147483648 rsi rax ld," refused -> native-form 0 }T
T{ s" 1 12 rax lea," refused -> native-form 0 }T
T{ s" rax rsp rcx lea+," refused -> native-form 0 }T   \ an index that no form has
T{ s" 4294967295 rax add#," refused -> native-form 0 }T
\ A number after long, short or byte (the next instruction has its own size again).
T{ s" short 5 rax lit," refused  s" long 1 40 lshift rax lit," refused  s" byte 0 rax lit," refused
   s" short -5 rax keep-lit," refused -> native-form 0 native-form 0 native-form 0 native-form 0 }T
T{ s" 5 rax lit," laid s" B805000000" compare -> 0 }T
T{ s" 2147483648 0 rsi st#," refused -> native-form 0 }T
T{ s" code-here 1 40 lshift + call," refused -> native-far 0 }T
T{ s" code-here 1 40 lshift - jump," refused -> native-far 0 }T
T{ s" 0 rax lea-abs," refused -> native-far 0 }T
T{ s" 0 rax ld-abs," refused s" 0 call-abs," refused -> native-far 0 native-far 0 }T
T{ s" 128 hop-over" refused drop -> native-far }T

\ ---- The table of forms. An instruction that was laid down is copied: its word does not run
\ again; other operands, another word, more than 16 bytes and a full region do run it.
variable runs
: seven, ( a b c -- ) 1 runs +! 2drop drop 7 0 do ret, loop ;
: long, ( a b c -- ) 1 runs +! 2drop drop 17 0 do ret, loop ;
: seven-of ( a b c -- n ) ['] seven, ['] laid-down with-codes runs @ ;
T{ 1 2 3 seven-of 1 2 3 seven-of -> 1 1 }T
T{ 9 2 3 seven-of 1 9 3 seven-of 1 2 9 seven-of -> 2 3 4 }T
T{ code-used 1 2 3 seven-of drop code-used swap - -> 7 }T
0 runs !
T{ 1 2 3 ' long, ' laid-down with-codes 1 2 3 ' long, ' laid-down with-codes runs @ -> 2 }T
\ (The same operands in another order have a place of their own.)
T{ 1 2 3 4 form-at 2 1 3 4 form-at =  1 2 3 4 form-at 1 3 2 4 form-at = -> false false }T
\ (A form that another took the place of, or an instruction that ended in a THROW, is not
\ taken for one that was kept.)
: fails, ( a b c -- ) 1 runs +! 2drop drop ret, -1 throw ;
0 runs !
: fails-of ( -- ior ) 1 2 3 ['] fails, ['] laid-down ['] with-codes catch >r 2drop 2drop drop r> ;
T{ fails-of fails-of runs @ -> -1 -1 2 }T

\ long, short or byte said before an instruction of the table: it is another one, written by
\ the assembler and not kept; the next one is as ever.
T{ s" long rsi rdi mov, rsi rdi mov," laid s" 8BFE488BFE" compare
   s" rdx rcx add, long rdx rcx add, r8 r9 add," laid s" 4803CA03CA4D03C8" compare -> 0 0 }T
T{ s" short 8 rsi rax ld, 8 rsi rax ld," laid s" 668B4608488B4608" compare
   s" byte 8 rsi rax ld, 8 rsi rax ld," laid s" 488A4608488B4608" compare -> 0 0 }T

\ ---- A THROW in the middle of an instruction leaves nothing for the next one.
T{ s" rsi rdi add," laid s" 4803FE" compare -> 0 }T
T{ s" 100 rax reg g-d) byte -1 throw" refused -> -1 0 }T
T{ s" rsi rdi add," laid s" 4803FE" compare -> 0 }T
T{ s" 77 g-# short rsi reg -1 throw" refused -> -1 0 }T
T{ s" 8 rsi rdi ld," laid s" 488B7E08" compare -> 0 }T

\ ---- Gforth's own assembler goes on as before (it writes to the dictionary).
also assembler
: add-si ( -- ) .amd64 si di add ;
previous
: theirs ( -- n ) here add-si here swap - dup negate allot ;
T{ code-used theirs theirs code-used 3 roll = -> 3 3 true }T

\ ---- A full region: refused at its last byte, and the pointer stays inside.
: short-by ( n -- ) code-here + code-end ! ;
T{ 2 short-by  s" rsi rdi add," refused nip 3 < -> true }T
\ (With less room than a copy writes, the instruction is written by the assembler.)
0 runs !   100 short-by
T{ 1 2 3 seven-of 15 short-by 1 2 3 seven-of 16 short-by 1 2 3 seven-of -> 0 1 1 }T
\ (The 0: Gforth's mov, looks at two items also where it takes one.)
T{ 0 5 short-by  s" 5 rax lit," laid nip -> 0 10 }T
T{ code-here code-end @ u> -> false }T
T{ 0 short-by  s" ret," refused -> native-full 0 }T
\ (The region is not in the dictionary, where each cell of it would cost another.)
T{ code-base section-start @ here within -> false }T
\ (More than any system gives: a page, in which nothing finds room.)
T{ 1 60 lshift region-got -> 4096 }T
T{ code-end @ 1 + code-here - ' code-allot catch nip -> native-full }T

\ ---- A name that the assembler does not have; the hook for a relocation does nothing.
T{ s" asm: no-such-one g-none" ' evaluate catch nip nip -> -2 }T
T{ 1 ours+rel -> 1 }T

\ ---- noted-end: nothing more is noted, and the hook is Gforth's again.
noted-end
: later ( -- ) ;
T{ notes-count -> 0 }T
.( native/asm.fs: all tests passed) cr bye
