\ Wrong encodings of Gforth's x86-64 assembler (arch/amd64/asm.fs), Gforth 1.0.0.
\
\ Usage:  gforth repro.fs -e bye
\
\ Each line below holds the expected bytes and an instruction. The program assembles the
\ instruction into the dictionary, prints the bytes it got beside the expected ones, and
\ takes them back; nothing that it assembles is executed. "Expected" is the instruction as
\ GNU as encodes it, apart from the REX prefix 48 that Gforth puts, harmlessly, before
\ instructions that do not need it. The numbers are those of the report.
\
\ To try a changed asm.fs without building Gforth:
\   gforth -e "vocabulary assembler" changed/asm.fs repro.fs -e bye
\ (An empty vocabulary first, because the assembler's NEXT would hide Forth's.)

decimal
variable start-at   variable faulty   variable tried
create got 200 allot   variable got#
: +got ( c-addr u -- ) dup >r got got# @ + swap move r> got# +! ;
: got$ ( -- c-addr u ) got got# @ ;
\ The bytes from start-at to here, as text in hexadecimal.
: bytes>got ( -- )
  base @ hex  0 got# !
  here start-at @ ?do i c@ 0 <# # # #> +got loop  base ! ;
: column ( c-addr u width -- ) over - >r type r> 0 max spaces ;
\ Assemble a text, over some cells that a faulty instruction may take from the stack.
: assembled ( c-addr u -- ior )
  here start-at !  2>r 0 0 0 0 2r>  ['] evaluate catch  >r clearstack r> ;
: verdict ( c-addr u -- )   \ the expected bytes
  1 tried +!  got$ str= if ."   ok     " else 1 faulty +! ."   WRONG  " then ;
\ "expected | instruction"
: e: ( "bytes" "|" "text" -- )
  parse-name  '|' parse 2drop  0 parse  { x xu t tu }
  t tu assembled  if s" (refused)" 0 got# ! +got else bytes>got then
  here start-at @ - negate allot
  cr x xu verdict  got$ 23 column  x xu 23 column  t tu type ;
: fault ( "text" -- ) cr cr 0 parse type ;

cr .(          got                    expected               instruction)
also assembler

sclear fault 1. direct addressing: base and index are exchanged
sclear e: 488B0C2578563412 | 305419896 #) cx mov
sclear e: 488304257856341205 | 5 # 305419896 #) add

sclear fault 2. R12 as a base needs a SIB byte
sclear e: 498B0424 | r12 ) ax mov
sclear e: 498B442408 | 8 r12 d) ax mov
sclear e: 498B8C2408000000 | 8 r12 l) cx mov

sclear fault 3. BP and R13 as a base need a displacement
sclear e: 488B4500 | bp ) ax mov
sclear e: 498B4500 | r13 ) ax mov
sclear e: 488B540D00 | bp cx i) dx mov

sclear fault 4. the high bit of an index R8 to R15 is lost
sclear e: 4A8B440A00 | 0 dx r9 di) ax mov
sclear e: 4A8B84CA08000000 | 8 dx r9 *8 li) ax mov

sclear fault 5. I#) loses its index
sclear e: 488B14CD40000000 | 64 cx *8 i#) dx mov

sclear fault 6. MOV from AX to SP ) or to base+index goes to an absolute address
sclear e: 48890424 | ax sp ) mov
sclear e: 4889040B | ax bx cx i) mov
sclear e: 89048B | .d ax bx cx *4 i) mov

sclear fault 7. SPL to DIL and R8L to R15L are other registers
sclear e: 488AC6 | sil al mov
sclear e: 488AC5 | bpl al mov
sclear e: 498AC0 | r8l al mov
sclear e: 480F92C4 | spl setb

sclear fault 8. AH, CH, DH, BH with a REX prefix are other registers
sclear e: 8AC4 | ah al mov
sclear e: 80C505 | 5 # ch add

sclear fault 9. a byte MOV writes an immediate of eight bytes
sclear e: 48B105 | 5 # cl mov
sclear e: 49B105 | .b 5 # r9 mov

sclear fault 10. memory at R8 to R15, or these registers, with x87, segment and control registers
sclear e: 49DC01 | .fl r9 ) fadd
sclear e: 49DD01 | .fl r9 ) fld
sclear e: 418C19 | ds r9 ) mov
sclear e: 410F20D9 | 3 cr r9 mov

sclear fault 11. the prefix between the two opcode bytes of MOVZX, MOVSX, XADD, CMPXCHG8B
sclear e: 480FB6D1 | .b cl dx movzx
sclear e: 490FB7C8 | r8 cx movzx
sclear e: 480FBFD1 | cx dx movsx
sclear e: 480FC1D1 | cx dx xadd
sclear e: 480FC70B | bx ) cmpxchg8b

sclear fault 12. CMPXCHG has the opcode of the first 486
sclear e: 480FB10B | cx bx ) cmpxchg
sclear e: 480FB00B | .b cx bx ) cmpxchg

sclear fault 13. CALL and far conditional jumps are one byte off
sclear e: E8FBFFFFFF | here rel) call
sclear e: 0F84FAFF0F00 | here 1048576 + 4 jmpif
sclear e: 0F8512FCFFFF | here 1000 - jnz

sclear fault 14. cmpchx8b has a wrong opcode extension
sclear e: 0FC70B | .d bx ) cmpchx8b

sclear fault 15. a prefix inside the x87 instructions without operand
sclear e: D9FA | fsqrt
sclear e: D9E8 | fld1
sclear e: D9E0 | fchs

sclear fault 16. FBLD is FSUB
sclear e: 48DF23 | bx ) fbld

sclear fault 17. FUCOM and FUCOMP
sclear e: 48DDE1 | 1 st fucom
sclear e: 48DDE9 | 1 stp fucom

sclear fault 18. FSTSW to memory is FISTP
sclear e: 48DD3B | bx ) fstsw

sclear fault 19. PACKSSWB is PACKUSWB, and PACKUSWB is missing
sclear e: 0F63D1 | mm1 mm2 packsswb
sclear e: 660F63D1 | xmm1 xmm2 packsswb
sclear e: 0F67D1 | mm1 mm2 packuswb

sclear fault 20. EMMS takes two operands
sclear e: 0F77 | emms

sclear fault 21. MOVNTQ exchanges source and destination
sclear e: 0FE70B | mm1 bx ) movntq
sclear e: 660FE70B | xmm1 bx ) movntq

sclear fault 22. CVTTPD2DQ rounds
sclear e: 660FE6D1 | xmm1 xmm2 cvttpd2dq

previous
cr cr faulty @ . .( of ) tried @ . .( instructions are wrong.) cr
