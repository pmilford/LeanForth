# Gforth 1.0.0 and 1.0.2: wrong encodings in the x86-64 assembler, and five other faults

Hello,

thank you for Gforth. While using `arch/amd64/asm.fs` from a code generator written in Forth, I found instructions that are assembled to wrong bytes. Most of them give no message. A systematic comparison with GNU `as` then showed more. This report lists them by cause, with a program that shows each one (`repro.fs`) and a small patch (`asm.patch`). Part two describes five faults outside the assembler.

[OPTIONAL, FOR THE SENDER: "The generator belongs to the project ... (address)."]
[OPTIONAL, FOR THE SENDER: "The comparison, the patch and this text were prepared with the help of an AI model and read by me."]

## Version and platform

- Gforth 1.0.0 and 1.0.2 amd64, engines `gforth` and `gforth-fast` (the same results on all four, unless said), built from `gforth-1.0.0.tar.xz` and `gforth-1.0.2.tar.xz` with `./configure --prefix=... --with-lispdir=...`, `make`, `make install`; GCC 13.3.0; no changes to the sources.
- Ubuntu 24.04 (x86-64, glibc 2.39) under WSL2, Linux 6.18.
- Reference: GNU `as` and `objdump`, Binutils 2.42.
- `arch/amd64/asm.fs` is byte for byte the same file in 1.0.0, in 1.0.2 and in the development source (the `master` branch of the GitHub mirror, commit 1d5eb4082462, 20 November 2026; that one I only compared, on 28 December 2026).
- What was run on 1.0.2, on 29 December 2026: `repro.fs` without and with the patch, the example `low` below, and the programs of part two with their cures, on both engines. The other counts and runs are from 1.0.0.

## How to reproduce

    gforth repro.fs -e bye

This prints, for 51 instructions, the bytes that Gforth makes beside the expected ones. It executes none of them. With 1.0.0 and with 1.0.2 all 51 are wrong; with the patch none is.

For the comparison I assembled 69,956 instructions with Gforth 1.0.0 and with GNU `as` (sizes b, w, d, q; all 16 registers as source, destination, base and index; displacements of 0, 8 and 32 bits; the integer, x87, MMX, 3DNow! and SSE instructions of the file, in 64-bit mode) and compared what `objdump` makes of the bytes. The modes `.86` and `.386` were not compared.

---

# Part one: `arch/amd64/asm.fs`

"Bytes expected" is what GNU `as` gives, apart from the prefix `48` that Gforth puts, harmlessly, before instructions that do not need it.

| No. | Source | Bytes got | What they are | Bytes expected |
|---|---|---|---|---|
| 1 | `$12345678 #) cx mov` | `48 8B 0C 2C 78 56 34 12` | `mov rcx,[rsp+rbp]`, then four stray bytes | `48 8B 0C 25 78 56 34 12` |
| 2 | `r12 ) ax mov` | `49 8B 04` | incomplete: the next byte is taken as SIB | `49 8B 04 24` |
| 2 | `8 r12 d) ax mov` | `49 8B 44 08` | the same | `49 8B 44 24 08` |
| 3 | `bp ) ax mov` | `48 8B 05` | RIP-relative, four bytes missing | `48 8B 45 00` |
| 3 | `r13 ) ax mov` | `49 8B 05` | the same | `49 8B 45 00` |
| 3 | `bp cx i) dx mov` | `48 8B 14 0D` | `[disp32+rcx]`, four bytes missing | `48 8B 54 0D 00` |
| 4 | `0 dx r9 di) ax mov` | `48 8B 44 0A 00` | `mov rax,[rdx+rcx]` | `4A 8B 44 0A 00` |
| 5 | `64 cx *8 i#) dx mov` | `48 8B 14 2C 40 00 00 00` | `mov rdx,[rsp+rbp]`, stray bytes | `48 8B 14 CD 40 00 00 00` |
| 6 | `ax sp ) mov` | `48 A3` and 8 bytes | store to an absolute address, a left-over displacement | `48 89 04 24` |
| 6 | `ax bx cx i) mov` | `48 A3` and 8 bytes | the same | `48 89 04 0B` |
| 7 | `sil al mov` | `48 8A C2` | `mov al,dl` | `48 8A C6` |
| 7 | `r8l al mov` | `48 8A C0` | `mov al,al` | `49 8A C0` |
| 8 | `ah al mov` | `48 8A C4` | `mov al,spl` | `8A C4` |
| 9 | `5 # cl mov` | `48 B1 05 00 00 00 00 00 00 00` | `mov cl,5`, then seven stray zero bytes | `48 B1 05` |
| 10 | `.fl r9 ) fadd` | `49 CE 01` | invalid | `49 DC 01` |
| 10 | `.fl r9 ) fld` | none | refused: "mem expected!" | `49 DD 01` |
| 10 | `ds r9 ) mov` | `44 8E CB` | `mov cs,ebx` (invalid) | `41 8C 19` |
| 10 | `3 cr r9 mov` | `44 0F 22 CB` | `mov cr9,rbx` | `41 0F 20 D9` |
| 11 | `.b cl dx movzx` | `48 0F 48 B6 D1` | a `cmovs` from memory | `48 0F B6 D1` |
| 11 | `cx dx xadd` | `48 0F 48 C1 D1` | `cmovs rax,rcx` and a stray byte | `48 0F C1 D1` |
| 12 | `cx bx ) cmpxchg` | `48 0F 48 A7 0B` | also with 11 repaired: opcode `A7` | `48 0F B1 0B` |
| 13 | `here rel) call` | `48 E8 FB FF FF FF` | a call to `here 1+` | `E8 FB FF FF FF` |
| 13 | `here $100000 + 4 jmpif` | `48 0F 84 FA FF 0F 00` | `je`, one byte too far | `0F 84 FA FF 0F 00` |
| 14 | `.d bx ) cmpchx8b` | `0F C7 03` | invalid (`/0`) | `0F C7 0B` |
| 15 | `fsqrt` | `D9 48 FA` | invalid | `D9 FA` |
| 16 | `bx ) fbld` | `48 D8 23` | `fsub dword ptr [rbx]` | `48 DF 23` |
| 17 | `1 st fucom` | `48 DD F1` | invalid | `48 DD E1` |
| 17 | `1 stp fucom` | `48 DD F9` | invalid | `48 DD E9` |
| 18 | `bx ) fstsw` | `48 DF 3B` | `fistp qword ptr [rbx]` | `48 DD 3B` |
| 19 | `mm1 mm2 packsswb` | `0F 67 D1` | `packuswb mm2,mm1` | `0F 63 D1` |
| 20 | `emms` | `0F 77 xx` | `emms` and a stray byte; takes two stack items | `0F 77` |
| 21 | `mm1 bx ) movntq` | `0F E7 D9` | invalid (register as destination) | `0F E7 0B` |
| 22 | `xmm1 xmm2 cvttpd2dq` | `66 0F 5B D1` | `cvtps2dq xmm2,xmm1` | `66 0F E6 D1` |

I also ran a small `abi-code` word for each number except 14, each in its own process, on both engines of 1.0.0. Each gave a wrong result or an exception with 1.0.0 and the right result with the patch. For example, this prints 0 and not 5, on 1.0.2 too:

    abi-code low ( x -- y )
      si push  di ) si mov  .d dx dx xor  sil dl mov  si pop
      dx di ) mov  di ax mov  ret
    end-code
    5 low .

## Memory operands

**1. `#)` exchanges base and index.** `44 55 index` gives the SIB byte `2C`, `[rsp+rbp]` without displacement; the displacement bytes are then executed as code. All instructions with `#)` are affected, except `mov` with `AX`, which has its own form. *Change:* `55 44 index`.

**2. `R12` as a base needs a SIB byte, as `SP` does.** `)` tests for `SP` only; `d)` and `l)` use `)`. *Change:* test the low three bits.

**3. `BP` and `R13` as a base always need a displacement.** Without one, the encoding means RIP-relative (`)`) or no base at all (`i)`). `0 bp d)` is right. *Change:* let `)` and `i)` add a displacement of 0.

**4. `di)` and `li)` lose the high bit of an index `R8` to `R15`.** `index` keeps it in bit 17, and `)` then masks with `200077`. `i)` alone is right. *Change:* the mask `600077`.

**5. `i#)` loses its index.** It calls `#)`, which in 64-bit mode writes `SIB` again. *Change:* store the displacement directly.

**6. `mov` from `AX` to `sp )` or `base index i)` stores to an absolute address.** `?ofax` recognizes `#)` by the value 44, but every operand with a SIB byte and no displacement has this value. `?fix-i` avoids this for loads, not for stores. The address is what an earlier instruction left in `disp`. *Change:* also ask for `SIB @ 45 =`.

In the same word, `?fix-i` looks at two stack items before it is known that there are two. `5 # ax mov` on an empty stack (outside `code`) therefore gives "Stack underflow". The patch moves the call into the branch without an immediate.

## Registers

**7. `SPL` to `DIL` and `R8L` to `R15L`.** `breg` stores the register with `c,`, which cuts off the bits for REX. Also, `2000300 3 bregs` begins at register 0 and not 4. *Change:* `,` and `@` as in `xmmreg`, and `2000344 3 bregs`. `>reg` must then heed bit 19 too.

**8. `AH`, `CH`, `DH`, `BH`.** In `.amd64` mode the default size adds a REX prefix, and with one these four encodings mean `SPL`, `BPL`, `SIL`, `DIL`. The comment at the top of the file gives `AH AL mov` as an example. *Change:* these four registers switch the prefix off (`-rex`). A combination that needs REX, such as `ah r8 ) mov`, cannot be encoded and still gives no message.

**9. `n # reg mov` with byte size** lays down eight bytes of immediate, because `mov` asks for `.64now` only. *Change:* ask for the byte size first.

**10. The tests for the kind of an operand do not mask the REX bits.** `st?`, `?mem` and `xr?` compare the whole cell, so memory at `R8` to `R15` counts as an x87, control or segment register. *Change:* `$FFFF and` or `$FF00 and` first, as `sr?` and `reg?` do.

## Instructions

**11. `movzx`, `movsx`, `xadd`, `cmpxchg`, `cmpxchg8b`.** `movx` calls `0F,` before the registers are known, so one prefix comes before `0F` and another one after it. No operand size avoids it: `0F,` ends with `pre-`, which sets the default size again. *Change:* `: movx byte? @ xor mod0F ;`.

**12. `cmpxchg` uses `$A7`** (and `$A6`), as far as I know the opcode of the first steppings of the 486. It has been `$B1` and `$B0` since.

**13. `rel) call` and conditional jumps beyond a byte's reach.** The distance is computed for an instruction without a prefix, but `48` is laid down. In `jmpIF`, `-rex` comes after `0F,`. This also concerns `UNTIL` when the loop's body is longer than about 126 bytes. *Change:* `-rex` first. Your `testasm.fs` contains both forms, but `testdisasm.sed` removes the addresses.

**14. `cmpchx8b`** (the second word, in "Pentium/AMD K5 codes") uses `/0`; it should be `/1`. Perhaps it can go, since `CMPXCHG8B` exists.

## x87

**15. All 28 instructions made by `D9:`** (`fsqrt`, `fld1`, `fchs`, `fsin`, ...) get the REX prefix between `D9` and the second byte. *Change:* `-rex` before `finish`.

**16. `fbld`** has the opcode `$D8`; it should be `$DF`.

**17. `fucom`** uses `/6` and `/7`; it should be `/4`, and `/5` for the form that pops.

**18. `fstsw` to memory** uses `$DF /7`, which stores eight bytes and pops the x87 stack; it should be `$DD /7`. `ax fstsw` is right.

## MMX and SSE

**19. `PACKSSWB` and `PACKUSDW`.** Opcode `63` is PACKSSWB, but has the name `PACKUSDW`; opcode `67` is PACKUSWB, but has the name `PACKSSWB`. (The real PACKUSDW is an SSE4.1 instruction, `66 0F 38 2B`.) *Change:* the two names. Nearby, `PUNOCKLDQ` should be `PUNPCKLDQ`, and `PSWABD` should be `PSWAPD`; the patch keeps the old spellings as aliases.

**20. `emms`** is made by `mmx:` and so expects two operands.

**21. `movntq`** takes its operands in the order destination, source. The manual says "destination last", and `PSTQ` does it that way. *Change:* a `swap`, as in `PSTQ`. Code that already uses the reversed order would have to change.

**22. `cvttpd2dq`** has the opcode of `cvtps2dq`; it should be `$660fe6`. The file `testdisasm.out` records the wrong instruction.

By reading only: `arch/386/asm.fs` has the same lines for 3 (`bp )`), 12, 16, 17, 18, 19, 20 and 21.

## The patch

`asm.patch` (`patch -p1`) changes only `arch/amd64/asm.fs`, and applies to 1.0.0, to 1.0.2 and to the current source. Results of the comparison, on both engines:

| | Instructions (1.0.0) |
|---|---|
| compared | 69,956 |
| right in 1.0.0 | 45,133 |
| of these, changed by the patch | 0 |
| wrong in 1.0.0, right with the patch | 24,672 |
| still different from GNU `as` (next section) | 151 |

The high numbers come from the addressing modes, which appear with many instructions. I tested the patched file by loading it into an unchanged Gforth 1.0.0, not by building Gforth with it. The code of your `testasm.fs` stays the same, except for `call`, `jnz` and `cvttpd2dq`. To try it without a build:

    gforth -e "vocabulary assembler" arch/amd64/asm.fs repro.fs -e bye

The new vocabulary is needed because the old assembler's `NEXT` would hide Forth's.

## Not changed: these may be intended

- `cx ax imul` gives the form with one operand, which also writes `DX`; every other destination gives the form with two. That is easy to miss.
- `cbw` and `cwd` ignore the operand size, so there is no `cqo` for a 64-bit `idiv`. A prefix before them stays and changes the next instruction: `.w cwd ax bx mov` gives `99 66 8B D8`.
- `xmm1 cx movd` assembles `movd xmm1,ecx`. `testasm.fs` already notes that the two directions cannot be told apart.
- `1 <st fsub` gives `DC E1`. This is `fsub` in GNU `as`'s AT&T syntax and `FSUBR` in Intel's manual; the same holds for `fsubr`, `fdiv`, `fdivr` and the popping forms.
- `r#)` takes a distance from the next instruction, as its stack comment says. But `rbytes,`, which would turn an address into a distance, never runs: `opcode,` calls `pre-`, which clears `.arel` before `finish` looks at it. Was an address intended?
- An `IF` over more than 127 bytes prints "branch offset out of 1-byte range", goes on, and leaves a wrong jump.
- Immediates and displacements above 32 bits are cut off without a message.

## Manual

These places are the same in the manual of 1.0.2.

- "AMD64 Assembler": `200 AX MOV` ("direct addressing") assembles `mov rax,rax`; it should be `200 #) AX MOV`.
- "386 Assembler": `<reg/mem> cl shl` shifts `CL` and leaves the operand on the stack; the shift by `CL` is `<reg/mem> shl`.
- "AMD64 Assembler": `$FFFFFFFF # AX AND` ("Clear upper 32 bit AX") does not change `AX`, since the processor extends the sign of the immediate. `.d $FFFFFFFF # AX AND` clears the upper half. (After `RDTSC` it is clear anyway.)

---

# Part two: outside the assembler

I saw all five on Gforth 1.0.0 and on 1.0.2, with both `gforth` and `gforth-fast`. The source files concerned (`unix/pthread.fs`, `except.fs`, `kernel/int.fs`, `kernel/comp.fs`, `fold.fs`) differ between the two versions only in their copyright lines.

## A. A new task shares two heap strings with its creator, and THROW corrupts the heap

    : deep ( n -- ) recursive  dup 0= if 1 throw then  1- deep drop ;
    : many ( n -- ) 0 ?do i 63 and ['] deep catch 2drop loop ;
    1 many                        \ this task now has a stored backtrace
    variable ready
    : go ( -- ) 300000 many  1 ready +!@ drop ;
    : start ( -- ) 16384 cells newtask  ['] go swap initiate ;
    start start start  300000 many
    : finished ( -- ) begin ready @ 3 < while 1 ms repeat ;
    finished .( all done) cr bye

Expected: "all done". Got, in each of eleven runs of 1.0.0 (six with `gforth`, five with `gforth-fast`) and in each of six of 1.0.2 (three with each engine): a crash with status 139, usually after the message "double free or corruption (!prev)".

*Cause:* `newtask4` copies the creator's user area, and with it the pointers in `stored-backtrace` and `error-stack`. `thread-init` does not reset them. Each THROW inside a CATCH then resizes the same heap block from several threads. *Change:* `stored-backtrace off  error-stack off` in `thread-init`. With this line before the program, eight runs of eight of 1.0.0, and one with each engine of 1.0.2, ended with "all done":

    :noname defers thread-init  stored-backtrace off  error-stack off ; is thread-init

## B. A CATCH close to the end of the return stack never returns

    : inner ( -- ) ['] noop catch drop ;
    : down ( n -- ) dup if 1- recurse else drop inner then ;
    : t ( n -- ior ) ['] down catch dup if nip then ;
    : scan ( -- ) 4200 3900 do cr i . i t . loop ;
    scan bye

Expected: 0 for each depth that fits, then -5. Got: the program stops at some depth and does not go on. With the default stack size, single calls of `t` gave, on 1.0.0 and 1.0.2 alike:

| Engine | 0 | no return | -5 |
|---|---|---|---|
| `gforth` | up to 4069 | 4070 to 4075 | from 4076 |
| `gforth-fast` | up to 3941 | 3942 to 3947 | from 3948 |

*Cause:* `(try)` in `prim` pushes six cells, but sets `SPs->handler = rp-6` before the pushes are done. When the stack has room for fewer than six cells, a push faults in the guard page, and `handler` already points there. The signal handler enters `throw` with -5, `fast-throw` reads its frame at `handler`, this faults again, `throw` is entered again, and so on without end. I looked at `handler` in `store-backtrace`: at the six depths it points 1 to 6 cells below the last readable cell, and the same -5 comes again and again. From 4076 (3948) on, `down` itself faults first, and `handler` is still the outer frame. `included` and `evaluate` have such depths too (seen with `gforth`). `(try)` is the same in both versions.

*Change:* touch the last of the six cells before `handler` is set, for example with this line at the start of `(try)`:

    (void)*(volatile Cell *)(rp-6);

I have not built Gforth with it. The same idea in Forth works, on both versions: with a word before the CATCH that pushes eight cells and drops them, no depth hangs on either engine (4040 to 4090 with `gforth`, 3920 to 3960 with `gforth-fast`).

## C. `-$10` is not a number after `$-10`

    $-10 .  -$10 .

Expected: `-16 -16`, since the manual says of base prefix and sign that "Gforth supports both orders". Got: `-16`, then "Undefined word". A second `-$10` alone works.

*Cause:* `s>number?` calls `sign?`, which looks at bit 1 of `>num-warnings` before `s>unumber?` clears it, so it sees the sign of the number before. *Change:* `>num-warnings off` at the start of `s>number?`. (With `>num-warnings off` between the two numbers the line works.)

## D. Exit status 0 after an uncaught error, when BASE is 0

A file with the line `0 base ! foo`, run as `gforth file.fs`, ends with "uncaught exception: Division by zero", because the error report divides by `BASE`. (On this system `gforth-fast` said "Cannot allocate memory" instead, on both versions.) The exit status is 0; for `foo` alone it is 1. A test script therefore takes the failed run for a good one. Setting `BASE` to 0 is my mistake, of course, but the status should not be 0.

## E. A word made with `;code` or `set-execute` cannot be compiled

    create five 5 ,  docon: set-execute
    five .                        \ 5
    : t five ;                    \ error: Return stack overflow
    t .

Expected: `5 5`. Got: `5`, then "Return stack overflow" at `five` in the definition of `t`. A child of a defining word with `;code` fails in the same way, and so does any word after `' general-compile, set-optimizer`.

*Cause:* these words get `general-compile,` as their `compile,` method, "a (slow) implementation of `compile,` that works for every word": `postpone literal postpone execute`. But `fold.fs` optimizes `execute` after a known literal into `lits> compile,`. That calls the word's `compile,` method, which is `general-compile,` again, and so on until the return stack is full. `kernel/comp.fs` and `fold.fs` have the same code in both versions.

*Change:* write the literal out before `execute`, so that it is not folded:

    : general-compile, ( xt -- )  postpone literal lits, postpone execute ;

I did not rebuild the image with this. Given to a word by `set-optimizer` under another name, it works on both engines of both versions.

---

Kind regards,

[NAME OF THE SENDER]
