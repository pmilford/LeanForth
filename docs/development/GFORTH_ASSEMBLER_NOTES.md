# Faulty forms in Gforth's x86-64 assembler

Notes for Gforth's authors, if the owner wants to send them (his decision; nothing has been sent). They are about `arch/amd64/asm.fs` as Gforth 1.0.0 installs it, in 64-bit mode. Found while LeanForth's generator of machine code was built ([ADR 0034](../adr/0034-machine-code.md)); its own repairs are in `src/lib/native/asm.fs`.

## How to see them

This file shows the bytes of an instruction. The third column below is what GNU `objdump -D -b binary -mi386:x86-64` made of them (2026-12-28).

```
variable at  : go here at ! ;
: show ( -- ) cr at @ here over - bounds ?do i c@ hex 0 <# # # #> type space decimal loop ;
also assembler
go  .b cl dx movzx  show
```

| Source | Bytes | What they are | What they should be |
|---|---|---|---|
| `.b cl dx movzx` | `48 0F 48 B6 D1` | `cmovs` with an address | `48 0F B6 D1` |
| `r8 cx movzx` | `48 0F 49 B7 C8` | `cmovns` with an address | `49 0F B7 C8` |
| `sil al mov` | `48 8A C2` | `mov al, dl` | `48 8A C6` |
| `bpl al mov` | `48 8A C1` | `mov al, cl` | `48 8A C5` |
| `r8l al mov` | `48 8A C0` | `mov al, al` | `49 8A C0` |
| `here rel) call` | `48 E8 FB FF FF FF` | a call to one byte after `here` | `E8 FB FF FF FF` |
| `here $100000 + 4 jmpif` | `48 0F 84 FA FF 0F 00` | `je` to one byte too far | `0F 84 FA FF 0F 00` |
| `0 dx r9 di) ax mov` | `48 8B 44 0A 00` | `mov rax, [rdx+rcx]` | `4A 8B 44 0A 00` |
| `r12 ) ax mov` | `49 8B 04` | half an instruction: the next byte is taken as its index | `49 8B 04 24` |
| `8 r12 d) ax mov` | `49 8B 44 08` | the same | `49 8B 44 24 08` |
| `bp ) ax mov`, `r13 ) ax mov` | `48 8B 05`, `49 8B 05` | an address relative to the next instruction, four bytes missing | `48 8B 45 00`, `49 8B 45 00` |

No message comes in any of these cases.

## Why, and a change for each

The changes were tried together on a copy of the file: each row above but the last then gives the bytes of the last column, and twelve other forms gave the same bytes as before. Nothing else of Gforth was run with them. The file counts in octal there.

| Form | Cause | Change that worked |
|---|---|---|
| `movzx`, `movsx`, and by reading `cmpxchg`, `xadd` | `movx` lays down `0F` with a prefix before the registers are known, and then a second prefix | `: movx -rot >mod  byte? @ xor finish0F ;` |
| `spl` to `dil`, `r8l` to `r15l` | `breg` keeps the register with `c,`, which cuts off its high bits; and `2000300 3 bregs` begins at register 0 in place of 4 | `Create [F] , [A] DOES> @ .b`, and `2000344 3 bregs` |
| `rel) call` | the prefix `48` is not counted in the distance | `-rex` before `$E8` |
| `jmpif` with a far target, and so `jz` and the others | the same; its `-rex` comes after `0F,` | `-rex` as its first word |
| `di)` with an index `r8` to `r15` | `)`, which `d)` calls, masks with `200077` and so drops the index's high bit | the mask `600077` |
| `r12` as a base | it needs an index byte, as `sp` does | in `)`: `dup R12 = IF SP I) EXIT THEN` |
| `bp )` and `r13 )` | without an offset this encoding means another address | none tried; `0 bp d)` is right |

## Not faults, but easy to trip over

- `r#)` takes the distance from the next instruction, though its stack comment does not say so; `rel)` takes the address.
- `cx ax imul` is the form with one operand: it also writes `dx`. `cx dx imul` is the form with two.
- There is no `cmov`.
- A THROW in the middle of an instruction leaves its operands behind, and they change the next instruction. `sclear` (or `.amd64`) clears them.
- `arch/arm64/asm.fs` holds only the licence text.

## One more, in the compiler: `general-compile,` without end

A `create` word given `' general-compile, set-optimizer` cannot be compiled on gforth-fast 1.0.0: `create ee ' general-compile, set-optimizer  : t [ ' ee compile, ] ;` ends with "Return stack overflow". `general-compile,` compiles the token as a number and then `execute`; the optimizer of `execute`, which sees a number known at that moment, compiles that word directly, by `general-compile,` again. `src/il/native/routines.fs` writes the waiting numbers first: `: entry-compile, ( xt -- ) postpone literal lits, postpone execute ;`.

An earlier look at the vendor's current source (2026-12-28) found `movzx`, `sil` and `bpl`, `rel) call`, `di)` and `r12` there too. The others were found later and looked at in 1.0.0 only.
