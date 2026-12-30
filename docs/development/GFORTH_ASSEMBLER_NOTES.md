# Gforth's x86-64 assembler: what our generator uses and repairs

LeanForth's machine code ([ADR 0034](../adr/0034-machine-code.md)) is written by Gforth's own assembler, `arch/amd64/asm.fs`. In Gforth 1.0.0 and 1.0.2 (the same file; run on both, 2026-12-29) that file assembles some instructions to wrong bytes, mostly without a message. The full list, 22 causes found by comparing 69,956 instructions with GNU `as`, is in the [report for Gforth's authors](gforth-report/REPORT.md), with a program that shows them and a patch. Its second part has five faults outside the assembler. We have not sent it, and there is a [short follow-up](gforth-report/ADDENDUM-1.0.2.md) in case the owner has; [sending it](gforth-report/FOR-THE-OWNER.md) is the owner's step. LeanForth does not need the patch.

## What we would meet

The numbers are the report's. All repairs are in `src/lib/native/asm.fs`.

| No. | Form | What we do |
|---|---|---|
| 2 | `r12` as a base | refused (`native-form`) |
| 3 | `bp` or `r13` as a base without an offset | always an offset, also when it is 0 |
| 4 | `di)` with an index `r8` to `r15` | `i)`, and the offset 0 set by hand |
| 7 | `sil`, `bpl` and the like | `.b` with the register's full name |
| 11 | `movzx` | `mod0f` with its opcode |
| 13 | `rel) call`, and `jmpif` with a far target | `-rex` before it |

The other causes concern forms that `asm.fs` does not have. Nothing else in LeanForth uses Gforth's assembler.

How this is made sure: `tests/lib/native/asm.fs` compares every instruction word of `asm.fs` with 5,790 lines of bytes (`asm-bytes.txt`), which GNU `objdump` read back as the instruction meant. The forms with two registers are there over all pairs of registers, since most of the faults show with some registers only. An instruction word without a line fails the test. `make_asm_bytes.py` writes the table; only it needs Binutils.

## Easy to trip over

- `r#)` takes the distance from the next instruction; `rel)` takes the address.
- `cx ax imul` is the form with one operand: it also writes `dx`. `cx dx imul` is the form with two.
- `cmovz`, `cmovl` and the others exist; `cmovif` takes the condition as a number. `min` and `max` use it.
- The processor has no form with `sp` as an index; Gforth lays down one without an index. We refuse it.
- A THROW in the middle of an instruction leaves its operands behind, and they change the next instruction. `sclear` (or `.amd64`) clears them.
- `arch/arm64/asm.fs` holds only the licence text.

## A fault in the compiler: `general-compile,` without end

A `create` word given `' general-compile, set-optimizer` cannot be compiled on Gforth 1.0.0 or 1.0.2, by any of its engines: `create ee ' general-compile, set-optimizer  : t [ ' ee compile, ] ;` ends with "Return stack overflow". `general-compile,` compiles the token as a number and then `execute`; the optimizer of `execute`, which sees a number known at that moment, compiles that word directly, by `general-compile,` again. `src/il/native/routines.fs` writes the waiting numbers first: `: entry-compile, ( xt -- ) postpone literal lits, postpone execute ;`. It is section E of the [report](gforth-report/REPORT.md).

## A CATCH that never returns

Gforth's CATCH (0.7.3, 1.0.0 and 1.0.2) never comes back when fewer than six cells of the return stack are left (section B of the report). `src/lib/portability.fs`, which every file loads, has a CATCH that writes twelve cells first, so a full stack is an ordinary THROW; `tests/lib/catch-room.fs` tries every depth around the end.
