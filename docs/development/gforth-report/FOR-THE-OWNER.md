# Sending the Gforth report

I have sent nothing. The checks of 28 December 2026 were made on Gforth 1.0.0; on 29 December the main ones were made again on 1.0.2, and nothing is repaired there.

**If you have sent the report already:** `ADDENDUM-1.0.2.md` is a short follow-up. If not, send `REPORT.md`, which now covers both versions, and leave the addendum out. The texts as they were are in `REPORT-before-1.0.2.md` and `FOR-THE-OWNER-before-1.0.2.md`.

## Where and how

Gforth's manual (appendix "Bugs") asks for reports in the Savannah bug tracker: <https://savannah.gnu.org/bugs/?func=addbug&group=gforth>. It wants a program that shows the fault, the version, the machine, the build options and any changes; `REPORT.md` has them. I found no rule about one report per fault.

1. In `REPORT.md`, fill in `[NAME OF THE SENDER]`, and keep or delete the two `[OPTIONAL ...]` lines.
2. Log in to Savannah. Without a login that address showed me only the list of bugs, so you probably need an account.
3. I recommend six items: part one as one item, with `asm.patch` and `repro.fs` attached, and A, B, C, D and E of part two as one item each, with the version section copied into each.
4. The other way is the mailing list gforth@gnu.org. You must subscribe before you can post: <http://lists.gnu.org/mailman/listinfo/gforth>. The README allows reports there and in comp.lang.forth.

## For you to decide

- **Say that an AI wrote the patch and the text?** I recommend yes. Gforth is a GNU project, and its authors may care where a patch comes from. The second optional line says it.
- **Name the project?** Your choice; the report works without it.

## What is certain

- Part one: 22 faults. All eleven rows of our notes are right; they come from 6 causes. The other 16 are new. Each was seen in the bytes, and all but no. 14 also by running a word.
- The patch: 24,672 wrong forms repaired, none of 45,133 right ones changed. Tested by loading the file, not by building Gforth.
- Part two: five faults, A to E, each seen on both engines, in plain Gforth.

## What is not certain

- **Current source.** 1.0.2 was built and run: all 51 examples are wrong there, the patch applies and repairs them, and A to E are there on both engines. The large comparison (69,956 instructions) was not repeated, since `asm.fs` is the same file. Of the development source I only read the GitHub mirror (commit 1d5eb4082462); its `asm.fs` is the same too. Savannah's own repository did not answer (error 502).
- **B:** the cause is found and was seen at work (`(try)` in `prim`), but the suggested C line was not built or tried; only the same idea in Forth was. **E:** the new `general-compile,` was tried under another name, not in a rebuilt image.
- **No. 12:** that `A7` was the first 486's opcode is from memory.
- **No. 21** (`movntq`) and the section "these may be intended" are matters of opinion. The report says so for the section.

## Doubtful, not in the report

- `mkdir-parents` deletes a file that stands where a folder should be. True in 1.0.0; already removed in 1.0.2.
- After an error with stdout and stderr both closed (`gforth -e foo 2>&1 | true`), Gforth hangs, and `timeout` had to kill it with KILL. A comment in `kernel/int.fs` says that the authors know of such a hang.
- `,` can pass the end of the dictionary by a few bytes before the next `allot` throws. There is a reserve behind the end, so probably harmless.
- `activate` and `initiate` drop the error number of `pthread_create`, so a thread that could not start goes unnoticed. Read in the source, not tried.

## Our own notes

`GFORTH_ASSEMBLER_NOTES.md` and the header of `src/lib/native/asm.fs` say that there is no `cmov`. That is wrong: `cmovz`, `cmovl` and the others exist and gave the right bytes in the comparison.
