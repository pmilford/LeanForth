# Addendum: the same faults in Gforth 1.0.2

Hello,

my report about `arch/amd64/asm.fs` and five other faults was made with Gforth 1.0.0. I have now built 1.0.2 (`gforth-1.0.2.tar.xz` from ftp.gnu.org, SHA-256 `4e7573845cdf3af71df6103040ec9e54eddf71adbb744a51e75bc0d644ddbd7e`) in the same way on the same system, and ran the programs of the report on `gforth` and `gforth-fast`. Nothing has changed:

- **Assembler.** `asm.fs` is the same file as in 1.0.0. `repro.fs` reports 51 of 51 instructions as wrong. `asm.patch` applies to 1.0.2 without changes; with it, 0 of 51 are wrong. The large comparison with GNU `as` was not repeated.
- **A** (a new task shares two heap strings with its creator): a crash with status 139 in six runs of six. With the two strings reset in `thread-init`, the program ends properly.
- **B** (a CATCH close to the end of the return stack never returns): the same depths, 4070 to 4075 with `gforth` and 3942 to 3947 with `gforth-fast`.
- **C** (`-$10` after `$-10`): "Undefined word".
- **D** (exit status 0 after an uncaught error when BASE is 0): status 0. One detail to add for both versions: `gforth` says "Division by zero", `gforth-fast` said "Cannot allocate memory" here.
- **E** (a word made with `set-execute` cannot be compiled): "Return stack overflow".

The workarounds given in the report for A, B, C and E work on 1.0.2 as well. The changes that I suggested to the C source and to the image are still not tried in a build.

Kind regards,

[NAME OF THE SENDER]
