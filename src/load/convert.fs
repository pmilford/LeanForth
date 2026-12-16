\ Layer entry: the Lean-to-LeanForth converter (converter slice 1b;
\ untrusted, never loaded by the kernel): the parser's trees
\ (src/load/syntax.fs) written as LeanForth text through one table of rows,
\ laid out by present/print-forth.fs, the library's names and argument
\ counts asked through deferred words. src/load/cli.fs loads it for
\ bin/leanforth convert (cli/leanforth-convert.fs).
require ./syntax.fs
require ../convert/command.fs
