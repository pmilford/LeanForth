\ The command line's parse (converter slice 1a; docs/user/PARSE.md):
\ parse --syntax DATA [--all] FILE.lean prints the trees of
\ syntax/module.fs, read with the syntax data DATA
\ (docs/programming/SYNTAX_DATA.md). Exit 0 when every command parsed, 4 at
\ a parse error or input it cannot read (the syntax data, a file not UTF-8),
\ 2 at a form the parser does not support, 3 when memory runs out. It sets
\ cli/leanforth.fs's deferred cli-parse-run; src/load/cli.fs loads it after
\ cli/leanforth.fs, so the command line of exports and snapshots loads no
\ parser. Untrusted, like the rest of the command line.
require ../lib/lib.fs
require ../lib/decimal.fs
require ../lib/outcome.fs
require ../lib/bytes.fs
require ../lib/text-run.fs
require ./tally.fs
require ./leanforth.fs
require ../syntax/module.fs

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
: cli-syntax-unread ( outcome -- code )
  ." error: the syntax data, line " grammar-error swap .decimal ." : code " .decimal cr
  outcome>code ;
: cli-lean-unread ( outcome -- code ) ." error: cannot read the Lean file" cr outcome>code ;
: cli-parsed ( c-addr u -- code )
  2dup utf8-valid? 0= if 2drop ." error: the Lean file is not UTF-8" cr exit-malformed exit then
  cli-all? parse-text outcome>code ;
: cli-parse-file ( -- code )
  0 cli-file text-file-whole dup ok? 0= if nip nip cli-lean-unread exit then
  drop over >r cli-parsed r> free drop ;
:noname ( -- code )
  cli-syntax-file dup 0= if 2drop ." error: parse needs --syntax DATA" cr exit-malformed exit then
  grammar-read dup ok? if drop cli-parse-file else cli-syntax-unread then grammar-free ;
is cli-parse-run

base !   \ the BASE this file was loaded with
