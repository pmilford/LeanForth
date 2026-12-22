\ A command's exit codes 0 to 5, and the one each outcome gives (cli/tally.fs and the
\ bridge's refusals, bridge/add-decl.fs, answer with them; docs/user/COMMAND_LINE.md). No
\ Lean knowledge; untrusted: a code reports a verdict, it makes none.
\
\ exit-accepted 0 all accepted (or the command done); exit-rejected 1 something rejected;
\ exit-undecided 2 unsupported or unknown; exit-limit 3 out of fuel or room;
\ exit-malformed 4 malformed input or command line; exit-fault 5 an internal fault.
\ outcome>code ( outcome -- code ) gives an outcome's (outcome.fs), exit-fault for a value
\ that is no outcome. Cost: one table read.
\
\ Example:
\   outcome-full outcome>code .   \ prints: 3
\
\ Interface: exit-accepted exit-rejected exit-undecided exit-limit exit-malformed
\ exit-fault outcome>code.
\ State: none; cli-codes is a table laid down while loading, read only after.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./module.fs
require ./outcome.fs

lf-lib-private module-open
lf-lib set-current
0 constant exit-accepted     \ every declaration accepted, or the command done
1 constant exit-rejected     \ something rejected
2 constant exit-undecided    \ unsupported or unknown
3 constant exit-limit        \ a resource limit: out of fuel or room
4 constant exit-malformed    \ malformed input or command line
5 constant exit-fault        \ an internal fault
lf-lib-private set-current
\ Indexed by outcome: ok, invalid, exhausted, unknown, rejected,
\ unsupported, full; the table must end at HERE, otherwise the load stops.
create cli-codes
  exit-accepted , exit-malformed , exit-limit , exit-undecided , exit-rejected ,
  exit-undecided , exit-limit ,
here cli-codes - outcome-full 1+ cells <>
[if] .( exit-code.fs: one code per outcome) cr abort [then]
lf-lib set-current
: outcome>code ( outcome -- code )
  dup outcome? if cells cli-codes + @ else drop exit-fault then ;
module-close
base !   \ the BASE this file was loaded with
