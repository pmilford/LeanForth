\ The line that says how the checker ran, for every report that has verdicts (code-mode.fs
\ knows it; docs/design/MACHINE_CODE.md). A checker that ran as machine code rests on the
\ generator too, so the line names the runs whose result is for others.
\   .checker-way ( -- )  without an end of line
require ../lib/decimal.fs
require ./code-mode.fs

: .without-room ( -- )
  words-without-room @ ?dup if
    ." , but for " .decimal ."  words that found no room" then ;
: .checker-way ( -- )
  checker-native? 0= if ." the checker ran as Forth" exit then
  ." the checker ran as machine code" .without-room
  ." ; to give the result to others: elab --final, or --no-machine-code" ;
