\ Tests of src/il/native/ (values.fs): constants computed at their first read, by the index
\ beside the seeds, read by machine code: those of tests/il/seed-index-cases.fs, whose
\ functions read a constant with an initialiser, one without and a closed term, none of
\ them computed when the function is made. On another Gforth the machine code is made and
\ left unused (tried.fs).
include ../seed-index-cases.fs
include ./tried.fs
T{ make pin indexed -> outcome-ok 0 outcome-ok }T
cases
cr .( tests/il/native/late.fs: all tests passed) cr
bye
