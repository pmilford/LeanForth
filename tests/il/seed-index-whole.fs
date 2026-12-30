\ The cases of seed-index-cases.fs on seeds read whole (load.fs), as without an index.
include ./seed-index-cases.fs
T{ whole -> outcome-ok }T
cases
T{ ld load-inits -> 6 0 }T
cr .( tests/il/seed-index-whole.fs: all tests passed) cr
bye
