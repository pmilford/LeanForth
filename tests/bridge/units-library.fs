\ Unit tests of the second check that goes on in the library's session (ADR 0025, stage B):
\ bridge/library-plan.fs, taken.fs and units-check.fs together. The first part is
\ recheck.fs's tests whole, each file checked over a library checked before.
: by-hand-over ( -- ) ;
: by-library ( -- ) ;
include recheck-cases.fs
cr stood @ . .( files stood of ) runs @ .
.( tests/bridge/units-library.fs: done) cr bye
