\ A command line of a test's own for bin/leanforth run's words (src/il/run.fs, which reads
\ argc and argv; tests/support/args.fs): run$ ( c-addr u -- n ) runs `run WORD...` in this
\ process, the words of the text separated by spaces, and gives the command's exit status.
\ Include it after src/il/run.fs (or src/load/run.fs). Used by tests/il/run-cli.fs and
\ bridge-calls.fs.
\ Example:  s" --seed tests/il/fixtures/run.seed double 21" run$ .   \ prints 42 0
include args.fs
: }line ( -- n ) args! il-run ;
: run$ ( c-addr u -- n ) line{ words+ }line ;
