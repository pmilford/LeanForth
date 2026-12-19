\ A command line of a test's own for bin/leanforth run's words (src/il/run.fs, which reads
\ argc and argv): run$ ( c-addr u -- n ) runs `run WORD...` in this process, the words of
\ the text separated by spaces, and gives the command's exit status. Include it after
\ src/il/run.fs (or src/load/run.fs). Used by tests/il/run-cli.fs and bridge-calls.fs.
\ Example:  s" --seed tests/il/fixtures/run.seed double 21" run$ .   \ prints 42 0
create av 64 cells allot   create cbuf 16384 allot   variable c#   variable n#
: c-keep ( c-addr u -- p ) cbuf c# @ + {: c u p :} c p u move 0 p u + c! u 1+ c# +! p ;
: arg+ ( c-addr u -- ) c-keep av n# @ cells + ! 1 n# +! ;
: line{ ( -- ) 0 c# ! 0 n# ! s" run" arg+ ;
: }line ( -- n ) av argv ! n# @ argc ! il-run ;
: words+ ( c-addr u -- ) begin dup while field-next arg+ repeat 2drop ;
: run$ ( c-addr u -- n ) line{ words+ }line ;
