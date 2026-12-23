\ Included by a test, after src/lib/process.fs, whose copies of the process do work that block
\ coverage is to count: a copy ends by the system's call and so runs no BYE, which writes the
\ counts (scripts/coverage-prelude.fs). Under coverage process-end first writes this copy's
\ counts as a run of its own, beside this process's: run.N-cPID and its .cwd, both read by
\ scripts/coverage.py. Without coverage it does nothing. A copy that a signal ends has no
\ counts, and the line of process-end itself is never counted.
[defined] lf-cover-file [if]
get-order get-current
lf-lib-private order+  lf-lib order+  definitions
: copy-run-name ( -- c-addr u )   \ in memory of its own
  lf-cover-file {: a u :}  0 39 call-1 u>decimal {: n nu :}
  u nu + 2 + allocate throw {: to :}  a to u move  s" -c" to u + swap move
  n to u + 2 + nu move  to u nu + 2 + ;
: with-cwd ( c-addr u -- c-addr' u' )
  {: a u :}  u 4 + allocate throw {: to :}  a to u move  s" .cwd" to u + swap move  to u 4 + ;
: write-text ( c-addr u name-addr name-u -- )
  w/o create-file throw >r r@ write-file throw r> close-file throw ;
: copy-saved ( -- )
  lf-cover-file with-cwd slurp-file  copy-run-name with-cwd write-text
  copy-run-name w/o create-file throw >r ['] .cover-raw r@ outfile-execute r> close-file throw ;
:noname ( n -- )
  ['] copy-saved catch drop  nr-exit-group call-1 drop ; ' process-end replace-word
set-current set-order
[then]
