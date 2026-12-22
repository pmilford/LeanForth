\ A server that runs each line of standard input in a process of its own: for the test server
\ of bin/leanforth elab (elab-server.fs) and the test of this file (test_fork_server.py).
\ The caller (elab_corpus.py's Server, a child subreaper) takes the run's exit status: the run
\ is the child of a process between, which ends at once and so leaves it to the caller. The
\ server waits for the process between, so that no ended child of its is left.
\ waitpid is a C function: Gforth compiles it when this file loads, in the folder named by
\ the environment's libccnameddir (with a slash at its end), else in its cache.
\ Interface: serve-lines ( xt -- ) says "ready", then runs xt ( c-addr u -- ) on each line in
\ its own process, which must end itself.   Example: ' elab-one serve-lines
require unix/libc.fs
c-library elabwait
  \c #include <sys/wait.h>
  c-function waitpid waitpid n a n -- n ( pid status-addr options -- pid' )
end-c-library
create served-line 4096 chars allot
: run-apart ( c-addr u xt -- )   \ in the process between
  fork() 0= if execute then 0 (bye) ;
: run-line ( c-addr u xt -- )
  fork() ?dup if 0 0 waitpid drop 2drop drop else run-apart then ;
: serve-lines ( xt -- )
  ." ready" cr stdout flush-file drop
  begin served-line 4096 stdin read-line throw while
    over served-line -rot run-line repeat 2drop ;
