\ Ctrl-C at the steps of a parallel check (kernel/env-schedule.fs): inside a submission,
\ a job's end and the wait for the first one. Each time the check ends by it (-28), the
\ record of the workers' jobs is right, all is let go, no worker is left, and the next
\ check of the same export is whole. Each in a copy of this process, which a hang would
\ end by an alarm. Test-only.
require ../../src/load/cli-checker.fs
include ../support/copy-coverage.fs
include ../support/tester.fs
lf-lib order+ lf-lib-private order+
decimal
T{ lf-sched-host-ok -> task-host task-threads <> process-copies? or }T
task-host task-threads = process-copies? and [if]
\ The four words of lib/task.fs that the pool runs in those steps, each the same but for a
\ Ctrl-C in its middle, once.
variable struck   \ the job that it was about, or true
: ctrl-c ( x -- )
  struck @ if drop exit then  struck !  getpid signal-user nr-kill call-2 drop ;
: struck-queue ( job -- ior )
  dup ctrl-c  queue-full? if drop task-queue-full else queue-put work-signal 0 then ;
: struck-end ( job -- job ) dup ctrl-c  dup job-context @ context-release ;
\ Before job-wait waits:
: struck-begin ( job -- flag ) dup ctrl-c  0= lf-owner @ 0<> or ;
: struck-look ( addr n -- flag ) true ctrl-c  cells-zero? 0= ;

: started ( jobs -- outcome )
  20000000 ck-start ck-jobs!  s" tests/cli/nested.ndjson" false ck-load ;
: recorded? ( job -- flag )   \ some worker's
  false lf-sched-workers 0 ?do over i lf-sch-job @ = or loop nip ;
\ The next check, in a context of its own, or it would not be parallel:
: whole? ( -- flag )
  context-new throw context-use  3 started ok? if ck-check then
  ck-outcome ok? ck-jobs-run? and  ck-release ;
\ 1: Ctrl-C was heard; 2: its job is in the record; 4: all was let go; 8: no worker left;
\ 16: the next check is right.
: struck-check ( new old -- n )
  process-signals-plain 100 process-alarm! drop
  3 started ok? 0= if 2drop 32 exit then  replace-word
  ['] ck-check catch -28 = 1 and  struck @ recorded? 2 and +
  ['] ck-release catch 0= 4 and +  pool-running? 0= 8 and +  whole? 16 and + ;
: in-a-copy ( new old -- n true | false )
  process-fork dup 0= if drop struck-check process-end then
  process-ended status-code 2swap 2drop ;
T{ ' struck-queue ' job-queue in-a-copy -> 31 true }T
T{ ' struck-end ' job-unclaim in-a-copy -> 29 true }T
T{ ' struck-begin ' wait-refused? in-a-copy -> 29 true }T
T{ ' struck-look ' jobs-any? in-a-copy -> 29 true }T
[then]
T{ depth -> 0 }T
cr .( tests/core/schedule-interrupt.fs: all tests passed) cr bye
