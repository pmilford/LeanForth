\ Tests of the job pool (src/lib/task.fs) with checker contexts: jobs run
\ by the pool's workers, each in its own context, and contexts interleaved
\ in one task, must give exactly the results of the same jobs run one
\ after another, with any number of workers. Each job builds and walks
\ random DAGs and ends with a recursive pass about dag-depth frames deep,
\ inside its worker (tests/lib/task-job.fs). Then every refusal: words
\ with a wrong stack effect, the main, current, shared and busy contexts,
\ jobs inside jobs, a full queue and workers that cannot be created. On
\ Gforth 1.0 the workers are threads; on 0.7.3 they are cooperative and
\ yield every few visits; task-serial.fs runs this file on the serial
\ host. Stack overflows are in task-overflow.fs.
include ../support/tester.fs
include ../support/checks.fs
require ../../src/lib/task.fs
lf-lib-private order+   \ the tests reach the pool's private record (ADR 0010)
T{ s" 0-5,8,10-11" cpu-count s" 3" cpu-count s" 0-3" cpu-count s" " cpu-count -> 9 1 4 0 }T
include ./task-job.fs

\ Results recorded inside a job (nested jobs, a worker's strings).
4 cells context-record: notes

\ Stack needs (context.fs): the largest stated data and return need is
\ kept, each on its own; pool-start refuses settings below it (below).
T{ context-needs -> 0 0 }T
600 300 context-need  100 700 context-need  50 50 context-need
T{ context-needs -> 600 700 }T

6 constant jobs
3 constant job-rounds
16 constant job-every
create serial-sums jobs cells allot
create serial-visits jobs cells allot
create job-contexts jobs cells allot
create job-handles jobs cells allot
: slot ( k table -- addr ) swap cells + ;
: aborts? ( addr xt -- flag ) catch dup if nip then 0<> ;  \ for ( addr -- ) words
: aborts0? ( xt -- flag ) catch 0<> ;  \ for words without inputs
: pooled? ( -- flag ) task-host task-serial <> ;

\ Job k, yielding every so many visits (0: never), in the current context.
: dag-job ( k every -- ) >r 7919 * 17 + job-rounds r> dag-start ;
: fresh ( -- context ) context-new throw dup context-use ;

\ The serial reference: each job alone, to the end, in a fresh context.
: record-serial ( k sum visits -- ) rot tuck serial-visits slot ! serial-sums slot ! ;
: serial@ ( k -- sum visits ) dup serial-sums slot @ swap serial-visits slot @ ;
: serial-job ( k -- )
  fresh swap dup 0 dag-job dag-run dag-results record-serial context-free throw ;
: serial-all ( -- ) jobs 0 ?do i serial-job loop ;
serial-all
T{ lf-context @ context-main = -> true }T
T{ depth -> 0 }T

\ Checking job k's results in its own context against the serial ones.
: wrong? ( k -- flag ) dup job-contexts slot @ context-use serial@ dag-results d= 0= ;
: wrong-count ( -- n ) 0 jobs 0 ?do i wrong? - loop context-main context-use ;
\ The recursive pass used over 900 cells of each stack inside the worker.
: deep? ( k -- flag )
  job-contexts slot @ context-use
  dag-state dag-deep @ 900 > dag-state dag-data @ 900 > and ;
: deep-count ( -- n ) 0 jobs 0 ?do i deep? - loop context-main context-use ;

\ A context per job, then every job submitted, then all waited for.
: prepare ( k -- context )
  fresh tuck over job-contexts slot ! job-every dag-job context-main context-use ;
: submit-job ( k -- ior )
  dup prepare ['] dag-run job-submit >r swap job-handles slot ! r> ;
: submit-all ( -- failures ) 0 jobs 0 ?do i submit-job 0<> - loop ;
: wait-all ( -- failures ) 0 jobs 0 ?do i job-handles slot @ job-wait 0<> - loop ;
: free-all ( -- failures ) 0 jobs 0 ?do i job-contexts slot @ context-free 0<> - loop ;
: batch ( -- failures )
  submit-all wait-all + wrong-count + deep-count jobs - + free-all + ;

T{ ' submit-all rs-checked ' wait-all rs-checked -> 0 0 }T
T{ wrong-count deep-count -> 0 jobs }T
T{ lf-context @ context-main = -> true }T
T{ free-all -> 0 }T
\ A second batch, which reuses freed memory, gives the same results.
T{ batch -> 0 }T

\ Any number of workers gives the serial results: the pool restarts with
\ 1, 2 and every core; each count is kept between 1 and task-cores.
: with-workers ( n -- ) pool-stop to task-workers pool-start throw ;
: live ( -- n ) workers-running ;
T{ pool-running? live task-pool pool-live @ = -> pooled? true }T
T{ 1 with-workers live batch -> pooled? 1 and 0 }T
T{ 2 with-workers live batch -> pooled? 2 task-cores min and 0 }T
T{ 0 with-workers live -> pooled? 1 and }T
T{ task-cores 5 + with-workers live -> pooled? task-cores and }T
T{ task-cores with-workers live batch -> pooled? task-cores and 0 }T
T{ pool-stop live pool-start live -> 0 0 pooled? task-cores and }T

\ A word that throws ends its own job with that THROW code, while other
\ jobs run on unaffected.
: thrower ( -- ) 37 throw ;
: run-thrower ( -- ior )
  context-new throw dup ['] thrower job-submit throw job-wait swap context-free throw ;
T{ ' run-thrower rs-checked -> 37 }T
T{ submit-all run-thrower wait-all wrong-count free-all -> 0 37 0 0 0 }T

\ Throws in jobs once the main task has thrown. On Gforth 1.0 a THROW
\ inside a CATCH stores a backtrace, and a failed EVALUATE its error
\ frames, in heap strings of the throwing task's own. Workers started after
\ the main task threw must not start with its strings (task.fs,
\ worker-start), or throws in jobs resize and free them from other threads
\ and corrupt the heap. So, with the pool started after the main task
\ threw: no job starts with a main-task string (checked before any job
\ throws, so that it fails cleanly); then jobs throw at many depths, the
\ main task's strings stay unchanged, and it throws on. Other hosts keep
\ no such strings per task; there the jobs' throws are checked alone.
: threads? ( -- flag ) task-host task-threads = ;
threads? [if]
: strings@ ( -- backtrace errors ) stored-backtrace @ error-stack @ ;
: string-sum ( $addr -- x ) $@ 0 -rot bounds ?do 31 * i @ + 1 cells +loop ;
: strings-sum ( -- x ) stored-backtrace string-sum error-stack string-sum + ;
[else]
: strings@ ( -- 0 0 ) 0 0 ;
: strings-sum ( -- 0 ) 0 ;
[then]
: main-throws ( -- ior ior )
  ['] thrower catch  s" no-such-word-here" ['] evaluate catch nip nip ;
: strings-job ( -- ) strings@ notes 2! ;
: deep-throw ( n -- ) ?dup if 1- recurse then 38 throw ;
: throw-job ( -- ) 200 0 do i 32 mod ['] deep-throw catch 2drop loop 38 throw ;
create throw-contexts jobs cells allot
create throw-handles jobs cells allot
: throw-context ( k -- context ) throw-contexts slot @ ;
: throw-new ( -- ) jobs 0 ?do context-new throw i throw-contexts slot ! loop ;
: throw-submit ( xt k -- xt )
  tuck throw-context over job-submit throw rot throw-handles slot ! ;
: throw-all ( xt -- ) jobs 0 ?do i throw-submit loop drop ;
\ How many jobs gave ior.
: ior-count ( ior -- n ) 0 jobs 0 ?do over i throw-handles slot @ job-wait = - loop nip ;
create main-strings 2 cells allot
\ Whether a job's string x is the main task's, main; none (0) never is.
: shared? ( main x -- flag ) over = and 0<> ;
: either-shared? ( backtrace errors -- flag )
  main-strings 2@ rot shared? >r swap shared? r> or ;
: noted ( k -- backtrace errors )
  throw-context context-use notes 2@ context-main context-use ;
: throw-shared ( -- n ) 0 jobs 0 ?do i noted either-shared? - loop ;
: throw-free ( -- failures ) 0 jobs 0 ?do i throw-context context-free 0<> - loop ;
variable main-sum
T{ pool-stop main-throws pool-start -> 37 -13 0 }T
strings@ main-strings 2!  strings-sum main-sum !  throw-new
T{ main-strings 2@ 0<> swap 0<> and -> threads? }T
T{ ' strings-job throw-all 0 ior-count throw-shared -> jobs 0 }T
T{ ' throw-job throw-all 38 ior-count strings-sum main-sum @ = -> jobs true }T
T{ main-throws throw-free -> 37 -13 0 }T
T{ lf-context @ context-main = -> true }T
T{ depth -> 0 }T

\ A word with a wrong stack effect fails with task-unbalanced, even one
\ that consumes and replaces a cell, and the job record, the worker and
\ the memory around them are unharmed.
create victim 8 cells allot  victim 8 cells -1 fill
: leaves ( -- x ) victim ;
: eats ( x -- ) drop ;
: swaps ( x -- y ) drop victim ;
: victim-intact? ( -- flag ) true 8 0 do victim i cells + @ -1 = and loop ;
: effect-ior ( xt -- ior ) context-new throw tuck swap job-submit throw job-wait
  swap context-free throw ;
T{ ' leaves effect-ior ' eats effect-ior ' swaps effect-ior -> task-unbalanced dup dup }T
T{ victim-intact? -> true }T
T{ submit-all wait-all wrong-count free-all -> 0 0 0 0 }T

\ task+! (re-entrancy audit L1): jobs on every worker each add 1 to one
\ cell 100,000 times, and no addition is lost.
variable tally
: adds ( -- ) 100000 0 do 1 tally task+! loop ;
: adders ( -- ctx job ... ) task-cores 0 ?do
  context-new throw dup ['] adds job-submit throw loop ;
: adders-done ( ctx job ... -- ) task-cores 0 ?do job-wait throw context-free throw loop ;
T{ 0 tally ! adders adders-done tally @ -> task-cores 100000 * }T
T{ 5 tally ! -2 tally task+! tally @ -> 3 }T

\ Refusals: an address that is not a context, the main context, the
\ caller's current context; nothing is claimed, so each can be freed.
create not-a-context 4 cells allot  not-a-context 4 cells erase
T{ not-a-context ' dag-run job-submit -> 0 task-refused }T
T{ 0 ' dag-run job-submit -> 0 task-refused }T
T{ context-main ' dag-run job-submit -> 0 task-refused }T
\ A refused submission's handle, 0, is refused by job-wait, which reads
\ nothing (it once read job 0's fields and crashed: tests/lib/task.fs
\ waited for the 0 that job-submit gave when the host refused every
\ worker, near its process limit).
T{ 0 job-wait 0 ' job-wait rs-checked -> task-refused task-refused }T
context-new throw constant c1
c1 context-use
T{ c1 ' dag-run job-submit -> 0 task-refused }T
context-main context-use
T{ c1 context-idle? -> true }T

\ Ownership: a submitted job owns its context until it is waited for:
\ a second job on it is refused, and it cannot be selected or freed;
\ afterwards it is idle again.
c1 context-use 0 0 dag-job context-main context-use
c1 ' dag-run job-submit throw constant j1
T{ c1 ' dag-run job-submit -> 0 task-refused }T
T{ c1 context-idle? c1 ' context-use aborts? -> false true }T
T{ c1 ' context-free aborts? -> true }T
T{ lf-context @ context-main = -> true }T
T{ j1 job-wait c1 context-idle? -> 0 true }T
T{ c1 context-use 0 serial@ dag-results d= context-main context-use -> true }T

\ Inside a job: submitting, waiting, making, freeing, claiming or releasing
\ a context and stopping the pool are all refused, and the main context is
\ not the job's.
: note ( x k -- ) cells notes + ! ;
: nester ( -- )
  c1 ['] noop job-submit 0 note 1 note  j1 job-wait 2 note
  ['] context-new aborts0? 3 note ;
: nest-aborts ( -- )
  context-main ['] context-use aborts? 0 note
  c1 ['] context-free aborts? 1 note  ['] pool-stop aborts0? 2 note ;
context-new throw constant c2
: in-job ( xt -- ior ) c2 swap job-submit throw job-wait ;
: note@ ( k -- x ) cells notes + @ ;
: notes@ ( -- a b c d )
  c2 context-use 0 note@ 1 note@ 2 note@ 3 note@ context-main context-use ;
T{ ' nester in-job notes@ -> 0 task-refused 0 task-refused true }T
T{ ' nest-aborts in-job notes@ drop -> 0 true true true }T
\ Claiming the idle c1 gives false, and releasing its own c2 aborts.
: claimer ( -- )
  lf-owner @ c1 context-claim 0 note  c2 ['] context-release aborts? 1 note ;
T{ ' claimer in-job notes@ 2drop c1 context-idle? -> 0 false true true }T
T{ c1 context-free c2 context-free -> 0 0 }T

\ The comparison detects interference: with the random seed planted in one
\ shared variable instead of each context, interleaved jobs no longer give
\ the serial results.
: step-in ( context -- more? ) context-use dag-step ;
: both-step ( a b -- a b more? ) over step-in over step-in or ;
: interleave ( a b -- ) begin both-step 0= until 2drop context-main context-use ;
: prepare-pair ( -- a b ) 0 prepare 1 prepare ;
: pair-wrong ( -- n ) 0 wrong? 1 wrong? + negate context-main context-use ;
: free-job ( k -- ) job-contexts slot @ context-free throw ;
: free-pair ( -- ) 0 free-job 1 free-job ;
T{ prepare-pair ' interleave rs-checked pair-wrong -> 0 }T
free-pair
: all-step ( -- more? ) false jobs 0 ?do i job-contexts slot @ step-in or loop ;
: interleave-all ( -- ) begin all-step 0= until context-main context-use ;
: prepare-all ( -- ) jobs 0 ?do i prepare drop loop ;
T{ prepare-all interleave-all wrong-count deep-count free-all -> 0 jobs 0 }T
variable shared-seed
: shared-seed-cell ( -- addr ) shared-seed ;
' shared-seed-cell is dag-seed-cell
T{ prepare-pair interleave pair-wrong -> 2 }T
free-pair
' dag-own-seed is dag-seed-cell
T{ prepare-pair interleave pair-wrong -> 0 }T
free-pair

\ Stack coverage: the workers' depths less the slack, nothing more.
: depths ( -- data return ) task-data-cells task-return-cells pooled? 0= if
  2drop s" STACK-CELLS" env-cells s" RETURN-STACK-CELLS" env-cells then ;
T{ depths task-slack-cells - swap task-slack-cells - swap job-stacks-cover? -> true }T
: at-limit ( -- data return ) depths task-slack-cells - swap task-slack-cells - swap ;
T{ at-limit 1+ job-stacks-cover? at-limit swap 1+ swap job-stacks-cover? -> false false }T
\ The layout is sealed: no need can be stated any more.
: need-refused? ( -- flag )
  s" 1 1 context-need" ['] evaluate catch dup if nip nip then 0<> ;
T{ need-refused? context-needs -> true 600 700 }T

T{ lf-context @ context-main = -> true }T
T{ depth -> 0 }T

pooled? [if]
\ A full queue: every worker held at a gate (a shared variable, only in
\ this test), then task-queue-jobs jobs queued; one more is refused, and
\ nothing is claimed. Released, all finish.
variable gate  0 gate !
: gated ( -- ) begin gate @ 0= while task-yield repeat ;
task-queue-jobs pool-size + constant held
create held-contexts held cells allot
create held-jobs held cells allot
: held-new ( -- ) held 0 ?do context-new throw i held-contexts slot ! loop ;
: held-submit ( k -- )
  dup held-contexts slot @ ['] gated job-submit throw swap held-jobs slot ! ;
: taken ( -- ) begin task-pool pool-queued @ while task-yield repeat ;
: hold-workers ( -- ) pool-size 0 ?do i held-submit loop taken ;
: fill-queue ( -- ) held pool-size ?do i held-submit loop ;
: release ( -- failures )
  true gate ! 0 held 0 ?do i held-jobs slot @ job-wait 0<> - loop ;
: held-free ( -- failures ) 0 held 0 ?do i held-contexts slot @ context-free 0<> - loop ;
held-new context-new throw constant c3
T{ hold-workers fill-queue task-pool pool-queued @ -> task-queue-jobs }T
T{ c3 ' noop job-submit c3 context-idle? -> 0 task-queue-full true }T
T{ release held-free -> 0 0 }T
T{ c3 ' noop job-submit throw job-wait -> 0 }T

\ Workers that cannot be created (stacks too large to allocate): the
\ failure is reported, nothing runs or is claimed, and the pool starts
\ again once the setting is back. (Gforth 1.0 also prints why to stderr.)
task-data-cells constant normal-cells
T{ pool-stop max-n 8 cells / to task-data-cells pool-start live -> task-no-worker 0 }T
T{ c3 ' noop job-submit c3 context-idle? -> 0 task-no-worker true }T
normal-cells to task-data-cells
T{ pool-start live c3 ' noop job-submit throw job-wait -> 0 pooled? task-cores and 0 }T
\ A host that refuses workers, as near its process limit (spawn-limit!):
\ refusing every one, the pool is refused, nothing is claimed, and
\ job-wait refuses the 0 handle; refusing some, the pool runs with those
\ made, and every job gives the serial results, a throw its code; the
\ limit lifted, the pool starts whole again.
: limited ( n -- ior ) pool-stop spawn-limit! pool-start ;
T{ 0 limited live -> task-no-worker 0 }T
T{ c3 ' noop job-submit c3 context-idle? -> 0 task-no-worker true }T
T{ c3 ' noop job-submit drop job-wait c3 context-idle? -> task-refused true }T
T{ 1 limited live batch -> 0 1 0 }T
T{ 2 limited live batch run-thrower -> 0 2 task-cores min 0 37 }T
T{ -1 limited live batch -> 0 task-cores 0 }T
\ Each refused task is disposed of: on Gforth 1.0 its two pipes are
\ closed (task-unmade), so twenty refusals leave as many files open as
\ before (counted with the pool stopped, as each worker has its own
\ pipes); on 0.7.3 it is freed (tasker.fs's kill).
threads? [if]
include ../support/open-files.fs
: refusals ( n -- ) 0 ?do 0 limited drop loop -1 spawn-limit! ;
T{ pool-stop open# 20 refusals open# = -> true }T
T{ pool-start live -> 0 task-cores }T
[then]
\ Stack settings below the stated need: the pool does not start, every
\ submission is refused and nothing is claimed, until the setting is back.
task-return-cells constant normal-return
T{ pool-stop 600 to task-data-cells pool-start live -> task-stacks-small 0 }T
T{ c3 ' noop job-submit c3 context-idle? -> 0 task-stacks-small true }T
normal-cells to task-data-cells  700 to task-return-cells
T{ pool-start live -> task-stacks-small 0 }T
normal-return to task-return-cells
task-host task-threads = [if]
\ The workers' return stacks are of task-return-cells, not of the main task's size alone.
\ After stacks-least! the workers have room for what was stated, and not for much more.
: down ( n -- ) ?dup if 1- recurse then ;
variable n-down
: nested ( n -- ior )   \ in a job of a pool made now
  pool-stop pool-start throw  n-down !  c3 [: n-down @ down ;] job-submit throw job-wait ;
least-cells 2* constant beyond
T{ 400000 to task-return-cells  300000 nested  true stacks-least!  beyond nested 0=
   context-needs nip nested -> 0 false 0 }T
false stacks-least!  normal-return to task-return-cells
pool-stop
[then]
T{ pool-start live c3 ' noop job-submit throw job-wait -> 0 pooled? task-cores and 0 }T
c3 context-free throw
T{ depth -> 0 }T
[else]
\ The serial host makes no worker, so a spawn limit changes nothing.
T{ 0 spawn-limit! pool-stop pool-start live -1 spawn-limit! -> 0 0 }T
[then]

\ job-wait-any, a scheduler's wait for the first of several jobs: -1 when
\ every cell is 0; else the lowest position of a finished job, which
\ job-wait then gives back at once. pool-workers! sets the size of the
\ next start, stopping a running pool first.
create any-jobs 3 cells allot  any-jobs 3 cells erase
context-new throw constant a1  context-new throw constant a2
: any-cell ( k -- addr ) cells any-jobs + ;
: any-wait ( -- k ) any-jobs 3 job-wait-any dup any-cell dup @ job-wait throw 0 swap ! ;
T{ any-jobs 3 job-wait-any -> -1 }T
a1 ' noop job-submit throw 1 any-cell !
T{ any-wait any-jobs 3 job-wait-any -> 1 -1 }T
a1 ' noop job-submit throw 0 any-cell !  a2 ' noop job-submit throw 2 any-cell !
T{ any-wait any-wait + any-jobs 3 job-wait-any -> 2 -1 }T
\ Inside a job it waits for nothing, whatever the cells hold: here a job that has ended.
variable any-seen   : any-asked ( -- ) any-jobs 3 job-wait-any any-seen ! ;
a2 ' noop job-submit throw 1 any-cell !
T{ a1 ' any-asked job-submit throw job-wait  any-seen @  any-wait -> 0 -1 1 }T
T{ 2 pool-workers! task-workers pool-running? -> 2 task-cores min false }T
T{ a1 ' noop job-submit throw job-wait pool-size -> 0 pooled? 2 task-cores min and }T
task-cores pool-workers!
T{ a1 context-free a2 context-free -> 0 0 }T
T{ depth -> 0 }T

\ Ctrl-C during a wait of each kind, in a copy of this process that is ended when it hangs:
\ it is heard, the pool stops, and a job of the next one runs.
task-host task-threads = process-copies? and [if]
: struck ( -- ) 100 ms  getpid 2 nr-kill call-2 drop  100 ms ;
variable s1  context-new throw s1 !   variable struck-job
: struck-by ( -- ) s1 @ ['] struck job-submit throw struck-job ! ;
: one-waited ( -- ) struck-by struck-job @ job-wait drop ;
: any-waited ( -- ) struck-by struck-job 1 job-wait-any drop ;
: stop-waited ( -- ) struck-by pool-stop ;
: next-job ( -- ior ) context-new throw ['] noop job-submit throw job-wait ;
: goes-on ( xt -- n )   \ 1: Ctrl-C was heard; 2: and the next job is right; 4: no worker left
  process-signals-plain 20 process-alarm! drop
  catch -28 = 1 and  pool-stop  next-job 0= 2 and +  pool-stop pool-running? 0= 4 and + ;
: in-a-copy ( xt -- n true | false )
  pool-stop  process-fork dup 0= if drop goes-on process-end then
  nip process-ended status-code ;
T{ ' one-waited in-a-copy  ' any-waited in-a-copy  ' stop-waited in-a-copy
   -> 7 true 7 true 7 true }T
s1 @ context-free throw
[then]

." task host " task-host . ." (0 serial, 1 cooperative, 2 threads), " pool-size .
." workers; recursive pass used "
fresh 0 0 dag-job dag-run dag-state dag-deep @ . ." return and "
dag-state dag-data @ . ." data-stack cells" cr
lf-context @ context-free throw
bye
