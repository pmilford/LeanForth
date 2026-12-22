\ Test: a LeanForth text checked one declaration at a time by the kernel's
\ session (src/kernel/env-session.fs), then whole, as `leanforth check
\ [--env EXPORT] FILE.lf` checks it. tests/author/test_stepwise.py runs it
\ twice a text:
\   $GFORTH tests/author/stepwise.fs FILE.lf EXPORT|- records
\ prints the records the command's exporter writes for the text (cli/
\ check-lf.fs); the script splits them into steps, each one declaration
\ with the names, levels and expressions it reaches, a blank line after
\ each step; then
\   $GFORTH tests/author/stepwise.fs FILE.lf EXPORT|- STEPS-FILE
\ checks each step in the set of those accepted before it, over the EXPORT (or,
\ for -, over tests/cli/inductive.ndjson, whose names the text's must not
\ meet), then the text whole, and prints for each declaration the
\ session's outcome and fuel, the whole run's, and "same" or "DIFFERENT".
\ The text runs to its end before its first step: the words and the
\ checker use the same stores. Test-only.
require ../../src/load/checker.fs
require ../../src/load/front.fs
require ../../src/cli/check-lf.fs
require ../../src/kernel/env-session.fs
decimal
100000000 constant fuel
2variable text  2variable library  2variable steps
next-arg text 2!  next-arg library 2!  next-arg steps 2!
library 2@ s" -" compare 0= [if] 0 0 library 2! [then]
: must ( outcome c-addr u -- )
  rot dup ok? if drop 2drop exit then
  ." stopped: " outcome-text type ."  " type cr 1 (bye) ;

\ ---- The steps: a file of records, a blank line after each step.
variable steps-fid
65536 constant line-most
create a-line line-most 2 + allot
: next-line ( -- c-addr u more? ) a-line dup line-most steps-fid @ read-line throw ;
: produce ( -- outcome )
  begin next-line over 0<> and while
    kss-session-stage stage-line dup ok? 0= if exit then drop
  repeat 2drop outcome-ok ;
: more-steps? ( -- flag )
  steps-fid @ file-position throw steps-fid @ file-size throw d< ;

\ ---- The session's outcomes and fuel, one pair for each declaration.
create stepped /slab allot  stepped /slab erase
2 cells dup slab-limit-max stepped slab-init s" results" must
: refused. ( outcome -- )
  ." step refused: " outcome-text type kss-session-stage stage-error space type space type
  ."  line " . cr ;
: result ( first n outcome -- fuel outcome )
  >r if r@ swap ck-used else drop 0 r@ refused. then r> ;
\ The set of the text's declarations accepted so far, grown from the last.
create seen /slab allot  seen /slab erase
cell dup slab-limit-max seen slab-init s" a set's slots" must
variable seen-last  0 seen-last !
: seen-slots ( -- addr n )
  seen slab-clear lf-input-count kss-base# ?do
    i lf-env lf-env-slot lf-slot-accepted? if i seen slab-push s" a set's slots" must then
  loop seen slab-base seen slab-count ;
: seen-set ( -- set )
  seen-slots seen-last @ kss-set s" the accepted declarations" must
  seen-last @ kss-set-free dup seen-last ! ;
: check-step ( -- )
  ['] produce seen-set kss-add result stepped slab-2push s" results" must ;
: check-steps ( -- )
  steps 2@ r/o open-file throw steps-fid ! begin more-steps? while check-step repeat ;

: show-line ( c-addr u -- outcome ) type cr outcome-ok ;
: write-lines ( -- outcome )
  ['] show-line lfc-reached? if lf-author-export-reached else lf-author-export then ;
: made ( c-addr u -- outcome ) lfc-run ['] write-lines ok-and ;
: library! ( -- ) library 2@ dup if lfc-env! else 2drop 0 0 lfc-env! then ;
: base! ( -- ) library 2@ dup 0= if 2drop s" tests/cli/inductive.ndjson" then lfc-env! ;
: base-checked ( -- outcome )
  fuel lf-env-pool-start lf-check-input nip fuel lf-check-budget ;
: records ( -- )
  fuel ck-start library! lfc-fresh false lfc-library-ready s" the library" must
  text 2@ ['] made lfc-making s" the text" must ;
: stepwise ( -- )
  fuel ck-start base! lfc-fresh false lfc-library-ready s" the library" must
  ck-stage stage-seal s" the library's seal" must ck-stage-facts
  ck-stage kss-open s" the session" must true kss-session-stage stage-any-version!
  base-checked s" the base" must
  ['] lf-check-declaration kss-ready s" the session is not ready" must check-steps
  lf-env lf-env-free drop kss-close ck-release ;

\ ---- The whole run, compared from its last declaration's results back.
: whole ( -- )
  fuel ck-start library! text 2@ false ck-lf-load s" the whole text" must ck-check ;
: whole-at ( k -- fuel outcome )
  lf-input-count stepped slab-count - + dup ck-fuel-of swap lf-env lf-env-slot lf-slot-outcome @ ;
variable differ  0 differ !
: shown ( fuel outcome -- ) outcome-text type space . ;
: compared ( k -- )
  dup stepped slab-at 2@ 2dup shown rot whole-at 2dup shown d=
  if ." same" else ." DIFFERENT" 1 differ +! then cr ;
steps 2@ s" records" compare 0= [if] records bye [then]
stepwise whole
: report ( -- ) stepped slab-count 0 ?do i compared loop
  stepped slab-count . ." declarations, " differ @ . ." different" cr ;
report  differ @ 0<> negate (bye)
