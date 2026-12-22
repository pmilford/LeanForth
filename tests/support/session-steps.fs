\ Test support: one step of the kernel's session (kernel/env-session.fs)
\ read from a file tests/core/session/NAME.ndjson, for tests/core's
\ env-session.fs, context-move.fs and session-refusals.fs. step! names the
\ file; step-produce ( -- outcome ) hands its lines to the session stage,
\ as kss-add's xt; add runs kss-add with it, in the set given; every is
\ the set of all accepted steps, one line without branches.
\ two-stage is a stage for the base export tests/cli/inductive.ndjson (six
\ declarations; another is base-path's): base-read stages it afresh, session opens a session over
\ it, checks the base and makes the session ready.
\ Test-only.
2variable step-path
create step-line 4096 allot
: step-file ( -- fileid ) step-path 2@ r/o open-file throw ;
: step-get ( fileid -- u more? ) step-line 4096 rot read-line throw ;
: step-lines ( fileid -- outcome )
  begin dup step-get while
    step-line swap kss-session-stage stage-line
    dup ok? 0= if nip exit then drop
  repeat drop drop outcome-ok ;
: step-produce ( -- outcome ) step-file dup step-lines swap close-file throw ;
create step-name 128 allot  variable step-len
: step+ ( c-addr u -- ) tuck step-name step-len @ + swap move step-len +! ;
: step! ( c-addr u -- )
  0 step-len ! s" tests/core/session/" step+ step+ s" .ndjson" step+
  step-name step-len @ step-path 2! ;
\ Add the step named c-addr u in set: ( first n outcome ).
: add ( c-addr u set -- first n outcome ) >r step! ['] step-produce r> kss-add ;
\ A list of slots, and the set of every accepted session slot, as a
\ library's line of sets grows: each made from the last, which is freed.
\ It aborts when the kernel does not admit them together.
create slot-list 65536 cells allot
: slot-accepted? ( d -- flag ) lf-env lf-env-slot lf-slot-accepted? ;
: accepted-slots ( -- addr n )
  slot-list lf-input-count kss-base# ?do i slot-accepted? if i over ! cell+ then loop
  slot-list tuck - 1 cells / ;
variable every-last  0 every-last !
: every ( -- set )
  accepted-slots every-last @ kss-set abort" the accepted slots are no set"
  every-last @ kss-set-free dup every-last ! ;
2variable base-path  s" tests/cli/inductive.ndjson" base-path 2!
create two-stage /stage allot  two-stage /stage erase
: base-read ( -- outcome )
  two-stage stage-free two-stage /stage erase 12 two-stage stage-init drop
  base-path 2@ two-stage stage-load-unchecked ;
: session ( -- outcome )
  two-stage kss-open 20000000 64 lf-check-input nip outcome-and
  20000000 lf-check-budget ['] lf-check-declaration kss-ready outcome-and ;
