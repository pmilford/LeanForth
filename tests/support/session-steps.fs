\ Test support: one step of the kernel's session (kernel/env-session.fs)
\ read from a file tests/core/session/NAME.ndjson, for tests/core's
\ env-session.fs, context-move.fs and session-refusals.fs. step! names the
\ file; step-produce ( -- outcome ) hands its lines to the session stage,
\ as kss-add's xt; add runs kss-add with it.
\ two-stage is a stage for the base export tests/cli/inductive.ndjson (six
\ declarations): base-read stages it afresh, session opens a session over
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
create two-stage /stage allot  two-stage /stage erase
: base-read ( -- outcome )
  two-stage stage-free two-stage /stage erase 12 two-stage stage-init drop
  s" tests/cli/inductive.ndjson" two-stage stage-load-unchecked ;
: session ( -- outcome )
  two-stage kss-open 20000000 64 lf-check-input nip outcome-and
  20000000 lf-check-budget ['] lf-check-declaration kss-ready outcome-and ;
