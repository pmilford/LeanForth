\ Unit test of the whole differential report in-process (src/bridge/: every extern, with
\ scope.fs, names.fs, bvars.fs's apply-beta and level.fs): BridgeTest.caseReport of each of
\ the 375 term cases (one term parsed at a time: parsing them all at once needs a larger
\ locals stack than make's runs give), then BridgeTest.mvarLines (600 metavariable cases),
\ pairLines (expr-eqv, expr-equal, expr-lt and expr-quick-lt on every pair of 66 terms) and
\ probeLines (the reviews' probes: instantiateMVars in ctxP with the sharing of each result,
\ levels, the re-check's nested delayed mvars, the input itself or a copy, the 32-bit cuts
\ and 53 x 53 pairs) of the seed (its Lean
\ run by the IL in this process, tests/bridge/fixtures/bridge.seed) must give pinned Lean's
\ lines, tests/bridge/fixtures/bridge.expected, in order (Lean's C++). run-bridge.py compares
\ the same report through bin/leanforth run; this file runs it in a test that loads the
\ modules, so that coverage counts it.
include support.fs
lean' BridgeTest.caseTexts constant 'case-texts
lean' BridgeTest.caseReport constant 'case-report
lean' BridgeTest.mvarLines constant 'mvar-lines
lean' BridgeTest.pairLines constant 'pair-lines
lean' BridgeTest.probeLines constant 'probe-lines
lean' BridgeTest.dbgLines constant 'dbg-lines
s" tests/bridge/fixtures/bridge.expected" slurp-file 2constant want
variable rest-a  variable rest-u  variable differ
want rest-u ! rest-a !
\ The next expected line (without its newline), the rest kept.
: take-line ( -- addr u )
  rest-a @ rest-u @ 2dup 10 scan 2dup 1 /string 0 max rest-u ! rest-a ! nip - ;
: check-lines ( a -- )
  0 differ ! dup array-size 0 ?do
    take-line 2 pick i array-get-core string-text compare if 1 differ +! then loop dec ;
\ A case's report: its header and caseLines' 21 lines (each case of bridge.expected has 22).
22 constant case-lines
\ A term too deep for this test's stacks: Gforth's locals stack overflow (-2058), or the
\ invalid address (-9) a frame larger than its guard meets. run-bridge.py's run, with run's
\ stacks, checks those cases; here their expected lines are skipped.
: too-deep? ( code -- flag ) dup -2058 = swap -9 = or ;
: skip-lines ( n -- ) 0 ?do take-line 2drop loop ;
variable deep#
\ Case i's lines against the next expected ones: the lines that differ added to n.
: case-differ ( n i -- n' )
  box 'case-report ['] execute catch ?dup if
    dup too-deep? 0= if throw then drop 2drop 1 deep# +! case-lines skip-lines exit then
  check-lines differ @ + ;
: cases-differ ( -- n deep ) 0 deep# !
  0  'case-texts execute @ array-size 0 ?do i case-differ loop deep# @ ;
\ Too deep without make's -l 1M, and -d 1M where Lean's functions are machine code, which keep
\ their variables on the data stack (with both none is): 11 terms on gforth, 13 on gforth-fast (its
\ frames are larger), each in two cases (as itself and as the next); the other 349 or more cases
\ are checked line by line.
T{ cases-differ 26 > -> 0 false }T
T{ 0 box 'mvar-lines execute dup array-size swap check-lines differ @ -> 600 0 }T
\ eqv, equal, lt, quickLt
T{ 0 box 'pair-lines execute dup array-size swap check-lines differ @ -> 66 0 }T
T{ 0 box 'probe-lines execute dup array-size swap check-lines differ @ -> 351 0 }T
\ expr-dbg-to-string's branches (src/bridge/print.fs)
T{ 0 box 'dbg-lines execute dup array-size swap check-lines differ @ -> 146 0 }T
T{ rest-u @ -> 0 }T
bye
