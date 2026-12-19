\ Unit test of instantiate-expr-mvars and instantiate-level-mvars (src/bridge/mvars.fs, with
\ scope.fs, names.fs, bvars.fs's apply-beta and level.fs) on the differential test's 600
\ metavariable cases, of expr-eqv, expr-equal, expr-lt and expr-quick-lt on every pair of 66 of
\ their terms, and of the review's probe (BridgeTest.probeLines: instantiateMVars in ctxP with
\ the sharing of each result, levels, the input itself or a copy, the 32-bit cuts and 53 x 53
\ pairs): BridgeTest.mvarLines, pairLines and probeLines of the seed (its Lean run by the IL in
\ this process, tests/bridge/fixtures/bridge.seed) must give pinned Lean's lines, the tail of
\ tests/bridge/fixtures/bridge.expected from its first `mvars` line (Lean's C++). run-bridge.py
\ compares the whole report through bin/leanforth run; this file runs these parts in a test
\ that loads the modules, so that coverage counts it (the whole report's term parsing needs a
\ larger locals stack than make's runs give).
include support.fs
lean' BridgeTest.mvarLines constant 'mvar-lines
lean' BridgeTest.pairLines constant 'pair-lines
lean' BridgeTest.probeLines constant 'probe-lines
s" tests/bridge/fixtures/bridge.expected" slurp-file 2constant want
variable rest-a  variable rest-u  variable differ
: from-mvars ( -- ) want s\" \nmvars 0 0 " search 0= abort" no mvar lines" 1 /string rest-u ! rest-a ! ;
\ The next expected line (without its newline), the rest kept.
: take-line ( -- addr u )
  rest-a @ rest-u @ 2dup 10 scan 2dup 1 /string 0 max rest-u ! rest-a ! nip - ;
: check-lines ( a -- )
  0 differ ! dup array-size 0 ?do
    take-line 2 pick i array-get-core string-text compare if 1 differ +! then loop dec ;
from-mvars
T{ 0 box 'mvar-lines execute dup array-size swap check-lines differ @ -> 600 0 }T
T{ 0 box 'pair-lines execute dup array-size swap check-lines differ @ -> 66 0 }T   \ eqv, equal, lt, quickLt
T{ 0 box 'probe-lines execute dup array-size swap check-lines differ @ -> 174 0 }T
T{ rest-u @ -> 0 }T
bye
