\ The proof outlines of the golden file tests/present/outlines.golden
\ (plan task 2.4.4; compared by tests/present/check_outline.py): every
\ pinned export's outlines; composition's every step (detail); composition
\ with its log truncated at step 31 and with a log without formulas (no
\ outline from either); and composition with g applied to value, rejected
\ (no outline; its steps end with the rules that failed); and two logs
\ given with a verdict they do not belong to (refused). Test-only.
require ../support/print-outline.fs

: section ( c-addr u -- ) ." == " type cr ;
: ample ( -- ) lf-log-capacities lf-log-limits ;
: outlines ( c-addr u -- ) false po-file ;
: steps ( c-addr u -- ) true po-file ;

s" identity" section s" tests/reference/identity.ndjson" outlines
s" composition" section s" tests/reference/composition.ndjson" outlines
s" type-identity" section s" tests/reference/type-identity.ndjson" outlines
s" poly-identity" section s" tests/reference/poly-identity.ndjson" outlines
s" constant-fixture" section s" tests/reference/constant-fixture.ndjson" outlines
\ The first real theorems (plan task 5.4.1): Nat.add_zero and Nat.zero_add,
\ with number literals; the log is complete and the steps are listed.
\ Only those two of the export's declarations are printed.
2variable the-file  2variable the-name
: only-named ( file u name u -- )
  the-name 2! the-file 2! pr-log-on the-file 2@ po-load
  lf-input-count 0 ?do i pr-due? if i pr-step if leave then
    the-name 2@ i lf-input-name pr-named?
    if the-file 2@ i false pr-print drop then then loop
  po-free ;
s" nat-add-zero" section
s" tests/reference/inductive/nat-add-zero.ndjson" s" Nat.add_zero" only-named
s" nat-zero-add" section
s" tests/reference/inductive/nat-add-zero.ndjson" s" Nat.zero_add" only-named
s" composition --detail" section s" tests/reference/composition.ndjson" steps

s" composition, log truncated" section
lf-log-terms lf-log-set
30 lf-log-mark-capacity lf-log-term-capacity lf-log-level-capacity lf-log-limits
s" tests/reference/composition.ndjson" false po-run-file ample
s" composition, log without formulas" section
lf-log-steps lf-log-set s" tests/reference/composition.ndjson" false po-run-file

s" composition-wrong-argument" section
s" tests/core/check-declaration-cases/composition-wrong-argument.ndjson" outlines
s" composition-wrong-argument --detail" section
s" tests/core/check-declaration-cases/composition-wrong-argument.ndjson" steps

\ Relaxed declarations (ADR 0023): each of a mutual group by itself and one
\ alone, the header only, never as accepted; then a safe one that uses one.
s" partial-two" section s" tests/core/relaxed/partial-two.ndjson" outlines
s" unsafe-self --detail" section s" tests/core/relaxed/unsafe-self.ndjson" steps

\ A caller that passes a verdict the log does not belong to (M1 of the
\ review of 2026-11-03): a rejected declaration's log given as accepted,
\ and composition's log after identity's input is loaded in its place.
\ Only the refusal is printed.
s" a rejected declaration's log, given as accepted" section
s" tests/core/check-declaration-cases/composition-wrong-argument.ndjson" po-check-file
outcome-ok 0 false lf-outline
s" composition's log, after identity is loaded" section
s" tests/reference/composition.ndjson" po-check-file
s" tests/reference/identity.ndjson" po-reload
outcome-ok 0 false lf-outline
\ And a log the structural check rejects (N1 of the second review):
\ composition's, with step 26's start overwritten to its own step.
s" composition's log, damaged" section
s" tests/reference/composition.ndjson" po-check-file
26 26 lf-log-record logrec-start ! outcome-ok 0 false lf-outline
lf-log-off lf-log-set
bye
