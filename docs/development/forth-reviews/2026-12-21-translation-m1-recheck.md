# Forth review: re-check of the fix round of translation slice M1 (branch tr-m1-fix)

Range: 0519cfd6..784afcf7. Findings: 0 high, 2 medium, 1 low. Verdict: **F1-F5 are fixed as reported; fix R1-R3 (about ten
lines), then merge, without another review round if the lines are those below.** No answer was found that differs from
pinned Lean's without a named refusal, except R1, where the run stops but its message leaves out Lean's text.
The branch has one later commit, c4b7ac63 (Gforth 0.7.3 locals), outside this range and not reviewed.

## Findings

**R1 (medium, was there before the fix round). A Lean exception that nothing catches loses its text.**
src/il/run.fs:342 `status`. evalConst (checkMeta := false) of a function whose IR is only an extern without a boxed form
(module-system file imported at level .exported), then the closure is called:
- Lean: `(interpreter) IR of declaration 'MM.g' not available; this may point to a missing `meta` check in a metaprogram`, exit 1
- LeanForth: `leanforth run: the run stopped with THROW -4315`, exit 5
So F1's closure case raises the right error, but a user of `run` cannot read it. Fix, tried with the number -4315, where it
prints Lean's text (add caught-text and string-text to the file's rt-needs):

    : uncaught ( code -- 5 ) [rt] caught-text dup [rt] string-text
      s" uncaught exception: " err-labelled [rt] dec 5 ;
    : status ( code -- n ) dup [rt] rt-exception = if uncaught exit then ...

It needs a unit or run-cli test and a planted fault.

**R2 (medium, tests). Three order faults of the new words survive tests/il/ir-object.fs and tests/il/program.fs.**

| Fault | Where | Effect |
| --- | --- | --- |
| extern asked before [init] | program.fs `run-constant` | an [init] extern gives the "IR of declaration" text, or ignores the value run-init kept |
| extern asked before @[export] | program.fs `compile-own` | a called extern with an export name gives "Could not find native" where Lean may run a native function |
| @[export] asked before the kept value | program.fs `init-read` | an exported [init] constant is refused; Lean and LeanForth give 17 today (my RA.e9) |

The first is not reached by my end-to-end probe (its [init] opaques are not externs: same 23 lines with the fault in).
These tests, put after `T{ bodies before - -> 1 }T`, pass on the branch and catch all three; record the three faults:

    s" ix" nm p0 7 d-extern  s" UseF" s" F!" call1 fun  s" F!" nm p1 7 d-extern  s" iv!" 7 1 box e-num const
    4 env1 constant e13c
    T{ e13c s" ix" nm ' code-value-of catch nip nip
       s" cannot evaluate `[init]` declaration 'ix' in the same module" thrown-text -> true }T
    T{ e13c s" UseF" refused -> ir-refused-throw }T
    T{ 21 box e13c s" iv!" nm init-value! e13c s" iv!" nm code-value-of -> 21 box }T

Two leaks survive as well: `some?` without its dec (program.fs) and `sorry-check` without its dec (interp.fs). A count of
live objects before and after an @[export] refusal and a sorry catches them; each needs a fault too.

**R3 (low, reuse; two lines). The end of `option-take` exists twice more.** src/rt/ctor.fs:107, src/rt/io.fs:97
`io-result-take-value` and src/il/load.fs:117 `io-value` all take field 0 counted and let the object go. The last two were
there before. check-duplicates.py misses them (under its size). By the project's rule: fix now or give it a plan row.

    : field-take ( o -- x ) dup 0 ctor-get dup inc swap dec ;                 \ ctor.fs
    : option-take ( opt -- x | 0 ) dup scalar? if drop 0 else field-take then ;

`io-result-take-value` becomes `field-take`; `io-value` ends in `[rt] io-result-take-value`.

## 1. F1, F2a, F2b against pinned Lean

Own module RA and driver, native `lean --run` against LeanForth on the four seeds (gforth-fast).
- F1: 23 result lines byte-equal: an extern constant read directly, by a function, in a closure, of UInt64, twice; externs
  called and mapped, with and without scalars; an extern with a C name Lean does have (same error in both); an exported
  [init] constant; prefer_native set to true and to a string; an exported function that is not reached.
  The first review's own files were not rerun; its ext1-ext4 cases are rewritten in RA.
- F2a: `expG` called and as a closure, an export name no executable has, a UInt64 one: Lean 6, [6, 6], 4, [2]; LeanForth
  prints "refused: the IR of RA.expG" with the reason, exit 5. Named, as intended; the whole run stops there, also where
  Lean interprets the function because the C name is unknown.
  An exported small constant was inlined by Lean and gives 5 in both; reading one is unit-tested only.
- F2b: evalConst with prefer_native false: Lean 6[6, 6]; LeanForth names the option, exit 5. run-init: unit test only.

## 2. F3, F4

`put-text` and `opt-take` are gone. il.fs is the right home for `il-text` (both readers use its arena), rt/ctor.fs for
`option-take` (beside `option-some`; five callers). `option-val` stays as a two-word cover with a flag, for its many
callers. Searched all of src/rt, src/il, src/bridge, src/load by name and shape. R3 is the only leftover.
check-duplicates.py: 187 groups, none new or grown. check-lib-callers.py: clean.

## 3. Own faults

Eight planted, each run on the test files of its module: 2 caught (nesting count never lowered; seed text not decoded),
5 survived (R2), 1 survived and is equivalent in practice (a boxed form that is itself an extern, which Lean never makes).

## 4. New words

- Stack effects: read on every path of il-text, into-body, option-take, some?, export-name?, ?exported, no-ir, compile-own,
  closure-xt, full-reason, prefer-native?, ?native; as declared.
- Ownership: the hooks that own their arguments get counted ones, and options and Names are given back. A refusal
  in `?exported` happens before an emitter is taken and leaves the record's stub and environment as they were.
- Nesting: the depth is in the reader's record, zeroed for each Decl, so a THROW leaves nothing behind. At run's stack
  sizes, on gforth and gforth-fast, 65,536 nested join points and 65,536 nested arms are read and compiled; 65,537 arms
  are outcome full.
- No new module-level state. The new THROW code -4316 is used once.

## Forth style

Metrics (8 files): 403 words, 88% of 1-2 lines, 11% of 3-5, none longer; no missing stack comment; no line over 90.
No style finding.

## Run and not run

Run: the six changed test files on gforth 1.0.0 (all pass); the probes, faults and depth test above; pinned Lean 4.35.0.
Not run: the tier, the Mathlib cases, recorded faults, cover-changed (as the brief says); gforth-fast and 0.7.3 for the
test files; heartbeats against native Lean (planned, 9.4.9k). No kernel or bridge semantics change in the range.

## Outcome (2026-12-21, branch tr-073)

- R1 fixed: `status` prints Lean's text by `show-uncaught` (src/il/load.fs), which the initialisers' error line now
  uses too; tests/il/run-cli.fs, fault `tr-m1r-uncaught-number`.
- R2 fixed: the three tests above and one for each leak (a count of the Name kept by the test); faults
  `tr-m1r-extern-before-init`, `-extern-before-export`, `-export-before-value`, `-some-leaks`, `-sorry-leaks`.
- R3 fixed: `take-field ( o i -- x )` in src/rt/ctor.fs, used by `option-take`, `io-result-take-value`, `io-value`, and
  by src/bridge/mvars.fs's `note-delayed` and src/bridge/scope.fs's `pop-entry` and `scope-pop`; fault
  `tr-m1r-take-field-leaks`, and `tr-m1-option-uncounted` now plants in it.
- Each of these faults was run and caught on Gforth 1.0.0. The fix commits are not re-reviewed.
