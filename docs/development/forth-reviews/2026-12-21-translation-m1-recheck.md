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

## Review of the fixes and of Gforth 0.7.3

Range: 784afcf7..35d51b4b without what came from main: c4b7ac63, 7a923285, 2b2b0af9, 414103e5, 436e822a, 1a8979b3, 35d51b4b.
Findings: 0 high, 2 medium, 2 low. Verdict: **R1-R3 are fixed and the fallbacks are right on both Gforths; fix G1 and G2
(small, no source word changes), then merge.**

### Findings

**G1 (medium). The 0.7.3 guard does not run by default, and would have missed the break that 35d51b4b repaired.**
scripts/pre-tier.sh:34.
(a) It runs only with GFORTH073 set. .claude/work/tier-when-room.sh:14, which starts pre-tier before a tier, does not set
it, so the step prints "skip". scripts/tested-tree.py:149 already has another name for the same thing, LF_GFORTH073, with a
default. Use that name and that default, and skip only when the file is not there.
(b) With a quotation put back into src/bridge/module-export.fs, all four guard files pass on 0.7.3: only src/cli/olean.fs
loads that file. Loading src/cli/olean.fs there takes 0.8 s, fails with the quotation and passes without it. Add it
as a fifth step (`scripts/gforth-strict.sh src/cli/olean.fs -e bye`).

**G2 (medium, tests). A lost count in each of the three callers of take-field survives.** Planted in src/bridge/scope.fs
`pop-entry` and `scope-pop` (`ctor-get` for `take-field`; five bridge test files pass) and src/bridge/mvars.fs
`note-delayed` (the record kept; mvars.fs and inner.fs pass). The recorded fault tests take-field itself, not its uses.
For scope.fs these lines, in tests/bridge/maps.fs before the `live-blocks @ sc scope-init 40 box` test, pass on both Gforths
and catch both faults on both:

    \ An entry dropped gives its result back, a scope left its generation's node.
    T{ sc scope-init sc scope-push v dup inc 7 1 store dec v rc@ -> 2 }T
    T{ sc scope-pop sc sc-gens @ rc@ -> 2 }T   \ the scope's and the entry's node's
    T{ 7 at-key v rc@ sc sc-gens @ rc@ -> 0 false 1 1 }T
    sc scope-free

`note-delayed` needs the like in tests/bridge/mvars.fs (the delayed record's count before and after); I did not write it.
Record a fault for each.

**G3 (low). The locals fallback asks the whole search order for `|`.** src/lib/portability.fs:30 `[defined] | 0=`. On 0.7.3,
a program that has its own word `|` before it loads the library gets neither `:}` nor `|`, and the load ends in "Dictionary
overflow" (reproduced). Nothing in the project defines one. Ask LOCALS-TYPES alone, which is current there:

    s" |" get-current search-wordlist dup [if] 2drop [else]  ...  [then]

(not run; the else part is today's).

**G4 (low). Lines over 90 characters**: tests/bridge/report.fs:43 (125) and :47 (108).

### 1. src/lib/portability.fs

- **Gforth 1.0:** the file defines the same six names as at 784afcf7 (env-cells, max-n, signum, ndrop, 3drop, 3dup).
- **Both hosts:** the current word list, the search order and the stack depth after loading are as before it.
- **Locals on 0.7.3:** `:}` does what the host's `}` does. `|` reads names with the host's own list first, so a local may be
  named like a Forth word (`dup` tried), and each starts at 0. The comment after `--` is skipped; names after `|` that run
  past the line abort with a message, and no such list exists in src or tests. Typed names (`F:`) after `|` do not work;
  none are used. `zero-literal` and `names-end?` stay visible names on 0.7.3; nothing else uses them.
- **3dup:** `dup 2over rot` was right, but 436e822a put the version with locals back, so that is what the head has. It is
  right on both hosts.
- **name>interpret:** `name>int`, as declared. For a compile-only word 0.7.3 gives an error word and not 0; no caller asks.
- **traverse-wordlist:** right order, stop, empty list and cells below; the next name is read after the word has run.

### 2. R1-R3

- **R1** fixed as proposed, with `show-uncaught` shared with `error-text`. My end-to-end case prints Lean's text.
- **R2** fixed: my tests, the two count tests and five faults. By reading; I did not run the recorded faults.
- **R3** fixed: `take-field ( o i -- x )` counts the field, then lets the object go. Ownership is the same as before in each
  use: note-delayed (field 1, d-pending), pop-entry (field 1, tl), scope-pop (field 0, up), io-value, io-result-take-value
  and option-take (field 0). Nothing with this shape is left in src; the two `-own` words of tasks.fs read a task's cell.
- `unboxing` (words.fs) compiles the same literal; `while-ok` (module-export.fs) is the old quotation with a name.

### 3. Guard, Makefile and own faults

- `-l 1M` reaches both engines through the wrapper; report.fs and run-cli.fs pass with it on 1.0, gforth-fast and 0.7.3.
- The guard's command returns nonzero on a failed test, a failed load and a missing engine.
- Own faults in portability.fs: the current word list not put back (caught by lib/lib on both, by il/il on 0.7.3), and the
  names after `|` not zeroed (caught by lib/lib on 0.7.3 only, so the guard is what finds it). Then the three of G2.

### Forth style

Metrics (8 files): 589 words, 78% of 1-2 lines, 21% of 3-5, none longer; no missing stack comment; no source line over 90.
Reuse searched by shape over src (field taken and object let go, printing captured as text); nothing new to report.

### Run and not run

Run: 13 test files on 1.0 and 0.7.3 (lib, rt, il, bridge), three on gforth-fast, the probes above.
Not run: the tier, the recorded faults, cover-changed, the whole suite on 0.7.3, tests/cli/olean.fs as a test, the commits
that came from main. docs/development/forth-reviews/LOG.md needs a row for this range.

### Outcome (2026-12-21, branch int-small-fixes; the fix commits are not re-reviewed)

- G1 fixed: `scripts/pre-tier.sh` takes the engine from `scripts/tested-tree.py` (`LF_GFORTH073`, its default) and
  loads `src/cli/olean.fs` as a fifth step.
- G2 fixed: the tests in tests/bridge/maps.fs (as above) and tests/bridge/inner.fs; faults `tr-m1r-note-delayed-leaks`,
  `-pop-entry-leaks` and `-scope-pop-leaks`.
- G3 fixed: LOCALS-TYPES alone is asked, with `0= [if] ... [else] drop [then]` (the form proposed left a 0 on the
  stack); tests/lib/lib.fs has a `|` of its own. G4 fixed.
- Quotations: slice 4b-1 brought `[: ;]` into src/bridge, so src/lib/portability.fs now has them for 0.7.3 too.

## Last section: the small fixes (`5032140a..5443bd1e`, src/ only)

**Accept. No message found that is now wrong about what happened.**

- `[: ;]` on 0.7.3: 14 probes with the same results on 1.0 and 0.7.3: locals declared before, between and after
  quotations; LEAVE before and after one, in nested loops and inside one; three nested levels with locals; CASE; DOES>; EXIT; 100,000
  rounds; an undefined word inside a quotation inside a loop, then new definitions with locals and LEAVE. An outer local named inside a
  quotation is "Undefined word" on both.
- The `|` test asks `locals-types` only, and stands inside `[undefined] {:`, so Gforth 1.0 never runs it.
- Diagnostic 99: Lean's sentence (inductive.cpp 1009, 1059) fits the binder case. The "failed to restore" sites
  (inductive-nested.fs:540) need an auxiliary type applied to too few arguments, which only a reserved `_nested` name could write (by
  reading). A nested type with a wrong number of levels does not reach 99: the bridge answers first.
- `culprit!` in `nested-type+`: right; `bc+` names each constructor again before reading it.
- **B1** (low, outside this range): for that wrong number of levels the bridge says "incorrect number of universe levels parameters for
  'L', #0 expected, #1 provided"; pinned Lean 4.35.0 says "(kernel) invalid return type for '_nested.L0_1.nil'". Both refuse.
- **B2** (low): the fallback's faults were planted by hand only (gforth073.toml says so); no automatic run repeats them.
- Exit 0: tests/bridge/inductive.fs, tests/lib/lib.fs (1.0 and 0.7.3). Metrics of the 3 files: 294 words, none over 5 lines;
  duplicates: none new. Not run: tests/kernel-calls, the rest of tests/bridge, any tier.
