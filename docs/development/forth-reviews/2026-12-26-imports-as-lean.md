# Joint Forth review of branch tr-fast: the repairs, and the imports taken unchecked

Range reviewed: `33a10c0d4..c5f483b2d` (repairs of REVIEW-fast.md) and `3a93d1088..442386654` (step 2), head `442386654`.
Findings: **0 high, 2 medium, 6 low.** Verdict: **GO WITH CHANGES** (M1 and M2 before the merge; the low ones there or as plan rows).
Reviewer: Opus 5.6, effort high. Everything was run in private clones (`review-fast/a2`, `a3`, `e2e`); the worktree is unchanged. This does not replace the owner's yes on the ADR.

## 1. The repairs of my first review

| | State | What I ran |
|---|---|---|
| M1 guard | closed, with one leftover (L1 below) | 33 planted violations: all that name a listed word are caught, also with `` `evaluate ``, `Forth:evaluate`, `' ;macro`, over a line end |
| M2 unsafe bodies | closed | my 19 bodies again: the unsafe ones throw -4104 or do not compile; `'a'`, CASE, ?DO, BEGIN bodies work |
| L1 two `macro:` | closed | `rt-macro:`; the metrics, duplicates, coverage, portability, outcome and guard scripts know both |
| L2 public parts | closed | both private |
| L3 gforth-itc | closed | `tests/lib/macro.fs` passes on gforth, -fast, -itc, -ditc and 0.7.3 |
| L4 code compared | closed | `words-in-place.fs`: 111 placed, 1 differs (the trial), as it says |
| L5 documents | closed | read |

## 2. Findings

### M1 (medium, answers differ from Lean by order). `src/bridge/session.fs`, `bare-new` and `unit-step`: a hidden name that another Environment brings LATER is known to the kernel
The last commit refuses a hidden name that another Environment had *before*. The other order is open: the name is bare first, then the file's code uses an Environment that has it. That makes a library slot of the name, every
library slot is in the set, and the kernel now unfolds the import through it. `unseen?` is not asked again (the import is written; and `ks-bare` has the name).
Case (`review-fast/e2e/Rev.lean`, over the test module `Hides`, `overQ := q`, q hidden): `t : overQ = 3` by `Eq.refl`, asked of the file's Environment, then a theorem over `importModules #[{module := `Hides, importAll := true}]`,
then `t2`, the same as `t`.

| | t | other Environment | t2 |
|---|---|---|---|
| pinned Lean 4.35.0 | unknown constant | taken | **unknown constant** |
| here | unknown constant | taken | **taken** |

No false theorem: the second check still judges. But code that goes on by the answer goes another way than in Lean, and ADR 0024 ("Two are not only names ... status 2: a constant that the session has as an import of another
Environment") is true for one order only. Repair, tried in `a3` (`t2` is then refused as in Lean; the use in the other Environment is status 2; the session, ask, add-decl and recheck unit tests pass):

    \ A constant of the unit is a bare name of this session: the kernel must not come to know it.
    : any-bare? ( -- flag )
      false [: ( flag val -- flag' ) val-name ks ks-bare nmap-has? or ;] unit-each ;
    : unit-step ( -- outcome )
      any-bare? if other-known exit then
      any-known? if all-same? if outcome-ok else other-known then exit then
      new-unit dup ok? if unit-known! then ;

With a unit test beside `gone-then` in the other order, a case in `modules.txt`, and a planted fault.

### M2 (medium by the reuse rule, blocking). `src/bridge/session.fs:266-271`: `last-of` and `lean-name` are `staged.fs`'s `text-part` and `tier-name` (`src/bridge/staged.fs:101-107`)
Same recursion and same two branches; only the tier is fixed. The copy is older than the branch (it was in `settled.fs`), but the branch moves it, makes it public and gives it a second caller. Repair, tried in `a3` (session, ask,
add-decl, recheck, staged and units unit tests pass): move `text-part` and `tier-name` to `compare.fs`, which both files require, and

    : lean-name ( id -- name ) lf-name-tier tier-name ;

The fault `join-number-name` moves with it. (`read-back.fs`'s `name-read` keeps a memo: another word.)

### L1 (low, guard). `tests/core/check_log_isolation.py`, NAME_LOOKUP: `in-place` is missing
`lf-lib-private order+  :noname drop postpone true ; : verdict ( -- f ) false ; in-place` in a kernel file passes the guard; run, `' verdict execute` gives 0 and a word that uses `verdict` gives -1.
It needs a deliberate writer. Repair: add `"in-place"` to NAME_LOOKUP and to `macro.fs`'s entry of DEFINES_TEXT_WORD, with a test.

### L2 (low, state after an error). `src/bridge/session.fs`, `bare-stepped`: the question is not cleared on a THROW
`assumed-step` and `ks-ask` catch, clear and throw on; `bare-stepped` clears only when `stepped` returns. After a THROW before the check (`?room` while the set is picked) the next declaration is rejected unread. It fails safe (never
accepted). By reading; I did not provoke the THROW. One word for both places:

    \ xt ( i*x -- j*x ) run with q in the place of the next check, and q gone after it.
    : with-question ( i*x xt q -- j*x ) ks ks-question !  catch  0 ks ks-question !  throw ;

The clearing itself is untested too: without it all five unit files pass. One line sees it (tried: 0 as it is, not 0 with the fault):
`w-nameless true over-import 2drop  ks ks-question @ -> 0`.

### L3 (low, test gap). `src/bridge/session.fs`, `recorded-shape`, `block-audited`: the shape is tested only for one type without indices
Two faults of mine pass `session`, `ask`, `add-decl` and `recheck`: every type of a mutual block gets the first one's shape (`0 recorded-shape`), and the number of indices is always 0. By reading, either could give the kernel eta or a projection
over a type that has none, in the first check only. I did not try them on the end-to-end cases. Repair: `shape-of-U`'s test for a block of two types, one with an index, and both faults listed.

### L4 (low, style). `src/bridge/session.fs:214, 259-263, 534, 684`: `ks-over` is four cells with `2 cells +` and `3 cells +`
The branch adds the fourth. Name them, as the file does for `apart`:

    begin-structure /over
      field: over-find  field: over-visible  field: over-mine   \ the hooks of ks-over!, or 0
      field: over-assumes                                       \ the flag of ks-assumes!
    end-structure
    /over context-record: ks-over
    : ks-assumes! ( flag -- ) ks-over over-assumes ! ;
    : ks-over! ( find visible mine -- )
      false ks-assumes!  ks-over over-mine ! ks-over over-visible ! ks-over over-find ! ;

`mine-hook` then serves `closure-begun` as well.

### L5 (low, factoring and names)
- `ks-spent ( outcome -- outcome )` only notes; `ask.fs` drops the result. `( outcome -- )`, with `outcome dup ks-spent exit` in `own-verdict`.
- `bare-new` notes the name before its slot exists; after a refusal `unseen?` says that it has one. Harmless today (the next line that names it fails); note it after `bare-stepped`.
- `rejected` (`src/bridge/ask.fs`) is an outcome's name for a word that builds an answer: `refusal-answer`, say.

### L6 (low, tests)
- `kd-bare` cleared in `call-start`: removing it is caught by nothing. Add a question over a missing name and then `unasked` in one session, or say why it cannot matter (the kernel's own refusal gives the same exception).
- The heading in `tests/bridge/session.fs` says of the mark "set before it is looked at"; no test sees the order (my fault that marks afterwards passes). Test it or drop the claim.

## 3. What I looked for and did not find
- **Dead words of the old rule:** none left in `src`, tests or documents (`pass-alone`, `followed?`, `or-assumed`, `assumes?`, `names-itself?`, `assumes-hook`, `assumed-fuel`, `rv-alone`).
- **The locks,** by reading only (the trust reviewer attacks them): `held-one` asks the count for every line; `proved?` walks the slots, so helpers that are only counted meet the mark too; `relaxed-one` walks for the lock; stand-ins are never told as accepted.
- **Steps:** only fuel gives `exhausted`; the lower limit needs a declaration that ran out of more than 10^8. As ELAB.md says.
- **New state:** fields of the context records `ks`, `kd`, `cl` and the fourth cell of `ks-over`; no VARIABLE, VALUE or table written after loading.
- **Documents:** ELAB.md, BRIDGE.md, the three ADRs and the plan rows agree with the code, but for the sentence named in M1. I did not measure their times and percentages.
- **Listed faults:** the text of every listed fault is still in its file. Of 16 of mine (a 17th was malformed and is left out) the five unit files catch 9. The 7 others: L2, L3 (two), L6 (two), and two that change nothing visible (`names-left` without `ks-bare`, whose map is empty there; an outcome of `lf-env-shape!` dropped).

## 4. Reuse
Searched: LIBRARY_WORDS.md, FORTH_LIBRARY.md and all of `src/` for name building, name maps, hooks and unit walks. Found: M2. `check-duplicates.py` (184 groups, none new) does not see M2; `check-lib-callers.py` passes. The rest uses what exists (`nmap-*`, `ok-and`, `slab-*`, `cl-refuse`).

## 5. Forth style
`forth-metrics.py --words 10` on the 8 files: 1,194 words, 62 % of 1-2 lines, 38 % of 3-5, none longer; one word without a stack comment (`src/lib/macro.fs`), one line over 90 characters (`src/bridge/session.fs`). Passed: forth-quality (ratchet), outcome-steps, portable-forth, layers, doc-links, verdict-version, lib-index, the guard's own tests.

## 6. Run and not run
Run: the unit files `session`, `ask`, `add-decl`, `recheck` on gforth, gforth-fast and 0.7.3, `tests/cli/elab.fs` on gforth: all pass but `ask.fs` on 0.7.3, which fails at the 900-deep question; `b4dffc342` fails at the same line, so it is not this branch's.
Not run: `make tier`, `test-elab-modules`, `test-elab-assumed`, Mathlib files, coverage, timings. The whole end-to-end suite has not been run with the repairs of M1 and M2.

The repairs of L1 to L6 are written out but not tried.

**GO WITH CHANGES**

## Answers

By the author of the branch, 2026-12-27. The repairs have not been looked at again by the reviewer.

- **M1: repaired, by one rule for this and for B1 of the [trust review](2026-12-26-imports-as-lean-trust.md).** Not `any-bare?`: it sees only a name that was bare first, and `t` over an import written earlier
  (`EC`, `EF`, `EG`, `EJ` there) stays accepted. Now `judge-slot` goes through what the kernel looked up in each check and question of the first check (`strays-noted`), and `ks-ended` makes the outcome unsupported when an import
  answered that the call's Environment lacks. `Rev.lean` is the case `another-between`: `t` gets Lean's `unknown constant`, `t2` "LeanForth's kernel used the constant ... of another environment", status 2.
  `bare-new`'s own question is gone. Six faults `assume-stray-*`, and 11 further cases `another-*` in `tests/elab/modules.txt`.
- **M2: repaired as proposed.** `text-part` and `tier-name` are in `compare.fs`; `lean-name` is one line; no copy stays. (`compare.fs` had to load `src/core/compact-names.fs` for that, which
  the layer rule did not let it: one row more in `scripts/check-layers.py`, found by `pre-tier.sh`.) The fault `join-number-name` moved with them.
- **L1: repaired.** `in-place` is in NAME_LOOKUP and in `macro.fs`'s entry of DEFINES_TEXT_WORD; test `test_no_layer_gives_a_word_an_optimizer`.
- **L2: repaired as proposed,** `with-question`, for `bare-stepped`, `assumed-step` and `ks-ask`. Tests: the cell is 0 after a nameless constant and after a THROW.
- **L3: repaired.** A block of two types, one with an index; faults `assume-shape-first` and `assume-shape-plain`.
- **L4: repaired as proposed;** `mine-hook` serves both callers.
- **L5: repaired.** `late-noted ( outcome -- )` only notes; `ks-ended` is the word that the callers ask. The name is noted after the step, and only when that ended as it must (`assume-bare-after-asked`). `refusal-answer`.
- **L6: repaired.** A question over a missing name and then one that the kernel refuses by itself, in one session. The claim about the order of the mark is dropped from the heading: nothing can look between the two.
- **`ask.fs` on 0.7.3:** no fault of the test. `scripts/gforth-strict.sh`, by which `make` and `test-hosts` call each Gforth, gives the stacks of `scripts/gforth-options` (`-r 1M`). Called by itself, 0.7.3 has its own small return stack
  and stops at the 900-deep question; with `-r 1M -d 1M -l 1M` it passes. A comment in the test says so.
- **Style:** `macro.fs`'s `:noname` has its stack comment. The line of `session.fs` over 90 characters is one JSON text, older than the branch, and stays.
