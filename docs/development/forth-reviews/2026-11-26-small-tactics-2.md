FORTH REVIEW: small-tactics-2

**Range:** `b892c993..7975f210` (9 commits). Reviewed in worktree a worktree of its own.
**Verdict: blocking.**
**Findings by severity:** 3 blocking, 2 medium, 7 low, plus 6 style findings.

## Blocking

**B1. calc puts its new goals after the other goals; Lean puts them in front. LeanForth then accepts proofs that Lean refuses.**
- Where: `src/front/tactics/calc.fs:74-75` (`tcx-goals` calls `lf-goals-append`, which is appendGoals). The wrong order is also stated in the header at calc.fs:21-22 and :32, and in the `by-calc[` row of `docs/user/LANGUAGE_REFERENCE.md:2015` ("new goals after the others").
- Lean's evalCalc calls `pushGoals mvarIds`. Basic.lean:471 defines it as `mvarIds ++ s.goals`, so the new goals go to the front. A `trace_state` confirms the order `[left.calc_1, left.calc_2, right]`.
- Probe `cp_order` (`p/cp_order.lf` in the reviewer's scratch directory):
  - Goal `a = b ∧ c = c`, then `constructor`, `calc a = b := ?_`, `exact rfl`, `exact h1`.
  - Pinned Lean refuses it: Type mismatch `rfl … a = b`.
  - LeanForth accepts it (exit 0). Its step log after calc is `[right ⊢ c = c, left ⊢ a = b]`.
- `cp_tagged.lf` is the same: Lean refuses (expected `c = b`), LeanForth accepts.
- No test has other goals open when calc runs, so nothing catches this.
- Fix: follow Lean's order (pop the main goal, then push the new goals in front). For example:
  - add `: lf-goals-push ( list -- outcome ) lf-goals run-cat gl-set-ok ;` to goals.fs;
  - let calc's xt return `( val goals )`;
  - have `tcr-closing-unchecked` assign and pop the main goal, then `lf-goals-push`.
- Add `cp_order` and `cp_tagged` as accept/refuse twins, and fix the two docs.

**B2. The declared known gap lets LeanForth accept text that Lean refuses.**
- Where: `src/front/tactic-core.fs:293` (`lf-tac-rfl-reducible` uses only `lf-with-reducible`). rfl.fs's `trf-exact` → `lf-tac-ensure-type` reads `lf-tac-transparency`, which is the frame's setting, not the scope's.
- So inside rw's closing `rfl`, the `exact Iff.rfl` rule runs at the block's transparency: default outside a block, `all` inside `with_unfolding_all`.
- `gap_iff`: `(h : a = b) : (Nat.pred (Nat.succ a) = b) ↔ (b = b) := by rw [h]`.
  - Pinned Lean: "unsolved goals".
  - LeanForth: accepted on the branch, and also on main b892c993 (main already forced default in `lf-tac-defeq`).
- `gap_all` (the same inside `with_unfolding_all`): accepted on the branch, refused by Lean. This variant is new with this branch.
- The kernel still checks the term, so no false theorem gets in. But a Lean-refused text is accepted, and the docs (D.12, meta-must.fs:235-244) describe this only as "elaborates at default".
- Not affected:
  - HEq goals (`gap_heq`): 93, not supported (fails closed).
  - Eq goals (`gap_eq`): 89, as Lean.
- Fix, either of:
  - run the rfl row with the top frame's transparency set to reducible and restored with CATCH/THROW (sketch: `: lf-tac-at ( i*x xt mode -- j*x ) lfr-block-transp >r dup lfr-transp! ['] lf-meta-at catch r> lfr-transp! throw ;` with `lfr-transp! ( mode -- ) lfr-top tfr-transp !`). Batch-d's rwa then answers 93 per fault `sm2-block-transp-in-force`; that is acceptable because it fails closed.
  - or answer "not supported" in `trf-exact` when `lf-defeq-mode` differs from `lf-tac-transparency`.
- Add `gap_iff` and `gap_all` as refused twins.

**B3. Reuse rule (owner, 2026-11-13/18): a general combinator sits inside a module.**
- `ecl-each ( x1 x2 x3 xt -- y1 y2 y3 )` at `src/front/elab-calc.fs:107` is a general tri-map (Factor's `tri@`). No library word exists for it, and no other copy exists in `src/`.
- Fix: move it to `src/lib/lib.fs` as `tri@` with a test and a fault, or write `ecl-types!` and `ecl-levels!` without it.
- The fix is trivial, but the rule makes this blocking.

## Medium

**M1. Test gap in the checkedAssign change: an open metavariable plus an out-of-scope local is never tested.**
- On that path only `lf-meta-check-assignment` checks the scope (`goal.fs:436-446`).
- My fault `rv-checked-skip` (ignore the check's verdict) survived `batch-small-2/test.fs`, `check.py`, `tactic-lib.fs`, `tactic-basic.fs` and both rec-depth tests.
- My unit probe catches it: `m/zz-ca-probe.fs` in the reviewer's scratch directory (U1 below; caught in 1.0 s). Add U1 and plant the fault.

**M2. A natural `_` left in a calc proof (Lean's 461) is untested.**
- My fault `rv-new-goals-natural` (`true lf-tac-new-goals`) survived every test I ran.
- Under that fault, `calc a = b := _ … ; exact h1` would be accepted although Lean refuses it.
- My probe `cp_natural` shows the correct 461 today. Add it with a follow-up step.

## Low

1. **No test that a stopped run's frames are dropped.** `rv-run-anew-keeps` (tactic-run.fs:1161) survived. Add a test: a run that stops inside `by-with-unfolding-all`, then a new authoring run with a term proof that needs default transparency.
2. **Only the refusing side of the depth bound is tested.** `rv-weight-default` (weight 4) survived: only 119 nested blocks refused is tested, not 118 accepted.
3. **Three surviving faults on hard-to-reach conditions:**
   - `rv-fits-rhs-type-skipped`: the extension's rhs-type condition; needs a heterogeneous relation.
   - `rv-uv-swapped`: Trans's `u`/`v` levels are 0 in every test; needs a relation in Type. Record it as a gap.
   - `rv-ascribed-always`: probably equivalent.
4. **New public words have no direct stack-effect tests** (coverage class 3); they are only exercised through text: `syn-ascribe!`, `syn-ascribed?`, `lf-tac-new-goals`, `lf-close-main-goal-unchecked`, `lf-tac-diagnostics.`, `lf-elab-configured`, `lf-tac-transparency!`.
5. **Docs:**
   - `lf-tac-elab-must` and `lf-tac-transparency!` are missing from the interface headers of tactic-core.fs and tactic-run.fs.
   - D.12 (LANGUAGE_REFERENCE.md:3159) understates B2.
   - The by-calc row and calc.fs header are wrong about goal order (B1).
6. **First-hole ascription may differ for notation written as an application** (`∧`, `↔`, `∣`). Lean ascribes the type to the first hole of `_ ∧ p`; LeanForth's `ecl-first-leaf` does not descend into application nodes. Not probed end to end; the effect is probably only on error codes.
7. **`lf-calc-lhs`/`lf-calc-rhs` repeat `lf-meta-args2`** (meta-spine.fs:99). Could be `: ecl-parts ( e -- r a b ) dup lf-calc-rel swap lf-meta-args2 ;`.

Places where LeanForth answers "not supported" and Lean refuses (fail closed, mostly documented):
- `wn_calc_proof` and `cp_final_mis`: 131 where Lean reports a type mismatch.
- `wn_inst`: 139 where Lean reports a type mismatch.
- Error positions: LeanForth reports at the calc token, Lean at `step.term`.

## Trust and state (item 3)

- **`lf-close-main-goal-unchecked`** skips only `tcr-fresh-free` (logUnassignedAndAbort). That is Lean's `checkNewUnassigned := false` for calc (Tactic/Calc.lean:24). `checkedAssign` still runs, natural holes still give 461 through `lf-tac-new-goals false`, and the kernel still checks the finished term. Nothing bypasses the kernel.
- **Transparency restore:** `lfr-advance-at` uses `lf-meta-at` (CATCH/THROW). A refused nesting block is popped by `lfr-unopen`.
  - The `try` / `first` / `any_goals` handler paths keep the frame's transparency (wn_first2, wn_first3, wn_any).
- **Dropping frames:** `lfr-run-anew` runs only in `lf-author-begin`, which also resets the term store, so it cannot drop live frames. `lf-tactic-by`'s `lfr-fresh` also clears frames.
- **New globals:** none written after load.
  - `defer lf-tac-transparency`: set at load.
  - The `twr-mode-*` records: built at load.
  - `ecl-trans-frames` and `ecl-step-frames`: context slabs.
  - `tfr-transp` and the syntax node fields: in context records.
- **Addresses:** `ecf`, `ecs` and `lfr-top` are recomputed at every use; no absolute address is cached across a call.
- **`lfr-room` 24→32:** bounded by `lfr-roomy`'s abort at load.

## Probe table (LeanForth branch | main | pinned Lean 4.35.0)

**Calc accepted** (all: branch accepted with type/value equal node for node to Lean, including `Trans.trans.{0,0,0,1,1,1}` and the instances | main error 1, word absent | Lean accepted):
- `cp_eqlt` (= then <), `cp_lteq` (< then =), `cp_lelt` (≤ then <), `cp_ltlt3` (< < <)
- `cp_defeq`: left side `pred (succ b)`, defeq to the previous right side `b`
- `cp_holeplus`: `_ + 0 = c`
- `cp_holes3`: tags `calc_1`..`calc_3`, then `case calc_3` and `case calc_1`
- `cp_hole_ext`: order is the `?_` goal, then `calc.step`
- `cp_step_case`: `case step` finds `calc.step`
- `cp_one_hole`
- `cp_have`: calc inside `have … := by`
- `cp_try`: a failing calc (513) inside `try`
- `cp_later`: `a ≤ _ := ?_`, assigned by the next step
- `cp_mvar_goal`: `apply Nat.le_trans`, then calc closes `a ≤ ?m`
- `cp_wr`: calc inside `with_reducible`

**Calc refused or not supported:**

| Probe | Branch | Main | Lean |
|---|---|---|---|
| `cp_order` | **ACCEPTED** | error 1 | refused |
| `cp_tagged` | **ACCEPTED** | – | refused |
| `cp_ext_le` | 96 | – | Type mismatch |
| `cp_final_mis` | 131 | – | refused |
| `cp_ext_mis` | 131 | – | not run |
| `cp_natural` | 461 | – | 461 text |
| `wn_calc_lhs` | 513 | – | 513 |
| `wn_calc_proof` | 131 | – | Type mismatch |

**with_reducible accepted** (branch accepted, 14 lines equal to Lean's | main error 1 | Lean accepted):
- `wp_after`, `wp_nest`, `wp_first_out`, `wp_then`, `wp_allgoals`, `wp_iter`, `wp_try_in`
- `wp_any` (`any_goals` at default): accepted on both sides

**with_reducible refused:**

| Probe | Branch | Lean |
|---|---|---|
| `wn_back` | 96 | 96 |
| `wn_first_in` | 96 | 96 |
| `wn_then` | 96 | 96 |
| `wn_apply` | 380 | 380 |
| `wn_iff` | 97 | 97 |
| `wn_any` | 469 | 469 |
| `wn_first2` | 96 | 96 |
| `wn_first3` | 96 | 96 |
| `wn_inst` | 139, not supported | Type mismatch |

**Known gap:**

| Probe | Branch | Main | Lean |
|---|---|---|---|
| `gap_iff` | **ACCEPTED** | **ACCEPTED** | unsolved goals |
| `gap_all` | **ACCEPTED** | – | unsolved goals |
| `gap_heq` | 93 | – | refused |
| `gap_eq` | 89 | – | unsolved goals |

**Depth:**
- `rd_calc` (118 nested `with_reducible` around a three-step calc): accepted on both sides.
- `rd_iter` (50 nested around `iterate 134`): accepted on both sides.
- `rd_iter2` (`iterate 2` around 117 nested): LeanForth 99, Lean accepts.
- I found no mix where Lean runs out of recursion depth and LeanForth accepts. LeanForth has no term-level `by`, so calc step proofs cannot hold tactic blocks.

**checkedAssign unit probes** (`ca-probe.fs` in the scratch `p/` folder):

| Probe | Branch | Main | Lean |
|---|---|---|---|
| U1: open metavariable + stray local | 98 | 93 | refused |
| U2: `?g := succ ?g` | 98 | 93 | refused |
| U3: `?g := add ?m ?g` | 98 | 93 | refused |
| U4: metavariable of a wider context | not supported, not assigned | 93 | narrows and assigns |
| U6: open metavariable of the goal's own context | assigned | 93 | assigned |

**Verdict changes on main vs branch from checkedAssign:** "not supported" became refused (U1-U3) or assigned (U6). No case found where LeanForth now accepts and Lean refuses.

## Faults (mine; `scripts/mutants.py --list`, scratch copies, jobs ≤ 3)

The test column names the run where the verdict was decided: "test.fs" is `batch-small-2/test.fs` alone; "broad" is `batch-small-2/check.py`, rec-depth `test.fs` and `check.py`, `tactic-lib.fs` and `tactic-basic.fs` together, run only on the faults that survived test.fs.

| Fault | Result | Test |
|---|---|---|
| `rv-ascribe-dropped` | survived test.fs, caught by check.py | broad |
| `rv-fits-rhs-type-skipped` | survived | broad |
| `rv-extend-type-unchecked` | caught | test.fs |
| `rv-checked-skip` | survived the suite, caught by my probe | broad, then my probe |
| `rv-run-anew-keeps` | survived | broad |
| `rv-transp-not-restored` | caught | test.fs |
| `rv-weight-default` | survived | broad |
| `rv-new-goals-natural` | survived | broad |
| `rv-uv-swapped` | survived | broad |
| `rv-ascribed-always` | survived (probably equivalent) | broad |
| `rv-unchecked-checks` | caught | test.fs |

## Reuse

Searched:
- `FORTH_LIBRARY.md` and `LIBRARY_WORDS.md`, for combinators;
- grep across `src/` for `>r r@ execute rot`, `lf-term-first@ lf-term-second@`, `ok? 0= if lf-tac-elab-fail`, `lf-goals-append`, `lf-name-append-tag`;
- `check-duplicates.py`: "187 baseline groups, none new or grown";
- `check-lib-callers.py`: every lib file has a caller.

Results:
- The calc frames correctly use meta-must.fs's `lf-with-record` (70 users). `lib/frame.fs` is for DAG walks and does not apply.
- `lf-tac-elab-must` is a rename of the private `tcr-synthesized`, not a copy.
- `edc-tac-with` (elab-decl.fs:175) could be `lf-elab-configured dup lf-tac-elab-must`.
- Findings: B3 (`ecl-each`) and Low 7 (`lf-meta-args2`).

## Forth style

**Metrics** (11 changed files): 1000 words; 82% are 1-2 lines, 17% are 3-5 lines, none longer. Every word has a stack comment. 3 globals (registration rows), no locals, 36 deep shuffles, 99 return-stack operations.
- elab-calc.fs: 55 words, 5 deep shuffles, 8 return-stack operations.
- `check-forth-quality.py`: the ratchet holds. The calc.fs baseline row is the approved registration row; tactic-run.fs and goal.fs are within their baselines.

**Findings:**
- S1. `ecl-levels` (elab-calc.fs:121) walks six fields with `i cells +`, and `ecl-applied` reads twelve cells from `ecf-alpha`. Both rely on the layout of `/ecf`. Use `6 cells +field ecf-levels` and `12 cells +field ecf-args` with named index constants, or state the layout invariant at the structure.
- S2. `lf-calc-trans` returns a Lean error code that callers use as a flag (`?dup if` in `ecl-chain`, `if` in `tcx-tried`). Return `( x y true | x code false )`.
- S3. calc.fs: `tcx-calc` drops the target and tag that closeMainGoalUsing passes, and `tcx-target` re-instantiates `tb tb-want` on each of its four reads. Pass the target on the stack: `tcx-fit ( val vtype target -- val' )`.
- S4. `tcx-extend` calls `lf-calc-relation?` only for its flag, then `2drop drop`. Export a flag-only `lf-calc-rel? ( e -- flag )` (today's `ecl-rel?`).
- S5. with-reducible.fs:45-57 repeats the four-word registration three times. Factor it: `: twr-tactic ( mode kind c-addr u -- ) 2 pick lf-tactic-lean! tuck lf-tactic-mode! ['] lf-tac-all swap lf-tactic-action! ;`.
- S6. `ecl-next` (2 lines, `>r`, `tuck swap … swap`) would read better split: `ecl-step ( k -- proof type rhs )`, then `: ecl-next ( k -- ) ecl-step >r ecl-chain r> ecs ecs-prev ! ;`.

## Run and not checked

**Run:** Gforth 1.0.0 (`.tools/gforth/bin/gforth`, through `bin/leanforth` with `GFORTH` set) and pinned Lean 4.35.0 (binary called directly). About 45 probe files and unit probes, on the patterns slice. 19 faults in 3 `mutants.py` runs. `forth-metrics`, `check-duplicates`, `check-lib-callers`, `check-forth-quality`.

**Not checked:**
- `make cover-changed`, gforth-fast, Gforth 0.7.3;
- the implementer's fault list and suites;
- relations valued in Type, and universe levels other than 0/1 (no natural form for them);
- annotation through `∧`/`↔` end to end;
- multi-file runs for stale frames;
- the rows in TACTIC_INVENTORY.md and LEANFORTH_WORDS.md.

AI review does not replace the required human review.

All probe and fault files are in the reviewer's scratch directory (`p/` and `m/`); a copy is kept outside the repository, in the main checkout's untracked `.claude/work/small-tactics-2-probes/`.
## Resolution (fix round, 2026-11-26, branch `small-tactics-2-fix`)

The branch was rebased on main `c8c8a04b` (simp group 4 had landed); the reviewed commits
`b892c993..7975f210` are `778a340a..df773359` there (the registry golden written again with
`check_registry.py --write`), the fixes are `95cf7f93` (code, tests, faults, reference),
`50e79bbc` (plan row 9.4.8z12) and `95ee1d6a` (S5 taken back), and calc's reference section is
D.13 (simp's took D.12).

- **B1 fixed** (`95cf7f93`). Pinned Lean's `trace_state` after `constructor` and a calc with three
  `?_` and a last step gives `left.calc_1`, `left.calc_2`, `left.calc_3`, `left.calc.step`,
  `right`: the `?_` goals in order, `calc.step` last, all in front of the other goals.
  `goals.fs` gains `lf-goals-push` (pushGoals; no word did it before: the other pushers are
  `lf-goals-append`, `lf-replace-main` and the runner's unfocus); `lf-close-main-goal-unchecked`'s
  xt gives `( val goals )`, and the main goal is assigned and popped before the goals are pushed
  (Lean pops it first). `w-calc-order.lf` (the review's `cp_order` with `h2 : c = c`) and
  `w-calc-tagged.lf` are wrong twins refused with Lean's "Type mismatch" (96); `cc_order` is an
  accepted twin with `right` open beside the calc, its term equal to Lean's node for node and its
  step log in Lean's order. calc.fs's header and the `by-calc[` row are fixed. Faults
  `sm2-calc-goals-appended`, `sm2-calc-pushed-before-pop`, `sm2-goals-push-appends`.
- **B2 fixed** (`95cf7f93`), the review's first option: `meta-must.fs`'s `lf-tac-at ( i*x xt mode
  -- j*x )` sets the tactics' transparency (the top frame's, through the hook
  `lf-tac-transparency-to`, which `tactic-run.fs` sets) and the one in force, both put back by
  CATCH and THROW; `lf-tac-rfl-reducible` runs rfl's row in it. `w-rw-iff.lf` (`gap_iff`) and
  `w-rw-all.lf` (`gap_all`, inside `by-with-unfolding-all`) are refused with Lean's "unsolved
  goals" (89), outside a block and inside one. Batch-d's `rwa` on `¬ a ≤ c`, which the review
  expected to answer 93: Lean accepts it because Init's unification hint `Not p =?= p → False`
  fails at once against `Iff ?a ?a` (Iff is an inductive type: `p → False =?= Iff ?a ?a` is false
  with no assignment), so `exact Iff.rfl` is a Lean error that `try` takes back and `assumption`
  closes the goal. `defeq.fs` answered not supported for any Not side; it now ports that case (a
  Not side against a side whose whnfR has an inductive type or a constructor at its head: false,
  as Lean), anything else on a Not side still not supported (plan row 9.4.8z12 (m)). The text stays
  accepted, by Lean's rule, not by a looser check. Fault `sm2-block-transp-in-force` is re-pointed
  to a probe in `test.fs` (a LeanForth scope alone, `lf-with-reducible`, changes the transparency in
  force, not the tactics'): with rw's rfl setting both, batch-d no longer tells them apart. Faults
  `sm2-rw-rfl-scope-only`, `sm2-tac-at-unrestored`, `sm2-tac-at-frame-unset`, `sm2-hint-not-rigid`,
  `sm2-hint-other-side`, `sm2-hint-rigid-pi`. D.13 says what rw's closing rfl does now.
  **Verdicts changed by B2:** no text of the test suite (`make test` on the fix: every target but
  the style ratchet, fixed after, passed). Of the review's probes: `gap_iff` and `gap_all` accepted
  before, 89 now (Lean: "unsolved goals"); `gap_eq` 89 and `gap_heq` 93 unchanged; batch-d's `rwa`
  case accepted before and now (Lean accepts it).
- **B3 fixed** (`95cf7f93`) by the second option: `ecl-each` is gone; `ecl-types` and `ecl-sorts`
  read the three fields each, in Lean's order (inferType a, b, c, then getLevel α, β, γ; the
  tri-map applied its word to the third value first). A library `tri@` was the other way: no
  library file has room for it in the style ratchet (`bounds.fs` is at its baseline of
  return-stack operations, which this round may not raise), and the field reads need no
  combinator.
- **M1 fixed**: U1 is a unit test (an open metavariable beside a local out of the goal's scope:
  98, the goal open); fault `sm2-checked-assign-verdict-ignored` (the review's `rv-checked-skip`).
- **M2 fixed**: `w-calc-natural.lf` (`cp_natural` with a step after it: Lean's 461 and context,
  the step never run) and its unit test; fault `sm2-calc-natural-goal`.
- **Low 1 fixed**: a run that stops inside `by-with-reducible`, then a new authoring run whose
  term proof needs default transparency: accepted; fault `sm2-run-anew-keeps-frames`.
- **Low 2 fixed**: rec-depth's `test.fs` checks 118 nested `by-with-reducible` pass and 119 are 99;
  fault `sm2-wr-weight-default`.
- **Low 3 recorded**: the three surviving faults are known gaps in the comments of
  `tests/mutants/faults.d/batch-small-2.toml` (`rv-fits-rhs-type-skipped`: every relation LeanForth
  can write is homogeneous; `rv-uv-swapped`: no relation in Type has a form yet;
  `rv-ascribed-always`: probably equivalent), and relations in Type and heterogeneous ones are plan
  row 9.4.8z12 (k).
- **Low 4 fixed**: stack-effect tests of `lf-calc-rel?`, `syn-ascribe!`, `syn-ascribed?`,
  `lf-tac-at` (outside a run, inside one, after a THROW), `lf-elab-configured` (mode and flags),
  `lf-tac-transparency!` (a probe tactic), `lf-tac-new-goals` and `lf-close-main-goal-unchecked`
  (probe tactics: the new goal first, a bare natural metavariable refused), `lf-goals-push`
  (goals.fs), and `lf-tac-diagnostics.` (510's detail holds the hint).
- **Low 5 fixed**: `lf-tac-elab-must` is in tactic-core.fs's interface header and
  `lf-tac-transparency!` in tactic-run.fs's; D.13 now says what rw's closing rfl does; the goal
  order (B1).
- **Low 6 planned**: plan row 9.4.8z12 (k) (the first-hole ascription through `∧`, `↔`, `∣`).
- **Low 7 fixed**: `ecl-parts` and `ecl-sides` use `lf-meta-args2`.
- **Style**: S1 fixed by the layout invariant stated at `/ecf`; S2 fixed (`lf-calc-trans ( result
  rtype step stype -- x y true | x code false )`, faults `sm2-calc-result-not-checked` and
  `sm2-calc-goals-dropped` follow the new text); S3 planned (9.4.8z12 (k): calc.fs's baseline
  allows no deep shuffle, so passing the target down waits for a reshaping of the extension's
  words); S4 fixed (`lf-calc-rel?` public, `tcx-extend` uses it); S5 not taken: `scripts/check-tactic-plugins.py` reads each row setter's kind where it is written, so a shared registration word fails it (the reviewed head's `7975f210` had unrolled one for that reason; `95cf7f93` tried `twr-tactic`, `95ee1d6a` took it back); S6
  fixed (`ecl-sided`, then `ecl-next` in one line, no return stack). The reuse note:
  `edc-tac-with` is now `lf-elab-configured dup lf-tac-elab-must`.
- **Unchecked list**: TACTIC_INVENTORY.md's calc row points at D.13.

Checks run on the fix (Gforth 1.0.0, pinned Lean 4.35.0 called directly): the unit tests of
batch-small-2, batch-d, rec-depth, `tests/front/defeq.fs` and `tests/front/goals.fs`;
`batch-small-2/check.py` and `check.py --lean --write-golden` (Lean's golden gains `cc_order`;
Lean refuses the 10 wrong twins with the messages given); the review's probes again (every row of
its tables as before except `cp_order`, `cp_tagged`, `gap_iff`, `gap_all`, now refused as Lean
refuses them); all 24 faults of `faults.d/batch-small-2.toml` caught, with `fe-defeq-hints-off`,
`fe-meta-stuck-hints-run`, `fe-hint-proj-key`, `s2-hint-fuel-unsupported` and
`tf-synth-failure-is-125`; `make cover-changed` (every block on a changed line ran);
`forth-metrics.py`, `check-duplicates.py`, `check-forth-quality.py`, `mutants.py --check`. The
tier's run is recorded in the hand-back.

---

## Re-check of 2026-12-02

An independent forth-reviewer re-check of the fixes `95cf7f93` and
`95ee1d6a` (range `df773359..95ee1d6a`: rw's closing rfl at the tactics'
transparency and Init's unification hint on a Not side), saved as
written, then its Resolution.

RE-CHECK: rw closing rfl and the Not hint

**Range:** `df773359..95ee1d6a`. That covers fix 95cf7f93, the record dee785cd and the follow-up 95ee1d6a. I checked it on a scratch copy of main 820ecf9a; src/ and tests/ have not changed since 95ee1d6a.

**Findings:** blocking 0, high 0, medium 1, low 2, style notes 2.

**Verdict: not blocking.** Both parts of the fix match Lean.
- (a) In 30 probes, LeanForth never accepts what Lean refuses, and never gives a hard refusal where Lean accepts. The only differences are 4 "not supported" answers, all from gaps that existed before.
- (b) Lean's sources show that "false" is Lean's answer for the whole comparison there, not just for the hint.
- What is missing is tests: two planted faults survive (findings M1 and L1).

## Is (b) faithful? Yes
- **Where hints run.** `isDefEqOnFailure` is at ExprDefEq.lean:2186-2190. It tries `unstuckMVar t`, then `unstuckMVar s`, then `tryUnificationHints t s <||> tryUnificationHints s t`.
  - It runs only at the end of `isExprDefEqExpensive` (2410-2435), after eta, proj, whnfCore, Nat/offset, `isDefEqDelta` (1849), eta-struct and `isDefEqApp`.
  - With the default `throwOnStuckAfterApp=false` (97-98), `isDefEqAppFallback` (2393-2408) then tries `isDefEqLateSpecialCases` (2373: string literal, `isDefEqUnitLike` at 2341), and otherwise answers false.
- **A `Not` side reaches the hint only at reducible or instances transparency.** At default and all, `Not` is a delta candidate, so `isDefEqDelta` unfolds it to `p → False` before the failure step. This matches the comment that the rule matters for rw's `with_reducible rfl`.
- **The one candidate fails, and Lean has nothing left that can say true** (UnificationHint.lean:99-130).
  - `tryCandidate` checks `Not ?p =?= t`, then `?p → False =?= s`, at reducible, with hints switched off, under `checkpointDefEq` (so no assignment survives).
  - A pi is never equal to an application headed by an inductive type or a constructor.
  - The late cases cannot help: `isDefEqUnitLike` needs the type of t to be a structure, and here it is `Prop`, a sort.
  - Proof irrelevance (tried earlier) needs t to be a proof; `Not p` has type Prop, so it never is.
  - Eta for structures needs a constructor application whose type equals Prop, which is impossible.
  - So false is the answer of the whole isDefEq at that point, not just of the hint.
- **`Not p h` (two arguments).** Lean's index key has 2 arguments where the hint pattern has 1, so there is no candidate. LeanForth's `lf-not-app?` requires exactly one argument (term-eqv.fs:151,161), so it has none either. They agree.
- **How the side is reduced before lookup.** Lean's index uses whnfR with `iota := false, proj := .no` (UnificationHint.lean:31). LeanForth reduces further, so it can see a `Not` that Lean's key misses. Then Lean has no candidate (false) and LeanForth's candidate fails (false), so they agree whenever the other side has an inductive or constructor head; otherwise LeanForth says unsupported. This never splits true against false.
- **Metavariable sides.** LeanForth skips a hint on a metavariable t, as Lean does (`t.isMVar → false`). An other side headed by a metavariable is not "rigid", so the answer is unsupported.
- **Both directions** are tried, as in Lean (`de-other`, defeq.fs:468).

I found no input where Lean's isDefEq is true (or assigns a metavariable) and the new rule answers false.

## Probe table: LeanForth (scratch main) vs pinned Lean 4.35.0
Each probe was run with `bin/leanforth check` on the decide slice; all theorems take `a b (c) : Nat`.

| # | proof (Lean form) | Lean | LeanForth |
|---|---|---|---|
| p01 | `id a = b := by rw [h]` | unsolved goals | 89 ✓ |
| p02 | same, then `rfl` | accepted | accepted ✓ |
| p03 | same, then `exact rfl` | accepted | accepted ✓ |
| p04 | `try rw [h]`, then `rfl` | accepted | accepted ✓ |
| p05 | `rw [h] at h2`, goal `id c = c` | unsolved goals | 89 ✓ |
| p06 | `rw [h] at h2`, goal `c = c` | accepted | accepted ✓ |
| p07 | p05, then `rfl` | accepted | accepted ✓ |
| p08 | `rwa [h]`, h2 : b = b, goal `id a = b` | accepted | accepted ✓ |
| p09 | `rwa [h]`, goal `a ≠ c` | accepted | accepted ✓ |
| p10 | `rw [h]` on `¬a=c ↔ ¬b=c` | accepted | accepted ✓ |
| p11 | `with_reducible exact h` (h : ¬a≤c), goal True | Type mismatch | 96 ✓ (new false) |
| p12 | `exact h`, same, at default | Type mismatch | 136 not supported (old gap) |
| p15 | `with_reducible exact h` (h : a≤c ∧ True), goal ¬a≤c | Type mismatch | 96 ✓ |
| p16 | `with_reducible exact Iff.rfl`, goal ¬a≤c | Type mismatch | 96 ✓ |
| p19 | `a + 0 = b := by rw [h]` | unsolved goals | 89 ✓ |
| p20 | `with_unfolding_all rw [h]`, then `rfl` | accepted | accepted ✓ |
| p21 | `with_reducible rw [h]`, then `exact rfl` | accepted | accepted ✓ |
| p23 | `rw [h]; exact h2` on ¬ | accepted | 133 not supported (documented gap) |
| p24 | `with_reducible exact h`, ¬a≤c against itself | accepted | accepted ✓ |
| p25 | `with_reducible exact h` (h : a ≠ c), goal ¬a=c | accepted | accepted ✓ |
| p27 | `with_reducible exact h` (h : ¬a≤c), goal a≤c ∧ True | Type mismatch | 96 ✓ |
| p28 | `with_reducible exact h` (h : True), goal ¬a≤c (Not on the other side) | Type mismatch | 96 ✓ |
| p31 | `0 + a = b := by rw [h]` | unsolved goals | 89 ✓ |
| p32 | `first \| rw [h]; done \| rw [h]; rfl` | accepted | accepted ✓ |
| p33 | `with_reducible rw [h]`, then `exact h2` on ¬ | accepted | 133 (same gap as p23) |
| p34 | `with_reducible_and_instances exact h`, goal True | Type mismatch | 139 not supported (old gap, u-wr-inst) |
| p35 | `rwa [h] at h2`, goal `id b = c` | accepted | accepted ✓ |
| p36 | `rwa [h] at h2`, goal `id c = c` | "Type mismatch: The rewritten hypothesis" | 456, same text ✓ |
| p37 | `with_reducible_and_instances rw [h]`, then `exact rfl` | accepted | accepted ✓ |
| p38 | `first \| rw [h]; done \| rwa [h]` on ¬ | accepted | accepted ✓ |

The cases where Lean answers true through the hint (`¬p` against `p → False`) cannot be written in natural form, which has no `->`. The unit test `not-ab eqab False tpi red-hint` answers unsupported there, which fails closed.

## Findings

**M1 (medium, test class 5 and the no-coverage-debt sweep rule): running out of budget inside the new hint check is never tested.**
- Code: `de-rhs-rigid`, src/front/defeq.fs:466 (and the first whnfR in `de-hint-free?`, :471). The failure path is hidden in `ok-apply`, so `make cover-changed` cannot see it.
- My fault F4 changed it to `lf-meta-whnf-r dup ok? if drop de-rigid-ok else 2drop false outcome-ok then`. It survives tests/front/defeq.fs and batch-d/test.fs.
- Yet the behaviour visibly changes: with `3 lf-meta-budget!`, `not-ab iff-ab red-hint` answers exhausted (2) on main and unsupported (5) under F4. Budgets 1-2 and 4 give exhausted, 5 and up give `false ok`, both times. A heap sweep gives 27 refusals, 0 bad, both times.
- Fix, in tests/front/defeq.fs:
  ```forth
  T{ 3 lf-meta-budget! not-ab iff-ab red-hint lf-meta-default-budget lf-meta-budget!
     -> false outcome-exhausted }T
  ```
  Add a budget sweep (each n from 1 to 6 gives exhausted, or the final `false outcome-ok`), and the fault `sm2-hint-whnf-failure` in faults.d/batch-small-2.toml.

**L1 (low, class 1 and mutation): the constructor branch of `de-rigid-head?` is never tested.**
- Code: defeq.fs:463-464.
- My fault F1 (`lf-meta-head lf-kind-inductive de-kind? ;`) survives defeq.fs and batch-d.
- A well-typed comparison cannot reach this branch (a constructor application is never a Prop). It is still correct: Lean answers false (a pi against a constructor application, and eta-struct fails on the types).
- Fix: add a unit test with `not-ab` against a constructor constant the test's environment holds (for example `0 s" True.intro" cn`, if loaded), expecting `false outcome-ok`, plus a fault. Or remove the alternative with an "unreachable:" justification.

**L2 (low, class 8, Lean compatibility): no Lean-compared wrong twin where (b)'s new false decides the verdict.**
- The only end-to-end path that reaches it is batch-d's `rwa_not`, where `assumption` hides it.
- Fix: add p16 (`by-with-reducible ' Iff.rfl by-exact by-end` on `a c ≤ ¬`) and p28 (Not on the other side) to batch-small-2's WRONG list with Lean's "Type mismatch" (96), and their twins to batch-small-2-wrong.lean.

## Faults (scratch copies, focused tests only)
| # | Fault | Result |
|---|---|---|
| F1 | `de-rigid-head?` without the constructor check | **survives** defeq.fs and batch-d (L1) |
| F2 | `lf-tac-at` sets the frame but not the transparency in force (`drop catch` for `['] lf-meta-at catch`) | caught by batch-small-2/test.fs (`hiff ... by-rw[ -> 89`) |
| F3 | `lf-tac-at` puts the frame back only on a normal return, not on THROW | caught by batch-small-2/test.fs (`throws7` probe) |
| F4 | budget failure in `de-rhs-rigid` becomes "not free" | **survives** defeq.fs (M1) |
| F4b | budget failure becomes "hint fails" | equivalent at the inputs tried (a later step runs out of budget anyway) |

## Reuse (step 3a)
- **Searched:**
  - src/lib/outcome.fs: there is no pure "map in an outcome chain" word, so the two small adapters `de-not-ok` and `de-rigid-ok` are not copies of a library word.
  - All of src/ for predicates on inductive or constructor kinds. whnf.fs's `wc-ctor-app?` has a different contract; print-lf.fs only has a CASE.
- **Reused:** `lf-not-app?` (term-eqv.fs), `de-kind?`, `lf-meta-at` (meta-config.fs:102).
- **Scripts:** `check-duplicates.py` reports 188 baseline groups, none new or grown. `check-lib-callers.py` is clean.
- **No reuse finding.**

## Re-entrancy (step 4a)
- One new global: `defer lf-tac-transparency-to` (meta-must.fs:257). It is written only at load time (meta-must.fs:259, tactic-run.fs:1015), the same pattern as the existing `lf-tac-transparency`. Like the other DEFERs, it has no sealed check.
- `lf-tac-at` writes only the runner's top frame (`tfr-transp`) and the transparency in force (a context member). No new module state.

## Forth style
- **Metrics:** `forth-metrics.py --words 10` on defeq.fs and meta-must.fs gives 360 words: 66% of one or two lines, 33% of three to five, none longer. No missing stack comments, 0 globals, 2 context members; the longest word is 5 lines.
- **Note: the name `de-hint-free?`** now also covers "a candidate exists but fails". A comment, or a name like `de-no-hint-holds?`, would help.
- **Note: 95ee1d6a repeats a three-line registration phrase three times** (with-reducible.fs:45-57). If no checker forces one row per line, name the phrase:
  ```forth
  : twr-rows ( c-addr u mode kind -- ) tuck lf-tactic-mode! ['] lf-tac-all over lf-tactic-action! lf-tactic-lean! ;
  ```
  The commit title ("set one by one") suggests a checker does force it; I did not verify that.

## What was run
- Pinned Lean 4.35.0 on probes.lean and probes2.lean.
- `bin/leanforth check` with `GFORTH=.tools/gforth/bin/gforth` on 30 probe files.
- `gforth tests/front/defeq.fs`, `tests/front/tactics/batch-small-2/test.fs` and `tests/front/tactics/batch-d/test.fs`, on the base copy and on the fault copies.
- Budget, fuel and heap sweeps added to a copy of defeq.fs.
- forth-metrics, check-duplicates and check-lib-callers.
- Everything under `ulimit -u 500`. No make check, tier or mutants.py, and no agents.

All files are under /tmp/claude-1000/-home-peter-code-LeanForth/69a89404-3a7f-48aa-b333-1f7651c5eb48/scratchpad/.
- The scratchpad already held files from earlier sessions.
- `lf/` already existed; I checked that its src/, tests/ and bin/ exactly match HEAD's tracked files.
- I deleted and re-copied only `lf-f1` to `lf-f4` there.

## Not checked
- The `p → False` and `Not p h` shapes end to end (no natural-form syntax for them). They are argued from the sources above.
- Kernel-form probes.
- gforth-fast.
- batch-small-2's `check.py` (the Lean-compared run end to end).
- Whether the first whnfR in `de-hint-free?` can fail on its own.
- D.13 in LANGUAGE_REFERENCE.md beyond its first lines.

An AI re-check does not replace the project's human review.
### Resolution of the re-check (2026-12-02)

| Finding | Resolution |
|---|---|
| M1 | Fixed in `5eb4990d`: `tests/front/defeq.fs` runs the hint's check out of budget (budget 3: exhausted) and sweeps budgets 1 to 6 (each gives exhaustion or the answer, false); fault `sm2-hint-whnf-failure` (whnfR's failure taken as a failed check) is caught. |
| L1 | Fixed in `5eb4990d`: a constructor at the other side's head is rigid (`¬ a = b` against `Nat.zero`: false, as Lean's); fault `sm2-hint-constructor-not-rigid` is caught. |
| L2 | Fixed in `5eb4990d`: wrong twins `w-wr-not-iff.lf` (p16: `with_reducible exact Iff.rfl` on `¬ a ≤ c`) and `w-wr-not-true.lf` (p28: the Not on the goal's side), with pinned Lean's "Type mismatch" (96) in `batch-small-2-wrong.lean`; p16's detail is not compared, as Lean hides Iff.rfl's implicit argument where LeanForth prints `?m.N`. |
| Style: `de-hint-free?` | Kept its name (faults quote it); a comment says what "free" means: no hint can make the comparison hold, the failed candidate included (`5eb4990d`). |
| Style: with-reducible.fs's three registrations | Kept: the plug-in check reads each row setter's kind one by one (`scripts/check-tactic-plugins.py`; the first review's S5, `95ee1d6a`). |

No finding of the re-check is open.
