# Forth review: prover batches B and C, `by-ext`, `rw` side goals and `by-split` (2026-12-17)

`by-ext` and `by-ext[ x y ]` (Lean's `ext`; src/front/meta-tactic/ext.fs, tactics/ext.fs), `rw`'s
side goals and `rw .. at h` with them, `cases` on an `Iff` hypothesis, `by-split` and
`by-split at[ h ]` for an if-then-else (Lean's `split`; src/front/meta-tactic/split.fs,
tactics/split.fs), mkAppM's check as Lean's hasAssignableMVar (src/front/app-builder.fs), and
the shared words `lf-is-proof!`, `lf-closed!`, `lf-matcher-const?`, `lf-unported-holding`,
`lf-simp-add-named`, `lf-simp-neutral-with`, `lf-goal-apply-simp-target`,
`lf-goal-simp-step-local`, `lf-goal-by-cases-dec`, `lf-simp-mode-off` and `walk-drain`
(lib/walk.fs).

Range `ad72bc23..47ada5bc` (branch prover-b, rebased on main before the merge). Two independent
reviews by the Forth reviewer (Opus), each followed by a fix round; the second fix round and the
rebase onto omega batch O1 were read by the orchestrator. An AI review does not replace the
owner's human review.

## Outcome

- First review (batch B, 29 probes): 24 equal to pinned Lean 4.35.0 node for node; one high
  finding (`by-ext[ rfl ]` accepted where Lean refuses) and one medium (mkAppM rejected an outer
  level metavariable Lean keeps), five low. All fixed; the re-check confirmed each.
- Re-check (batches B and C, 27 probes): 19 equal node for node, 2 refused as Lean; one high
  finding: after `by-split`, a later standalone `by-dsimp` inherited the simp run's mode and
  reduced less than Lean's (one proof accepted with another term, one refused where Lean
  accepts). Two medium test gaps, three low. All fixed in the second fix round: `lf-dsimp-main`
  clears the mode first (`lf-simp-mode-off`); both reproductions are end-to-end twins equal to
  Lean node for node, with a planted fault. The same leak after `by-unfold`, in older code, was
  real and is covered by the same fix (twin `uf_dsimp`).
- The second fix round's first tier met a memory runaway (38 GB, stopped by the kernel) in a
  unit test of `ext`: a data lemma's declaration was used undecoded, and meta-env.fs's `me-rec`
  dropped the failed decoding's outcome and read the record before the table. Fixed (`mex-decl`
  decodes first; `me-rec` now throws a failed decoding), each with a test and a planted fault.
- The rebase onto omega batch O1 met two semantic conflicts, resolved in the commits where they
  arise: `abl-closed` (app-builder.fs) is this branch's rule in main's one-walk form (an
  unassigned term or level metavariable of the new depth is Lean's error, one of an outer depth
  stays in the term); by-cases.fs's byCasesDec is rebuilt on `lf-lambda-local`. omega's seven
  callers of mkAppM pass no metavariable; `make reference-omega-init` is unchanged (397 of 398
  equal, 0 different).
- On the merged head (the rebase implementer's runs): `make tier` exit 0 with 94 of 94 planted
  faults caught; `make reference-hand-init` 29 proofs equal to pinned Lean's; the Init simp
  comparison 715 of 787 equal, 0 different.

## Open (plan 9.4.8z22)

- `split` on a `match`, `at *`, several locations and an over-applied if-then-else answer "not
  supported yet" (99).
- `n = succ n` (Lean's acyclic step) and `Fin.mk` equations: not started.
- An open question on older code: `lf-mvar-assignable?` leaves out syntheticOpaque
  metavariables where Lean's isAssignable checks only the depth; the simp callers always run
  one depth deeper, and a pinned-Lean probe gave an equal term. No change made.
- `tests/syntax/check_parse.py hand` runs one Lean process over every hand file and reached
  22 GB resident: split the files across processes.

## The first review, as reported

Independent Forth reviewer (Opus), on a git archive. Verdict: NOT READY TO MERGE until H1 is fixed
and M1 fixed or planned. Findings: 1 high, 1 medium, 5 low (four test gaps, one style).

## Differs from pinned Lean
- H1. LeanForth accepts `by-ext[ rfl ]`; Lean refuses `ext rfl`. src/front/tactics/ext.fs:52-53
  (tet-intro). Lean's ext names its variables with rintro patterns, and the pattern `rfl` means
  "substitute"; LeanForth adds a hypothesis named `rfl`. Reproduction: f g : Nat -> Nat,
  h : forall x, f x = g x, goal f = g, `by-ext[ rfl ]` then `' h ' rfl $ by-exact`: LeanForth
  accepts (log: `rfl : Nat |- f rfl = g rfl`); pinned Lean: "Tactic `subst` failed: invalid
  equality proof". Fix: refuse a name `rfl` with 99 in tet-intro until rcases' subst is ported.
- M1. mkAppM refuses where Lean returns a term. src/front/app-builder.fs:436-438 (abl-closed): the
  new head check rejects any level metavariable in the head, including one of an outer depth;
  Lean's hasAssignableMVar only rejects those of the new depth. Reproduction: mkAppM id #[?x] with
  ?x : PUnit.{?v}, ?v an outer level metavariable: Lean returns id.{?v} PUnit.{?v} ?x; LeanForth
  throws -4204 (rejected); Eq.refl the same. Before the batch this was 99; now it is a Lean error
  that `try` and `first` catch, so another branch can run than in Lean. The comment at :432-435
  does not match the code. Fix: reject only head level metavariables of the current depth, or 99
  for outer ones.

## Low
- L1 (test gap). test.fs:95-96 checks ext's depth limit of 100 only by parity; fault "depth 2" not
  caught. Count the nested Eq.symm applications (100).
- L2 (test gap). No test of a rule's new goals together with its `?_` holes; fault "holes before
  new goals" (rewrite.fs:110) not caught. Add as end-to-end twins (all agree with Lean):
  `rw [Nat.sub_add_sub_cancel ?_]`; the same `at e`; `rw [Nat.sub_add_sub_cancel ?_, Nat.sub_add_cancel]`.
- L3 (test gap). instances.fs:264-265 (lf-class?): the path where a metavariable's value is a pi
  ending in a class is untested; fault (`it-quick` in place of `recurse`) not caught.
- L4 (rollback, uncertain). ext.fs:61-63 (tet-try): after a caught Lean error raised inside
  tet-each, the depth counter tet-left and the goal list tet-goals are not restored (in Lean the
  depth is a parameter, the goal list restored on catch). Restore them or comment why unreachable.
- L5 (style). meta-tactic/ext.fs:114-116, 129-130: mex-applied? reads mex-out directly; pass the
  address lf-ext-theorems returns:
  `: mex-applied? ( a k -- a flag ) cells over + @ lf-ext@ drop ['] mex-caught lf-commit-when if mex mex-goals ! true else drop false then ;`

## Fidelity, probes, faults
Line by line equal to Lean: applyExtTheoremAt, getExtTheorems' order, tryIntros, withExt1/withExtN,
depth 100, errors 670/671; apply newGoals .all; parent tags; rw otherMVarIds, finishElabRewrite,
goal order; isClassQuick?'s metavariable case. The three changed unit tests' new expectations are
Lean's (MetaM probe). 29 text probes on the Init snapshot: 24 equal node for node; wrong twins
refused by both (670, 671, 96) except `rfl` (H1); one stopped on the reviewer's own statement.
Faults: 7 planted; 4 caught, 3 not (L1, L2, L3). No new module-level state; 655 words, none over 5
lines. Not blocking: apply's ap-alone still gives 99 where lf-other-mvars could now serve.

## The re-check review, as reported

Independent Forth reviewer (Opus), on a git archive. Verdict: NOT READY until H1 is fixed and M1,
M2 get tests. Findings: 1 high, 2 medium, 3 low, 1 open question.

## Differs from pinned Lean
- H1. After `by-split`, a later `by-dsimp` reduces less than Lean's: it can accept a proof with a
  term other than pinned Lean's, or refuse one Lean accepts. `lf-simp-neutral-with`
  (src/front/simp/main.fs:584-585) sets `sm-dis` and nothing clears it. The standalone dsimp path
  never calls `sm-ready`: lf-dsimp-main (simp/dsimp.fs:91) -> dsp-reduce (:84) -> lf-simp-reduce
  -> sm-reduce-step (main.fs:343), where sm-neutral? (:192) is still true from split's run, so
  dsimp only folds literals (no projection, beta or unfolding).
  Reproduction 1: `(if p then (a, b).fst + 0 else a) = a`, `by-split`, then
  `by-dsimp-only[ ' Nat.add_zero ]` in the first case and `by-rfl` in the second: LeanForth
  accepts with `Eq.refl (Prod.fst (a, b))` where Lean's proof holds `Eq.refl a`.
  Reproduction 2: the same with `(a, b).fst` and `h : a = b`: LeanForth refuses with 514 "dsimp
  made no progress"; pinned Lean accepts.
  Cause confirmed: with `0 sm sm-dis !` after the run the first term equals Lean's node for node.
  Fix: clear the run's mode when a standalone dsimp starts, so a thrown run is covered too:
  `: sm-mode-off ( -- ) 0 sm sm-unfold ! 0 sm sm-dis ! ;` called first in lf-dsimp-main. Add both
  reproductions as Lean twins and a fault that removes the reset. The same leak probably exists
  for `sm-unfold` after `by-unfold` (older code, not probed): probe it and fix it the same way.

## Medium (planted faults no test catches)
- M1. findSplit? must look in a forall's domain before its body (SplitIf.lean:73); swapping the
  two in meta-tactic/split.fs:128 passes the tests. Twin:
  `(if p then a else a) = a -> (if q then a else a) = a` with `split <;> intro _ <;> split <;> rfl`.
- M2. The discharger must take the newest matching hypothesis first (findDeclRevM?); `find-index`
  (oldest first) in split.fs:164 passes the tests. Twin with `(hp : p)` and `(if p then a else b) = a`
  where two hypotheses fit.

## Low
- L1. A `match` and the "structure" hint cases (e.g. `p <-> p`) stop with 93, where
  docs/user/LANGUAGE_REFERENCE.md:2438 and tactics/split.fs:14-16 promise 99 (lf-unported at
  split.fs:109, :211). No end-to-end test of the match stop. Reproduction on Init:
  `' Nat.pred by-unfold  by-split`. Fix: 99 at the tactic layer or document 93; add a u-match twin.
- L2. An over-applied if, `(if p then f else g) (if q then a else b) = ..`, stops with 93; Lean
  accepts. Document it; plan row.
- L3 (style). msp-visit (split.fs:139-144) returns outcome-rejected to mean "found". Add
  `walk-drain ( walk -- outcome )` to lib/walk.fs (empties the work stack, gives ok); msp-visit ends
  `msp-hit ! drop msp-walk walk-drain`, msp-find reads `msp-hit @ ?dup`.
- Open question (older code): lf-mvar-assignable? (mvars.fs:358) leaves out syntheticOpaque
  metavariables; Lean's isAssignable checks only the depth (MetavarContext.lean:509-512). Callers
  in simp/rewrite.fs and simp/congr.fs not checked.

## First review's findings: all fixed (H1, M1 with a MetaM probe on four cases, L1, L2, L3, L5); L4's comment holds.
## Moved words: identical bodies; sm-neutral? equals sm-unfolding? in every run through sm-ready (H1's path is the exception).
## split against Lean: line by line equal (candidate test, visit order, repeated search, byCasesDec's
term and tags, getSimpContext's four lemmas, the discharger, the hypothesis step, errors 672/673).
## Probes: 27 + a MetaM probe: 19 equal node for node; 2 refused as Lean (672, 673); 3 stopped where
Lean accepts (match, over-applied if, Iff); the two H1 probes; one baseline.
## Faults: 5 planted; 3 caught, M1 and M2 not. Metrics: 795 words in 8 files, none over 5 lines; no new module-level state.
