# Forth review: prover batch A, cases, injection, generalizing and rw by equation theorems (2026-12-16)

New tactic words `by-cases` and `by-cases-with` (Lean's `cases`, with unifyEqs, injection and
the acyclic refusals), `generalizing[ x y ]` on induction, `generalize .. at[ * ]`,
`by-paren .. by-end` (Lean's `(t; t')`) and `rw [f]` by a definition's equation theorems;
the goal-equations library under them (src/front/ctor-app.fs, meta-tactic/injection.fs,
unify-eq.fs, generalize-vars.fs, tactics/cases.fs).

Range `1c9b8bc4..6f3c85a1` (branch prover-a, rebased on main before the merge): reviewed on
`1c9b8bc4..502efde3`; fix round after it. Independent Forth reviewer (Opus), read-only. The fix
round answered every finding (below); its source change is 55 added and 39 removed lines in ten
files, which the orchestrator read line by line instead of a second review, and its implementer
ran the tier (exit 0, 78 of 78 planted faults caught), `make reference-hand-init` (13 proofs equal
to pinned Lean's node for node, every wrong twin refused by both) and the Init simp comparison
(715 of 787 equal, 0 different) on the fixed head.

## Resolution of the findings

1. Test gap, reduced sides in unifyEqs: fixed, a `s_red` twin and a planted fault that it catches.
2. Test gap, getCtorNumPropFields: fixed, a `Vector.mk` equation checked against pinned Lean, and a fault.
3. Duplicate group grown to three copies: fixed, `slab-from` in `src/lib/slab.fs` (test, profile)
   replaces all three; the group left the duplicates baseline.
4. Documents said 99 where the code gives 93: fixed.
5. The forbidden set of `generalizing` used a semantic dependency where Lean's `collectFVars` is
   syntactic: fixed (`lf-term-has?` on instantiated terms), three new tests, two new faults.
6. A block after "unneeded" in tactic-alts.fs: not a defect (the logger always rethrows); a test pins the 645 answer.
7. Style: `mue-xyk` rewritten without deep shuffles; the general run helpers moved to meta-must.fs.

Open, as plan tasks (plan 9.4.8z22): `n = succ n` (Lean's acyclic step), `cases` on an `Iff`
hypothesis, `Fin.mk` equations, `by-rfl` on `BitVec.cast rfl x = x`; later callers of `slab-from`
(elab-app.fs, simp/congr.fs).

## The review as written (on `502efde3`)

Read-only Opus review of a git archive of 502efde3. Verdict: **may merge after fixes** (2 test gaps, 1 reuse plan row).
Findings: 0 high, 3 medium, 5 low (2 of them style). **No answer differs from pinned Lean.**
## Fidelity: 39 probes of my own (LeanForth on the simp-e Init snapshot vs pinned Lean 4.35.0)
- Equal term, node for node (30):
  - cases on Option (with and without `with`), Prod, Bool, And, Fin, Exists, Decidable; Or with swapped alternatives.
  - Eq with a dependent hypothesis; Nat with a dependent `0 < n` (casesAuxOn); HEq; List.Sublist l [] (noConfusion
    against cons); Nat.lt (whnfD to Nat.le).
  - succ a = succ b; a+2 = b+1 and 3 = n+1 (unequal offsets); succ a = 0; Nat.zero = 1; some x = none;
    some x = some y; x::l = y::l; a::l = []; id (succ a) = succ b.
  - generalizing[ m ] with a dependent k : m = m and with an unneeded m; generalize at[ * ] over 2 hypotheses;
    rw [id]; rw [h].
- Same refusal and text as Lean (5): generalizing[ n ] on the target (648); too many names (208); by-paren with a
  failing second step (96); rw [Nat.succ] (218); assumption after a nested cases (381).
- Not supported yet, never accepted (4):
  - h : n = succ n: 93; Lean closes it by acyclic, which is not ported.
  - cases on h : p <-> q (2 probes): 93 in tl-classed (telescope.fs:155) at the field p -> q. Induction on Iff fails
    the same way, so this predates the branch.
  - Fin.mk a ha = Fin.mk b hb: 93, from lf-defeq! in mug-eq (unify-eq.fs:103).
- Read line by line against Lean's unifyEq?, injectionCore, mkNoConfusion, CtorRecognizer, generalizeTargetsEq,
  evalCasesCore/evalAlts, addImplicitTargets, GeneralizeVars and processId: no missed branch.
## Findings
1. MEDIUM, test gap, unify-eq.fs:195-197 (mue-reduced, Lean's `a' != a || b' != b`): my fault F2 (`and` -> `or`)
   passes prover-a/check.py and test.fs. Fix: add the twin `theorem s_red (a b : Nat) (h : id (Nat.succ a) =
   Nat.succ b) : a = b := by cases h; rfl` (equal on this head) and a fault.
2. MEDIUM, test gap, injection.fs:78-86 (getCtorNumPropFields): my fault F3 (`lf-is-prop! 1 and` -> `drop 0`)
   passes both tests. No test injects a constructor with a Prop field (Fin.mk stops earlier, 93). Fix: a unit test
   of lf-goal-injection-core on a hand-built Fin.mk or Subtype.mk equation that checks n = 1, and a fault.
3. MEDIUM, reuse (blocks by the owner's rule): duplicate group fc8626296052 grows from 2 to 3 copies (unify-eq.fs:99
   mug-at). Its reason calls a slab-window word "a clean-up candidate", but no plan row exists. Fix: add the plan
   row and cite it, or write the word.
4. LOW, docs: unify-eq.fs:13 and :39-40, and tactics/cases.fs:30-32, say the library's refusals are 99. They are 93
   (lf-unported through lf-tac-must), as the acyclic probe shows. Fix: say 93.
5. LOW, read, not probed: generalize-vars.fs:75-78 build the forbidden set with lf-depends-on? (exprDependsOn, which
   also counts an unassigned mvar's context). Lean's collectFVars is syntactic, so with an mvar left in a target's
   type LeanForth can refuse with 648 where Lean generalizes. Fix: use lf-term-has? on the instantiated type there.
6. LOW, read, not probed: tactic-alts.fs:263-265. After tal-unneeded (645) the alternative's block still runs, on no
   goals; Lean's applyAltStx does not run it. The outcome is the same, but later messages can differ. Fix:
   lf-alt-run skips lf-tac-block when tal-case answers false.
## Behaviour changes (brief item 2)
- 99 -> 93 for rw [Nat.add] (check_s2.py, check_showcase.py): pinned Lean gives "Failed to rewrite using equation
  theorems for `Nat.add`" with the eq_def hint (run). S2 has no equation data, so 93 is a cautious refusal. Accept.
- mue-elim-offset? is UnifyEq.lean:84's `getEnv.contains`. The induction reorder (eliminator before generalizeVars)
  is evalInduction's order. Both are Lean's.
- The "unreachable:" entries (ctor-app.fs:182/185, injection.fs:100, meta-tactic/cases.fs:71/77, meta-must.fs:255)
  hold for every export Lean writes. Only a hand-made non-generated C.noConfusion reaches them, and each fails
  closed (lf-reject). Keep them.
## Planted faults (scratch only; each restored and compared with 502efde3)
Caught: F1 no tryToSkip in mue-subst-eq (check.py); F4 tal-reached? always true (test.fs); F5 a positive Int
literal as negSucc (simp-procs/test.fs). Not caught: F2 (finding 1) and F3 (finding 2).
## Reuse (step 3a) and re-entrancy
- Searched runs.fs, meta-must.fs and src/ by name and shape. subst.fs's heqToEq is Subst.lean's, not a copy.
  contradiction's mcd-ctor chain and simprocs' sp-ctor-of now use lf-ctor-app? and lf-match-ctor-app?.
- check-duplicates.py: 185 groups, none new or grown beyond the baseline. check-lib-callers.py: pass. Group
  6202e2e4464c (a 7-token frame idiom) is acceptable as recorded.
- New state is only context-slab frames; load time adds error rows and tactic registrations. No new VARIABLE or VALUE.
## Forth style
forth-metrics --words 10, 20 changed files: 1164 words (82% of 1-2 lines, none over 5); no missing stack comments;
73 deep shuffles, 232 return-stack ops, 1 line over 90 chars. Baseline change: only the new tactics/cases.fs entry.
- S1, LOW: unify-eq.fs:175-178 (mue-lt, mue-xyk) take 4 items and use three `2 pick`s. Factoring:
  `: mue-raise ( x k m -- x' m ) dup >r - ?dup if mue-plus then r> ;  \ mkAdd x (k - m) unless 0`
  `: mue-xyk ( xa ka xb kb -- x y k ) 2 pick over min mue-raise swap >r mue-raise r> swap ;`
- S2, LOW: general run helpers sit in modules: rewrite.fs:136 trw-copy and elim.fs:291-293 lf-instantiate-run.
  Move them to meta-must.fs beside lf-run+.
## What I ran (at most 2 jobs; nothing after 21:15)
- 39 probes with gforth-fast on simp-e (elab-dump "cli-dump" check), pinned Lean on 4 twin files.
- prover-a check.py (13 s) and test.fs (3 min 42 s), clean and under the faults; simp-procs/test.fs under F5.
- forth-metrics, check-duplicates.py, check-lib-callers.py; a stored-backtrace trace in the scratch copy.
- Not run: the tier, make test, the Init harnesses, cover-changed, Gforth 0.7.3. Tokens: about 150k.
This AI review does not replace the owner's human review.
