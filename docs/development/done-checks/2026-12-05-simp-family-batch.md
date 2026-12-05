# Done check: the simp family batch (plan 9.4.8z19), 2026-12-05

Independent done checker (Sonnet), main a2881d1a. Its report follows in full, then the
coordinator's resolution.

## Report

MIXED (claims 1-7: works end to end on the fixture slices; the wording over-promises in places listed below. I did not judge the CI, review and coverage parts of "done")

Setup. Main a2881d1a, `ulimit -u 500`, nice 10, `make JOBS=2`, no agents. I wrote nothing in tracked files. My scratch files are in the checker's scratch folder: c1..c6 (LeanForth text), l_*.lean and lr_*.lean (Lean twins), split/ (one theorem per file, so the first refusal does not hide the rest), run.py.
Command shape: `bin/leanforth check --env tests/front/{simp,eqns}-slice.ndjson --elab-data tests/front/{simp,eqns}-slice.elab.ndjson FILE`. Pinned Lean: `.tools/elan/toolchains/leanprover--lean4---v4.35.0/bin/lean FILE`.
Input form: LeanForth text for all claims. Every LeanForth acceptance below was also accepted by Lean on the twin. Where the twin is simp_rw, Lean has no such tactic, so the twin carries the copied simp_rw prelude from tests/front/tactics/simp-rw/simp-rw.lean, which that file says is Mathlib's definition.
The LeanForth word is "accepted: ... axioms propext" for the theorem, and the kernel re-checks the term the front end builds.

Claim 1. A user can write by-simp / by-simp[ ] / by-simp-only[ ] with `<-`, `-' NAME`, `'*`, a side-condition rule and `simp [f]`, and `bin/leanforth check` accepts them with the kernel checking the term.
Stage: works end to end for the forms below. Narrower than the wording for `by-simp[ ]` with a side condition and with `simp [f]` (see gaps).
- Accepted by both (exit 0 / Lean exit 0): c1_rev (`by-simp[ ' h <- ]`), c1_only (`by-simp-only[ ' Nat.zero_add ' h ]`), c1_erase (`by-simp[ -' Nat.zero_add ' h ]`), c1_star (`by-simp-only[ '* ]`), c1_side2 (`by-simp-only[ ' Nat.sub_add_cancel ' h ]`, side condition b ≤ a), c1_plain (`by-simp`), c1_cond (`by-simp[ ' r ' hp ]` with r : p → q, side condition p; Lean `simp [r, hp]` exit 0).
- Wrong theorem c1_bad (a = b gives a + 1 = b): LeanForth exit 4 "error 89 unsolved goals"; Lean exit 1 "unsolved goals ⊢ b + 1 = b".
- `simp [f]` in bracket form: c2_p1 `by-simp[ ' Nat.pred ]` on pred (succ n) = n accepted (exit 0, Lean 0), and `by-simp-only[ ' Nat.pred ]` on pred(succ(succ n)) accepted (c2_p2, Lean 0). `simp only [Nat.add]` on c2_lib2 was accepted (see claim 2 run).
Gaps (LeanForth refuses with error 99, exit 2; Lean accepts):
- c1_side: `by-simp[ ' Nat.sub_add_cancel ' h ]` on a - b + b + 0 = a, and c1_side3 on a - b + b = a, both 99.
- c2_lib3: `by-simp[ ' Nat.pred ]` on pred(succ(succ n)) = succ n is 99.
- c2_p3: `by-simp[ ' Nat.add ]` on Nat.add n (succ m) = succ (Nat.add n m) is 99.
- Docs D.12 (about lines 3500-3510) and tests/front/tactics/simp-disch/u-default-set.lf name the side-condition 99. They do not say that `simp [f]` with the default set (by-simp[ ' f ]) also answers 99 on goals like c2_lib3.
- The `simp [f]` documentation line "a definition to unfold: 99" is the only hint.

Claim 2. A user can write `' f by-unfold` and `by-unfold[ ' f ' g ]`, with `at[ h ]`.
Stage: works end to end (eqns slice).
- Accepted by both: c2_a (`by-unfold[ ' quad2 ' dbl2 ]` then by-rfl), c2_b (`' quad2 by-unfold at[ k ]`), c2_c (`' dbl2 by-unfold at[ k ]`), c2_lib (`' Int.natAbs by-unfold`, a recursive library definition), c2_lib2 (Nat.add).
- Wrong theorem c2_bad (dbl2 n = n + n + n): LeanForth exit 4 "error 97 Tactic `rfl` failed"; Lean exit 1 "Tactic `rfl` failed".
- Scope: the library definitions I could try here are those whose names are in the eqns slice (Nat.add, Nat.pred, Int.natAbs, bne, List.merge); I tried the first three.

Claim 3. A user can write by-simpa in six spellings (including `e by-simpa-using`).
Stage: works end to end (simp slice).
- Accepted by both: c3_plain (`by-simpa`), c3_rules (`by-simpa[ ' r ]`), c3_only (`by-simpa-only[ ' and_true ]`), c3_using (`' h by-simpa-using`), c3_using_rules (`' h by-simpa-using[ ' r ]`), c3_only_using (`' h by-simpa-only-using[ ' Nat.add_zero ]`).
- Wrong theorem c3_bad (h : p, goal q): LeanForth exit 4 "error 517 Type mismatch: After simplification, term"; Lean exit 1 "Type mismatch: After simplification, term h".
- Init harness (claim 7) shows simpa 0 of 26 Init one-liners accepted. So "works" is for hand-written text on the slice, not for Init's own simpa proofs.

Claim 4. A user can write by-simp-rw[ ' r1 ' r2 <- ] with `at[ h ]`.
Stage: works end to end.
- Accepted by both: c4_fwd (`by-simp-rw[ ' h1 ' h2 ]`), c4_rev (`by-simp-rw[ ' h <- ]`), c4_at (`by-simp-rw[ ' h1 ' h2 ] at[ h ]`), c4_binder (`by-simp-rw[ ' Nat.zero_add ]` under a ∀).
- Wrong theorem c4_bad (rule that does not fire): LeanForth exit 4 "error 500 `simp` made no progress"; Lean exit 1 "`simp` made no progress".
- Wording: simp_rw is Mathlib's tactic, not Lean's. D.16 says so at its start. The first mention of by-simp-rw in the plan row and in the table at LANGUAGE_REFERENCE.md:2273 does not.

Claim 5. A user can write by-dsimp, by-dsimp[ ], by-dsimp-only[ ] with `at[ ]`.
Stage: works end to end only for by-dsimp-only[ ] and for by-dsimp on a hypothesis whose type contains a literal sum. Plain by-dsimp and by-dsimp[ ] on Nat equations answer 99 in the fixture.
- Accepted by both: c5_only (`by-dsimp-only[ ' Nat.add_zero ]`), c5_both (`by-dsimp-only[ ' Nat.add_zero ] at[ h |- ]`), c5_proj (`by-dsimp-only[ ]` on Prod.snd (a, b) = b), c5_fin (`by-dsimp at[ x ]` with x : Fin (4+3); Lean exit 0 with a linter warning).
- Wrong theorem c5_bad (`by-dsimp-only[ ]` with nothing to change): LeanForth exit 4 "error 514 `dsimp` made no progress"; Lean exit 1 "`dsimp` made no progress".
- 99 where Lean accepts: c5_default_at (`by-dsimp at[ h ]`), c5_brackets (`by-dsimp[ ' Nat.add_zero ]`), c5_plain (`by-dsimp`), c5_lit (`by-dsimp` on 4 + 3 = 7), c5_lit2. The cause is documented at D.17 (about lines 4198-4213): the fixture slice lacks default-set lemmas for `=`. The doc names `by-dsimp at[ x ]` with Fin (2+3) and `h : a = 2 + 3` as examples, but says nothing about plain `by-dsimp` on a Nat equation.
- On Init, by-dsimp, by-dsimp[ ] and the dsimp-only forms are not counted in the 348/787 (shapes bare/brackets/simpa/simp_all only), so I have no Init evidence for dsimp.

Claim 6. A user can write by-simp-all, by-simp-all[ ], by-simp-all-only[ ].
Stage: works end to end.
- Accepted by both: c6_only (`by-simp-all-only[ ]`, a = b, b = c), c6_plain (`by-simp-all`), c6_only_rules (`by-simp-all-only[ ' Nat.add_zero ]`).
- c6_rules (`by-simp-all[ ' Nat.add_zero ]` with h : a + 0 = b, goal b = a): LeanForth 99, Lean accepts. This is the default-set simp_all with a rule on the slice. D.18 says a case of the default set can answer 99, but gives no such example.
- Wrong theorem c6_bad (a = b, goal a + 1 = b): LeanForth exit 4 "error 89 unsolved goals"; Lean exit 1 "unsolved goals".
- Documented not supported: simp_all's contextual rules (an arrow between propositions) answer 99.

Documentation commands, run as written from the repository root:
- D.12 simp-unfold/simp-unfold.lf: exit 0, accepted 657.
- D.12 simp-disch/disch.lf: exit 0, accepted 2035.
- D.14 unfold/unfold.lf: exit 0, accepted 662; `uf_target: accepted; axioms: none` matches the doc.
- D.15 simpa/simpa.lf: exit 0; `sa_and_true: accepted; axioms: propext` matches.
- D.16 simp-rw/simp-rw.lf: exit 0; `sr_order: accepted; axioms: none` matches.
- D.17 dsimp/dsimp.lf: exit 0; `ds_at: accepted; axioms: none` matches.
- D.18 simp-all/simp-all.lf: exit 0; `sa_late: accepted; axioms: propext` matches.
- I also ran simp-5/simp-5.lf and simp-4/brackets.lf: exit 0.
Each file ends with "accepted: N; axioms: propext, Classical.choice, Quot.sound (allowlisted); none NOT PROVED". N is the count of declarations in the snapshot, not the file's theorems.

Claim 7. `make reference-simp-init` reports 348 of 787 with SIMP_INIT_EQNS=1, and 265 plain, 0 different.
Stage: works end to end for the EQNS run. The plain run is not run, because the instruction was to run the EQNS one once.
Command: `SIMP_INIT_EQNS=1 nice -n 10 make reference-simp-init JOBS=2 INIT_EXPORT=(machine-local work folder)/init-eqns.ndjson INIT_SNAPSHOT=(machine-local work folder)/init-2.lfsn`.
It took about 10 minutes and exited 0. Output: "348 of 787 accepted with terms equal to pinned Lean's re-run node for node (L = 783); 709 written, 78 cannot be written".
- Shapes: bare 64 of 190, brackets 188 of 450, simpa 0 of 26 (4 written, 4 not supported), simp_all 96 of 121.
- "0 accepted with a different term; 0 with a different helper theorem (112 helpers equal); 0 accepted where Lean's re-run fails"; "0 accepted with a statement LeanForth elaborates differently; 0 not accepted by the kernel".
- The snapshot init-2.lfsn is dated Dec 3. The simp front end is not baked into it, only Init's declarations. Here 348 of 787 is 44% of Init's one-line simp proofs; 439 are not accepted (mostly "not supported yet").

Wording to correct (nothing here is stated as "proved by LeanForth" outright):
1. The plan row 9.4.8z19 and LANGUAGE_REFERENCE.md D.10-D.18 use "proved by `by-simp-only[ ... ]`" in the LeanForth rows of the three-form tables (for example near lines 3530 and 3650). Better: "checked by LeanForth's kernel after `by-simp-only[ ... ]`".
2. The LeanForth text proof is checked by the kernel, but the tactic search is not what Lean ran. Say "term built by LeanForth's tactic, re-checked by LeanForth's kernel; equal to Lean's term on the tested cases".
3. The plan row and the table at LANGUAGE_REFERENCE.md:2271 present `by-simp[ ]` with a side condition and `simp [f]` as working. State that with the default set a side condition such as b ≤ a (c1_side) and some `simp [f]` goals (c2_lib3, c2_p3) answer 99. Today only `by-simp-only[ ]` and Prop-hypothesis side conditions (c1_cond) work there. Add this to D.12 near lines 3500-3510 and 3557-3580.
4. The plan row says 348 of 787 accepted: add "simpa 0 of 26 accepted, dsimp and unfold not in the count, and the other 439 'not supported yet' or 'cannot be written'".
5. Plain by-dsimp, by-dsimp[ ] and by-simp-all[ ] with the default set answer 99 on the slice for ordinary Nat equations. Add one line to D.17 and D.18 naming that limit.
6. The progress entries (PROJECT_PROGRESS.md lines 32-34) say "no done check yet"; update them after this report.

Not checked: CI jobs, the Forth review log, coverage classes; the plain reference-simp-init run (265 plain).

## Coordinator's resolution (2026-12-05)

Verdict taken as given: MIXED - every claim works end to end on the fixture slices, with
wording to tighten. Plan row 9.4.8z19 is therefore recorded as "works end to end", not Done.

- Items 3 and 5 (limits not named): fixed in the same commit - D.12, D.17 and D.18 of
  `docs/user/LANGUAGE_REFERENCE.md` now name the checker's refused cases (`by-simp[ ]` with a
  side condition or a definition on the slices, plain `by-dsimp` and `by-dsimp[ ]` on a Nat
  equation, `by-simp-all[ ' Nat.add_zero ]`).
- Item 4: the plan row already gives simpa 0 of 26; it now also says dsimp and unfold are not
  in the count.
- Item 6: the progress entry is updated in the same commit.
- Items 1 and 2 ("proved by `by-simp-only[ .. ]`" in the three-form tables): not changed here.
  The phrase names the tactic text that closes the statement and is used the same way in every
  tactic section since batch 1 (24 places); the term such text builds is checked by LeanForth's
  kernel. The owner decided on 2026-12-05 to keep the phrase (`docs/project/OWNER_DECISIONS.md`, "Wording, converters and clean-up").
- Not checked by the done checker and not claimed: the plain harness run (265; the fix round
  ran it on 2026-12-05), CI, the review log, coverage classes (the tiers and reviews record them).
- What Done still needs: Init evidence for `simpa` (0 of 26 today:
  22 cannot be written) and for `dsimp` and `unfold` (not counted); hand-translated proofs
  (plan 9.4.8z20).
