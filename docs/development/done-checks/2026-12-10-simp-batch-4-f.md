# Done check: simp batch 4, task F (plan 9.4.8z19), 2026-12-10

Independent done checker (Sonnet), on main 363fb3f4 (code 1f262a7d). The report follows as delivered.

MIXED (stage: works end to end for the harness numbers and for `a ∈ l`; the GetElem? and monad-function parts of the claim were not shown by me; DONE for the stated scope only if its open item is accepted).

Commands (fresh shell, repo root, ulimit -u 500, nice -n 10, no tracked file changed; scratch only in /tmp/claude-1000/s/802049767039/scratchpad/done-b4f/):

(1) Harness logs, read only, I did not re-run the harness.
- .claude/work/simp-b4f-harness.log (the equation-data run): line 5 reads "569 of 787 accepted with terms equal to pinned Lean's re-run node for node ... 727 written, 60 cannot be written". It also shows "0 accepted with a different term; 0 with a different helper theorem (200 helpers equal) ; 0 accepted where Lean's re-run fails" and ends "exit 0".
- .claude/work/simp-b4f-harness-default.log: line 4 reads 461 of 787, the same zero-different lines (163 helpers equal), "exit 0".
- Both match the claim (569, 461, 0 different). The "was 546 / 438" figures come from the earlier batch's row, not from these logs.
- I did not check the "17 local-function heads stay refused" figure against the log. It rests on the plan row and the review.

(2) My own cases. Snapshot .claude/work/simp-d/init-2.lfsn with --elab-data .claude/work/simp-d/init-eqns.elab.ndjson, run as check_simp_init.py runs them: `gforth-fast src/main.fs tests/front/elab-dump.fs -e "cli-dump-kinds (bye)" check --snapshot ... --elab-data ... FILE.lf`.
- The Dec 10 snapshot .claude/work/parallel-init/init-1.lfsn with that data was refused, exit 4: "elaboration data of another export".
- The data is from 2026-12-03, not regenerated for 1f262a7d. I did not regenerate it, because init-data.sh is a heavy run during the push.
- t_mem: `(a + 0 ∈ l) ↔ (a ∈ l)` over List Nat, written as `l a 0 + Membership.mem  l a Membership.mem Iff`, by-simp. LeanForth accepted it (exit 0). The kernel-bound type and value were dumped, with `of_eq_true` over Membership.mem. Pinned Lean accepts the twin `theorem ... := by simp`.
- t_wrong: `(a + 1 ∈ l) ↔ (a ∈ l)`, by-simp. LeanForth stopped with error 500 "`simp` made no progress" (exit 4). Pinned Lean's twin gives "`simp` made no progress" (exit 1). The verdicts agree.
- t_get: `l[i + 0]? = l[i]?` over List Nat (GetElem?.getElem?), by-simp. LeanForth answered error 99, "not supported yet: this case of the tactic" (exit 2). Pinned Lean accepts the twin.
  - This is the claimed gained shape, but I could not show it, so GetElem? is not confirmed by me.
  - The data is old, so this may be an artifact of the 12-03 data and not a real gap. I cannot tell which.
- Monad function (`Nat.succ <$> some (a + 0) = some a.succ`): my LeanForth text did not elaborate, error 131 "a coercion (plan FE4)". My own text was probably at fault. The pinned Lean twin ran with no error. I made one more attempt with GetElem!.getElem!, but the word is unknown (error 1). So no monad or Coeffs.ofList case was tested.
- Net: one gained shape (`a ∈ l`) works end to end with Lean agreement and a wrong twin refused in the same way as Lean. The other shapes are unshown. I did not test Coeffs.ofList.

(3) Review record and quality check.
- docs/development/forth-reviews/2026-12-10-simp-batch-4-f.md exists. Its range is 8db06fdd..98a0f935 and its verdict is "may merge AFTER FIXES (B1, M1)". It records 23 getFunInfo heads against pinned Lean: 21 equal, 2 refused, 0 different.
- LOG.md line 194 covers 8db06fdd..1b80b341, with the fixes and the re-check (R1, R2 fixed). The re-check section is in the log row. I did not read its full text.
- `python3 -I scripts/check-forth-quality.py`: exit 0, "ratchet holds; review log covers Forth changes since 3ac0558".
- git status showed no tracked changes made by me.

(4) Wording.
- The plan row (docs/project/PLAN_DRAFT.md:858, the tail of the row) says "done check pending for batch 4 task F". It already lists the open items: no `.lf` twins for the gained goals, local-function heads, `Nat.lt_irrefl`-like heads, and the baseline of `fun-info.fs` not re-measured. That is honest, and it never says "LeanForth proved".
- The task description's phrase "now rewrites under `a ∈ l`, `GetElem?` lookups, `Coeffs.ofList` and monad functions" is stronger than the evidence. Only the harness count backs it. The review's probes were getFunInfo field comparisons, not rewrites. My own probes confirmed `a ∈ l` only.
- Corrected wording: "getFunInfo's facts are exact for 21 of 23 probed heads; the Init harness gains 23 goals (569 of 787, 461 without the equation data), 0 different. `simp` rewriting under `a ∈ l` is confirmed on one `.lf` case against pinned Lean. `.lf` cases for `GetElem?`, `Coeffs.ofList` and monad functions are still to be written."
- The plan row does not say that 17 `sc-kinds?` goals are all local-function heads. I did not verify that claim.

Not checked: the harness re-run; the 17 refused heads; `GetElem?`, `Coeffs.ofList` and monad `.lf` rewrites; the coverage baseline of `fun-info.fs`; the full review text of the re-check.
