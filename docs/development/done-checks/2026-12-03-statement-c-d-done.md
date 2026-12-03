# Done check: statement language, slices C and D with leftovers (2026-12-03)

Independent done checker (Sonnet), on main a0b310b8, plan row 9.4.8z18. Its report follows unchanged.

**Coordinator's resolution (2026-12-03, 15:33):** verdict DONE on behaviour. Gap 1: LANGUAGE_REFERENCE.md's ascription section now says that a wrong `rfl` proof such as `1 Nat : 2 =` is answered 131, not supported yet (exit 2), where Lean rejects it; gap 2: the plan row now says 106 of the 587 written statements are accepted with Lean's term and the other 481 are not accepted; gap 3 follows from gap 1 (the missing coercion step, plan FE4, answers before a rejection can); gap 4: the Forth review with its re-check ([2026-12-03-statement-c-d.md](../forth-reviews/2026-12-03-statement-c-d.md)), the tier (exit 0 on tree d4dc445d) and the push's local CI (a0b310b8, exit 0) are recorded, so the row is set to Done; gap 5 stays as plan 9.4.8z17.

---

DONE (statement claims 1-5 and the reference-simp-init numbers). One caveat on scope: 106 of 587 is a narrow slice, and a wrong `rfl` answers exit 2, not exit 1 (details under Gaps). Stage reached: works end to end for the statements and proofs I wrote. I did not check the Forth review, the tier or CI, so the plan row's "done" is not established by this check.

Setup: fresh shell at /home/peter/code/LeanForth, `ulimit -u 500`, `nice -n 10`, CPU mode day. Scratch files are in .claude/work/done-cd/. Lean twins were run with the pinned lean 4.35.0. Exit codes below are bin/leanforth's. Ascription runs used `--env tests/front/s2-slice.ndjson --elab-data tests/front/s2-slice.elab.ndjson`. Instance, by-cases and `max`/`imax` runs used the decide-slice pair, except `u.lf`, which used the s2-slice pair.

(1) A user can write a type ascription `e T :` in a .lf statement and have `bin/leanforth check` accept it.
- My a.lf has `7 Nat : 7 =` and `Nat explicit: k  k Nat : k =`. Exit 0, both accepted, axioms none.
- Lean twin `(7 : Nat) = 7` and `(k : Nat) = k`: accepted.
- Wrong: `1 Nat : 2 =` := rfl gives exit 2 (error 131, "a coercion (plan FE4)"). Lean rejects it. The same happens for plain `1 2 =` := rfl, which is documented at LANGUAGE_REFERENCE.md:908.
- Wrong: `1 True : 1 =` gives exit 4, error 127 (a numeral where a proposition is expected). It matches Lean's wording.
- Wrong: `0 Nat Nat -> : 0 =` gives exit 2, error 133 (implicit lambda).

(2) A user can write string literals `s" text"`.
- a.lf has `s" hello world"` twice and `s" q" String : s" q" =`. Exit 0, both accepted. Lean twins accepted.
- Wrong: `s" ab" s" ac" =` := rfl gives exit 2 (131). Lean rejects with "Not a definitional equality".
- Documented limits behave as written: unclosed string `s" abc =` gives exit 2, error 525. A backslash `s" a\nb"` gives exit 2, error 526.

(3) A user can use `_` and numerals as operands of a level `max`/`imax` before Sort/Type.
- u.lf has `2 _ max Sort`, `_ 0 imax Type` and `1 3 max Sort`, each used as a binder type. Exit 0, all accepted, axioms none.
- Lean twins `Sort (max 2 _)`, `Type (imax _ 0)` and `Sort (max 1 3)`: accepted.
- Wrong: `2 _ max` with no Sort or Type after it, used as a binder type, gives exit 4, error 1 (unknown name). This is documented in the repo's w-max-holes.lf.

(4) A user can write theorems with class-typed parameters or hypotheses that instance search uses.
- i.lf has `Prop explicit: p  p Decidable instance: d` and `q Decidable explicit: d`, each with `decide p = decide p` := rfl. Exit 0, accepted. Lean twins accepted.
- Wrong: `decide p = decide p` with no instance gives exit 4, error 125 (failed to synthesize). Lean gives the same refusal.
- "Newest local first, before global instances": my_bc1 has a local `Decidable p` and `by-cases: h`. LeanForth reports axioms none, and Lean reports "does not depend on any axioms". The local instance wins over Classical.propDecidable.

(5) A user can use `by-cases:` with and without a Decidable instance.
- Decidable: `a b ≤ by-cases: h` on Nat gives axioms none. Lean agrees.
- No instance: `p q ∨ by-cases: h` gives exit 0 with axioms propext, Classical.choice, Quot.sound. Lean `#print axioms` agrees.
- Whole file i.lf: exit 0, "accepted: 1295; axioms: propext, Classical.choice, Quot.sound (allowlisted); none NOT PROVED".
- Documented limits: `p q → by-cases:` gives exit 2, error 93. Lean accepts this goal, so it is a gap, but a documented one. `a by-cases:` with `a : Nat` gives exit 2, error 99. LANGUAGE_REFERENCE.md says p no proposition answers 99 and the exit is 2, not a rejection.

Term agreement with Lean: I ran the repo's own checkers.
- `python3 tests/front/tactics/{ascription,local-instances,batch-c,universes}/check.py`, with GFORTH and LEAN exported. All four exit 0.
- Each prints "terms equal pinned Lean's node for node".
- Counts, accepted files / wrong twins / not-supported: ascription 2/1/4, local-instances 3/2/3, batch-c 9/9/4, universes 6/7/4.
- Without GFORTH set, these scripts fail with "gforth: command not found". bin/leanforth itself finds `.tools`. Hand-written files with node-for-node comparison to Lean were not done; my own files were compared by verdict only.

`make reference-simp-init JOBS=2 INIT_EXPORT=.claude/work/IM/init.ndjson INIT_SNAPSHOT=.claude/work/parallel-init/init-1.lfsn`: exit 0, about 3 minutes.
- Output line 4: "106 of 640 accepted with terms equal to pinned Lean's re-run node for node ... 587 written, 53 cannot be written".
- Also "0 accepted with a different term; 0 accepted where Lean's re-run fails"; "0 ... elaborates differently (a BUG); 0 not accepted by the kernel".
- This matches the claim: 587 written, 106 equal, 0 different.

Gaps and wording:
1. Most wrong theorems whose only fault is a failed `rfl` are not rejected. They give exit 2 "unsupported (131, coercion)", not exit 1 or 4. That matches existing documentation (LANGUAGE_REFERENCE.md:908, 1168), but the user-facing sentence "refused as Lean refuses them" (lines 1161-1171) covers only 127 and 130. Suggested wording at line 1168: "a wrong proof such as `1 Nat : 2 =` := rfl is answered 131, unsupported (exit 2), not rejected; Lean rejects it."
2. Plan row 9.4.8z18 (PLAN_DRAFT.md:857) says "587 of 640 statements written, 106 accepted". It should say 106 of the 587 written statements are compared, and the other 481 are neither accepted nor compared. Read literally, "accepted" suggests wider coverage than the 106 node-for-node equal terms.
3. Exit-code wording: 125 and 127 give exit 4 (invalid text), which matches the claim. No check of mine reached exit 1, because no wrong theorem got that far (131 is raised first).
4. Plan row 9.4.8z18 still reads "done check pending". This report would update it only to "works end to end for the claims above". "Done" additionally needs the logged Forth review, the tier and CI evidence. I did not verify those.
5. 9.4.8z17 (d) to (g) and (i) to (k) remain "not started", as the row says. (i), by-cases on `p → q`, is one of the documented limits above.
