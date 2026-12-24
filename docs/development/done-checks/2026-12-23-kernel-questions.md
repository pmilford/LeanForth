MIXED

# Done check: the survey gaps joined onto int-axioms (head 1e0dc2ef9 = tree of ea7f72ff8; main d679e059), 2026-12-23

Independent checker. Own `git archive` of the head in `int/done-survey-gaps/tree`, own seeds (`done-survey-gaps/seeds`, SHA-256
equal to SEED.md), own case files in `done-survey-gaps/cases`, pinned Lean 4.35.0, gforth-fast. The worktree was not written to.
`lf` = `tree/bin/leanforth elab --seeds SEEDS --lean-path $TOOLCHAIN/lib/lean F.lean` (`run.sh` also runs pinned `lean F.lean`).

## 1. The two points of done-axioms.md: "A user can read on `elab`'s text line which allowed axioms a NOT PROVED theorem rests on, and is told truly what a run without memory for the list leaves."
**Holds. Stage: works end to end** (memory case: planted fault only).
- `lf c1.lean`, status 0: `both: accepted; NOT PROVED: depends on myA; also on Classical.choice, propext, Quot.sound; uses 133 ...`.
  ELAB.md:80 says the same.
- Copy `fault/` (lf-env-axiom-deps returns full from the ninth call; `runfault.sh`), status 3, text: the two lines printed stay, then
  `error: no memory left to list the axioms; nothing of the file counts`. `--json`: lines stay, `"accepted":0`, `"status":3`.
  ELAB.md:371 says this. No "nothing of the file is reported" left in docs/user or src/cli.

## 2. "A user can run `elab` on a file that asks the kernel questions and gets Lean's answers; what LeanForth cannot answer the same way is noted and the status is 2, never a silent other answer; no question makes a declaration count."
**Does not hold as worded. The last part holds.**
- **Silent other answer, status 0, no note** (`q12.lean`): `Kernel.check` of `Nat.succ "a"`, code matches `.error (.appTypeMismatch ..)`
  and defines `sawMismatch` from it. Pinned Lean: `theorem mismatchNotSeen : sawMismatch = false` **rejected**, status 1.
  `lf`: `mismatchNotSeen: accepted`, `accepted: 6 declarations ... refused: 0`, **status 0**, no `Lean.Kernel` line.
  `q2.lean` (status 0, no note): appTypeMismatch, funExpected, typeExpected, letTypeMismatch, invalidProj all come back `.other`
  (letTypeMismatch as "declaration type mismatch"); unknownConstant is right. The message loses Lean's terms (`q6`).
- **Binder info is lost, status 0** (`q3`, `q9`): `id`'s type is `forall {α : Sort.{u}}, α -> α` in Lean, `forall (x : Sort.{u}), x -> x`
  here; `bindingInfo!` reads default, not implicit. A note is printed, but it names only the names, and `q9` accepts
  `sawImplicit = false`, which Lean rejects.
- Fix: note a refusal whose Lean exception carries terms (status 2), or build those exceptions; same choice for a lost binder info.
  TrapezoidalRule prints no `Lean.Kernel` line, so a stricter status does not touch it.
- Held (all against pinned Lean): `sg/kw.lean` (the old wrong answer) same output, status 0; `q10` 58 answers of check/whnf equal but for
  binders, the one `@&` mdata difference noted, status 2; `q1` isDefEq and local variables equal; `q6` level and expression
  metavariables and an empty environment noted, status 2; `q4` an environment older than a declaration: unknownConstant as Lean,
  whnf/isDefEq noted, status 2; `q11` one name declared twice: same answers as Lean, status 0; `q8` 35 `dbgToString` texts identical.
- No acceptance by a question (`q5`): false theorems added with `debug.skipKernelTC` after questions about their proof, one named as the
  question's own number: both `rejected`, status 1 (pinned Lean: status 0).

## 3. "`elab --compare` on TrapezoidalRule.lean ends with status 0, 51 of 51 equal, and on Stieltjes.lean with status 0, 170 of 170."
**TrapezoidalRule: holds, works end to end. Stieltjes: not run by the checker.**
- `mathlib.sh .../TrapezoidalRule.lean`, status 0: `the file's constants are all Lean's`, `equal: 51; ... different: 0`,
  `accepted: 14 declarations and 37 more ...; refused: 0`, 38,665 imported constants; 21 min wall, 19 min CPU, load 13 to 19.
- Stieltjes: started, then stopped on the caller's instruction; no result. The writer's `sg/stieltjes2.*` says status 0, 170 (not evidence).

## 4. "The plan rows and pages that the branch changes say what is true, no more."
**Not quite. Wrong or stale:**
- docs/user/ELAB.md:214-215. Write: "A term in an answer equals Lean's but for what the kernel does not keep: every binder is named `x`
  and is explicit. Where Lean refuses a term with an error that carries terms (application type mismatch, function expected, type
  expected, let type mismatch, invalid projection), LeanForth gives `Kernel.Exception.other` with Lean's heading only. Neither changes
  the status, so code that looks at these can act otherwise than in Lean and the file can end with status 0."
- src/cli/elab.fs:522 (and ELAB.md:218): "... equals Lean's, but its binders are named x and are explicit".
- docs/development/BRIDGE.md:191 and src/bridge/ask.fs:11: "Lean's exception" holds only for those without terms (unknownConstant
  seen); write "else `other` with Lean's heading".
- docs/project/PROJECT_PROGRESS.md:36: "approved by the owner but for two points added since, which he is asked; full tests open" is
  stale (OWNER_DECISIONS.md: answered 2026-12-23). Write: "approved by the owner (the two later points on 2026-12-23); full tests clean
  on 51192874, open on the joined head".
- docs/project/PLAN_DRAFT.md:898 (9.4.9zj): "the independent review of the exact change and the done check are due" is stale
  (LOG.md:271-273; the last fixes, 956dd349, were not read again). Add to "Open limits": refusals with terms come back `.other` and
  binder info is lost, both with status 0 (this check).
- Read and agreeing: 9.4.9zh (g4 log: make tier exit 0, head 51192874), 9.4.9zj's Trapezoidal figures against sg/trapezoidal2 and the
  521 dbgToString expressions against the fixtures.

## Seen beside the claims
- The shared seeds were destroyed at 13:44:50 (30 bytes each) and restored by the caller at 13:53; the checker's first run was void and
  repeated. All runs above that count used the checker's own seeds.
- Full tests on this head: `int/g5/tier-final.log` running (about 35 ok lines, no failure at 15:27); not finished. Its pre-tier log ends
  FAILED on "verdict version", run before 1e0dc2ef9; `scripts/check-verdict-version.py --base main` now exits 0.
- Rule broken by the checker: two `find` runs from the repository root for `*.seed` walked into `.tools` (read only; both ended).

## Not run
Suites, coverage, CI, planted faults other than the one above, Gforth 0.7.3, a question in a `module` file made by me, Stieltjes,
`ShareCommon.State.shareCommon`, `run --missing` (9.4.9zm), 9.4.9zs, the Physlib figures, OWNER_DECISIONS' record of what was said
or tried with `convert`, the question cost figure (1.1 ms) and the 65/79 answer counts.

## Answer (the coordinator, 2026-12-23)

- **Claim 2, a refusal given as Lean's own:** fixed on tr-survey-gaps. A refusal by the kernel itself (`Kernel.Exception.other` with the heading, where Lean's has terms) is told in the report
  and the status is 2. `q12.lean` without its theorem is the corpus case `kernel-refuses`; planted fault `question-refusal-untold`. Reading the terms back is in row 9.4.9zj.
  The review of that fix found two more of the kind before the kernel runs, a term with two faults and a local whose type lacks a variable: both are told too (cases `kernel-two-faults`, `tests/bridge/ask.fs`).
- **Binder names and infos:** the line and ELAB.md now name both; the status stays, as Lean's `==` finds the answers equal. Keeping them is in row 9.4.9zj.
- **Claim 4:** the sentences are corrected.

# The last check of the same day, head af0c9d70b: MIXED for one sentence

(The second check, on 2d06a9411, found two silent differences, metadata around a constant's parameter and around a local variable; the
review [2026-12-23-survey-gaps-mdata.md](../forth-reviews/2026-12-23-survey-gaps-mdata.md) that followed found four more. This check is of the code with the fixes.)

Claims 1, 3 and 4 hold. No silent other answer found. Not CLEAN for one sentence of claim 2 (ELAB.md:245), which says more than is true.

Own `git archive af0c9d70b` (`int/done-survey-gaps/tree3`), own seeds (`done-survey-gaps/seeds`, SHA-256 equal to SEED.md of this head),
cases and outputs in `done-survey-gaps/cases3` (`F.lean`, `F.lean.out` pinned Lean 4.35.0, `F.lf.out` elab; runner `run3.sh F.lean`,
which runs `bin/leanforth elab --seeds ... --lean-path ... F.lean`). One job at a time, nice -n 10, ulimit -u 1200, load 8 to 16.
No worktree written to, no suite run, nothing committed, nothing of mine still running.

### 1. "A user can run `elab` on a file that asks the kernel questions; where LeanForth's answer is, or can be, another than Lean's the report says so and the status is 2 (binder names and kinds: a line, status unchanged; ELAB.md names what stays untold); no question makes a declaration count."
**Holds. Stage: works end to end.**
- `n10`, `n12` (my two findings): status 2 with `... its answer or its error can be another than Lean's: the run may differ`.
- Reviewer's `s1` (check of a field and of a fun's variable), `a1` (stopped beta), `s2` (`have`): status 2 with that line.
- `s2` and `n10`, `n12`: the theorem that pinned Lean rejects is still `accepted` under status 2, as after any told difference.
- `e1` (error of `addDeclCore`, caught): status 0, the theorem on it accepted, Lean rejects it. A stated exception (ELAB.md:247).
- `a4`: Lean lists 8 unfolded names, LeanForth `[]`, status 0. Stated exception.
- Earlier q and n cases, statuses: q1 2, q2 2, q3 0, q4 2, q5 1, q6 2, q8 0, q9 2, q10 2, q11 0, q12 2, kw 0, n1 0, n2 2, n3 2,
  n4 2, n5 0, n6 0, n7 2, n8 0, n9 0, n11 0. Outside the `Lean.Kernel` lines (and `_uniq` numbers) each report equals that of 2d06a9411,
  where I had held them against Lean (only n10 and n12 changed, from 0 to 2).
- New attempts: `p1` whnf of a `have` after theorems and an isDefEq had unfolded the constant: told, 2. `p2` metadata that only comes
  out of a constant's value unfolded by check, after theorems unfolded it: told, 2. `p3` environments from before a declaration and two
  that differ in one value: each answered from its own; the one question Lean answers and LeanForth does not: told, 2. `p4` unsafe and
  partial constants, wrong level count: identical, 0. `p5` `let` and `have` locals: identical, 0. `p6` constructor type with metadata
  between binders (Lean refuses the block): not supported, no declaration counts, 2.
- Right files keeping 0: `r1` (check, whnf, isDefEq on user definitions; answers equal up to binder names), `p4`, `p5`, `kw`, `n5`.
- `r2` (a right file, whnf/check over local `a`, `l`): **status 2 though all five answers equal Lean's** up to binder names. By its
  shape the known needless telling (`@&` in constants' types); I did not prove the cause.
- No acceptance by a question (`q5`): both false theorems `rejected`, status 1.

### 2. "The new line and the pages (ELAB.md, BRIDGE.md, ADR 0012 A4, PLAN rows 9.4.9zj/zw/zx, PROJECT_PROGRESS.md) are true, no more than true, and clear."
**Holds but for one sentence.** The line is true in every run and clear. BRIDGE.md, Amendment 4, rows zw and zx agree with the runs.
The sentences of my last check are corrected.
- **docs/user/ELAB.md:245** "(all rare, and none can make a declaration count)": a user reads that no false acceptance can come of
  them. `e1` shows one: status 0 and `notSeen` accepted, which pinned Lean rejects (row 9.4.9zw says so itself). Replace the line by:
  "Three differences are known that are not in the report, and the status stays 0 (all rare). None lets a refused declaration count,
  but code that looks at one can declare something else than in Lean, and a theorem about that is then accepted where Lean rejects
  the file:"  (This also makes the known "three are known" correction.)
- Small, docs/project/PLAN_DRAFT.md:898 "found three more, told now; its re-check ... due": the review has four medium findings, and
  the re-check is done (in .claude/work only). Write: "found four more: three are told now, the fourth is row 9.4.9zw".
- Small, docs/project/PROJECT_PROGRESS.md:35 "Two need a runtime function we lack (plan 9.4.9zj)": "Two needed a runtime function
  we then lacked (plan 9.4.9zj)".
- Optional, ELAB.md:236 "or in the form that Lean's kernel reduces it to when no metadata is in the way" is hard to read:
  "and can then be reduced further than in Lean".

### 3. "`elab --compare`: TrapezoidalRule.lean status 0, 51 of 51; Stieltjes.lean status 0, 170 of 170."
**Holds. Stage: works end to end.** `mathlib3.sh`, one after the other, this head, my seeds.
- TrapezoidalRule: status 0; `the file's constants are all Lean's`, `equal: 51; ... different: 0`; `accepted: 14 declarations and 37
  more ...; refused: 0`; 38,665 imported constants; 18 min 42 s wall; no `Lean.Kernel` line.
- Stieltjes: status 0; `equal: 170; ... different: 0`; `accepted: 94 declarations and 76 more ...; refused: 0`; 19,622 imported
  constants; 6 min 8 s wall; no `Lean.Kernel` line.

### 4. The two points of done-axioms.md
**Hold.** `c1.lean`: `both: accepted; NOT PROVED: depends on myA; also on Classical.choice, propext, Quot.sound; ...`, status 0. The
memory message still reads `no memory left to list the axioms; nothing of the file counts` (src/cli/elab.fs:316), and ELAB.md says
printed lines do not count; by reading only, the planted memory fault was not run again.

### Not run
Suites, corpus cases, coverage, planted faults, Gforth 0.7.3, `--json` of the question lines, `LEAN_NAT_MAX_SIZE`, the memory fault,
`run --missing` and the Physlib statements. My first start of `n10` and the pinned-Lean run of `n12` died at the process limit
(`fork: Resource temporarily unavailable`, the machine's other runs); both were run again.

### Answer (the coordinator)

- ELAB.md has the checker's sentence in place of the one that said too much, and the reworded line 236; the plan row and the progress page have the two small corrections.
- `r2` (status 2 though the answers are Lean's) has the shape of plan row 9.4.9zx, its cause not proved, and ELAB.md says that the line is also there for some answers that are Lean's.

**Verdict on 8fc391bb, with these texts: CLEAN** for the whole claim (the same checker, who read them and ran the sentence on `Nat.add x 3`: Lean's answer, status 2).
