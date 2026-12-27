# Independent trust review of DESIGN-assume-all.md

Reviewer: Opus 5.6, high effort, 2026-12-26. Not the author. 
Own copies in `.claude/work/speed/review-assume/`: trees `clone` (base b4dffc342), `t4` (the rule), `g5`, `g6` (planted faults), seeds, attack files `atk/`.
Run a file: `bash run.sh TREE FILE`; pinned Lean: `bash lean.sh run FILE` (both in that folder).
"Lean" is pinned Lean 4.35.0. Every status below was seen by the reviewer unless it says otherwise.

## Findings

### F1 (HIGH: the design's claim is wrong) Status 0 where pinned Lean stops with `unknown constant` is NOT settled

Section 5(b) and the ADR text say row 9.4.9zzi closes "without touching `src/kernel`": the kernel "does what Lean's does: asked whether
the name unfolds it says no; asked for its type it stops". Lean's kernel asks a third question. To reduce a projection it looks up the head of
the structure with `env().get`, which throws (`type_checker.cpp:427`, `reduce_proj_core`). Ours (`src/kernel/iota.fs`, `lf-iota-proj-field`
by `lf-iota-ctor` by `lf-whnf-find`) takes "no such constant" as "not a constructor" and goes on.

| File (`review-assume/atk/`, module `RH.lean` built by Lean) | Pinned Lean | `t4` | base |
|---|---|---|---|
| `UR1.lean`: `t : d25a = d25.1`, where `d25a := qpair.1`, `d25 := qpair` and `qpair` is hidden | **1**, `(kernel) unknown constant '_private.RH.0.qpair'` | **0**, `t: accepted` | 0 |
| `UR2.lean`: the file throws unless `Kernel.isDefEq d6 d27` answers (`d27 := default` of a hidden instance) | **1** | **0** | 0 |
| `UR3.lean`: what the file declares hangs on `Kernel.whnf d25a` | **1** (`answer` is `false`) | **0** (`answer` is `true`) | 0 |

Commands: `bash lean.sh run UR1.lean`; `bash run.sh t4 UR1.lean`. No false theorem comes of it (pass 2 judged all three).

How often: two generated tests, each term asked of both kernels.
`RFuzz.lean`: about 40 exposed definitions over 17 hidden constants, 2,149 pairs. `RFuzz2.lean`: 6,000 random pairs of typed terms, up to 3 deep.
Results and the trial repair are below.

| Test | Pairs | Lean's `addDecl` and `t4` agree | Lean `unknown constant`, `t4` **accepts** | Lean `unknown constant`, `t4` another refusal | `t4` refuses what Lean accepts |
|---|---:|---:|---:|---:|---:|
| `RFuzz.lean` | 2,149 | 1,992 | 2 | 155 | 0 |
| `RFuzz2.lean`, seeds 1 and 2 | 6,000 | 5,623 | **308** | 69 | 0 |
| the same with the trial repair (`t5`), `RFuzz` and seed 1 | 5,149 | **5,149** | 0 | 0 | 0 |

All 534 differences have the one cause above: the projection of a structure whose head is a hidden constant.

**Repair (tried, tree `t5`, 5 lines more in `src/kernel/iota.fs`):** before `lf-iota-proj-field` asks for a constructor, the head is looked up as `env().get` does:
a constant that the environment lacks ends the check with `rejected`, unknown constant. `UR1` then gives 1 with Lean's text. It is a change of `src/kernel`
that follows Lean's published rule, so it needs its own ADR line, tests, comparison and the owner's yes. Section 1, 5(b), 8 ("No file of `src/kernel` changes") and
the closing of row 9.4.9zzi must be corrected. Without the repair the row stays open and ELAB.md must keep its third known difference.
With the repair the exceptions agree to the name of the constant in all 5,149. Three Mathlib files (`Logic/Relation`, `Order/Monotone/Basic`, `Data/Nat/Choose/Sum`) give the same output on `t5` as on `t4`, status 0.
Not run with it: Init, the kernel's own tests, more of Mathlib. The questions (`UR2`, `UR4`, `UR5`) end with status 2 on `t5` until F3 is repaired too.
`RFuzz.lean` and `RFuzz2.lean` belong in the test plan (one fixed seed each, both kernels compared): `hidden-type-*` alone did not see this.

### F2 (HIGH: do not build it as written) The new lock is weaker than today's

The design replaces today's count of assumed slots by a flag "set when the session is opened under the rule" (sections 3, 7, 8). A rule that comes back
*after* pass 2's session is open is then not seen. Tried with one planted line in `recheck.fs` (`['] followed? ks-assumes!` after `started`), on `UBadBlockProj.lean`:

| Tree | Lock | Result |
|---|---|---|
| `t7` | today's count | 5, `internal fault: an import was taken unchecked` |
| `t6` | the design's flag at opening | **0, `bad : False` accepted** |

**Repair.** The mark must be made where the unchecked slot is made (`judge-assumed`, the one place), not where the session is opened. Keep the count, and
set the flag at opening as well: two locks, each asked by `accepted-one`. Better still, a third that does not depend on the session at all: mark the *slot* (as a relaxed slot is),
and let `reached-told` (`src/cli/elab.fs`) throw when a declaration reaches one, as it does today for a relaxed slot. Then a verdict is asked for its own foundations.
Planted faults to add: the rule back after the session opened; each lock left out alone, with the rule on.

Two smaller weaknesses of the same kind, found by reading:
- `followed?` is "`rv-alone` is 0" (`recheck.fs`), and `pass-free` erases `rv` whole. The dangerous answer ("a second check follows") is thus what an erased record says. Nothing
  erases it during a pass 1 with `--trust-imports` today. Turn the flag round: true only when pass 2 will follow.
- `unseen-xt` of the trial is a module-level `variable`. In pass 2 it would fail closed (every import a bare name, refused), but it breaks the rule on state, and
  `ks-over!` does not reset it. It belongs in the record that `ks-over!` clears.

### F3 (HIGH: a right file is lost) Questions that meet a hidden name end with status 2

`unseen-exc` was built for declarations only, and the design does not say that questions lack it (it lists only the fuel limit as missing). `Kernel.isDefEq`, `whnf` and `check` over a hidden name
answer "not supported", and the file gets status 2, where Lean's code gets `unknownConstant` and may go on.

| File | Lean | base | `t4` |
|---|---|---|---|
| `UR4.lean`: matches on `.error (.unknownConstant ..)` | 0 | 1 | 2 |
| `UR5.lean`: takes an error as a no; a right file | 0 | **0** | **2** |

**Repair:** the same exception, by the same word, for the three questions. Plan it in the slice, with one case for each.

### Question 3: blocks. No hole found

Eight blocks that no kernel takes, each put into module `BB.lean` (the last into `AllE.lean`), and a proof of `False` (or `1 = 0`) over it in a file of its own. Pinned Lean gives status 0 to all.

| File | Wrong in | `t4` |
|---|---|---|
| `UB_Rec` | a recursor without minor premises | 1, `Tw` rejected |
| `UB_Large2` | a proposition with two constructors that eliminates into every universe: `1 = 0` | 1, `Or2` rejected |
| `UB_Big` | a universe too low | 1, `Big` rejected |
| `UB_Nest` | not positive, through a nested structure, by projections alone | 1, `NW` rejected |
| `UB_Mut` | not positive, through a mutual type, by projections alone | 1, `M2` rejected |
| `UB_Ctor` | a constructor of type `False` | 1, `Cx` rejected |
| `UB_All` | the `all` list names `Nat` | 2, refused by the audit in pass 1 |
| `UAllE` | the `all` list is empty | 5 (question 7) |

`--all` and `--all --separate` over five of the files: the same statuses, 1, 1, 0 (`UR1`, F1), 1, 1. The quotient cannot be exchanged from a module: it is in the checked base (read, not attacked by a run).

### Question 7: the damaged `all` list. Harmless

`nested` in `src/bridge/session.fs` (line 445) takes the head of the list without asking whether it is empty. The empty list is the boxed scalar, so it reads at one fixed low address, always unmapped:
THROW -9, status 5. The address cannot be chosen by the file. Smaller than the author's: module `AllE.lean`, file `UAllE.lean`: base 5, `t4` 5, Lean 0.
In `elab --all` the file alone gets 5; the two files listed after it kept their right statuses 0 and 1 (`emlist`). Repair: one test for the empty list, status 4. It may be its own plan row.

### F4 (MEDIUM, older than this design; the design's text is wrong) How long a hostile file can take

- An endless import that the file's own declarations meet: about 13 minutes, then 80 s for each further declaration (the author's `ULoop`; not repeated).
- Own declarations that *end* just below 10^9 steps: no cut, each its 13 minutes or more, in both passes. (By reading.) The same is true in a plain file today.
- "Pass 2 is not where the time goes" (section 5(a)) holds only for ill-typed endless imports. **Well-typed dear ones each have the full number in pass 2, and nothing ends that.**
  Tried with the limits made 50 times smaller (tree `t8`: 2*10^7 and 2*10^6). `Slow.lean` has four theorems `ack 4 n = 7 := rfl`, built with `debug.skipKernelTC`; `USlow.lean` uses each once:
  the second check of the imports takes 147 s, 37 s each. By proportion that is about 30 minutes for each such import at 10^9, so N imports take N half hours. An estimate, not a run.
- **`--max-seconds` does not end it with `--all`.** `USlow.lean` in a list, with its module built and `--max-seconds 40`: **200 s**. The process that holds the library checks
  the imports, and the limit is only that of a file's copies (`elab-all.fs`, `limits`). `--separate` and `timeout` around the command do hold it (by reading). ELAB.md (lines 509 and 706) and the design give `--max-seconds` as the advice.

**Repair.** Correct the two texts now. A plan row: the library process needs a limit for one import's check, or skips to `with-file` after one ran out.

### Question 4, honest files

No loss found. `CategoryTheory/Abelian/Indization.lean`, the dearest known (226 million steps), **in full** on `t4`: status 0, 5 constants accepted, 1,099 s
(own checks 416 s in pass 1, 443 s in pass 2). The author had run only its first check. The argument holds by reading too: before a declaration has run out, each has the number that the base gives it.
Two corrections to the text:
- ADR 0014, Amendment 9, names more dear theorems than the three of the design: also `Proj.awayi_comp_map` (212 million) and `PadicInt.coe_adicCompletionIntegersEquiv_apply` (137 million).
- The lower limit also begins after a declaration ran out of a limit of *its own* (`maxHeartbeats` above 20,000,000 internal units gives more than 10^8 steps). Say so, or begin it only after the full number.

### Question 1: the ways out of pass 1. None found in `t4`

By reading `elab.fs`, `elab-all.fs`, `recheck.fs`, `session.fs`, `units.fs`, `units-check.fs`, `add-decl.fs`, `ask.fs`; by running where a file is named.
- **"accepted"** is printed by `accepted-one` alone, from the open session. `second-check` ends the rule, and `recheck` closes pass 1's session and ends the rule once more (`pass-free`).
- **A stop between the passes:** `partial?` is false for every file with the header, so nothing accepted in pass 1 is told, whatever the throw, limit or exit. A throw inside a check breaks the session:
  pass 2 is then left out (`twice?`), and the report stops with status 5 (`?broken`) before a line.
- **Running tasks:** `?none-waits` stands before pass 2, which no other task can enter (`unswitched`).
- **`--all`:** the library process and the checking copies never call `begin-pass`. The hand-over has no outcome "accepted". Run with wrong blocks both ways: right statuses.
- **The file's own code calls `addDeclCore` and puts the result in place** (`UX1.lean`): Lean 0, `t4` 1, `bad2` rejected.
- **`--trust-imports`** with `UB_Rec`, `UB_Large2`, `UB_Big`, `UR1`: the same status and the same first lines as the base (2, 2, 2, 6).
- The planted faults repeat: `g5` status 5 by the lock's text, `g6` (no lock) **0 with `bad : False` accepted**.
- Code that writes into the process's memory is outside, as ADR 0024 says.

**One lock is not enough**, because one plain mistake (the rule on in pass 2) is all that stands before it: see F2 for the second and the third.

### Question 2, further kinds

| File | What | Lean | `t4` |
|---|---|---|---|
| `UO1`, `UO2` | the file declares the hidden name itself, after or before an import with it was used, and proves `d1 = 5` by its own value | 0 | 1, the theorem rejected in pass 2 (base 2, 1) |
| `UO3` | the same, with a right value | 0 | 2, two constants of one name (base 2) |
| `UO4` | a declaration names a hidden constant | 1 | 1 |
| `UO5` | `import all`, with `decide` | 0 | 0 |
| `UO6` | `meta import` | 0 | 0 |

In 8,149 generated pairs `t4` never refused what pinned Lean accepts: risk 2 of the design did not show itself. Private inductive types and constructors of a module are visible to the importer when an exposed body names them, so a
hidden constructor or recursor hardly occurs; none was built.

### Question 5: the case runs

The reviewer ran **all 260 on `t4`**: the same five differ, no other (`logs/t4-modules.out`). So the gap between `t3` and `t4` is closed. The five new answers are right; the first three were compared with pinned Lean by the run itself.
The list misses, as no case has them: `UR5` (0 to 2, F3), `UR4` (1 to 2), `UO1` (2 to 1, better).
The cases through `elab --all` (`elab_modules.py --all`) were run by nobody.

### Question 6: missing from the test plan

1. A case for the head of a projection (`UR1`, `UR2`, `UR3`), and the generated comparison with one fixed seed (F1).
2. Questions over a hidden name: `UR4`, `UR5` (F3).
3. Planted: the rule back after pass 2's session is open; each lock left out alone (F2).
4. Planted: `pass-alone` lost, so that `--trust-imports` runs with the rule on. The lock must stop it.
5. A recursor that does not fit and a wrong large elimination (`UB_Rec`, `UB_Large2`), a mutual and a nested block (`UB_Mut`, `UB_Nest`). The plan has only `mk : (T -> False) -> T`.
6. The hidden name declared by the file itself, before and after (`UO1`, `UO2`).
7. A dear, well-typed import in pass 2, with a small limit (`USlow`), alone and with `--all --max-seconds`.
8. `elab_modules.py --all` over all cases once before the merge.

### Not done

Mathlib beyond four files; the unit tests, plain `gforth`, 0.7.3; a stack overflow or lack of memory forced between the passes; a quotient spoiled in a `prelude` module.
No program of this review is left running; the shared seeds are unchanged (compared byte for byte with the private copy that was used).

## Verdict: FIX FIRST

The rule itself is sound: no false theorem was accepted in `t4`, by any file tried. But the design may not go to the owner as it stands:
1. **F1:** its claim that the known difference from Lean ends without a change of `src/kernel` is wrong. Take the kernel repair in, with its gate, or leave row 9.4.9zzi open and say so.
2. **F2:** keep the count; do not replace it by a flag set at opening; add the mark on the slot.
3. **F3:** give the questions Lean's `unknownConstant`, or right files are lost.
F4 is a correction of two texts and a plan row. After 1 to 3 are in the text, a short second look is enough; no new design is needed.

---

# Second look (2026-12-26, 19:20 to 20:02), at the second version of the design and tree `v9`

Only what changed. My copies: `review-assume/v9`, `k9`, planted trees `L1-*`, `L2-*`, `L3-*`, `P-back*`, trial repair `v10`; files in `review-assume/atk2/`, logs in `review-assume/logs/`. All runs alone or in a list by `run.sh`.
**No false theorem was accepted in `v9`.** Two new findings, both with a small repair that was tried.

### S1 (MEDIUM) One line of the report passes neither lock: `relaxed`

An unsafe or partial declaration is told by `relaxed-one` (`src/cli/elab.fs`), which asks neither the count nor the mark.
`URel.lean`: `unsafe def viaBad : False := ...` over the wrong import `Wrong.lean`. Pinned Lean 0.

| Tree | Result |
|---|---|
| `v9` | 1, `Wrongcert` rejected (right) |
| `P-back` (the author's fault "the rule comes back", **both locks in place**) | **0**, `viaBad: relaxed (unsafe); proves nothing` |
| `P10` (the same fault, with the repair) | 5, by the count |

The line claims no proof, so nothing false is accepted. But the exit status is 0 over an import that nobody checked, and the design says each lock ends that with 5.
**Repair (tried, `v10`):** move `?none-assumed` from `accepted-one` to the head of `held-one`. `URelOk` (a right unsafe definition) and `URight` keep status 0.
The mark cannot be asked there by `slots-walked` as it is: `reached-told` throws at every relaxed slot.

### S2 (MEDIUM) A right import is called malformed, status 4, when a recursor of its block is hidden

`RN.lean`: an inductive type nested in a private one, added by `addDecl` from the file's code. Lean leaves `Knest.rec_1` out of the public part. `URN.lean`: `theorem a1 (k : Knest) : k = k := rfl`.

| | Result |
|---|---|
| pinned Lean | 0 |
| the same text without `module` (`PlainRN.lean`), `v9` | 0, all accepted: the import is right |
| base | 2, "cannot check without the hidden parts of the imports": true |
| `v9` | **4**, "the constant 'Knest.rec_1' is not of the kind or safety its block needs": **not true** |

The bare name stands as an axiom, and the block's reader (`closure.fs`, `of-kind`) takes that for a damaged record. Blocks written in ordinary Lean are not hit: `RP.lean` (private constructors and fields nested in a
private type) gives 0 on both trees, as Lean exports `rec_1` there. So it is rare, and refused before too; new is only the wrong blame and status.
**Repair (tried, `v10`):** in pass 1 `unexplained?` is true when the constant at fault is one that the Environment lacks:
`ks-assumes? if cl-culprit dup if find+ 0= then exit then told? 0=`. `URN` is 2 again with the old text; `UM1` 4, `UD1` 1 and `UAllE` 4 stay.

### 1. F1: the text is right, and section 11 is complete

- The narrowed row 9.4.9zzi says what I find. `QM.lean`, 48 terms of my own (recursors, K, eta, unit-like types, literals, `let`, hidden instances, projections of variables, wrong projections; 2,400 answers over `check`, `whnf`, `isDefEq`):
  every answer of `v9` that is another than Lean's `unknown constant` where Lean reaches its kernel's look-up goes away with `k9`. No second cause was found.
- `RFuzz2` with a seed nobody had used (11), 1,500 pairs, `k9`: 1,500 as Lean.
- Not run with the repair, as the design says: Init, the kernel's tests, Mathlib's sample.

### 2. F2: the locks are independent, and both are needed

New faults, not in the author's table; wrong files `UWrong`, `UB_Mut`, `UB_Large2`:

| Fault | both | count only | mark only | none |
|---|---|---|---|---|
| `L3`: the session goes on judging by the audit alone (`ks-assuming` left on), `UWrong` | 5 | **0, `bad` accepted** | 5 | 0 |
| `L1`: the rule on in the library's process, list with `--all` | 1, 1, 1 | 1, 1, 1 | 1, 1, 1 | 1, **0, 0** |
| `L2`: the rule on in the copy that checks over the library | 1, 1, 1 | 1, 1, 1 | 1, 1, 1 | **0, 0, 0** |

- `L3` is a fault that the count cannot see and the mark does. The other way round the author's `back-noslot` shows it. So neither lock is only a copy of the other.
- Marks and count survive the copy of the library's process, so an answer remembered from there is covered (`L1`).
- In a list the lock's fault is **not told in the text**: every file whose status is not 0 is checked once more without the library, and that second result is printed (hence 1, not 5). Safe, and right. The reason stands only in
  `checkedAgain` of the JSON lines. A test of a lock in a list must read that field, or it tests nothing.
- `P-back` with `--json` 5; with `--all` 5 for the three wrong files, 0 for the right one (`URight`, by its first check over the library's constants); with `--separate` 5 for all four.
- Besides S1 no other line, axioms list or status was found that goes round them.

### 3. F3: the table holds; no remaining difference gives a new status 0

`QKinds` repeated: the same numbers as the author's in each row. Files that branch on each difference, so that Lean refuses them:

| File | Difference | Lean | base | `v9` |
|---|---|---|---|---|
| `BR2` | `addDeclWithoutChecking` takes what we refuse | 1 | 1 | 1 |
| `BR3` | the quotient | 1 | 2 | 2 |
| `BR4` | an ill-formed question that Lean answers with no | 1 | 2 | 2 |
| `BR5` | the other text (`typeExpected`) | 1 | 2 | 2 |
| `BR6` | which of two hidden names is told | 1 | 2 | 1 |
| `BR1` | the name of a bound variable in `whnf`'s answer | 1 | **0** | **0** |

`BR1` is older than this design, needs no hidden name, and the report says "answered without binder names"; ELAB.md has it (lines 307 to 334). But section 6 should say that it is a second way to status 0 where Lean refuses,
and that `whnf` over a hidden name, which the base did not answer (2), can now meet it. "Ill-formed" is wider than a number applied to a number: loose variables, metavariables, unknown free variables, a wrong number of
levels and projections out of range also give no answer, status 2.

### 4. The status changes: right, but for S2

Malformed 2 to 4, and wrong in form 2 to 1, are what the same import gives a file without a `module` header (`PM1` 4 and `UM1` 4; `PD1` 1 and `UD1` 1; base 2 for `UM1` and `UD1`), and what the table of statuses in ELAB.md says.

### 5. The limits: as described. Two corrections

Tried with both numbers 50 times smaller (`v9s`):
- `ULim2`: four honest theorems, one endless, the same four again: all eight accepted, the endless one out of fuel. `UAskSpin`: as the author says. `USlow`: 150 s, as before: pass 2 is unchanged.
- **`UOmega` is not a term that grows.** The file asks for `(fun x => x x) (fun x => x x)`, which stays as it is. With the full number it **ends**: `v9`, 758 s, status 2. The author stopped it at 400 s. The growing one is `x x x` (`UGrow.lean`): no end in 160 s even with the small limits.
  Section 5(a) must name that file for row 9.4.9zzh, and the test plan too.
- A question that runs out gives status **2** ("not supported yet"), not 3 as section 4 says; 3 comes from a declaration (`v9s`: `UOmega` 2, `UAskSpin` 3).
- For the builder of the unit test: the default `maxHeartbeats` gives 10^9 steps by itself (5 a heartbeat), so a smaller `default-fuel` alone does not shorten a declaration.

### 6. The test plan: enough with these additions

1. `URel` with the planted fault "the rule comes back": 5 (S1).
2. `URN` (2, or 0 if the builder does better), and a planted fault that takes the new condition out (S2).
3. `L3` as a planted fault: the session left judging by the audit alone; 5 by the mark's text.
4. `L1` or `L2` in a list, reading `checkedAgain` in the JSON.
5. `BR1` as a recorded known difference; `UGrow` in place of `UOmega` for the growing term.
Items 1 to 8 of my first list are in.

### Not done

The unit tests, plain `gforth`, 0.7.3, the tier; the 260 cases and the lists on `v9` (I read the author's logs: the same five cases); the cases on `v10`; the author's Mathlib runs were not repeated.

## Verdict of the second look: GO WITH CHANGES

The three points of my first report are answered. Before it is built, put into the design: S1 (the count asked for every line), S2 (a hidden recursor is not a malformed import), the two corrections of section 5 here, and the five tests.
None of it needs a third look at the design: the review of the code sees it. The kernel repair of section 11 stays apart, with its own gate.

---

# The code as built (2026-12-26, 23:16 to 23:58): branch `tr-fast`, `3a93d1088..442386654`

My clones: `review-assume/h` (the head), `b` (the base), `m` (`main`, 191d3baf9), `r9` (trial repair of B1), `P1` to `P5` (planted), `hs` (small limits); files in `review-assume/atk3/`. Seeds: my own copy.
**No false theorem was accepted.** One new way to status 0 where Lean refuses (B1), one wrong blame (B2).

### B1 (HIGH) The refusal of a hidden name that another Environment had has two holes; one makes `main` better than the head

`bare-new` (`src/bridge/session.fs`) refuses a name that the session has as an import of another Environment. It is asked only when an import is *written* and only when the name is *new*:

1. **The name first, the import later.** `unseen?` looks into `ks-bare` before `bare-new`: a name met once as a bare name is never asked about again. If then another Environment of the file's code brings the real constant,
   it gets a slot, all library slots are in every set, and the kernel unfolds it.
2. **The user of the name is written already.** `oq := q` was taken for the other Environment. In the file's own it is known, its closure is not walked again, and `unseen?` is not called.

`HQ.lean`: `private def q := 3`, exposed `oq := q`. The files make `own.add q` (a second Kernel.Environment, never put in place), ask one `addDeclCore` in it, and go on in their own.

| File | What | Lean | `main` | base | head | `r9` |
|---|---|---|---|---|---|---|
| `EB` | bare name first, then the other Environment, then `t : oq = 3 := rfl` | 1, `unknown constant` | 1 | 1 | **0, `t` accepted** | 1 |
| `EC` | the other Environment first, over `oq`; then `t` | 1 | 0 | 0 | **0, `t` accepted** | 2 |
| `EF` | the same, a question `isDefEq oq 3` decides what is declared | 1 | 0 | 0 | **0** | 2 |
| `EG` | the same with `q := 7` in the other: the kernel answers `oq = 7` with yes | 1 | 0 | - | **0** | 2 |
| `EJ` | the answer no, where Lean throws | 1 | 0 | - | **0** | 2 |
| `EK` | the file catches Lean's exception: a right file | 0 | 1 | - | 1 | 2 |
| `ED` | the author's case | 1 | 2 | - | 2 | - |
| `EE` | the other Environment has `q` as a *declaration* of the file's code | 1 | 2 | - | 1 | 1 |
| `EH` | a question about a name that only a dropped Environment has | 0 | 2 | - | 0 | 0 |

`EB`, `EC` and `EG` in a list, `--all` and `--separate --all`: 0 as well.

So: **yes, the first difference that the author names hides an older hole, and it is in `main` too** (`EC`, `EF`, `EG`, `EJ`: 0 there). The order of `EB` is worse than `main`: 1 there, 0 now. No false theorem: pass 2 judges over the real
constants, and `t` is true. But the ADR says "what uses them is a limit, status 2", and that is not so.

**Repair (tried, `r9`, about 15 lines).** Do not ask when an import is written, but after each check and question of pass 1 what the kernel looked up: the candidate has every look-up (`lf-cand-looked@`), as `ask.fs` already uses it.
If one was answered by a library slot whose name the Environment of the call lacks, the outcome is `unsupported`, before it is told to the file's code. This sees both orders and every other. `URight` stays 0.
`bare-new`'s own question can then go or stay. Tests: `EB`, `EC`, `EG` as cases; the look-up left out as a planted fault. The refusal of an `unsupported` outcome needs a text of its own (the trial says only "gave no verdict").
With `r9` the unit tests `session`, `ask`, `add-decl` and `recheck` pass, and `Mathlib/Order/Monotone/Basic.lean` gives the same output as on the head, status 0. Not run with it: the 260 and more cases, more of Mathlib.
Without the repair: the ADR and ELAB.md must say that this difference stays, and `EB` must go back to 1 or 2.

### B2 (LOW to MEDIUM) The new 2 to 4 is not right: it blames a right import

Three honest modules, written in ordinary Lean but for one `addDecl`: `SeenU.lean` (`unsafe def A`), `LeftS.lean` (a safe `A`), `OverS.lean` (`v := A.succ` over the safe one, which it imports privately).

| File | Lean | `main`, base | head |
|---|---|---|---|
| `TV`: imports `OverS` | 0 | - | 0: `v` is right |
| `TU`: imports `SeenU` and `OverS` | 0 | 2, "two constants named 'A', in SeenU and LeftS": true | **4**, "the constant 'A' is unsafe or partial, and a safe constant uses it": **not true of `v`** |

Nothing is accepted wrongly, and the ADR's table says it openly ("wrong as the file sees it"). But 4 stands for a malformed import, and this one is not: the same mistake as S2. **Repair:** on this refusal alone, which is rare, ask
`sole?` as the base did (the modules are read only then), or let the first check pass it by as Lean does and leave the verdict to the second. If it stays, ELAB.md must say what the status means here.

### 1. Does the code do what the design says? Yes, but for B1. The differences found

- The two that the author names: B1 and B2.
- The rule is a plain flag that `exported-pass` sets, and `lone-pass` is a word of its own; the design had a question asked each time. Simpler, and as safe: `ks-over!` clears it, and `recheck` calls that before its session opens.
- The mark is asked for while the slots are walked (`reach-one`), not when they are told, and also for an unsafe declaration. Stronger than the design.
- A bare name's slot is made by the closure, once a session, and not by a unit of its own; the hole 1 of B1 comes from there.
- `lean-name` moved to `session.fs`; the text of `--times` lost the word "checked" and has no "taken", unlike the design's section 7. Harmless.
- `ks-spent` reads the number that the check began with, so a declaration with a small `maxHeartbeats` does not lower the later ones. As designed.

### 2. The earlier attack files on the head, beside pinned Lean

| Files | Lean | Head |
|---|---|---|
| `URel` (S1) | 0 | 1, `Wrongcert` rejected; with the rule planted: 5, below |
| `URelOk` | 0 | 0 |
| `URN` (S2) | 0 | 2, "cannot check without the hidden parts": as asked |
| `URP` (the same in ordinary Lean) | 0 | 0 |
| `UR1`, `UR2`, `UR3` | 1 | 0: the known difference, row 9.4.9zzm |
| `UR4`, `UR5` | 0 | 0 |
| `BR1` | 1 | 0, "answered without binder names": known, recorded as a case |
| `BR2`; `BR3`, `BR4`, `BR5` | 1 | 1; 2, 2, 2 |
| `UB_Rec`, `UB_Large2`, `UB_Big`, `UB_Nest`, `UB_Mut`, `UB_Ctor` | 0 | 1, the block named |
| `UB_All`, `UAllE`, `UM1`, `PM1` | 0 | 4 |
| `UD1`, `UX1` | 0 | 1 |
| `UO1`, `UO2`; `UO3`; `UO4` | 0; 0; 1 | 1; 2; 1 |
| `UO5`, `UO6` | 0 | 0 |

`QM` (2,400 answers) and `QKinds` (829): each answer the same as `v9`'s. With both limits 50 times smaller (`hs`): `ULim2` keeps its eight honest theorems, `UAskSpin` 3, `UOmega` 2 (ends), `USlow` 3 (96 s),
`UGrow` no end in 100 s: row 9.4.9zzh. With the real numbers none of these was run again.

### 3. The locks as built, with my own plants: they hold

Files `UWrong`, `UB_Mut` (`False` proved) and `URel` (the unsafe line). Each cell: every status, and no false line unless said.

| Plant | Ways | both | count alone | mark alone | none |
|---|---|---|---|---|---|
| `P1`: the rule on again when the second check begins, after its session is open | file, `--json`, `--separate --all`, `--all` | 5 | 5 | 5 | 0, false lines told |
| `P2`: every slot judged by the audit alone | the same | 5 | **0, false lines** | 5 | 0, false lines |
| `P3`: `--trust-imports` runs the followed pass | `--trust-imports` | 5 | 5 | 5 | 6, false lines |
| `P4`: the rule on when the library's session opens | `--json --all` | 1 (checked again) | 1 | 1 | `UB_Mut` 0, false line |
| `P5`: the rule on in the copy that goes on over the library | `--json --all` | 1 (checked again) | 1 | 1 | 0, false lines |

- The text names the right lock each time. `checkedAgain` holds it for `P4` and `P5`. The relaxed line is behind both locks now.
- `P2` with the count alone is the mark's reason to exist, as the author's test says. A list with `P1` gives the right file 0: all it needs was checked by the library's process.

### 4. What is new in the code and not in `v9`

Attacked: the bare names' memo and the refusal by another Environment (B1); names that only a dropped Environment has (`EE`, `EH`: right); the walk for the unsafe line (`URelOk`, `URel`); the hidden recursor's text (`URN`); a
clash of an unsafe and a safe name (B2). By reading: a THROW in `bare-stepped` leaves `ks-question` set, so that the next slot is refused: closed, and the session is broken then anyway.

### 5. `assume-bare-roomless`: equivalent, yes

The fault put in (`heq`), beside the head, over an import that names a hidden constant, with 0 to 5 expressions of room, twice each (the second time with room again), and for a question's own name: every outcome and text equal. A
stand-in alone never ran out: it needs no new number. Only with *fewer* numbers than are in use, which cannot be, do they differ, and then the fault gives `invalid` for `full`: still a refusal. For lack of memory (not tried) the
same: the line of the import names something without a slot and is refused.

### Not done

The author's cases and planted faults, the tier, 0.7.3, plain `gforth`; Mathlib beyond one file; the full step numbers. Style is the Forth reviewer's.

## Verdict on the code as built: GO WITH CHANGES

- **B1 before the merge:** at least the order of `EB`, where the head gives 0 and `main` gives 1; better the repair of `r9`, which closes both orders and the older hole.
- **B2:** repair, or say in ELAB.md what 4 means there.
- The locks, the second check and the statuses of wrong imports hold. The owner's yes to the ADR stays the last gate; the summary for the owner should name `UR1`, `BR1` and, unless repaired, `EC` as files with 0 that Lean refuses.
A short look at the repair of B1 is enough; the rest needs no new review.

## Answers to the review of the code as built

By the author of the branch, 2026-12-27. F1 to F7, S1 to S3 and the rest of the two reviews of the design were answered in the design and are in the code reviewed above. The short look at the repair of B1 that the verdict asks for is open.

- **B1: repaired as tried in `r9`.** After each check and question of the first check the names that the kernel looked up are gone through (`strays-noted`, `src/bridge/session.fs`); one that an import answered and the call's Environment
  lacks makes the outcome unsupported (`ks-ended`), before the file's code is told. `bare-new`'s own question is gone, so there is one rule. The refusal has its own text: "LeanForth's kernel used the constant 'X' of another environment that
  the file's code used, and this one lacks it". All files of `atk3/` are cases (`another-*`): `EA` 1, `EB` 1, `EC` 2, `ED` 2, `EE` 1, `EF` 2, `EG` 2, `EH` 0, `EI` 1, `EJ` 2, `EK` 2. So none has status 0 where Lean refuses;
  `EK`, a right file, gets 2 (1 before). ADR 0024 and ELAB.md say so. Cost: on five files of Mathlib 0.007 % more instructions, measured with `r9`.
  The question is asked only where the call has an Environment: without that condition it refused every import where the second check runs in another process with the rule planted, and hid the two locks from their own test
  (`make test-elab-assumed`; fault `assume-stray-nowhere`). It is no third lock.
- **B2: repaired as proposed.** Before an unsafe or partial constant is refused under a safe import, the find hook asks `sole?` (`exported-finds`, `src/bridge/recheck.fs`); the modules are read then only. `TU` (`seen-unsafe-namesake`) is 2 with the
  true reason, `TV` (`left-safe-one`) 0. Found beside it: the file's *own* unsafe constant of that name had the same wrong blame, status 4, with `--trust-imports` too; now 2, "two constants named 'A', in this file and in LeftS" (`own-unsafe-namesake`).
- **`assume-bare-roomless`** is no longer equivalent: a name is noted only after its step ended as it must, and the unit test over a nameless constant sees the fault.
- **`P2` with the count alone** is why each slot has a mark; nothing to change.
- **For the owner:** files that Lean refuses and that still get status 0 are `UR1`, `UR2`, `UR3` (plan row 9.4.9zzm) and `BR1` (with a line in the report). ELAB.md names all four.

# Second look at the code (2026-12-27, 04:38 to 05:10): `442386654..45fe4e761`

My clone `review-assume/n`; new files in `review-assume/atk4/` (Lean's module files beside them). Only the repairs were looked at. Machine: at most two heavy runs.

### 1. B1: closed as I reported it; one sister case is open, and it is in `main` too

What the head gives on new files, beside pinned Lean:

| File | What | Lean | Head |
|---|---|---|---|
| `EB` (0 before); `EC`, `EF`, `EG`, `EJ` (0 before) | my files of the last report | 1 | 1; 2 each |
| `EE`, `EH`, `EK` | the same | 1, 0, 0 | 1, 0, 2 |
| `FH` | three Environments, the hidden name in the middle one, asked again in the third and in the file's own | 1 | 2, `q` named, both times |
| `FL` | three tasks over two Environments | 1 | 2 |
| `FK` | a term 200,000 deep over the other one (stack overflow in Lean), then the file's own | 1 | 2 |
| `FI`, `FJ` | `whnf` and `check` in the file's own, after the other | 0, 1 | 2, 2 |
| `FF` | a name removed again from a third Environment, not needed there | 0 | 0 |
| `FG` | the same, and Lean refuses there | 1 | 1 |
| `FC`, `FD` | `p` visible in both, with a body only in the other; reached under another object, or `p` first | 1 | 2 |
| **`FA`** | **`p` visible in both, body only in the other; `foo := p` used there first; then `t : foo = 3`** | 1, type mismatch | **0, `t` accepted** |
| **`FB`** | **the same with `p := 7` there; `isDefEq foo 7` decides what is declared** | 1 | **0** |
| **`FM`** | **the mirror: the file's own first; the right declaration in the other is refused, the file goes on by that** | 1 | **0**, "wrong as written: declaration type mismatch", not true |

#### B3 (MEDIUM) `strays-noted` asks whether the Environment has the *name*, not whether it has the same *constant*

`HP.lean` has `def p : Nat := 3`, which a file with a header sees as an axiom, and `foo := p`, exposed. `foo` is one object in both Environments, so it is known and its needs are not asked again: the second hole of B1, for a name that is visible.
`stray?` finds the name `p` in the file's own Environment and is content, though the slot is of the other's `p`. The class is that of B1: **no false theorem** (`t` is true over the real constants, which pass 2 has), but status 0 where Lean refuses.
`main` and the head before give 0 for `FA` and `FB` as well (`FM` was tried on `main`: 0): not a regression.

**Repair (tried, tree `r5`, three lines in `stray?`):** the slot strays also when the Environment's constant of that name is not the slot's (`ks-library-of`, `one-constant?`, both there already; for one object it is a comparison of addresses):

```
  lf-input-name lean-name {: n :}
  n kenv-finds dup 0= if drop true
  else n ks-library-of dup if one-constant? 0= else 2drop false then then  n dec ;
```

`FA`, `FB`, `FM`: 2. `tests/bridge/session.fs`, `ask.fs`, `recheck.fs` pass with it. The text needs "and this one lacks it, or has another". `Mathlib/Order/Monotone/Basic.lean` gives the same output as on the head, and the head the same as before. Not run with it: the cases, more of Mathlib, a measured cost.

A file **without** a header has the question form too (`PB`: Lean 1, `main` and head 0). A declaration there is caught: `PA` gets 2, "it uses 'p', which was another constant when it was elaborated", and `PC`, which goes for `False`, 1.
This is older than the branch and not of its rule (`ks-assumes?` is off there): a plan row.

**`EK` and `Rev`, right files that get 2:** honest and rare. "Not supported" says nothing against the file, and only code that builds a second Environment with a hidden constant gets there. The ADR says it (`another-caught`).
ELAB.md does not quite: it says why the answer does not count, but not that a file that *Lean accepts* can get 2 so. One sentence.

### 2. The locks still stand, and the test would notice

- My own plants again, on this head: `N1` (the rule on in the second check, after its session is open), `N2` (every slot judged by the audit alone), `N3` (`--trust-imports` runs the followed pass), each with both locks, each lock alone and none; over `UWrong`, `UB_Mut`,
  `URel` and, for `N1` and `N2`, the list with `--json --all`. The answers are those of the last report: 5 with both; `N2` with the count alone gives the false line, as before (the mark is there for it); with none the false lines show, so **the new rule hides no lock**.
- The author's `tests/elab/elab_assumed.py`: 20 cases, 0 failures.
- The guard taken out (`ks ks-kenv @ 0<>` in `strays-noted`, tree `nw`), `--only second-check`: **the test fails**: with the count alone and the mark alone "not every run was stopped by the lock that is left", and with none the lists give 5.
  The planted fault `assume-stray-nowhere` catches it in the unit test too (read, not run).

### 3. B2: repaired

| File | Lean | Head | `--trust-imports` |
|---|---|---|---|
| `TU`: an unsafe `A` in sight, `v` over the hidden safe one | 0 | 2, "two constants named 'A', in SeenU and LeftS" | 2, the same |
| `TW`: the unsafe `A` is the file's own | 0 | 2, "in this file and in LeftS" | 2, the same |
| `TV`: no other `A` | 0 | 0 | 6 (accepted on trust) |
| `TX`: `TV` without a header | 0 | 0 | - |
| `TZ`: an import that truly uses the unsafe `A` | 0 | 4, `A` named: right | - |

### 4. The new allowed load of `compare.fs`: opens nothing

It is one file for one file, not a folder. `compact-names.fs` is the table of names; it loads only `lib/` and two data files of `core/`, no rule of the kernel. `session.fs` and `staged.fs` had it already, through the kernel and the stage. `compare.fs` only reads
(`name-tag@`, `name-prefix@`, `name-text@`, `name-number@`). Without the row the check still refuses the load, and `src/load/bridge.fs`, whose layers have no `core`, does not reach `compare.fs`. All 14 entries keep their layers.

### 5. Beyond the findings

Nothing that changes an answer. `/over` with named fields, `with-question` (clears the question after a throw: the small gap I noted before), `mine-hook` moved, a stack comment in `macro.fs`, `in-place` in the log-isolation rule, two test-only fixes.
`bare-new` now keeps a name only when it got its slot; `assume-bare-roomless` is therefore a real fault now and no longer listed as equivalent: right.

### Not done

The whole list of cases, the tier, 0.7.3, the planted faults; more than one file of Mathlib.

## Verdict of the second look: GO, with one condition

B1 and B2 are repaired as asked and the locks hold. **B3** is no regression and no false theorem, so it need not stop the merge; but ELAB.md and the summary for the owner now *list* the files that Lean refuses and `elab` gives 0, and `FA`, `FB`, `FM` (and
`PB`, without a header) are missing there. So before the merge either take the three lines of `r5`, with `FA`, `FB`, `FM` as cases and a planted fault, or name the case in both lists with a plan row. I recommend the three lines; `PB` gets a plan row in any case.
If the three lines go in as in `r5`, no third look of mine is needed, only the cases and the tier.

## Answers to the second look

By the author of the branch, 2026-12-27.

- **B3: repaired with the reviewer's three lines, unchanged** (`stray?`, `src/bridge/session.fs`; comments beside them reworded). The text says "and this one lacks it, or has another". `FA`, `FB` and `FM` are the cases `another-body-declared`,
  `-answered` and `-refused`, status 2 each; two rows in `tests/bridge/session.fs`; faults `assume-stray-by-name` (the old question) and `assume-stray-by-object` (addresses compared in place of constants).
  With it, the rule planted into the second check gave status 2 in two of seven runs, where the test of the locks wants 5: the question refused a declaration before a lock was asked (nothing false was told).
  So `tests/elab/elab_assumed.py` now takes the question out of every planted copy, and the locks are tried without it.
- **`PB`, without a header:** not repaired. Plan row 9.4.9zzn, a line in ELAB.md's known differences, and the case `another-body-no-header`, which holds the present status 0. The same is so with `--trust-imports`,
  where the rule is off too: `FB` and `FM` get 6 there, as `EF`, `EG` and `EJ` do.
- **`EK` and `Rev`:** ELAB.md says that a file that Lean accepts can get status 2 there.
- **Found while testing B3, not repaired:** a hidden name that the kernel met first in the file's own Environment stays a mere name in a second one that has it. A right declaration there is told "rejected: unknown constant", status 1 where Lean
  gives 0 (case `another-bare-first`). In the mirror of `FM` with such a name the file gets 1, as in Lean, so no status 0 comes of it in what was tried. Plan row 9.4.9zzn; a repair would be new code in the rule, so it needs a look of its own.
- **The list for the owner** (Lean refuses, `elab` gives 0) is now `UR1`, `UR2`, `UR3`, `BR1` and `PB`, in ELAB.md and in ADR 0024.
