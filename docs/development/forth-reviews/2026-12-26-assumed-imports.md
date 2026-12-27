# Forth and trust review of tr-witt: an import that only its hidden parts make right is assumed in the first check

Range: `4780bd9d8..3a5441142` (branch tr-witt; 24 files, src +102/-31 in 7 files, nothing in `src/kernel`). Reviewer: independent AI review, trust and Forth in one (Claude Opus 5.6, high effort), 2026-12-26.
The same reviewer wrote the review of the design (its findings are [below](#findings-of-the-designs-review)), not the design or the code.

**Verdict: GO.** Findings: 0 high, 0 medium, 5 low. No way was found from an assumed slot to a report, a status 0 or 6, or another file. L1 is a wrong sentence for the user: correct it before the owner is asked.
This review is AI only. What `elab` accepts changes, so the owner's yes on the amendment of ADR 0024 is still needed.

## Findings

**L1 (low; a document says less than what happens): an import that rests on an endless import runs with the full 10^9 steps.** `docs/user/ELAB.md:704` ("the steps end most endless definitions in about two minutes"),
`docs/adr/0024-two-checks-of-a-module-file.md` (the rule's last point), `src/bridge/session.fs:360` (`default-fuel lf-check-budget`: an import never goes through `own-budget`).
Case: `Loop` publishes `loop : Nat := (fun x => x x) (fun x => x x)`; `LoopTwo` publishes `second : loop = 0 := Eq.refl 0` (both with `debug.skipKernelTC`); the file has `theorem t : True := (fun (_ : loop = 0) => True.intro) second`.
Pinned Lean: exit 0 in under a second. Ours: still running when my limit ended it at 420 s. At the speed measured for the design (10^8 steps in 127 s) 10^9 steps are about 21 minutes, for each such import. Before the branch the file had status 2 at once,
as `loop` was refused. No wrong answer: out of fuel is never accepted.
Repair: words. For instance: "end most endless definitions in about two minutes; an import that rests on one can take about twenty". I would not lower an import's steps: Mathlib's dearest theorem needs 226 million, more than `assumed-fuel`.

**L2 (low): `const-first` has no test of its own, and nothing sees that it gives the *first* name.** `src/bridge/replace.fs:184-191`. My fault that leaves out `w found? if false exit then` (it then gives the last one) survives
tests/bridge/{ask,add-decl,inductive,session,recheck}.fs. Three callers use it, one of which (`stand-in-of`) tells the user the name. Repair: three lines in tests/bridge/terms.fs, which tests the other walks (two constants that fit, none, one below a `let`), and that fault in tr-witt.toml.

**L3 (low): the condition "the culprit is in no module" is not tested.** `src/bridge/recheck.fs`, `import-text`: `cl-culprit mp-home 0< 0= and`. Left out, tests/bridge/recheck.fs passes. I found no way to reach it in pass 2 (a constant in no module is refused
before the kernel sees it), so by the coverage rule it needs a test, or a comment that begins "unreachable:". Keep the condition: without it a module number of -1 would be looked up.

**L4 (low): two of `judge-assumed`'s last three words can go without a test noticing.** `src/bridge/session.fs`, `lf-check-over lf-env-finish lf-meter-stop`. Without `lf-check-over`: the first step had the same terms and limit and was `rejected`, not `full`,
so I take it for unreachable, and right to keep. Without `lf-meter-stop` a memory limit stays armed after the step: one line in the test (a limit set, a wrong import assumed, the meter's limit is 0 after) and a fault.

**L5 (low): two planted faults are caught by a crash, not by an answer.** `trwitt-blocks-too` and `trwitt-said-too-early` end with exit 139. The second because the test executes a hook that is 0. `assumes?` in place of `assumes-hook @ execute` in `would-assume?` would need a unit; `assumes-hook @ dup if execute then` is enough.

## 1. The findings of the design's review

| Finding | State |
| --- | --- |
| F1 a hostile import keeps `elab` busy | Brake 1 built (`assumed-fuel`, 10^8). The rest is told to the user (ELAB.md, bold), to the owner (ADR 0024, point 5) and is plan row 9.4.9zzh. True but for L1 |
| F2 status 0 where pinned Lean refuses | Not built, honestly named. ELAB.md says it in plain words: Lean stops with `unknown constant`, LeanForth goes on, the status stays 0, it is no false theorem, and code that catches the error goes another way. My cases show just that (UHPNew and UHPOld 0, Lean 1; UBranch 1, Lean 0). ADR 0024 says that more files can meet it now. Plan row 9.4.9zzi. The reason given for not repairing it outside the kernel is right |
| F3 the guard asked too late | Closed: once, first in `accepted-one`; see 2 |
| F4 wording for a constant put in by code | Closed: "it uses 'W', which was another constant when it was elaborated" |
| F5 the reason names the module | Closed (`import-text`) |
| F8 a constant that names itself | Closed: refused, status 2 (USelf, USelfN; the trial gave 1 and 3) |
| own name and own parameters in the audit | Closed, with a fault each |
| the simpler remedy | Plan row 9.4.9zzj, fairly put |

## 2. Trust

- **Every way to an "accepted" line goes through `accepted-one`.** `.accepted` has that one caller. `accepted-one` is reached from `held-one` alone: from `final-one` (a run that ends) and `stopped-one` (one cut short). The JSON and the text form are chosen after it. `relaxed-one` and `stand-in-one` do not ask the guard;
  they never say accepted and count nothing as proved, so I ask for nothing there.
- **A `module` file never tells of pass 1.** `partial?` is false for it, `second-check` closes that session, and `exported-pass false`, `recheck`, `library-plan.fs` and `library-session.fs` all go through `ks-over!`, which clears the hook. So the library process and the checking copies of `--all` cannot assume. In `--all` the first half hands over what is declared, not a verdict.
- **`--trust-imports`:** `followed?` asks when an import is rejected, and `begin-pass` sets the answer before the pass. Both orders are tested. UWrong, UEvil, USmug and WUse (right only by its hidden part) give status 2 with it.
- **`assumable?` .. `own-budget`:** the hook is asked for `rejected` only, after the relaxed check and before the check for warnings, so a constant "accepted with a warning" is not assumed. The second step has its own full budget, as the budget is a setting that each check reads. The count rises before the slot is kept, the safe side. `ks-close` erases it with the slots it counts.
- **Full memory (not run last time).** All memory taken in the hook, then 0 to 1,140 pieces given back in steps, 79 runs through `add-decl`: either the add is right, or the THROW -524 goes out. `ks-assuming` was off after each, the session not broken, and the first add after the series was right.
- **Full return stack (not run last time).** 100 depths, one call apart, around the edge (3,729 calls): accepted up to the edge, refused from there on, nothing left on. **I did not get a THROW inside the assumed step this way:** the first step needs the same stack and fails first. That case rests on the author's test (`assumed-odd`, 7 for a ConstantInfo) and on its fault `trwitt-flag-stays`, which is caught.

My attack cases on the built code (private clone and seeds): URight 0, UWrong 1, UWrongB 1, UPlain 1, UEvil 1, WUse 0, UExample 1, UPassing 0, USmug 2, UAgain 2, UBranch 1, UHPNew 0, UHPOld 0, UEXP 1, UThrow 1, USelf 2, USelfN 2, UMal 2, UBad 2.
With `--trust-imports`: UWrong, UEvil, USmug, WUse 2. As expected everywhere; UBad's report is the trial's, byte for byte but for the time. `--json --all --compare-all --results` over 8 files: 0 1 1 1 1 0 1 0, all compared with Lean's module files; the reports differ from the trial's only in the longer reason and in `firstCheckTaken`, a field of slice 3 that this branch does not have.

## 3. `missing-in-public-declared-by-importer`, 2 -> 1

Right. N7's `claim_holds` proves N7's hidden `Claim`, which is `True`. The file declares its own `Claim := False` and proves `False` by `claim_holds`. Over the real constants that proof has type `True`, so it is ill typed, and `rejected` says so. Status 2 was given only because the import could not be judged in pass 1.
`Claim` itself is still told as not supported, with both modules. The worst status wins, which is 1. ADR 0024, the plan row and the case say it.

## 4. Forth

**Reuse.** `const-first` replaces two hand copies (`stand-in-step`, `mention-step`) and `val-first` moved to the module of the fields it reads; both have three users now, and no copy is left. `walk-f` holds an xt here and a Lean closure in the extern walks: `walk-free` counts neither down, so this is safe.
`mentions?` stopped at a flag and now stops at a name; a name is never 0, so the answer is the same. Searched for a word that says whether a constant names itself (closure, compare, data, add-decl): none. No general helper was written by hand. `check-duplicates.py`: none new or grown. `check-lib-callers.py`: clean.
`assumed-step` and `ks-ask` have the same shape (set a field, `catch`, clear, `throw`); two places with different ends, not worth a word yet.

**Style.** Every new word has a stack comment and at most 4 lines; no new global; two fields in `/ks` and one cell in `ks-over`, both records of the context, so nothing new for parallel use. Names say what they do. No dead code. `check-forth-quality.py`: ratchet holds.

| File | Words | 1-2 lines | 3-5 | over 5 | globals |
| --- | --- | --- | --- | --- | --- |
| session.fs | 172 | 69% | 30% | 0 | 2 |
| recheck.fs | 147 | 61% | 38% | 0 | 4 |
| replace.fs | 66 | 86% | 13% | 0 | 2 |
| decl.fs | 69 | 86% | 13% | 0 | 1 |
| add-decl.fs | 216 | 60% | 39% | 0 | 6 |
| inductive.fs | 134 | 65% | 34% | 0 | 3 |
| elab.fs | 313 | 55% | 44% | 0 | 13 |

**Tests by class.** Pass and fail with every outcome, malformed (loose variable, metavariable, unknown constant, name and parameter twice), interfaces (text, `--json`, `--trust-imports`), workflows (module cases, also `--all`), state (THROW, count and hook gone with the session), resources (fuel): present. Missing: L2 to L4.
**Planted faults.** The branch's 22: all caught (my run). Nine of mine: 4 caught; survived `rv-const-last` (L2), `rv-module-own` (L3), `rv-assumed-over` and `rv-assumed-meter` (L4), and `rv-line-check` (`one-line` left out; older code, tried with tests/bridge/session.fs alone, so not counted against the branch).

## 5. Documents

ADR 0024 (amendment), 0025, 0026, BRIDGE.md, ELAB.md, BI-34 and the plan rows are true against the code and what I ran, but for L1. The part for the owner is plain, names both things that remain, and says that the status is "proposed". `check-adr-status.py` and `check-doc-links.py` pass.
The log row and the saved copy of this review in `docs/development/forth-reviews/` are still to be made.

## Run and not run

Run, all on a private clone of `3a5441142`, Gforth 1.0.0 (gforth-fast), pinned Lean 4.35.0: the 19 cases, 4 of them with `--trust-imports`, the list of 8, ULoopTwo (ended at 420 s), the private unit test of memory and stack, 31 planted faults with the branch's `scripts/mutants.py`, metrics and the quick checks.
Not run: the 17 files of Mathlib, the tier, `cover-changed`, the branch's module cases (all recorded by the author), Gforth 0.7.3 and plain `gforth`, UHeadless and ULoops again, ULoopTwo to its end, any planted fault of the older lists, a memory limit of the process below 6 GB in a whole `elab`.

## Findings of the design's review

The same reviewer, 2026-12-25 and 26, on the design and its trial, verdict FIX FIRST. The cases are the reviewer's own files; those of them that became tests are in `tests/elab/modules.txt` (`assumed-*`, `hidden-type-*`). How each ended is in section 1 above.

| No | Severity | Finding | Case |
|---|---|---|---|
| F1 | high (to be settled before the merge, by a brake or by the owner's yes to a documented limit) | A smaller fuel does not end the loops. Time is not proportional to fuel when the spine of an application grows | `Loops`/`ULoops`, `lGrow` |
| F2 | medium | Status 0 where pinned Lean refuses the file, now also over assumed constants (2 before). The fault is older than this design, but the design says "nearer to Lean" and does not name it | `HP`/`UHPNew`, `UHPOld`, `UBranch` |
| F3 | medium | The second lock is planned in two places; a third place prints verdicts from slots | `cli/elab.fs:1020` |
| F4 | low | "Imported constant" is not what the code does: a constant that the file's own code put into the map without a kernel is assumed too | `USmug` |
| F5 | low | The message for a wrong import does not say where it is or that Lean accepts the file | `UWrong` |
| F7 | low | An assumed slot records no dependencies and no axioms, so if one ever leaked it would read "axioms: none" | `judge-taken`, `env-publish.fs:475` |
| F8 | low | A constant that rests on itself is assumed (a cycle of two is not); today it is refused | `Self`/`USelf`, `USelfN` |
| F6 | low | `--all` on the author's four small files used no library at all, so that row showed less than it says | author's `t-all.out`; my `all1` |

## Answers

By the author of the branch, 2026-12-26. No product code changed for them, only one comment in `src/bridge/session.fs`.

- **L1: repaired, in words.** `docs/user/ELAB.md` and the amendment of ADR 0024 (the rule, and "What remains") say that an import that rests on an endless one keeps the 10^9 steps of every import: about twenty minutes, by estimate, for each. An import's steps are not lowered.
- **L2: repaired.** Four cases in `tests/bridge/terms.fs` (the first of two in either order, one below binders, none); fault `trwitt-first-is-last`.
- **L3: repaired by a test.** Pass 2 does not reach the condition today, so `tests/bridge/recheck-cases.fs` asks `import-text` itself with a name of no module; fault `trwitt-homeless-told`. That fault ends in a crash, which is what the condition prevents; its reason says so.
- **L4: `lf-meter-stop` repaired by a test** (`assumed-within` in `tests/bridge/session.fs`; fault `trwitt-limit-stays`). **`lf-check-over` has no effect there today:** the steps of the audit make nothing that a memory limit counts, and the test shows that a limit of one byte does not end them. It is kept, as every check of the kernel ends so; the comment before `marked-if-axiom` and `judge-assumed` says why. No fault for it: none could be caught.
- **L5: repaired.** `trwitt-said-too-early`: the test asks a hook only when there is one. `trwitt-blocks-too`: the fault now lets a block through without asking whether it names itself, which crashed, so that the test's answer is what catches it. Both end with exit 1.
