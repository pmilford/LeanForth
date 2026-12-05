# Forth review: simp family slice 4 (2026-12-05)

The independent forth-reviewer's report on branch `simp-family-4b` (plan 9.4.8z19, slice 4: `by-dsimp`
and `by-simp-all`), in full; its scratch paths are described in words (machine-local, not in the
repository) and its worktree paths shortened to paths in the repository. The fixes are under
[Resolution](#resolution), on branch `simp-family-4c`.

## The review

**Range reviewed:** fa48c100..e2ede14c, branch `simp-family-4b`, 7 commits, head e2ede14c. I worked in a read-only worktree of the repository. Probes, fault copies and scratch files are in my scratch folder (machine-local).

**Findings by severity:** Blocking 3, Major 1, Minor 5, Low 6 (15 in total).

**Verdict: may merge after fixes.** B1–B3 must be fixed before the merge. M1 is a one-token fix; make it here, or cite a plan row. The Minor and Low findings are fixed in the branch or recorded as plan tasks.

**Kernel, core and import:** no file under `src/kernel`, `src/core`, `src/import`, `src/cli` or `src/lib` changed (`git diff --stat fa48c100..e2ede14c` over those paths is empty). No owner gate is triggered.

**Trust:** nothing found lets an untrusted result authorise a proof. Every acceptance still goes through the kernel. B1 is an acceptance of text Lean refuses, not an unsound proof.

---

### Findings

#### Blocking

**B1. `'*` is accepted in dsimp's brackets, which Lean's dsimp syntax does not have.**
- **Where:** `src/front/simp/args.fs:158-160`, `sar-star-item`. It refuses `'*` only for the simp_all kind:
  ```forth
  : sar-star-item ( -- )
    sar-simp-all? if lfa-e-simp-all-star lf-tac-stop then true sar sar-star ! ;
  ```
- **Lean:** `Init/Tactics.lean:743-744`. dsimp's brackets allow only `simpErase <|> simpLemma`, the same as simp_all at :735-736. Lean answers the parse error "unexpected token '*'; expected ']'".
- **Probes:**
  - q02 `by-dsimp-only[ '* ]`: LeanForth ACCEPTED (`d_star_only: accepted; axioms: none`); Lean `q02.lean:36:68: error: unexpected token '*'; expected ']'`.
  - q03 `by-dsimp-only[ ' Nat.add_zero '* ]`: LeanForth ACCEPTED; Lean gives the same parse error.
  - q18 `by-dsimp[ '* ]`: LeanForth 99 (unsupported), not Lean's error.
  - Because `sar-erase-local` checks `sar-star`, `'* -' h` is accepted for dsimp too.
- **Test gap:** no test or fault covers `'*` for dsimp. `sa4b-star-taken` covers simp_all only.
- **Fix:**
  ```forth
  515 lfa-lean s" unexpected token '*'; expected ']'" lfa-code: lfa-e-star-item
  \ '* : neither dsimp's nor simp_all's syntax has one (Init/Tactics.lean:735,
  \ 743; Lean's parse error, 515).
  : sar-star-item ( -- )
    sar sar-kind @ sar-k-simp <> if lfa-e-star-item lf-tac-stop then true sar sar-star ! ;
  ```
  - Add `T{ ... s" by-dsimp-only[ '* ]" emptied -> 515 0 }T` to `tests/front/tactics/dsimp/test.fs`.
  - Add a wrong twin `w-star.lf` with its Lean twin in `dsimp-wrong.lean`.
  - Add a fault that turns `sar sar-kind @ sar-k-simp <>` back into `sar-simp-all?`.
  - Say it in D.17.

**B2. dsimp's skipInstances is decided by binder kind, not Lean's FunInfo `isInstance`. This re-implements an existing word with a different rule.**
- **Where:** `src/front/transform.fs:166-177` (`xf-lam-at`, `xf-lam-instance?`, `xf-instance?`). An argument is skipped iff its binder is inst-implicit: `lf-meta-param drop lf-binder-instance =`, and `lf-binder-of ... lf-binder-instance =` for a lambda head.
- **Lean:**
  - `Transform.lean:138-146` skips `info.isInstance` of `getFunInfoNArgs`.
  - `FunInfo.lean:111` defines `isInstance := className?.isSome && !decl.binderInfo.isExplicit`.
  - So Lean also skips an implicit binder of class type, and visits an inst-implicit binder whose type is not a class, such as `inferInstance {α} [i : α]` and `inferInstanceAs`.
- **Existing word:** `congr-thms.fs:119` `lf-param-instance?` (`ck-instance?`, :73-76) already implements Lean's rule, and `simp/main.fs:362` (`sm-way`) uses it for simp itself. So dsimp and simp now disagree inside LeanForth about which arguments are instances.
- **Probe:** I could not show this with a probe. LeanForth text has no `@`-application, and the slice's implicit-class binders are on theorems only, whose applications are proofs and are not visited. It is a difference from Lean in the term dsimp produces (Mathlib definitions with `{inst : C}` binders reach it), and a reuse failure. Both block under the owner's rules.
- **Fix:**
  - Move `lf-param-instance?` (`ck-instance?`'s body) into `fun-info.fs`: it is FunInfo's field and transform.fs can load fun-info.fs.
  - Use it in `xf-instance?`:
    ```forth
    : xf-instance? ( k -- flag )   \ part k > 0 of an application: FunInfo's isInstance
      1- 0 xf-image@ dup lf-term-lam? if xf-lam-instance? exit then
      xf-n 1- lf-meta-fun-deps lf-must over >
      if lf-param-instance? lf-must else drop false then ;
    ```
  - Give `xf-lam-instance?` the same rule: kind not explicit, and the domain's head past its pis a class (`ck-class?`).
  - Add a test with an implicit class binder and an inst-implicit non-class binder, built through the unit API.

**B3. New shared word `lf-menv-ctor-params`, with the older copies left in place (library-first rule: every existing copy is replaced in the same branch).**
- **New word:** `src/front/meta-env.fs:491-493` `lf-menv-ctor-params ( d -- n outcome )`.
- **Copies still reading the same field:**
  - `src/front/whnf.fs:399-400` `wc-ctor-params`: `lf-meta-const-decl drop lf-menv-data lf-ict-params lf-more-field`.
  - `whnf.fs:335-337` `wc-ctor-arity`: the same params read.
  - `src/front/elab-term.fs:362-363` `et-params`: the same read with its own failure.
- **Alias:** `whnf.fs:633` keeps `synonym ws-params lf-menv-proj-params` for its one caller (whnf.fs:635).
- **Fix:**
  ```forth
  : wc-ctor-params ( ctor -- n ) lf-meta-const-decl drop lf-menv-ctor-params drop ;
  : et-params ( c -- p outcome )
    lf-menv-ctor-params dup ok? 0= if 2drop et-unported then ;
  ```
  - Rename whnf.fs:635's call to `lf-menv-proj-params` and delete the synonym.

#### Major

**M1. `sm-of-nat?` requires exactly 3 arguments; Lean's `isOfNatNatLit` allows 3 or more.**
- **Where:** `src/front/simp/main.fs:197-199`: `r@ 3 = and`.
- **Lean:** `Main.lean:39-40`: `e.getAppNumArgs >= 3`.
- **Why it matters now:** the word was moved here unchanged (it read `r@ 3 =` at fa48c100, main.fs:225), but this branch makes it dsimp's `doNotVisitOfNat` test too, through `dsp-not-visited` → `sm-literal?`.
- **Effect:** a numeral of function type applied to an argument, such as Mathlib's `@OfNat.ofNat (ι → M) 1 _ i`, is visited by LeanForth. Its raw literal is folded by `sm-fold-lit`, giving a term different from Lean's (or a 99). Lean marks the node done.
- **Probe:** cannot be shown with the Init slice, which has no function-typed numeral.
- **Fix:** `r@ 2 > and`, with a unit test on a 4-argument `OfNat.ofNat` built with the app builder.

#### Minor

**m1. Lean's stale-rule quirk in simp_all is ported faithfully but no test pins it.**
- **Lean:** `SimpAll.lean:100` erases `.fvar h` only, so the previous `.other id` of an entry that changes twice stays in the set.
- **LeanForth:** `sal-new` (`src/front/simp/simp-all.fs:111-113`) does the same.
- **My probe a23:** `(h1 : p ∧ a + 0 = b) (h2 : b + 0 = c) : q`, `simp_all only [Nat.add_zero, true_and]`. In round 3 the stale rule `p = True` (and `a = b`) clears h1. LeanForth's unsolved-goals message equals Lean's exactly (`a b c : Nat / p q : Prop / h2 : b = c / ⊢ q`).
- **My fault `rv-sal-erase-id`:** erase `sae-id` instead of `.fvar`. It survives simp-all/test.fs and check.py. A copy whose test is probe a23 catches it (`rv-sal-erase-id-probe`).
- **Fix:** add a23 and a24 with their Lean twins to `simp-all.lf` / `simp-all.lean`, and the fault to `faults.d/simp-family-4b.toml`.

**m2. D.17 does not list the dependent-hypothesis refusal.**
- **Where:** `docs/user/LANGUAGE_REFERENCE.md:4116` and the 99 list at 4186-4194.
- **Probe q05:** `at[ x h ]` where `h` depends on `x`. LeanForth answers 99, from `lf-goal-replace-local-decl-defeq` (`meta-tactic/assert.fs` `mat-free`). Lean accepts: `replaceLocalDeclDefEq` changes the type in place.
- **Fix:** add "a hypothesis another local depends on" to D.17's 99 list. The sentence "work as `by-simp-only[ ]`'s" overstates this case.

**m3. Stale "On all of Init" numbers.** Every stale number I found:
- **D.12** (`LANGUAGE_REFERENCE.md:3690-3694`): "Init's 640 one-line `simp` … proofs", "57 are accepted", "385 can be written", from the 2026-11-26 measurement. The implementer's harness now reports 348 of 787 with `SIMP_INIT_EQNS=1` and 265 without. I did not re-run the harness.
- **D.18** (4271-4275): 121 / 118 written / 96 accepted / 15 answer 99 leaves 7 written proofs that are neither accepted nor 99, unexplained. The 99 breakdown 10 + 2 leaves 3 unexplained.
- **`docs/development/TACTIC_INVENTORY.md:23`:** "57 of Init's 640 one-line simp proofs".
- **`docs/design/TACTIC_SIMP.md:380`:** "57 of Init's 640 one-line simp proofs accepted".
- **`docs/project/PROJECT_PROGRESS.md`:** not touched by the branch. Its newest simp entry says "236 of 640" (2026-12-04). Update it with the status change.

**m4. `ds-cand-with` takes 7 inputs, one of them an xt.**
- **Where:** `src/front/simp/default-set.fs:102-103`.
- **Factoring:** the shared prefix and the stop test as words; no xt is passed and the step keeps the 6-item state `any?` needs.
  ```forth
  : ds-take ( e base e0 h0 step0 k -- e base e p extra ) >r 2drop drop 2dup r> ds-pair ;
  : ds-stop? ( e' h step -- e' h step flag ) dup lf-simp-continue <> ;
  : ds-cand? ( e base e0 h0 step0 k -- e base e' h step flag ) ds-take lf-simproc-try ds-stop? ;
  : ds-dcand? ( e base e0 h0 step0 k -- e base e' h step flag ) ds-take ds-try-d ds-stop? ;
  ```

**m5. `lf-simp-add-decl-as` now keeps three cells on the return stack.**
- **Where:** `src/front/simp/theorems.fs:281-283`. The perm flag added `>r … r>` around the existing `2>r 2r@ drop … 2r>`.
- **Factoring:** claim the record first, as `lf-simp-add-hyp-as` (:292-294) already does. Check that `sth-decl-flags` does not need the forced root.
  ```forth
  : sth-rooted ( d post -- k n perm )   \ d's keys, its tree's root built first
    >r sth-decl-keys r> 2over drop swap sth-forced ;
  : sth-decl-record ( d post o -- d post t ) >r 2dup sth-decl-flags r> sth-origin-of ;
  : lf-simp-add-decl-as ( d post o -- )
    sth-decl-record -rot sth-rooted sth-perm! sth-insert ;
  ```

#### Low

**l1. `sal-loop` has no round bound** (`simp-all.fs:125`, `begin … until`). Lean relies on maxHeartbeats; LeanForth has none, so a non-terminating simp_all would run until a store fills. I found no input that does this: probe q23, a looping rfl rule, answers 99 in 1.9 s against Lean's "maximum recursion depth". Fix: bound the rounds with a fuel count answering 99, or document the gap.

**l2. `sm-reapplied` is a hand-written O(n²) loop over the arguments** (`main.fs:243`, `0 ?do i sm-arg+ loop`). `lf-meta-app-arg` walks the spine for each argument.
- It is Lean's `mkAppN f e.getAppArgs`, a general term operation buried in simp.
- The shape `n 0 ?do i X lf-mk-app loop` is also at `meta-tactic/apply.fs:188`, `generalize.fs:104`, `revert.fs:127`, `simp/simprocs/core.fs:56` and `simp/congr.fs:91`.
- Suggested word for `meta-spine.fs` or `app-builder.fs`, then used by `sm-proj-cont`:
  ```forth
  : lf-mk-app-args-of ( f e -- f' )   \ mkAppN f e.getAppArgs, O(n)
    dup lf-meta-app? 0= if drop exit then
    dup lf-term-second@ >r lf-term-first@ recurse r> lf-mk-app ;
  ```
- Not blocking: no existing word does it. Plan it with the other loop copies.

**l3. The tactic plumbing chain now has five copies.** `tds-tac`/`tds-lifted`/`tds-ported` (`tactics/dsimp.fs:44-46`) and `tsl-*` (`tactics/simp-all.fs:41-43`) repeat simp.fs:45-47, simp-only.fs:43-45 and simpa.fs:155-157; they differ only in the inner xt. Under the 2026-11-19 clean-up rule (a shared word would be about as long as each copy) they can stay. Record a plan task if a sixth copy comes.

**l4. Stale duplicate-baseline members.** `tests/duplicates-baseline.json:1389-1390` still lists `src/front/simp/main.fs:sm-kept-node?` and `sm-split?` in group b441222231c7. Both words were removed in this branch; the group records 23 copies and `--explain` finds 21. Refresh the entry.

**l5. No test of a let variable under dsimp.** My fault `rv-dsp-reduce-no-fvar` (dsimpReduce's `reduceFVar` call dropped from `dsp-reduce`, `dsimp.fs:84`) survives. Only a let free variable reaches the 99 in `sm-fvar`. Add a unit test with a let local, or record the block in the baseline as unreachable with its reason.

**l6. A fault in `sm-reapplied` hangs the dsimp test** instead of failing it. `rv-sm-reapplied-first-lost` (first extra argument dropped) was caught only by mutants' 900 s timeout, with gforth at 100% CPU. A walk somewhere has no step bound under an ill-formed reapplication. Worth a short look; no reachable hang was found without the fault.

#### Answers to the brief's baseline questions
- **fc8626296052** (`f f-base @ + s slab-at`): no slab library word now. The shared part is `+ s slab-at`, two words; each site fetches its own frame and base. A `slab-at+ ( k base slab -- addr ) >r + r> slab-at` would shorten no site. My grep finds 15 sites of `… + X slab-at` in src/front, including `2* +` pairs. Keep the group as accepted.
- **`sm-ctx-arrow?` in eba24912:** a true false positive (`--explain`: the guarded `dup a? if b else drop false then` idiom of different words).
- **forth-quality-baseline, 3 globals each for `tactics/dsimp.fs` and `tactics/simp-all.fs`:** these are the three `lf-tactic:` registrations per file, written at load. This matches the other tactic files and is acceptable.

---

### Probes: LeanForth against pinned Lean 4.35.0

I wrote 57 probes with Lean twins (Lean run as `lean -j 1 -DwarningAsError=true`). "EQ" means the LeanForth dump equals Lean's dump node for node, helper lines included.

| Outcome | Count |
|---|---|
| Both accept, terms EQ | 32 |
| Both accept, terms different | 0 |
| LeanForth accepts where Lean refuses | 2 (q02, q03 → B1) |
| Both refuse | 17 |
| LeanForth 99 where Lean accepts | 6 |

**dsimp:**

| ID | Probe | LeanForth | Lean | Result |
|---|---|---|---|---|
| q01 | Function.comp at h | acc | acc | EQ |
| q02 | `by-dsimp-only[ '* ]` | **ACC** | parse error | B1 |
| q03 | `[ ' Nat.add_zero '* ]` | **ACC** | parse error | B1 |
| q04 | at[ * ] | acc | acc | EQ |
| q05 | at[ x h ], h depends on x | 99 | acc | m2 |
| q06 | no progress at h | 514 | no progress | same |
| q07 | (a, b).2 | acc | acc | EQ |
| q08 | id a = a, only | 514 | no progress | same |
| q09 | [id] | acc | acc | EQ |
| q10 | [Nat.pred] on 0 | acc | acc | EQ |
| q11 | rfl and non-rfl rules mixed | acc | acc | EQ |
| q12 | target becomes True | acc | acc | EQ |
| q13 | hypothesis becomes False | acc | acc | EQ |
| q14 | at[ h h ] | acc | acc | EQ |
| q15 | default set, Fin (2+3) and Fin (1*4) | acc | acc | EQ |
| q16 | h : (fun q => q) p | 73 | no progress | both refuse |
| q17 | at[ * ] with a non-prop local | acc | acc | EQ |
| q18 | `by-dsimp[ '* ]` | 99 | parse error | B1 |
| q19 | hypothesis becomes True and is kept | 89 | unsolved goals | message identical |
| q20 | only [Nat.add_comm] | 514 | no progress | same |
| q21 | a + 0 = a, only | 514 | no progress | same |
| q22 | only [h], h not rfl | 514 | no progress | same |
| q23 | looping rfl rule | 99 | max recursion | both refuse |

**Plain simp after this branch's two behaviour changes** (the "base" column is the same probe at fa48c100):

| ID | Probe | LeanForth | Lean | Base | Result |
|---|---|---|---|---|---|
| s01 | binder domain dsimp'd | acc | acc | 99 | EQ |
| s02 | lambda domain dsimp'd | acc | acc | 99 | EQ |
| s03 | post rewrite needing unification | 99 | acc | 99 | |
| s04 | Eq α dsimp'd | 99 | acc | 99 | |
| s05 | ite with a fixed argument dsimp'd | 99 | acc | 99 | |
| r01 | perm lemma present, unused | acc | acc | 99 | EQ |
| r02 | perm lemma fires | 99 | simp no progress | 99 | |
| r03 | h : True as a rule | acc | acc | 99 | EQ |
| r04 | | 500 | simp no progress | | same |

**simp_all:**

| ID | Probe | LeanForth | Lean | Result |
|---|---|---|---|---|
| a01 | chain of 3 | acc | acc | EQ |
| a02 | order in unsolved-goals message | 89 | unsolved | message identical |
| a03 | duplicate hypotheses | acc | acc | EQ |
| a04 | True cleared, then exact | acc | acc | EQ |
| a05 | and-hypothesis | acc | acc | EQ |
| a06 | aux helper | acc | acc | EQ |
| a07 | k : h = h | 99 | acc | pre-existing has-cast congr |
| a08 | iff | acc | acc | EQ |
| a09 | ¬ a = b becomes False | acc | acc | EQ |
| a10 | order message, a True hypothesis cleared | 89 | unsolved | message identical |
| a11 | target only | acc | acc | EQ |
| a12 | try (509), then rw | acc | acc | EQ |
| a13 | bracket rule that is also a hypothesis | acc | acc | EQ |
| a14 | several rounds | acc | acc | EQ |
| a15 | self-rewrite | acc | acc | EQ |
| a16 | ∀ over a non-prop binder | acc | acc | EQ |
| a17 | arrow with a non-prop domain | acc | acc | EQ |
| a18 | default simp_all | acc | acc | EQ |
| a19 | hypothesis becomes False | acc | acc | EQ |
| a20 | -' h | 89 | unsolved | message identical |
| a21 | contextual arrow p → q | 99 | acc | documented in D.18 |
| a22 | simp_all [*] | 515 | parse error | same |
| a23 | stale .other rule | 89 | unsolved | message identical (m1) |
| a24 | stale rule closes the goal | acc | acc | EQ |
| a25 | dependent hypothesis is not an entry | 89 | unsolved | message identical |

**Re-run of the slice-3 probes:** all 52 probes of the slice-3 review were re-run at e2ede14c.
- No answer changed. For the 50 with recorded output, the check output is identical apart from the exit-code line, and all 29 dumps of accepted probes are identical.
- p77 and p78 had no recorded check file: at head p77 is accepted, and p78 answers 517 with Lean's "Type mismatch: After simplification" error.

---

### Planted faults (my own, in copies made by `scripts/mutants.py`)

I planted 17 faults. 12 were caught by the slice's tests, 1 more was caught only by my probe a23, 2 are equivalent, and 2 are test gaps. With `A && B` the first command that fails catches; every catch under 7 s was the Forth test file.

| Fault | Word | Test | Result |
|---|---|---|---|
| rv-sal-same-inverted | sal-same? | simp-all test.fs | caught (3.3 s) |
| rv-sal-one-round | sal-loop | simp-all test.fs | caught |
| rv-sal-assert-all | sal-final | simp-all test.fs | caught |
| rv-sal-erase-id | sal-new | test.fs + check.py | **SURVIVED** (m1) |
| rv-sal-erase-id-probe | same fault | reviewer probe a23 | caught |
| rv-sal-readd-inv | sal-readd | simp-all test.fs | caught |
| rv-dg-true-skipped | dg-target? | dsimp test.fs | caught |
| rv-dg-refl-skipped | dg-target? | dsimp test.fs | caught |
| rv-dg-hyp-always-replaced | dg-hyp | dsimp test.fs + check.py | survived, equivalent¹ |
| rv-dsp-proofs-visited | dsp-not-visited | dsimp test.fs | caught |
| rv-dsp-literal-visited | dsp-not-visited | dsimp test.fs | caught |
| rv-dsp-reduce-no-fvar | dsp-reduce | dsimp test.fs + check.py | **SURVIVED** (l5) |
| rv-xf-instances-visited | xf-skip? | dsimp test.fs | caught |
| rv-spp-erased-rule | preprocess.fs getPropHyps | simp-all test.fs + check.py | survived, equivalent² |
| rv-with-cut-throw-uncut | lf-with-cut | simp-all test.fs:114 | caught |
| rv-sm-reapplied-first-lost | sm-reapplied | dsimp test.fs | caught by 900 s timeout (l6) |
| rv-ds-cand-flag | ds-cand-with | dsimp test.fs then simp-procs test.fs | caught (30.9 s) |

¹ `lf-goal-replace-local-decl-defeq` returns the goal itself for an equal type (`assert.fs:245` `mat-equal?`), as Lean's `replaceLocalDeclDefEq` does.
² `rewrite.fs:164` skips erased origins when it matches, as `Rewrite.lean:284` (`inErasedSet`) does, so adding an erased hypothesis's rule changes nothing.

I did not re-run the implementer's 55 faults (`faults.d/simp-family-4.toml`, `simp-family-4b.toml`); their tier did.

---

### Reuse (FORTH_REVIEWER.md step 3a)

**What I searched:**
- `src/lib` combinators: `ok-each`, `ok-fold`, `any?`, `all?`, `run-each`, `cells-each`, `slab-*`.
- By name and by shape across src/front: projectCore? and reduceProj? ports, constructor numParams reads (`lf-ict-params`), argument-reapplication loops (`?do … lf-mk-app loop`), bounded lambda and pi descents, True/False tests, isInstance and FunInfo words, the tactic plumbing chain, and every new loop in the diff (`?do`, `do`, `begin … while/until`, `+loop`).

**Tool results:**
- `python3 scripts/check-duplicates.py`: "183 baseline groups, each with a reason, none new or grown".
- `python3 scripts/check-duplicates.py --new-words --base fa48c100 --head e2ede14c`: "new small copies: none".
- `--explain` for b441222231c7, fc8626296052 and eba24912d740.
- `python3 scripts/check-lib-callers.py`: "every src/lib/ file is used outside lib/ or listed with a plan row" (bigint.fs has tests only, plan FE1i-4).

**Reuse findings:**
- B2: `xf-instance?` re-implements `lf-param-instance?` with a different rule.
- B3: `lf-menv-ctor-params`'s older copies are still in place.
- l2: the `sm-reapplied` loop family.
- l3: the tactic plumbing chain.

**Reused well:**
- the `lf-scope` record replaced three copies.
- `lf-with-cut` shares `mm-cut-catch` with `lf-with-record` and `lf-with-cells`.
- `lf-menv-proj-params` was moved out of whnf.fs.
- `run-each` and `run-any?` are used for hypotheses.

The `projectCore?` field read in `sm-field` (main.fs:228-229) parallels whnf.fs's private `wc-field`, which works on a spine slab. That is not a copy of a callable word; note it for the planned projection clean-up.

### Re-entrancy (step 4a)

No new module-level mutable state is written after loading.

**New globals, all written at load:**
- 6 `lf-tactic:` registrations: by-dsimp, by-dsimp[, by-dsimp-only[, by-simp-all, by-simp-all[, by-simp-all-only[.
- 3 `lfa-code:` entries: 509, 514, 515.
- Constants: `so-k-other`, `sar-k-*`, `sm-let-tags`.
- Two deferred hooks, `lf-simp-dprocs` and `lf-simp-dsimp` (main.fs:341, 347). Only `default-set.fs:121` and `dsimp.fs:90` set them, at load. Tests re-point `lf-simp-dprocs` in `simp-procs/test.fs:317-321`.

**Run state is in context records and slabs:**
- `sm-ctxl` (context-record, set by `cell-with` and restored on every exit).
- `sal-entries` and `sal-frames` (context-slabs, cut by `lf-with-cut` / `lf-with-record`).
- `xf-xs` (context-slab).
- `/lf-scope` inside the `xfa` and `sa` frames.
- the `sar-kind` field of the existing `sar` record.

### Coverage classes (TEST_COVERAGE_REVIEW.md)

| Class | dsimp (`dsimp.fs`, `goal.fs` dg-*, main.fs reduceStep, transform) | simp_all (`simp-all.fs`, `lf-with-cut`, `lf-apply-simp-result`, origins, perm, contextual) |
|---|---|---|
| 1. Every outcome | accepted (12 twins), rejected (514, 89), 99 (u-default-eq) | accepted (14 twins), rejected (509, 89, 515), 99 (u-arrow) |
| 2. Malformed input | **`'*` missing (B1)** | `'*` → 515, `-' h` tested |
| 3. Interfaces and stack effects | `lf-dsimp-main`, `lf-goal-dsimp` target/at/at+ | `lf-apply-simp-result`, `lf-with-cut` (throw path too), other-origin, contextual |
| 4. Whole workflow | check.py against golden and twins | check.py against golden and twins |
| 5. Resources | slab and heap sweeps | slab and heap sweeps |
| 6. State | set emptied after 0, 514 and 99 | set emptied and `drained?` after 0, 509, 515 |
| 7. Regression pins | steps.golden | steps.golden |

Other new words: `lf-scope` and `lf-menv-*-params` have unit tests in `tests/front/front.fs` and `tests/front/meta-env.fs`.

**Gaps:**
- B1 (`'*` in dsimp).
- B2 (no test of an implicit class binder or a non-class instance binder).
- M1 (no 4-argument numeral).
- m1 (stale-rule quirk).
- l5 (let variable under dsimp).

### Docs
- The D.17 and D.18 console commands run as written: `bin/leanforth check --env tests/front/simp-slice.ndjson --elab-data tests/front/simp-slice.elab.ndjson tests/front/tactics/dsimp/dsimp.lf` and the same for `simp-all/simp-all.lf`. Both exit 0, all 12 and 14 twins accepted, and the quoted lines (`ds_at` / `ds_unfold: accepted; axioms: none`, `sa_p2` / `sa_late: accepted; axioms: propext`) match.
- The `ds_at`, `ds_unfold` and `sa_p2` LeanForth blocks and their Lean twins are verbatim in the test files (checked with a script).
- No "LeanForth proved" wording; the only hit is line 39's disclaimer.
- Wording gaps: B1 (D.17 should say `'*` is refused), m2 and m3.

---

### Forth style

**`python3 scripts/forth-metrics.py --words 10`** on the 21 changed src files:
- TOTAL: 1531 words; 74% of 1-2 lines, 25% of 3-5, none longer; no word without a stack comment.
- Globals 17: CREATE 1 and ME-TABLE 10, both pre-existing in meta-env.fs, plus LF-TACTIC: 6, which are new. Context members 26. No locals.
- 72 deep shuffles, 221 return-stack operations, no line over 90 characters.
- New files:

| File | Words | Shuffles | Return-stack ops | Globals |
|---|---|---|---|---|
| simp/dsimp.fs | 13 | 1 | 0 | 0 |
| simp/simp-all.fs | 33 | 2 | 7 | 0 |
| tactics/dsimp.fs | 7 | 1 | 0 | 3 |
| tactics/simp-all.fs | 7 | 0 | 2 | 3 |

- The longest definitions are 5 lines (me-params!, mv-offset, sar-one, sm-ready and others); none needs a justifying comment.
- `python3 scripts/check-forth-quality.py`: "ratchet holds". It warns about 3 commits without a logged review (8663eebc, 64540e54, 481ef768); this review covers them.

**Style findings:** m4 (`ds-cand-with`, 7 inputs) and m5 (three return-stack cells) need fixing; l2 and l3 are Low. Factorings are written out above. Also:
- `lf-scope-at` (`mvars.fs:283`) reads two adjacent named fields with one `2@`. It is documented and acceptable.
- `lf-simp-false?` inlines `s" False" lf-meta-const-named?` where `lf-simp-true?` uses `sm-true?`. An `sm-false?` would match.
- The rest of the new code reads well: one- and two-line words, named fields throughout, a `CASE` in `sar-one`, `any?`, `ok-each` and `run-each` instead of hand loops, and a load-time check that simp's and transform's step numbers agree (`dsimp.fs:49-51`).

---

### What was run (`ulimit -u 500`, at most 6 threads)

- **Probes:** my own probe runner ran the 57 probe pairs with `JOBS` ≤ 4: `bin/leanforth check` plus `tests/front/elab-dump.fs` in the worktree, and the pinned Lean binary on each twin.
- **Base comparison:** `git archive fa48c100` of `src`, `bin`, `scripts` and the simp slice files into a base folder of my scratch folder, then 10 probes run there.
- **Slice-3 re-run:** a re-run script of mine over the 52 slice-3 probes.
- **Checks:** forth-metrics, check-duplicates (three forms), check-lib-callers, check-forth-quality, and the two D.17/D.18 commands.
- **Planted faults:** `scripts/mutants.py` with two fault lists of my own (16 faults, 3 slots, `LEANFORTH_TEST_JOBS=2`, 900 s timeout; and 1 fault). Both use `--root` on the worktree and `--tmpdir` under my scratch folder; their controls passed.
- **Worktree:** never written. No `.tools` was created or linked. All runs were between 10:00 and 11:00 local time.

### Not checked

- I did not re-run make test, check or tier, `make cover-changed`, gforth-fast, Gforth 0.7.3, or the implementer's faults.
- I did not re-run the Init harness (`make reference-simp-init`). The 348/787, 265 and 96/121 figures are the implementer's.
- Not probed:
  - B2's difference: no LeanForth syntax reaches it.
  - M1: no function-typed numeral in the slice.
  - dsimp's `config[ ]`.
  - contextual `dischargeUsingAssumption?` (which ignores `lctxInitIndices`) and a proof binder `∀ h : p` under simp_all (covered by the implementer's fault `sa4b-proof-binder-taken`).
  - helper numbering beyond a06.
  - performance.
- I did not find the cause of l6's hang.

This AI review does not replace the project's required human review of trusted semantics and interfaces.

**Files:**
- Review scratch: my scratch folder, machine-local (the probes in three folders, the two fault lists, the slice-3 re-run and the base tree).
- Code: `src/front/simp/args.fs`, `src/front/transform.fs`, `src/front/meta-env.fs`, `src/front/simp/main.fs`, `src/front/simp/simp-all.fs`, `src/front/simp/default-set.fs`, `src/front/simp/theorems.fs`.
- Docs: `docs/user/LANGUAGE_REFERENCE.md`.

## Resolution

The fix agent's commits on branch `simp-family-4c`, from `e2ede14c`: `d257c90b`, `ff6f6ada`, `717b67c8`,
`86fb87bb`, `17660674`, `105473c3`, `73c0f914`, `84c54875`, `6fd1d615`, `9e832c40`, `ee88e137`, `b5b5f43d`,
`16a2112d`, `15b3cfb1`, `413d683f` (lines over 90 characters wrapped), `0f1f7855` (documentation), `619b9b0d` (two refusals the branch coverage check found never run) and the commit that adds this record; not yet re-checked by an
independent reviewer. No file of `src/kernel`, `src/core`, `src/import`, `src/cli` or `src/lib` changed. Every
fault named below was run with `scripts/mutants.py --only` and caught: the 12 new faults of `faults.d/simp-family-4c.toml` and the three whose text changed (`sa4b-star-taken`, `sf4-lambda-instance-visited`, `sf4-false-annotated`), 15 of 15; after `413d683f` and `619b9b0d`, the four whose text changed or that are new there (`s4c-ctor-arity-params-only`, `s4c-lambda-instance-by-kind`, `sf4-lambda-instance-visited`, `s4c-proj-major-unchecked`), 4 of 4.

- **B1 (Blocking)** — fixed in `d257c90b`. `lfa-e-star-item` (515, Lean's "unexpected token '*'; expected
  ']'") replaces the simp_all-only code word; `sar-starless` refuses `'*` for every kind but simp before any
  item is taken, so `'* -' h` and `-' h '*` are refused too, for dsimp and simp_all. Tests: five forms in
  `tests/front/tactics/dsimp/test.fs` (`by-dsimp-only[ '* ]`, `by-dsimp[ '* ]`, `' Nat.add_zero '*`,
  `'* -' h`, `-' h '*`) and `-' h '*` in `simp-all/test.fs`; the wrong twin `w-star.lf` with `w_star` in
  `dsimp-wrong.lean` (pinned Lean prints the parse error). D.17 and `LEANFORTH_WORDS.md` say it. Faults
  `s4c-dsimp-star-taken`, `s4c-star-after-items`; `sa4b-star-taken`'s text follows the new word.
- **B2 (Blocking)** — fixed in `ff6f6ada`. `lf-param-instance?` lives in `fun-info.fs` (FunInfo's
  isInstance: a binder that is not explicit whose type's head past its pis is a class; a definition head
  not supported), with `lf-type-instance?` for a binder given by type and kind; `congr-thms.fs`'s copy and
  its helpers are gone (`ck-instance?` adds only the subobject rule, `ck-subobject`), and `simp/main.fs`
  uses the same word. `transform.fs`'s `xf-instance?` and `xf-lam-instance?` decide by it (Lean's
  `Transform.lean:138-146`, `FunInfo.lean:111`). Tests in `dsimp/test.fs` through `lf-meta-transform`: an
  implicit `Decidable` binder of a lambda head is skipped, an instance-implicit binder of type `Nat`
  (`fun [i : Nat] ..`, `@inferInstance Nat a`) is visited (unsupported, as the annotation under it is),
  `@ite_self` skips its `Decidable` argument; `tests/front/simp-meta.fs` tests `lf-kind-instance?`,
  `lf-name-decl-kind` and `ck-subobject`. Faults `s4c-instance-by-kind`, `s4c-lambda-instance-by-kind`,
  `s4c-explicit-class-instance`; `sf4-lambda-instance-visited`'s text follows.
- **B3 (Blocking)** — fixed in `717b67c8` and `15b3cfb1`. `whnf.fs`'s `wc-ctor-params` and `wc-ctor-arity`,
  `defeq.fs`'s `de-ctor-arity` and `elab-term.fs`'s `et-params` read the field through
  `lf-menv-ctor-params`, the arity through the new `lf-menv-ctor-arity` (numParams + numFields, tests in
  `tests/front/meta-env.fs`, fault `s4c-ctor-arity-params-only`); the `ws-params` synonym is gone
  (`ws-proj-fn` calls `lf-menv-proj-params`). `15b3cfb1`: `lf-menv-ctor-arity` and `et-fields` chain through
  `outcome.fs`'s `ok-apply2`, which their hand-written chains copied (a new duplicate group otherwise).
  Readers of the same field left, with the reason: `defeq.fs`'s `de-ctor-fields-of` reads numFields, another
  field; the kernel's own readers (`kernel/check-block.fs`, `kernel/defeq.fs`'s `lf-dq-params`,
  `kernel/iota.fs`) read the kernel's declaration records, and the kernel loads no front-end file;
  `tests/core/check-block.fs` writes the field for its test.
- **M1 (Major)** — fixed in `86fb87bb` and `84c54875`. `sm-of-nat?` takes 3 or more arguments
  (`Main.lean:39-40`); `dsimp/test.fs` keeps a four-argument `OfNat.ofNat` (a numeral of type `Nat → Nat`
  applied) whole. `84c54875`: simp-1's test had pinned the earlier answer (visited, then unsupported); it now
  expects the term kept whole, as `simpApp` returns an `isOfNatNatLit` term (`Main.lean:651`). Fault
  `s4c-of-nat-three-only`.
- **m1 (Minor)** — fixed in `17660674`. Probe a24 is `sa_stale_close` in `simp-all.lf` with its twin in
  `simp-all.lean` (golden and `steps.golden` regenerated by pinned Lean), probe a23 the wrong twin
  `w-stale.lf` with `w_stale` in `simp-all-wrong.lean` (89 with Lean's goal text); the reviewer's fault is
  `s4c-sal-erase-id`, in `faults.d/simp-family-4c.toml`.
- **m2 (Minor)** — fixed in `0f1f7855`: D.17 lists a hypothesis another local depends on (the reviewer's probe
  q05) among the cases not supported yet, and the `at[ ]` sentence says so.
- **m3 (Minor)** — fixed in `0f1f7855`, from `make reference-simp-init` run once each way on this branch (2026-12-05, both exit 0). With Init's equation layer (`SIMP_INIT_EQNS=1`): 348 of 787 accepted node for node, 709 written, 0 different. Of the 640 `simp` and `simp [..]` proofs, 587 written: 252 accepted, 279 answer 99 (by reason in D.12), 56 stop at the statement (errors 131, 139, 117, 133, 120, 121: elaboration steps not ported yet). Of the 121 `simp_all` proofs, 118 written: 96 accepted, 15 answer 99 (10 unification, 2 the contextual arrow, 2 `no_index` keys, 1 congruence: the review's 3 unexplained), 7 stop at the statement (the review's 7 others). Without the layer: 265 of 787; simp 200 accepted, 331 answer 99, 56 at the statement; simp_all 65, 46, 7. Every statement stop is counted at the statement, none at the tactic, so the three columns add up for each shape. D.12, D.18, `TACTIC_INVENTORY.md` and `TACTIC_SIMP.md` carry the numbers.
  `docs/project/PROJECT_PROGRESS.md` is not touched (the brief leaves it to the owner's session).
- **m4 (Minor)** — fixed in `9e832c40`, as the review's factoring (its stack effects checked):
  `default-set.fs` return-stack operations 10 → 8, deep shuffles 1 → 1.
- **m5 (Minor)** — fixed in `ee88e137`, not as sketched. The sketch claims the record before the root is
  built; that is fault `bracket-before-root` (`faults.d/simp-group4.toml`: the claim would not find the
  default set's record, which `lf-rix-force` makes, and a second record would stand beside the data's; the
  simp-4 test catches it). So `sth-decl-flags` does need the forced root. Instead `sth-keys-rooted
  ( d post -- d post k n perm )` and `sth-decl-record ( o d post k -- t k )` keep Lean's order with at most
  two cells parked in a word. `theorems.fs`: return-stack operations 32 → 31, deep shuffles 9 → 10 (the
  `2over` that replaces `2r@`; the sum is unchanged).
- **l1 (Low)** — fixed in `105473c3`. `sal-rounds-max` (1000) rounds per call; past them not supported (99),
  with the comment on Lean's loop, which only `maxHeartbeats` stops. `lf-goal-simp-all-rounds` takes a
  smaller bound: a run that needs two rounds ends with 2 and is not supported with 1, the frames drained.
  Faults `s4c-rounds-one-more`, `s4c-rounds-unbounded`. D.18 says it.
- **l2 (Low)** — fixed in `6fd1d615`. `app-builder.fs`'s `lf-mk-app-args-of ( f e -- f' )` (mkAppN f
  e.getAppArgs) takes the arguments once with `meta-spine.fs`'s `lf-meta-spine` and `lf-meta-apply-all`,
  O(n) and without host recursion (the review's sketch recursed once per argument). `sm-proj-cont` uses it,
  and so does `simprocs/core.fs`'s `spc-applied` (reduceIte's mkApp5 f α c i tb eb of an ite or dite of
  exactly five arguments, e's own). Tests in `tests/front/tactic-lib.fs`, fault `s4c-app-args-dropped`.
  Left, because each applies f to another array than e's arguments: `meta-tactic/apply.fs`'s `ap-applied`
  (the new metavariables), `generalize.fs`'s `mgz-applied` (the generalized terms), `revert.fs`'s
  `mrv-applied` (the reverted free variables) and `simp/congr.fs`'s `sc-head-over` (the congruence results'
  new arguments). A shared "f applied to x(i) for i < n" word for these four is a task of plan 9.4.8z19's
  clean-up list.
- **l3 (Low)** — no change, as the review says: five copies under the 2026-11-19 clean-up rule; a sixth
  makes it a task of plan 9.4.8z19's clean-up list.
- **l4 (Low)** — fixed in `16a2112d`: group `b441222231c7` without `sm-kept-node?` and `sm-split?`, 21
  copies.
- **l5 (Low)** — fixed in `73c0f914`: a `let` variable, and `id` applied to it, under dsimp: not supported
  (99, `sm-fvar`); fault `s4c-dsimp-let-kept` (the reviewer's `rv-dsp-reduce-no-fvar`).
- **l6 (Low)** — explained; no bound is missing. The fault turned `n 0 ?do` into `n 1 ?do`. With n = 0 (a
  projection reduced with no argument after it, the common case) `?DO` starts at 1 with limit 0 and, as it
  skips only when start equals limit, counts up through the whole cell range: the hang was the planted
  loop itself. The same fault planted on `lf-mk-app-args-of` (the arguments from 1 on) fails the dsimp
  test at once (run by hand on the branch, then reverted).
- **Style note (`sm-false?`)** — fixed in `b5b5f43d`: `sm-false?` beside `sm-true?` in `simp/main.fs`, used by
  `lf-simp-false?` and by reduceIte's `spc-truth`; fault `sf4-false-annotated`'s text follows.
- **Found in this round** — `413d683f` wraps the eight lines over 90 characters this round had written
  (seven of its words and one comment; forth-metrics), each word unchanged; fault
  `s4c-ctor-arity-params-only`'s text follows and was run again (caught). On the 15 changed source files,
  from `e2ede14c`: deep shuffles 78 → 78, return-stack operations 181 → 178, no line over 90 characters.
- **Found by `make cover-changed`** — fixed in `619b9b0d`: two refusals on changed lines that no test
  reaches. B2's `xf-binder` refused a lambda binder without a record on its own, but the lambda head is
  visited first, which needs that record; `xf-lam-binder` now answers a binder past the head's lambdas
  and one without a record with one refusal, as the code before B2 did (the past-lambdas test reaches it).
  B3's rename touched `ws-proj-fn`'s refusal of a class projection without its record, which `ws-class`'s
  answer rules out; a missing record is now -1 (`outcome.fs`'s `room-result`), past every count, so the
  short-spine refusal answers it. Faults `s4c-lambda-instance-by-kind` and `sf4-lambda-instance-visited`
  follow the new text; `s4c-proj-major-unchecked` pins the short spine (a class projection applied to its
  parameters alone).
