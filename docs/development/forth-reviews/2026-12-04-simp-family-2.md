# Forth review: simp family slice 2 (2026-12-04)

The independent forth-reviewer's report on branch `simp-family-2b` (plan 9.4.8z19, slice 2), in full; its
scratch paths are shortened to `.claude/work/…` (machine-local, not in the repository). The fixes are under
[Resolution](#resolution), on branch `simp-family-2c`.

## The review

**Range:** `fba67b20..493129e7`. This is branch `simp-family-2b`, 8 commits, 122 files, +11570/-3592. I reviewed it in a worktree of its own.

**Findings:** 4 BLOCKING, 4 MEDIUM, 7 LOW.

**Verdict:** not ready to merge.
- Two Lean differences give accepted terms that differ from Lean's (B1, B2). Neither fails closed.
- `transform.fs` hand-writes the frame machine that `lib/frame.fs` provides (B3).
- The realizeConst counter has no test: 5 of my planted faults on it survive every slice test (B4).
- My 21 planted faults: 5 caught, 16 survived.
- The kernel edit is exactly behaviour-preserving.

### BLOCKING

**B1. A non-recursive library definition whose `eq_def` already exists is unfolded by delta. Lean uses the `eq_def`.**
- Where: `src/front/eqns.fs:107` (`lf-unfold-eqn-get`), and `scripts/export_simp.lean:273` (`let unfold ← if recursive then getUnfoldEqnFor? d else pure none`).
- Lean's `getUnfoldEqnFor?` (`Meta/Eqns.lean:316-318`) first returns `name.eq_def` whenever `env.contains` it. `Meta.unfold` then runs `Simp.main` and reduces the matcher.
- Probe `lean/NonRecEqDef2.lean` lists 20 such Init definitions. Examples: `Int.natAbs` (its `eq_def` is in `Init.Omega.Int`), `Char.utf8Size`, `ByteArray.utf8DecodeChar?`, `Sum.instBEq.beq`.
- Repro: `lf/natabs.lf` on the Init snapshot `.claude/work/simp-d/init-2.lfsn` with `init-eqns.elab.ndjson`, against `lean/NatAbs.lean`.
  - Lean turns `Int.natAbs (Int.ofNat n) = n` into `n = n`.
  - LeanForth leaves `@Int.neg.match_1 (fun x ↦ Nat) (Int.ofNat n) (fun a ↦ a) (fun m ↦ Nat.succ m) = n` and **accepts** a different term.
- Fix:
  - The exporter writes the `unfold` record for every definition whose `eq_def` exists (on_demand false).
  - `lf-unfold-eqn-get` uses that record whether or not the definition is recursive.
  - Until then, refuse with 93 when `name.eq_def` (or its private form) is in the library.
  - Update the `eqn-data.fs` header and the "A recursive definition of the library …" text in `LANGUAGE_REFERENCE.md` D.14.
- Test: a twin `unfold Int.natAbs` on a slice holding `Int.natAbs` and `Int.natAbs.eq_def`.

**B2. The helper counter differs after `simp [f]` for a non-recursive definition with a match.**
- Repro: `lf/c-cnt4.lf` against `lean/Counter.lean`. The proof is `simp only [Nat.pred] at h; simp only [Nat.succ_ne_zero]`.
  - Lean names the helper `cnt4._simp_1_4`.
  - LeanForth names it `cnt4._simp_1_3`.
- Cause:
  - `backward.eqns.nonrecursive` defaults to true, so Lean's `mkEqns` runs `splitMatch?` at the caller's level (`Elab/PreDefinition/Eqns.lean:285-396`, `Meta/Eqns.lean:240-335`).
  - That realizes `Nat.pow.match_1.eq_1/eq_2/splitter` (Nat.pred shares `Nat.pow.match_1`), which is one more realizeConst bump.
  - `lean/Pred.lean` and `lean/Bumps.lean` confirm it: a text definition `pr` with a match gives `_simp_1_4`.
  - Recursive `Nat.pow` gets no extra bump, because there the matcher realization is nested inside the `eq_def` realization.
- Fix: the data names, for each on-demand non-recursive eqns record, the matchers whose equations Lean realizes at the caller's level, and `eqns.fs` bumps for them through `lf-aux-realized`. Until then, refuse with 93 `simp [f]` for such records.

**B3. Reuse: `src/front/transform.fs:73-160` hand-writes an explicit frame stack for a non-recursive walk.**
- The hand-written parts are `/xff`, `xf-frames`, `xf-open`, `xf-step`, `xf-busy?`, `xf-run` and the busy flag.
- `src/lib/frame.fs` exists for exactly this ("a DAG node by node on an explicit, growable stack", plan 6.2.0).
- `simp/main.fs` already uses it for the same pre/post-visit shape: `' frame-return context-frames: sm-frames`, `sm-open` (`frame-admit`, a depth check, `frame-open`) and `frame-through`.
- AGENTS.md: "Never hand-write … a stack or frame for a non-recursive walk".
- Neither the commit message (632a673f) nor the file header says why `frame.fs` did not serve.
- Fix (or cite a plan row):
  - Lift `sm-open`'s admission and depth check into a shared word.
  - Run `lf-transform` as a frames pass. The node and the part images go on the pass stack (`frame-save`/`frame-restore`); `xf-cache` stays.
  ```forth
  \ lib/frame.fs or a shared front word: admission, a depth limit, open.
  : frame-open-max ( x frames cont xt max -- x frames xt )
    >r >r over frame-admit lf-must over frame-depth @ r> swap r> > if lf-unported then frame-open ;
  ' frame-return context-frames: xf-frames
  : xf-call ( x cont -- x frames xt ) xf-frames swap ['] xf-visit xf-depth-max frame-open-max ;
  \ xf-visit: cache, then pre; xf-part-done / xf-post-done are the continuations
  ```
  (The stack picture of `frame-open-max` is a sketch; mirror `sm-open`'s exact order.)

**B4. The realizeConst counter and its rollback have no test.**
- The brief's required twin, "a helper made after an equation was realized (counter)", is missing. No golden in `tests/front/tactics/{unfold,simp-unfold}` holds a `_simp_1_k` helper.
- None of these risky words has a planted fault: `lf-aux-realized`, `aux-on-branch?`, `aux-cut`'s branch cut, `eqs-realized`, `eqs-unfold-first`.
- My faults on them all survived the unfold and simp-unfold unit tests, both `check.py`s and simp-5's `check.py`: `rv-eqs-realized-no-bump`, `rv-eqs-unfold-first-skipped`, `rv-aux-branch-ignored`, `rv-aux-cut-branch-kept`, `rv-unfold-eqn-demand-ignored`.
- Tests to add, all of which already match Lean node for node including helper names (probes under `.claude/work/simp-s2-review/`):
  - `lf/c-cnt1.lf`: unfold Nat.add at h, then a helper, `_simp_1_2`.
  - `lf/c-cnt3.lf`: `simp [Nat.add] at h`, `_simp_1_4`.
  - `lf/c-cnt6.lf`: a failed `first` alternative that realized `eq_def`, `_simp_1_2`. This is the rollback case.
  - `lf/c-cnt8.lf` and `lf/c-cnt9.lf`: Nat.pow.
  - `lf/nodes.lf` against `lean/Nodes.lean`.
- Also add a second theorem in the same file that re-realizes the same equation, have `eqns-dump` print the helpers, and add the five faults above to `faults.d`.

### MEDIUM

**M1. `sm-lambdas` (`src/front/simp/main.fs:196-197`) does not look through annotations.**
- Lean's `getNumHeadLambdas` (`Expr.lean:1629-1632`) goes through mdata.
- So `sm-arity-ok?` (`:198-200`) can count too few lambdas and unfold a partial application that Lean leaves alone. That is not fail-closed.
- It is also a copy of `term-eqv.fs:182` `eq-lams`' loop.
- Fix: one word beside `eq-lams`, with a unit test that has an annotation between lambdas. `eq-lams` keeps its own semantics (`etaExpanded?`).
  ```forth
  \ getNumHeadLambdas (Expr.lean:1629): head lambdas, through annotations.
  : lf-head-lambdas ( e -- n )
    0 swap begin lf-annot-strip dup lf-term-lam? while lf-term-second@ swap 1+ swap repeat drop ;
  ```

**M2. A context field is used as a register: `lf-any-head!` / `lf-any-head?` (`src/front/meta-config.fs:197-198`).**
- `sm-any` (`simp/main.fs:202`) sets the field, `uf-head-mode` clears it on read, and `sm-any` clears it again afterwards.
- A throw out of `lf-meta-unfold` leaves it set. The next head unfolded anywhere, for example after a `first` alternative fails, then ignores transparency.
- `rv-sm-any-not-reset` survives.
- Fix: pass the mode explicitly, or at least scope it with a catch.
  ```forth
  : lf-with-any-head ( i*x xt -- j*x ) true lf-any-head! catch false lf-any-head! throw ;
  : sm-any ( e -- e' flag outcome ) ['] lf-meta-unfold lf-with-any-head ;
  ```
  Better still: `lf-meta-unfold-at ( e mode -- e' flag outcome )` in `unfold.fs`, with `uf-head-mode` taking the mode from the stack.

**M3. The text-definition equation generator has no working end-to-end caller.**
- Where: `src/front/eqns.fs:66-97` (`eqs-matcher-leaf?` through `eqs-generated`).
- Its only user path, `simp [f]` of a text definition (`x-text.lf`), realizes `dbl.eq_1` and then refuses with 93, because `discr-keys.fs` keys only the data's constants.
- So the realized statement and its counter bump are never compared with Lean. Lean's `dbl.eq_1` realizes with one bump: `b1` gives `_simp_1_2`.
- Its refusals are untested: `rv-eqs-matcher-allowed` and `rv-eqs-let-allowed` survive.
- Fix: either key text constants in this branch and add the twin (`dbl.eq_1`'s type and value, plus the helper after it), or cite a plan row for the caller.
- Add a unit test: a text definition whose body applies a matcher constant gives unsupported.

**M4. Missing tests that let more of my faults survive.** Each test to add:
- `rv-de-proj-inst-one-side` (`src/front/defeq.fs:798`): `p-strict` has no class projection on either side. Add `HAdd.hAdd … a b =?= Nat.add a b` at instances transparency, in both orders.
- `rv-spu-eqn-not-unerased` (`simp/preprocess.fs:232`): add the twin `simp only [Nat.add, -Nat.add.eq_2, Nat.add]`. It must rewrite with eq_2 again.
- `rv-neutral-proj-kept` and `rv-neutral-beta-on` (`meta-config.fs:186-189`): add a unit test of `mcfg-ctx` inside `lf-with-simp-neutral`. The flags must hold no-iota, no-beta and no-zeta, and the kind must be `lf-proj-no`.
- `rv-tzd-value-not-instantiated` (`transform.fs` `tzd-value`): add a let whose value holds an assigned mvar.
- `rv-tuf-local-compare-instantiated` (`tactics/unfold.fs:81`): add a hypothesis whose type holds an assigned mvar. Lean compares with the type as it stands (`Meta/Tactic/Unfold.lean`).

### LOW

- **L1. `transform.fs:123` off by one.** `xf-frames slab-count xf-depth-max >` allows 385 frames, but the header (`:40-41`) says at most `xf-depth-max`. Use `>=` and add a boundary test at 383 and 384 binders deep (`rv-xf-depth-one-more` survives).
- **L2. Stale header in `src/front/tactics/unfold.fs:22-27`.** It still lists "a hypothesis whose unfolding has a proof … 99". That case now works through `lf-goal-simp-local` (`uf_rec_at`).
- **L3. Last paragraph of `docs/project/OWNER_DECISIONS.md`.**
  - It is a status note, not an owner decision; it says itself "no new decision".
  - It names branch `simp-family-2`, but this is `simp-family-2b`.
  - "not reviewed, not merged" goes stale on merge.
  - Move it to plan row 9.4.8z19 and the report to the owner.
  - The change itself is verified: `src/kernel/defeq.fs:382` and `:446` use `lf-terms-second@` (`core/terms.fs:501`), whose body is exactly the replaced phrase.
- **L4. A latent fail-open in the exporter (`scripts/export_simp.lean:287`).** A definition whose equation realization throws is only counted in `defFails`; no left-out record is written. The reader would then see "no eq_def", answer delta and accept, instead of 93. The real Init run has 0 such failures today. Write the left-out record.
- **L5. The isClass? change is undocumented and has no new tests at its call sites.** `lf-class?` was replaced by `lf-class-whnf?` in `synth.fs` (`sy-class-type?`), `elab-pending.fs` (`lf-elab-class?`) and `simp/rewrite.fs` (`sr-class?`).
  - This is faithful to Lean's `isClass?` (quick, then expensive at reducible), but it changes the whole elaborator: a quick "undef" used to fail closed.
  - Neither 0c1495ce nor 493129e7 says so, and only the re-pointed fault `synth-class-quick` covers it.
  - Add a positive test at synth: an instance argument whose type is a reducible alias of a class.
- **L6. Stack shuffles (style).**
  - `tuf-check ( name t t' h -- t' h )` (`tactics/unfold.fs:67-68`) takes four items with `>r … nip nip r>`.
  - `eqs-made` (`eqns.fs:92`) chains over/tuck/swap/swap/rot/dup.
  - Factorings: `tuf-differs` and `tuf-check`, `eqs-statement` and `eqs-made`.
  ```forth
  : tuf-differs ( t t' name -- t' ) >r tuck lf-meta-eqv lf-tac-must if r> tuf-failed then r> drop ;
  : tuf-check ( name t t' h -- t' h ) >r rot tuf-differs r> ;
  : eqs-statement ( d body -- type value ) swap eqs-lhs tuck swap eqs-type swap eqs-value ;
  : eqs-made ( d body -- d' ) over >r eqs-statement r> dup eqs-eq1 lf-aux-realize ;
  ```
- **L7. A repeated save/set/catch/restore phrase.**
  - `lf-simp-with-prio` (`simp/theorems.fs:223-224`) is the save, set, catch, restore phrase of `lib/decimal.fs:57` `in-base`, with a fixed cell. Name it once and use it in both:
  ```forth
  : cell-with ( i*x xt x addr -- j*x ) dup @ >r tuck ! swap catch r> rot ! throw ;
  ```
  (Untested sketch: it consumes x and addr before the catch, so the restore needs addr kept, for example `dup >r … r>`.)
  - `kernel/caches.fs` `lf-cache-empty` could use the new `memo-ready`. That is a behaviour-preserving refactor.

### Reuse (step 3a)

What I searched:
- `src/lib` by name and shape: `frame.fs`, `walk.fs`, `memo.fs`, `slab.fs`, `context.fs`, `find.fs`, `decimal.fs`.
- `src/front` for lambda-counting words (found `eq-lams`), telescope openers (`lf-binder-local` is reused by `eqns.fs` and `simp/main.fs`), catch/restore wrappers (`grep "catch .*throw ;"`, 25 hits), `dag-walk.fs` users, and `frame-open` users.
- `scripts/check-duplicates.py`: "183 baseline groups, none new or grown". The baseline was edited, though:
  - `so-unfold-name?` moved from aca78af72b77 to 8c62bb325216;
  - `sm-kept-node?` and `sm-split?` joined b441222231c7;
  - `lf-simp-unfold?` left eba24912d740.
  - All are shape false positives whose stated reasons hold.
- `scripts/check-lib-callers.py`: OK.

What I found:
- Good reuse: `memo-ready` is a new library word with two callers; delta's private transform was removed; `wc-step-run` is shared for `lf-reduce-matcher`; `lf-simp-try-theorem?` reuses `sr-try`.
- Duplication: B3 (the frame machine), M1 (the `eq-lams` loop), L7 (the save/restore phrase).

### Re-entrancy (step 4a)

There is no new plain `VARIABLE`, `VALUE` or written `CREATE` table.
- Context records and slabs: `xf`, `xf-frames`, `xf-vals`, `xf-cache` (with its teardown), `tzd`, `tzd-args`, `eqs-out`, `eqs-xs`, `aux-branch`, `aux-tags`.
- New fields: `mcfg-neutral` and `mcfg-any` in `mcfg`, `sm-unfold` in `sm`, `sts-prio`.
- Written only at load: `lfa-code:` 507 and 508, and `lf-tactic:` `by-unfold` and `by-unfold[`. These are the 2 globals raised in the baseline.
- The only re-entrancy hazard is `mcfg-any`'s register use (M2).

### Lean fidelity and trust checked (no finding)

- **Transform semantics** checked against `Transform.lean:44-72`: pre's visit result goes to post; post's visit result is the image; post's continue equals done; the cache is keyed by the original node; binders visit their first part then their second; a let visits its value then its lambda (documented).
- **`deltaExpand` on a theorem** leaves the term unchanged. That is correct: `hasValue` with `allowOpaque` false.
- **`mdl-zeta`** fails closed for `delta?`'s `useZeta`.
- **`spu-prio`** matches `SimpTheorems.lean:577-581`.
- **`de-proj-inst?`** matches `isDefEqProjInst`.
- **Matched Lean node for node** (my probes): `uf2h`, cnt1, cnt3, cnt6, cnt8, cnt9, `zd3` (unfold under a binder) and `udep` (unfold at a hypothesis another one depends on).
- **Failed closed** as they should: a second unfold of Nat.add (93); simp after a target unfold hits a matcher (99); `x-text` (93).
- **Trust path:** realized equations are file declarations exported before the theorem, so the kernel checks them (`aux-lemma.fs:255-259`). `aux-cut` cuts the declarations, cache, branch and tags of a failed alternative (`:268-271`).

### Forth style

`python3 scripts/forth-metrics.py --words 10` on the 25 changed Forth files:
- 2053 words: 68% are 1-2 lines, 31% are 3-5, none is longer.
- Globals: 4 (2 `CREATE`, 2 `lf-tactic:`). Context members: 26.
- 119 deep shuffles, 771 return-stack operations.
- 3 long lines, all in pre-existing `kernel/defeq.fs`.
- New files: `transform.fs` has 39 words and 1 deep shuffle; `eqns.fs` has 24 words; `tactics/unfold.fs` has 23 words, 2 globals and 3 shuffles.
- The longest words are pre-existing ones in `kernel/defeq.fs`.

Style findings: B3 (hand-written frame machine), M2 (context field as a register), M1 (duplicated loop), L6 (shuffles), L7 (repeated phrase).
- No raw offsets: the new structures use `begin-structure`.
- No emulated locals and no `PICK`/`ROLL`.
- `xf-pre-of` and `xf-returned` use `CASE`.

### Planted faults (mine)

- List: `.claude/work/simp-s2-review/faults/faults.toml`.
- Output: `…/faults/run.out`.
- Run: `scripts/mutants.py --list … --jobs 4`, after 06:15, 14 minutes. The controls passed.

**Caught (5):** `rv-xf-cache-under-image`, `rv-eqs-type-swapped`, `rv-tuf-target-always-defeq`, `rv-sg-core-no-clear`, `rv-spu-even-smart-ignored`.

**Survived (16):**

| Faults | Test to add |
|---|---|
| `rv-eqs-realized-no-bump`, `rv-eqs-unfold-first-skipped`, `rv-aux-branch-ignored`, `rv-aux-cut-branch-kept`, `rv-unfold-eqn-demand-ignored` | B4 |
| `rv-eqs-matcher-allowed`, `rv-eqs-let-allowed` | M3 |
| `rv-sm-any-not-reset` | M2 |
| `rv-de-proj-inst-one-side`, `rv-spu-eqn-not-unerased`, `rv-neutral-proj-kept`, `rv-neutral-beta-on`, `rv-tzd-value-not-instantiated`, `rv-tuf-local-compare-instantiated` | M4 |
| `rv-xf-depth-one-more` | L1 |
| `rv-eqs-generates-proof` | Near-equivalent: `sar-decl` sends a Prop-typed name to the theorem path, so this check is unreachable from simp args. Add a unit test that `lf-eqns-get` of a proof-valued definition gives `0 0`. |

The implementer's 40 faults in `faults.d/simp-family-2.toml` were not re-run; they passed the recorded tier.

### Probes

All under `.claude/work/simp-s2-review/`:
- LeanForth: `lf/{natabs,c-cnt1,c-cnt3,c-cnt4,c-cnt6,c-cnt7,c-cnt8,c-cnt9,counter,nodes,zd,dep}.lf`, with their `.out`/`.dump` files.
- Lean: `lean/{NonRecEqDef,NonRecEqDef2,UnfoldNatAbs,UnfoldNatAbs2,NatAbs,Probe0,Probe1,Counter,Pred,Bumps,Pow,Nodes,Zd,Dep}.lean`.

### What was and was not run

**Run:**
- Pinned Lean 4.35.0, directly, one file at a time, on the Lean probes.
- `bin/leanforth check` and `tests/front/elab-dump.fs eqns-dump`, one at a time, on the LeanForth probes. Most ran on the equation slice; `natabs.lf` ran on the Init snapshot.
- `tests/front/transform.fs` and `tests/front/tactics/simp-unfold/check.py`, directly (both passed).
- `forth-metrics.py`, `check-duplicates.py`, `check-lib-callers.py`.
- `scripts/mutants.py` with my list.

**Not run:** `make tier`/`test`/`check`, `cover-changed`, gforth-fast, Gforth 0.7.3, the Init harnesses (`reference-simp-init`), the implementer's faults. The tier is recorded as passed on this head.

**Time rule:** between 03:45 and 06:15 I only read code and ran single light probes. The fault run started at 06:16.

### Uncertainties and remaining gaps

- Not ported: `mkSimpEntryOfDeclToUnfold`'s "exposed body" error. It probably never fires for plain (non-module) files.
- Unverified and outside this range: does `simp [-f]` erase the default set's toUnfoldThms equations?
- The brief's B.5-B.7 (default discharger, refusal breakdown, L2 fixtures) are not in this range.
- This AI review does not replace the owner's required review.

## Resolution

The fix agent's commits on branch `simp-family-2c`, `493129e7..1b28e16b` (`72e61c3a` added this record);
not yet re-checked by an independent reviewer. Every fault named below runs from
`tests/mutants/faults.d/simp-family-2.toml` (or `faults.toml`) and was caught, except where a gap is said.

- **B1, with L4** — fixed in `7e5ce015` and `dbac5252`. `lf-unfold-eqn-get` answers unsupported (93) when the
  data names no `eq_def` while the library holds `name.eq_def`, or for a recursive definition; the exporter
  (`scripts/export_simp.lean`) writes the `unfold` record for every definition whose `eq_def` the library holds,
  as `getUnfoldEqnFor?` (`Meta/Eqns.lean:316-318`) takes it first, and an `eqns_left_out` record for a definition
  or matcher whose realization threw (L4). Only the public `name.eq_def` is looked up: the private form is made
  under the user's own module (`mkEqLikeNameFor`, `Meta/Eqns.lean:80`), so the library never holds it. Twin
  `uf_eq_def` (unfold `Int.natAbs`) equals pinned Lean's term node for node on the equation slice, which gained
  `Int.natAbs`; a fixture of the old data answers not supported. Faults `eq-def-held-ignored`,
  `eq-def-recursive-ignored`, `eqn-finisher-threw-dropped`, `eqn-finisher-left-out-twice`.
- **B2** — fixed in `298d5203` and `9f962166`, fail-closed rather than as the review's literal "93 for simp [f]".
  When `simp [f]` realizes the equations of an on-demand record whose first equation is new on the branch, with
  no `eq_def` realized with them, and f's value holds a matcher (Lean's `mkEqns` then splits at the caller's
  level, `Elab/PreDefinition/Eqns.lean:285-308`, one more `realizeConst` bump the data does not count), the
  helper counter is marked not known (`aux-lemma.fs`'s `lf-aux-unsure`) and any later helper name in that
  declaration is not supported (99), never a name other than Lean's. Proofs that make no later helper
  (`s_pred`, `s_erased`) keep Lean's terms; the review's `c-cnt4` is pinned as `x-cnt4.lf` (99). The data
  naming those matchers, which would make the case work, is not done. Faults `aux-unsure-ignored`,
  `aux-unsure-kept`, `eqns-split-unmarked`, `eqns-split-first-ignored`; `eqns-split-eq-def-ignored` is a recorded
  gap (no definition of the slice's data with on-demand equations, a matcher and an `eq_def` realized with them).
  The whole fixture `no-eqns-add` reaches `eqs-first-new?`'s no-equations branch.
- **B3, with L1** — fixed in `d02c64d1`. `lf-transform` is a `lib/frame.fs` pass (`xf-frames`, a context frames
  member; activation records in the context slab `xf-acts`; `frame-through`), and `sm-open`'s admission and depth
  check is one word for both walks: `lib/frame.fs`'s `frame-admit-max` and `meta-must.fs`'s `lf-frame-open`. At
  most `xf-depth-max` (384) visits are in progress: 383 binders deep is transformed, 384 is unsupported, and no
  frame is left busy after either (L1). simp's walk takes the same word, so its limit is now also at most
  `sm-depth-max` in progress, as its header says (it allowed one more). Faults `rv-xf-depth-one-more`,
  `transform-nested-allowed`, `frame-admit-max-one-more`, `frame-admit-max-refusal-ignored`,
  `frame-open-refusal-not-thrown`, and the transform faults moved to the new text.
- **B4** — fixed in `ec99568f`. `tests/front/tactics/unfold/counter.lf` (`uf2h`, `cnt2h`, `cnt1`, `cnt1_again`,
  `cnt3`, `cnt6` with the rolled-back `first` alternative, `cnt6_again`, `cnt8`, `cnt9`), each helper name in the
  golden equal to pinned Lean's. The review's five faults are planted and caught.
- **M1** — fixed in `a64139ed`: `term-eqv.fs`'s `lf-head-lambdas` (`getNumHeadLambdas`, through annotations)
  beside `eq-lams`, used by `sm-arity-ok?`; unit test with an annotation between lambdas; fault
  `head-lambdas-annotation-stops`.
- **M2** — fixed in `c8761ae4` and `1b28e16b`: `whnf.fs`'s `lf-meta-unfold-at ( e mode -- e' flag outcome )`
  and `unfold.fs`'s `lf-unfold-step-at` take the head transparency on the stack (`lf-unfold-step`, left with no
  caller, removed); the `mcfg-any` field and its two words are gone, so `rv-sm-any-not-reset` has no text left. Faults `unfold-const-transparency-kept`,
  `simp-unfold-any-at-configured`, `unfold-at-mode-dropped`.
- **M3** — unit tests in `c4a908af`: `eqs-whole?` false for a let or an annotation at the body's top and for a
  matcher's constant anywhere, and `lf-eqns-get` of a definition whose type is a proposition is `0 0`. The
  end-to-end caller (simp [f] of a text definition, with text constants in the index keys) is plan 9.4.8z19
  slice 3. Faults `rv-eqs-matcher-allowed`, `rv-eqs-let-allowed`, `rv-eqs-generates-proof`.
- **M4** — tests in `c4a908af`, each fault planted and caught: `rv-neutral-proj-kept` and `rv-neutral-beta-on`
  (`mcfg-ctx` inside `lf-with-simp-neutral`), `rv-spu-eqn-not-unerased` (`simp only [Nat.add, -Nat.add.eq_2,
  Nat.add]` without smart unfolding makes progress again), `rv-de-proj-inst-one-side` (`n + m =?= Nat.add n m`
  at instances transparency in both orders: `isDefEqProjInst` is not ported, so unsupported both ways),
  `rv-tzd-value-not-instantiated` (a let value holding an assigned metavariable, `Transform.lean:229`),
  `rv-tuf-local-compare-instantiated` (a hypothesis whose type holds one, compared as it stands,
  `Meta/Tactic/Unfold.lean:40-42`).
- **L2** — fixed in `b35be33a`.
- **L3** — the paragraph is a dated record without status words, naming branch `simp-family-2` and commit
  `22f59060`, in `72e61c3a`, the commit that added this record.
- **L5** — `b35be33a`: its commit message records the `isClass?` change of `0c1495ce`; test at synthPending's
  class test (`DecidableEq Nat`), fault `synth-pending-class-quick`.
- **L6** — fixed in `b35be33a`: `tuf-differs` and `eqs-statement`; fault `eqs-statement-sides-swapped`.
- **L7** — fixed in `b35be33a`: `lib/decimal.fs`'s `cell-with`, used by `in-base` and `lf-simp-with-prio`, with
  tests and faults `lib-cell-with-not-set` and `lib-cell-with-old-lost`. `kernel/caches.fs`'s `lf-cache-empty`
  is left as it is.
