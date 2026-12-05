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
- **B2** — first fixed in `298d5203` and `9f962166` by a test of the kernel value for a matcher, which marked
  the helper counter not known (`aux-lemma.fs`'s `lf-aux-unsure`) for a non-recursive definition with a match.
  The re-check below (R1) showed that test incomplete: 61 recursive definitions of Init (`Nat.fold`, the
  well-founded ones) were given a helper name other than Lean's, so this entry's "never a name other than Lean's"
  was false for them. Fixed by data on branch `simp-family-2d` (`91e37745`, see the re-check's Resolution): the
  exporter writes, per definition, the constants each call realizes at the caller's level, and `eqns.fs` moves
  the counter by them; the split test, its words and its faults (`eqns-split-unmarked`,
  `eqns-split-first-ignored`, the gap `eqns-split-eq-def-ignored`) and the fixture `no-eqns-add` are gone. The
  review's `c-cnt4` is accepted with Lean's `cnt4._simp_1_4` (`counter.lf`; `x-cnt4.lf` removed). Faults
  `aux-unsure-ignored` and `aux-unsure-kept` stay.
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

## Re-check of 2026-12-04

**Range reviewed:** `493129e7..30214336` (branch `simp-family-2c`, 14 commits). I read it in the worktree `a worktree`, which is clean at `30214336`.
**Findings:** 1 BLOCKING, 2 MEDIUM, 5 LOW.
**Verdict:** may merge: **no**.
- B1, B3, B4, M1, M2, M3, M4, L2, L5, L6 and L7 are fixed as their Resolution entries say.
- B2's fail-closed condition is incomplete. LeanForth accepts a term whose helper name differs from pinned Lean's, for 61 recursive definitions of Init. I reproduced this end to end.
- Merge conditions are under "Verdict" at the end.

### BLOCKING

**R1. B2 is not closed: a recursive definition whose `eq_def` is realized on demand gets one or two more counter moves in Lean than `eqns.fs` counts, and nothing marks the counter as unknown.**
- Where:
  - `src/front/eqns.fs:92-95`. `eqs-splits?` returns false for every recursive definition whose `eq_def` is on demand; for the others it tests the kernel value for a matcher constant.
  - `src/front/aux-lemma.fs:160-161`.
- Why the condition is wrong:
  - The fix assumes that when the `eq_def` is realized on demand, the matcher equations are realized inside that realization.
  - That holds for `Nat.add` and `Nat.pow`. It does not hold when the `eq_def`'s proof never splits. Two examples:
    - Structural definitions whose `eq_def` is proved without a split, such as `Nat.fold`.
    - WF definitions, whose `eq_def` is copied from a private one by `copyPrivateUnfoldTheorem` (`Elab/PreDefinition/WF/Eqns.lean:52-74`).
  - In those cases `mkEqnTypes` then splits at the caller's level (`Elab/PreDefinition/Eqns.lean:285-308`), which realizes the matcher's splitter: one more `realizeConst` move per matcher.
  - The kernel value is also the wrong thing to test for recursive definitions. Lean splits the `eq_def`'s right-hand side, not the compiled value. The implementer's own gap note says `Nat.add` and `Nat.pow` have no matcher in their kernel values.
- Measured with pinned Lean:
  - `simp-s2-recheck/lean/Sweep.lean` covers all 11,300 Init definitions, each starting from the same environment.
  - It compares `auxDeclNGen.idx` before and after `getEqnsFor?` with `eqns.fs`'s model (one move for an on-demand `eq_def` of a recursive definition, one per on-demand equation, unknown when the split test fires).
  - Result: 10,686 agree, 552 are marked unknown (fail closed), and **61 recursive definitions differ while not marked**.
  - Examples: `Nat.fold`, `Nat.foldRev`, `Nat.dfoldRev`, `Nat.any`, `Nat.all`, `List.merge`, `List.mergeSort`, `List.findIdx?.go`, `List.findM?`, `Array.binSearchAux` (2 extra), `Array.foldrM.fold`, `Substring.Raw.prevn`, `BitVec.resRec` (2 extra), `Std.Internal.List.getEntry?`. The full list is in `lean/sweep.out`.
- Reproduction (Lean twin in `lean/Fold.lean` and `Fold2.lean`):
  ```
  theorem t2 (n : Nat) (f : (i : Nat) → i < 0 → Nat → Nat) (h : Nat.fold 0 f n = n) : (Nat.succ n = Nat.zero) = False := by
    simp only [Nat.fold] at h
    simp only [Nat.succ_ne_zero]
  ```
  - Pinned Lean names the helper `t2._simp_1_5`.
  - I ran `simp-s2-recheck/fold.lf` with `bin/leanforth check --snapshot simp-d/init-2.lfsn --elab-data simp-d/init-eqns.elab.ndjson`. That data's record for recursive definitions is the same as the new exporter writes.
  - LeanForth prints `t2._simp_1_4: accepted` and `t2: accepted`. The goals after step 1 are the same as Lean's (`h : True`). Only the helper name differs.
- Also untrue as written:
  - The Resolution's "never a name other than Lean's".
  - `docs/user/LANGUAGE_REFERENCE.md:3588-3594` and `:3782` ("so a helper `simp` makes after it has Lean's name").
  - The recorded gap of fault `eqns-split-eq-def-ignored` (`faults.d/simp-family-2.toml:455-461`). The exclusion it targets is not merely untested: this branch of the condition is wrong. Nothing shows that the `SIMP_INIT_EQNS=1 make reference-simp-init` it cites was run, or that it covers this case.
- A related gap (`PEmpty.elim`): `getEqnsFor?` gives `some #[]` and moves the counter once (a split at the caller's level). The exporter drops the record (`scripts/export_simp.lean:285`, `if eqns.isEmpty && unfold.isNone`), so LeanForth sees "no equations" and does not know about the move.
- Fix: make the data say what Lean does, rather than guessing from the kernel value.
  - Best: the exporter names, for each on-demand `eqns` record, the matchers whose splitter Lean realizes at the caller's level. Find them by comparing the environment before and after `getEqnsFor?` in a fresh environment, as `Sweep.lean` does. `eqs-match-bumps` then calls `lf-aux-realized` on each splitter name, which already knows the branch.
  - Smallest fail-closed version: the exporter writes a flag, or the count of extra moves measured in a fresh environment, and `eqns.fs` calls `lf-aux-unsure` when it is non-zero, recursive or not. The non-recursive matcher test can stay as a guard.
  - Write a record for `some #[]` too.
- Tests:
  - A `Nat.fold` twin (or `List.merge`). It needs `Nat.fold` and its equations added to `tests/front/eqns-slice.roots`.
  - A unit test that `eqs-match-bumps` marks it.
  - Turn `eqns-split-eq-def-ignored` into a caught fault, or retire it with the new rule.

### MEDIUM

**R2. No plan row is cited for B2's real fix.**
- The Resolution says "the data naming those matchers … is not done" but cites no row.
- I found no row in `IMPLEMENTATION_PLAN.md` or `PROJECT_PROGRESS.md`.
- AGENTS.md requires a fix before the merge or a plan task. Add a row, for example 9.4.8z19 slice 3 "equation data names caller-level matcher splits", cite it in the Resolution, and remove the claim R1 shows to be false.

**R3. The new word `eqs-unfold-demand?` (`src/front/eqns.fs:78-79`) has no test that tells its `and` apart from `or`.**
- My fault `rc-unfold-demand-or` survived `simp-unfold/test.fs`, `simp-unfold/check.py` and `unfold/check.py`.
- The untested case: a recursive definition whose `eq_def` the library holds (not on demand) and whose equations are on demand. Lean realizes no `eq_def` there and splits at the caller's level. The mutant would realize the `eq_def` again and also skip the split mark.
- Test: a fixture like `no-eqns-add`, with `Nat.add`'s `unfold_on_demand` false and its equations on demand. Check that `simp [Nat.add]` moves the counter by the equations only and is marked unknown. This depends on R1's fix.

### LOW

- **R4. simp's new depth bound is untested at the boundary.**
  - `rc-sm-old-bound` survives: `sm-call` with `sm-depth-max 1+`, which is the old behaviour.
  - `tests/front/tactics/simp-1/test.fs:207-209` only checks a 200-deep `Nat.succ` (about 400 visits).
  - Add a boundary pair, as `transform.fs` has, at exactly `sm-depth-max` visits in progress and one fewer.
- **R5. `xf-start`'s clearing of `xf-acts` and `xf-vals` after a thrown run is untested.**
  - `rc-xf-start-no-clear` survives. Results do not change, but stale activations and images pile up after every throw.
  - Test: after `throw-pre`'s run and one successful run, `xf-acts slab-count xf-vals slab-count -> 0 0`. Or assert that `lf-transform`'s throw path leaves them empty.
- **R6. `cell-with`'s home.**
  - It is correct, including on THROW: it restores the cell and passes the code on, and the nested and return-stack tests pass.
  - But it is a general scoping word placed in the decimal-number library. That makes `src/front/simp/theorems.fs:84` require `lib/decimal.fs` only to get it.
  - Suggested: move it to `lib/lib.fs`, or a small scope library, and keep `in-base` as `base cell-with`.
- **R7. `src/front/meta-must.fs` uses `frame-admit-max` and `frame-open` (`lf-frame-open`, `:204-205`) without `require ../lib/frame.fs`.**
  - It loads only through another file (`gforth src/front/meta-must.fs` alone works). Add the require.
- **R8 (style). `lf-frame-open ( x cont xt frames max -- x frames xt )` takes five items.**
  - Suggested factoring: keep the limit in the frames record, set once where the member is made, and let `frame-admit` refuse at that depth.
    ```forth
    \ frame.fs: a frames record's limit (0: none), checked by frame-admit
    : frame-limit! ( max frames -- ) frame-max ! ;
    : lf-frame-open ( x cont xt frames -- x frames xt ) dup frame-admit lf-must -rot frame-open ;
    ```
  - This is optional. The current word is correct and is shared by both walks.

### Items checked, in the order asked

**1. B1: fail-closed, and equal to Lean where accepted.**
- Old Init data (written before the fix, no `unfold` for `Int.natAbs`): `natabs.lf` on the Init snapshot now answers 93, where it used to accept a different term.
- New-format data: I patched a copy of the Init data so that `Int.natAbs`, `Char.utf8Size`, `Rat.divInt`, `UInt8.utf8ByteSize` and `Sum.instBEq.beq` name their library `eq_def` (`patch-b1-data.py`, with `records_sha256` recomputed). `b1.lf` is accepted for `u_natabs`, `u_utf8` and `u_divint`:
  - The axioms equal Lean's: none, none, and propext/Classical.choice/Quot.sound.
  - `u_natabs`'s goal after `unfold` is `n = n`, as Lean's.
  - `u_utf8` and `u_divint` were not compared node for node (no slice holds them).
- The private form:
  - `Meta/Eqns.lean:79-83`: in a file that is not a module, `setExporting` does nothing (`Environment.lean:650-652`). So `hasExposedBody` is true for every imported definition with a value, and `mkEqLikeNameFor` gives the public name.
  - Probe `Survey.lean`: 8 non-recursive Init definitions have only a private `eq_def` (for example `Char.succ?`, `List.minOn?`). For all 8, `getUnfoldEqnFor?` returns none, so Lean uses delta.
  - LeanForth looks up only the public name, so it also uses delta. The claim holds.
- The exporter's order (`getEqnsFor?` then `getUnfoldEqnFor?`) cannot realize a non-recursive definition's `eq_def` on the way. `layerNames` adds recursive definitions' `eq_def`s only, as before.

**2. B2:** incomplete; see R1 and R2. The other cases asked about:
- Second use in the same theorem, realization by an earlier theorem, several definitions in one theorem: consistent with Lean, or fail-closed.
- `simp [f]` of a non-recursive definition with two matchers, and `unfold` then `simp [f]`: fail-closed.
- A failed `first` alternative: the mark is not rolled back. That is correct, since Lean never puts the counter back (`CoreM.lean:421-424`), and it is fail-closed.
- Recursive definitions: wrong for 61 Init definitions (R1).
- Only one non-recursive definition differs, `PEmpty.elim`, which has no record (R1).

**3. B3: behaviour preserved apart from the bound.**
- Checked against `Transform.lean:44-72`:
  - The cache is checked before the depth.
  - pre's done, visit and continue, and post's done, visit and continue, are as Lean's.
  - Parts are visited in Lean's order: an application's head then its arguments, a binder's two parts, an annotation's child.
  - The image is cached under the original node.
  - The value-then-lambda order of a let is the earlier, documented difference.
- `frame-admit-max` traced: the refusal path leaves only the outcome (`ok-then?` drops the argument).
- `lf-frame-open`'s stack order equals the old `sm-open`'s.
- In `whnf.fs`, `lf-meta-unfold` used to start at `wc-delta`. For `wc-unfold-act`, `wc-full?` is false, so `wc-delta` was `wc-unfold-spent`; the change is equivalent.

**4. M2, M1, L7, L5.**
- M2: as Lean, because `matchConstAux` and `getConstInfoNoEx?` both take `ignoreTransparency` (WHNF.lean:844-912). No reference to `lf-unfold-step`, `lf-any-head` or `mcfg-any` is left.
- M1 (`lf-head-lambdas`) equals `getNumHeadLambdas`.
- L7: see R6.
- L5: commit message and test are present.

**5. Resolution entries.** Each is true except B2's claim (R1, R2). The named faults exist and are caught (below).
- The known gap `eqns-split-eq-def-ignored` is not acceptable as recorded (R1).
- The OWNER_DECISIONS paragraph is accurate: `22f59060` is an ancestor of the head and changes `src/kernel/defeq.fs`. It is still a dated record inside the decisions log, which the owner may accept.

**6. Anything the fixes broke.**
- Trust is unchanged: realized equations and helpers still go to the kernel, and the wrong helper name in R1 is a kernel-checked helper.
- No rollback path broke.
- Re-entrancy: no new VARIABLE, VALUE or written CREATE. New state:
  - The `aux-unsure` field of the `aux` context record, written by `lf-aux-unsure` inside a theorem and reset by `aux-fresh` at each declaration's start.
  - The context slab `xf-acts` and the context frames `xf-frames`.
  - The `mcfg-any` field is removed.

### Planted faults

**My 13** (`simp-s2-recheck/faults/faults.toml`, `run.out`; `scripts/mutants.py --jobs 4`, 4m54s): 10 caught, 3 survived.
- Caught: `rc-eq-def-suffix-eq1`, `rc-admit-max-wrong-outcome`, `rc-frame-open-all-unported`, `rc-xf-no-cache`, `rc-meta-unfold-any`, `rc-head-lambdas-top-only`, `rc-eqs-splits-always`, `rc-eqs-match-bumps-or`, `rc-xf-annot-child-skipped`, `rc-unfold-fuel-unsupported`.
- Survived:
  - `rc-unfold-demand-or`: R3, test given there.
  - `rc-sm-old-bound`: R4.
  - `rc-xf-start-no-clear`: R5.

**The implementer's** (`--only`, 18 ids, `impl-run.out`): 17 caught; `eqns-split-eq-def-ignored` survives as its recorded gap.

### Reuse

What I searched and found:
- `lib/frame.fs` is now used by `transform.fs`. `frame-admit-max` is a library word with both walks as callers, through `lf-frame-open`.
- I grepped `src` for the catch-and-restore phrase (`catch … throw ;`, 12 hits). The remaining ones go through setter words or `+!`; none is a plain-cell copy of `cell-with`.
- `lf-head-lambdas` and `eq-lams` share `eq-under-lam`.
- `check-duplicates.py`: "183 baseline groups … none new or grown".
- `check-lib-callers.py`: OK.
- No re-implementation found beyond R6's placement question.

### Forth style

`python3 scripts/forth-metrics.py --words 10` on the 15 changed Forth files:
- 937 words: 73% are 1-2 lines, 26% are 3-5, none is longer.
- Globals: 2, both `lf-tactic:` in `tactics/unfold.fs`, which existed before this range. Context members: 17.
- 45 deep shuffles and 177 return-stack operations.
- 2 lines over 90 characters, in `lib/frame.fs:250` and `:265`; both existed before this range.
- `transform.fs` has 40 words and 1 deep shuffle; `eqns.fs` has 35 words and 0 deep shuffles.
- Style findings: R8 (five-item word), R6 (placement). No raw offsets, emulated locals, or `PICK`/`ROLL`.

### What was and was not run

**Run:**
- Pinned Lean 4.35.0 directly, on `Survey`, `Bumps`, `Sweep` (whole Init), `PEmpty`, `Fold`, `Fold2`, `NonRec` and `B1`.
- `bin/leanforth check` on the Init snapshot `simp-d/init-2.lfsn`:
  - `natabs.lf` with the old data.
  - `fold.lf` with the old data.
  - `b1.lf` with the patched data.
- `gforth` loading `meta-must.fs` alone.
- `forth-metrics.py`, `check-duplicates.py`, `check-lib-callers.py`.
- `mutants.py` for my list and the `--only` list.

**Not run:**
- `make tier`, `test`, `check` and `cover-changed` (the tier is recorded as passed on this head), gforth-fast, Gforth 0.7.3, `reference-simp-init`.
- A regeneration of the Init equation data. I used a patched copy of the old data instead, and deleted it after the run; `patch-b1-data.py` rebuilds it.
- A node-for-node comparison of `u_utf8` and `u_divint`.

All probes are under `simp-s2-recheck/` (92 KB: `lean/`, `faults/`, `fold.lf`, `fold.short`, `b1.lf`, `b1.short`, `natabs.lf`, `natabs-old.out`, `patch-b1-data.py`). No `/tmp` folders were created.

**Uncertainties:**
- `Sweep.lean` measures moves in a fresh environment. A theorem confirmed the count for `Nat.fold`, and the counter tests (cnt3, cnt8, cnt4) agree with it. Moves that depend on what is already on the branch can differ, but in the direction the matcher names would handle.
- I did not check which first part LeanForth's projection node visits; that is unchanged in this range.

### Verdict

May merge: **no**. Conditions:
1. Fix R1 by data, or as the interim fail-closed flag, with the `Nat.fold` twin and a caught fault.
2. Correct the Resolution, `LANGUAGE_REFERENCE.md` and the gap record.
3. Cite a plan row for the full fix (R2).
4. Add R3's test.

R4 to R8 may be fixed in the same round or recorded. After the fix, an independent re-check of R1 and R3 only is enough. This AI review does not replace the owner's required review.

### Resolution of the re-check

The second fix agent's commits on branch `simp-family-2d`, `30214336..5ee893b9` (`91e37745`, `a4b818c1`,
`9f1dd99b`, `5ee893b9`; this record and the log row in `6d7ad00e`); not yet re-checked by an independent
reviewer. Every fault named runs from `tests/mutants/faults.d/simp-family-2.toml` and was caught
(`scripts/mutants.py --only`, 19 ids), except the gap said under R4.

- **R1** — fixed by data in `91e37745`, as the re-check's "Best" fix. `scripts/export_simp.lean --format=4.2`
  runs `getEqnsFor?` and `getUnfoldEqnFor?` for each definition in a fresh environment and writes, in four
  optional members of its `eqns` record, the constants of the call's `Meta.realizeConst` trace nodes (those
  realized at the caller's level, each a counter move: Meta/Basic.lean:2728-2748; checked to be as many as
  `auxDeclNGen` moved and each one of the constants that came) and the others that came with them (realized in
  the nested realizations' own state: on the branch, no move). It writes a record for `some #[]` too
  (`PEmpty.elim`). `eqns.fs` moves the counter through `lf-aux-realized` for each move not on the branch and
  puts the brings on it with the new `lf-aux-brought`; it no longer tests the kernel value (Lean:
  Elab/PreDefinition/Eqns.lean:285-308, WF/Eqns.lean:52-74, Match/MatchEqs.lean:143-151). Data written before
  (no members) leaves the counter not known after every on-demand realization. The members are optional, so
  format 4.2 is unchanged and needs no version bump (`elab-data.fs`'s key tables take a `?` mark before the
  optional keys); documented in `docs/programming/ELABORATION_DATA.md`, "The moves". One deviation from the
  brief: the moves are not tagged "in Init", since every constant a fresh-environment call realizes is new by
  construction; the exporter stops if one is not.
  - Init's data regenerated into `.claude/work/simp-d2/init-eqns.elab.ndjson` (`ELAB_FORMAT=4.2 LEAN=...
    scripts/export-elab.sh .claude/work/simp-d2/init-eqns.elab.ndjson .claude/work/simp-d2/init-eqns.ndjson
    Init`, the export a link to `simp-d`'s, its manifest written beside the link): 10,456 `eqns` records,
    10,425 with their moves (3 not known in Lean, 28 dropped by the finisher for a `congr_simp` the export
    lacks).
  - The sweep (`a4b818c1`): `tests/front/eqn-moves.lean` measures pinned Lean's counter for every Init
    definition, each call alone and in turn (E, U, UE, EU, EE) and for the 72 pairs of calls on two
    definitions where one brings what the other moves; `tests/front/check_eqn_moves.py` compares that with
    eqns.fs's rule on the data: 10,626 definitions (36 not in the export, skipped), 53,022 sequences, 52,893
    the same, 129 marked (125 not known, 4 unsupported), **0 unmarked differences**. Planted in the model:
    brings dropped gives 72 differences, brings counted as moves 2,169.
  - `Nat.fold` end to end on Init's snapshot with the new data (`gforth-fast src/main.fs
    tests/front/elab-dump.fs -e "cli-dump-kinds (bye)" check --snapshot .claude/work/simp-d/init-2.lfsn
    --elab-data .claude/work/simp-d2/init-eqns.elab.ndjson fold.lf`): `fold1._simp_1_5`, `fold2._simp_1_5`
    (a second use), `fold_first._simp_1_9` (a failed `first` alternative), `fold_unfold._simp_1_5`, each
    accepted and each the name pinned Lean gives.
  - The equation slice gains `List.merge` (well-founded) and `PEmpty.elim` (`Nat.fold`'s closure was 1,304
    declarations, about 4 MB); twins in `counter.lf`, each helper equal to pinned Lean's node for node:
    `cnt4._simp_1_4` (the review's `c-cnt4`, accepted; `x-cnt4.lf` removed), `brought._simp_1_4` (unfold
    `Nat.pow`, whose `eq_def` brings the splitter, then simp [`Nat.pred`]), `pred2._simp_1_4` (a second
    use), `pred_first._simp_1_7` (a failed `first` alternative). `List.merge` itself cannot be stated in a
    `.lf` text yet (its `le` argument is an auto-param: 133); its moves are unit-tested in
    `simp-unfold/test.fs` (eqns 5, unfold 1 then eqns 4).
  - Unit tests of the moves (`simp-unfold/test.fs`: Nat.pred again 0, bne 0, brought 2, old data not
    known, `PEmpty.elim` unsupported; `eqn-data.fs`: the accessors, four refused fixtures). Faults
    `eqns-moves-dropped`, `eqns-brings-dropped`, `eqns-unsure-dropped`, `unfold-moves-swapped`,
    `unfold-brings-dropped`, `eqns-empty-taken`, `aux-brought-moves`, `eqd-moves-some-taken`,
    `eqd-moves-unknown-kept`, `eqd-some-known-ignored`, `ed-shape-optional-unchecked`,
    `finisher-moves-unchecked`; `eqns-split-eq-def-ignored` retired with its words.
  - `simp [f]` of a definition whose equations are none (`some #[]`) answers unsupported (Lean adds no entry;
    not ported): plan 9.4.8z19, slice 3.
- **R2** — B2's fix is done (R1), and the first Resolution's B2 entry now says what is true; the items left
  are in plan 9.4.8z19, slice 3 (`PLAN_DRAFT.md`).
- **R3** — fixture `held-def-add` (`Nat.add`'s `eq_def` held, its equations on demand, no moves): unfold leaves
  the counter known, simp [`Nat.add`] does not (`simp-unfold/test.fs`). `eqs-unfold-demand?` is gone; faults
  `eqns-flag-swapped` and `unfold-flag-swapped` swap each call's flag.
- **R4** — partly: `simp-1/test.fs` pins the boundary (127 `Nat.succ` around a variable simplified, 128
  refused), but fault `rc-sm-old-bound` still survives: no term found refuses at exactly one visit past
  `sm-depth-max` (five shapes, 122 to 127 deep, refused alike with and without it), so another bound refuses
  first. A recorded gap; plan 9.4.8z19, slice 3.
- **R5** — `transform.fs`: after the throwing run and one more, `xf-acts` and `xf-vals` are empty; fault
  `rc-xf-start-no-clear`.
- **R6** — not done: `cell-with` stays in `lib/decimal.fs`; plan 9.4.8z19, slice 3.
- **R7** — `meta-must.fs` requires `../lib/frame.fs` (`9f1dd99b`).
- **R8** — not done (optional); plan 9.4.8z19, slice 3.
- Also: `aux-lemma.fs`'s `lf-aux-on-branch?`, whose only caller was a removed test, dropped in `5ee893b9`
  (`make cover-changed` found its block never run).

## Second re-check of 2026-12-04

**Range reviewed:** `30214336..20251e5d` (branch `simp-family-2d`, 8 commits). I read it in a worktree, which is clean at `20251e5d`.
**Findings:** 1 BLOCKING (duplication rule only, a small fix), 1 MEDIUM, 5 LOW.
**R1 is closed.** The fix follows Lean, the sweep reproduces its claimed numbers, and every helper name LeanForth accepted in my 13 end-to-end probes equals pinned Lean's.

### BLOCKING

**B1 (reuse rule). Two new words count, in the same way, how many keys of a counted-string table a JSON object holds.**
- The two words:
  - `src/front/elab-data.fs:743` `ed-optional#` counts the keys after the `?` mark that the value holds (through `has-key?`).
  - `src/front/eqn-data.fs:216` `eqd-held#` counts the four moves keys the value holds (through `elab-member`).
- The owner's rule of 2026-11-18 blocks a copy of a word written in the same branch. Suggested factoring, which also removes `eqd-held#`'s loop of return-stack operations:
```forth
\ elab-data.fs: how many of the keys from key to the table's end value holds
: ed-held# ( value key -- n )
  0 -rot begin dup count nip while
    2dup ed-holds? if rot 1+ -rot then counted-next repeat 2drop ;
: ed-optional# ( value key -- n )   \ the keys after the mark; none without one
  dup count nip if counted-next ed-held# else 2drop 0 then ;
synonym elab-held# ed-held#              ( value key -- n )
\ eqn-data.fs
: eqd-held# ( value -- n ) eqd-move-keys elab-held# ;
```

### MEDIUM

**M1. The writer can produce an `eqns` record that its own reader refuses, and that refusal makes the whole data file invalid.**
- Where:
  - `scripts/export_simp.py:198-207` (`moves_kept`).
  - `scripts/export_simp.lean:367-371` (`realizeDef`).
- The problem:
  - A `getEqnsFor?` that gives `some #[]` (no equations) and has no `eq_def` is only valid together with its moves (`eqd-some?`, `eqn-data.fs:202`).
  - Two paths write it without them:
    - The finisher strips the moves when a moved constant is missing from the export.
    - The exporter leaves them out when `callerMoves` gives none.
  - In both cases the reader refuses the file with error 37, and the whole data becomes unusable.
- Reproduction: `es.eqn_records` on a `PEmpty.elim` record (with `eqns_moves` naming a constant the slice lacks, or with no moves at all) returns `{"eqns":{"eqns":[],"name":["PEmpty","elim"],...,"unfold":null,...}}`, with no moves members.
- Impact: it fails closed and Init does not reach it (all 4 such records keep their moves). A Mathlib export could reach it.
- Fix:
  - Write such a record as `eqns_left_out` (unsupported), in `moves_kept` and in `realizeDef`.
  - Add a finisher test and a fault.

### LOW

- **L1. Fault `rc2-split-partial` survives** (`export_simp.py:110`).
  - The mutant lets `split` accept any subset of the four members.
  - No test checks that the finisher refuses three of the four. The Forth reader still refuses such a record later, or the finisher fails with a `KeyError`.
  - Add to `finisher_cases`: `es.split` of a line with three of the members raises `ElabError`.
- **L2. A reader from before this branch refuses the new data as malformed, not as another format version.**
  - I ran main `fba67b20`'s reader on its own `good` fixture with the four members added: outcome invalid, line 17, error 10.
  - The project's precedent (3.1, 3.2) bumps the version so that old readers answer error 7, unsupported.
  - My judgement: no bump is strictly needed, because no tagged release reads 4.2 and the refusal fails closed.
  - Either state this in `ELABORATION_DATA.md:967` ("The moves"), or label the data "4.3".
- **L3. `LANGUAGE_REFERENCE.md:3588-3595` says only data written before 2026-12-04 gives 99.**
  - Init's new data still has no moves for 31 definitions: 3 that Lean could not measure, and 28 the finisher dropped.
  - Example: `Array.binSearchAux`. LeanForth answers 99 (my probe); Lean names the helper `binsearch._simp_1_5`.
  - Add "or a definition whose moves the data could not record (31 of Init's, such as `Array.binSearchAux`)".
- **L4. The sweep is a Python re-model of the rule, and nothing runs it automatically.**
  - It is classed `manual` in `tests/test-classes.txt` and is not in the daily run.
  - Tests do tie the model to the Forth: `simp-unfold/test.fs` (Nat.pred, Nat.pow, List.merge, bne, dbl, `held-def-add`, old data), the four `counter.lf` twins and my 13 probes all agree with it.
  - Suggested:
    - Run `check_eqn_moves.py` in the daily `reference-simp-init` run, which already builds this export and data.
    - Add a unit test that runs `model()` on the slice's data for the sequences `simp-unfold/test.fs` measures, so the two cannot drift apart.
- **L5 (style).**
  - `eqd-spans!` (`eqn-data.fs:224`) and `eqd-unknown` (`:229`) depend on the four span fields being adjacent: they step by `2 cells +` and erase `8 cells`. These are raw offsets.
    - Suggested: one `8 cells +field eqd-spans` (four spans, in `eqd-move-keys` order) with `: eqd-span ( addr k -- span ) 2* cells swap eqd-spans + ;`.
  - `eqs-each ( a n xt -- )` (`eqns.fs:86`) is a general loop over the cells of an array, and no library has one. It is a candidate for `lib/bounds.fs` as `cells-each`. No copy exists today, so this is not blocking.

### The four items asked

**1. R1's fix is right.**
- **What a "move" and a "bring" are.** The distinction is Lean's own (Meta/Basic.lean:2728-2748).
  - A move is a constant `realizeConst` realizes at the caller's level. It is not yet on the branch, so it opens a `Meta.realizeConst` node and `wrapAsyncAsSnapshot`'s `mkChild` moves `auxDeclNGen` once.
  - A bring is a constant realized inside that realization (`realizeAndReport`, in a state of its own). It comes onto the caller's branch without a move.
  - `mkEqns` runs at the caller's level (Elab/PreDefinition/Eqns.lean:351-372). So `unfoldThmType`'s `eq_def`, `mkEqnTypes`'s split (splitter, :285-308) and each `eq_N` are moves, and `alreadyGenerated?` makes a second call move nothing.
- **The exporter's checks.** `callerMoves` requires that the trace nodes equal the counter's movement and that each node is exactly one of the constants that came. Otherwise it writes "not known". It stops if a constant the library holds is realized again. These checks are sound guards.
- **`eqs-moved`.** It does the following, as Lean does:
  - Moves the counter for each move not yet on the branch.
  - Puts the brings on the branch without moving it. The branch's save and cut covers brings too, so a failed `first` alternative rolls them back.
  - Without moves in the data, uses each call's own on-demand flag to mark the counter not known.
- **The sweep.** It compares the Python model with pinned Lean's counter, not with the Forth code path (see L4).
  - I re-ran it, about 22 s in Lean and 7 s in Python. The result is exactly as claimed: 10,626 definitions, 36 skipped, 53,022 sequences, 52,893 the same, 129 marked (125 not known, 4 unsupported), 0 unmarked differences.
  - The two model faults gave 72 and 2,169 differences, as claimed.
  - It did not cover two definitions that move the same constant: 58 constants are shared this way (for example, `Except.toBool` and `Except.toOption` share a splitter). I measured all 694 such ordered pairs; the model agreed on every one, 0 unmarked differences.
- **End-to-end probes** (`probes.lf` and `lean/Probes.lean`): `bin/leanforth check` on the snapshot `init-2.lfsn` with the new data in `simp-d2`. Every accepted helper name equals pinned Lean's:

| Probe | What it tests | Helper (LeanForth = Lean) |
| --- | --- | --- |
| `fold_h` | `simp only [Nat.fold] at h` | `_simp_1_5` |
| `fold_simp_unfold` | simp, then unfold, of `Nat.fold` | `_simp_1_5` |
| `merge_first` | WF definition, a failed `first` alternative | `_simp_1_6` |
| `merge_first2` | two failed alternatives | `_simp_1_11` |
| `merge_list` | `List.merge` in the simp list | `_simp_1_6` |
| `succ_merge` | the helper made before the realization | `_simp_1_1` |
| `pow_pred` | two definitions, one order | `_simp_1_6` |
| `pred_pow` | the same two, the other order | `_simp_1_7` |
| `except2` | a shared splitter, one order | `_simp_1_6` |
| `except2r` | the same, the other order | `_simp_1_6` |
| `resrec` | `BitVec.resRec`, `eq_def` held | `_simp_1_6` |
| `merge_again` | a second theorem re-using the realization | `_simp_1_6` |
| `unfold_first_merge` | a failed `unfold`, then simp | `_simp_1_7` |

- **Cases that answer 99 instead of a name** (all fail closed):
  - `binsearch` (data says not known).
  - `pempty` (`some #[]`).
  - `foldrm` and `foldrm_rev`, in both orders. This is not about the counter; I did not diagnose it.
  - 99 inside a `first` alternative propagates and is never caught. Probes `first_pempty` and `first_unsure`; Lean errors with "No goals" on the pempty twin.
- **Old data (`simp-d`, no moves):**
  - `fold_h`, `merge_first`, `pred_pow` and `except2` answer 99.
  - `succ_merge` (helper first) is accepted as `_simp_1_1`, which is right.
  - No name was ever wrong.

**2. The reader.** My fixtures in `fx/` were each refused with outcome invalid, its line and code, and nothing was kept:

| Fixture | Error |
| --- | --- |
| a number among the items | 10 |
| a string instead of a list | 10 |
| all four null | 10 |
| a duplicate key with one missing | 10 |
| a duplicate key with all four present | 10 |
| two of the four members | 10 |
| a brought name not declared | 12 |

- With the branch's own fixtures (3 of 4, not a list, an unknown move, an extra member), "all four or none" is enforced.
- An absent member's index -1 fails `ed-array?`, so the reader refuses it as malformed.
- It is documented in `ELABORATION_DATA.md` ("The moves").
- On the version bump, see L2.

**3. R3 and `has-key?`.**
- R3's test now tells the two flags apart. I planted `rc2-flag-or` and `rc2-flag-and`, each using both flags in the not-known branch; both were caught by `held-def-add` and `p-old`.
- `has-key?` (`src/import/manifest.fs:130`) is `json-find dup if nip then`, a pure reader, and the front end already reaches it through `all-keys?`. Adding it to the allowlist is appropriate. Under the owner's decision of 2026-11-19 it is reported, not asked.
- Pre-existing, not this branch's: these general JSON key words live in `import/manifest.fs` rather than `lib/json.fs`.

**4. Resolution entries.**
- The R1 numbers are confirmed: the data's 10,456 `eqns` records, 10,425 of them with moves, and the 3 not known plus 28 dropped (from the exporter's stderr). The sweep's numbers are above.
- R2, R3, R5 and R7 are as stated.
- R4's rest, R6, R8 and `PEmpty.elim` all cite plan row 9.4.8z19, slice 3 (`PLAN_DRAFT.md:858`).
- The corrections at `LANGUAGE_REFERENCE.md:3588-3595` and `:3782-3788` are true, apart from L3.

### Planted faults

Run with `scripts/mutants.py --list` on its own faults file, `--jobs 4` (24 s): 12 planted, 11 caught, 1 survived.
- Caught:
  - `rc2-flag-or`, `rc2-flag-and`
  - `rc2-each-drops-last`
  - `rc2-held-inverted`
  - `rc2-span-step`
  - `rc2-optional-all`, `rc2-optional-none`
  - `rc2-finisher-brings-kept`
  - `rc2-finisher-unfold-moves-unchecked`
  - `rc2-brought-not-on-branch`
  - `rc2-empty-after-moves`
- Survived: `rc2-split-partial`. L1 gives the test to add.
- I did not plant faults in the Lean exporter (`callerMoves`): catching one needs Init's data regenerated.

### Reuse

What I searched:
- `check-duplicates.py`: 183 baseline groups, none new or grown.
- `check-lib-callers.py`: OK; only `bigint.fs` is noted, which has a plan row.
- grep of `src/` for a loop over each cell (only a kernel "all" variant in `mixed-open.fs:304`).
- `FORTH_LIBRARY.md`'s loop words (`ok-each`, `all?`, `any?`: none is a plain each-cell loop).
- `manifest.fs`'s key-table words (`keys-size`, `keys-all?`, `exact-keys?`).

What I found: B1, and `eqs-each` (L5).

### Forth style

`python3 scripts/forth-metrics.py --words 10` on the 5 changed Forth files (`eqns.fs`, `eqn-data.fs`, `elab-data.fs`, `aux-lemma.fs`, `meta-must.fs`):
- 774 words: 80% are 1-2 lines, 19% are 3-5, none is longer.
- 70 CREATE globals, all in `elab-data.fs` and all from before this range; 4 context members.
- 39 deep shuffles, 99 return-stack operations, 0 lines over 90 characters.
- `eqns.fs`: 35 words, 1 deep shuffle. `eqd-spans!` is 5 lines.

Re-entrancy:
- New tables (`eqd-move-keys`, `eqs-eqns-call`, `eqs-unfold-call`) are written only while the files load.
- Brings live in the context slab `aux-branch`.
- No new VARIABLE or VALUE.
- Forth-2012 portable: `bytes.fs` (which `eqn-data.fs` now requires) provides `counted-next`, and `lib.fs` provides `bounds`.

Style findings: B1, L5.

### What was and was not run

**Run:**
- Pinned Lean 4.35.0 directly: `eqn-moves.lean` twice (the 72 crossing pairs, then the 694 shared-move pairs), `Probes.lean` and `First.lean`.
- `check_eqn_moves.py` on the new data.
- `bin/leanforth check` with `GFORTH=.tools/gforth/bin/gforth`:
  - 7 runs with the new data.
  - 5 runs with the old `simp-d` data.
- gforth reader probes, in the worktree and on main `fba67b20`.
- The finisher probe in Python.
- `mutants.py` on my 12 faults.
- `forth-metrics.py`, `check-duplicates.py`, `check-lib-callers.py`.

**Not run:**
- The tier, `make test`, `make check` or `cover-changed` (the tier is recorded as passed on this head).
- The implementer's fault list.
- gforth-fast, Gforth 0.7.3.
- An Init data regeneration.

### Uncertainties

- Moves are measured in a fresh environment, and the sweep covers only two-call sequences. Longer interactions were checked only by the 13 probes, the 4 twins and the unit tests.
- I did not diagnose why `foldrm` answers 99.

**Scratch:** the re-checker's own folder (1.9 MB):
- `probes.lf`, `probes-a.lf`, `probe-*.lf`, `old-*.lf`, `*.short`
- `lean/`
- `fx/`
- `faults/` (`faults.toml`, `run.out`)
- `seqs*.ndjson`, `moves*.out`

No `/tmp` folders were created.

### Verdict

May merge: **yes**, with these conditions:
1. Fix B1 before the merge: one shared `ed-held#`, about five lines.
2. Fix M1, or record it with its test under plan 9.4.8z19, slice 3.

L1 to L5 may be fixed or recorded. This AI review does not replace the owner's required review.

### Resolution of the second re-check

The closing agent's commits on branch `simp-family-2e`, `20251e5d..a5203a73` (`a0f8bd35`, `a84d0de0`,
`ae6d48ff`, `a5203a73`; this record and its log row in `e5481f78`, the citation of `a5203a73` in the commit
after it); not re-checked by an independent
reviewer (tests, a five-line reuse fix, the span field, the left-out record and documentation). Every fault named
runs from `tests/mutants/faults.d/simp-family-2.toml` and was caught (`scripts/mutants.py --only`, 8 ids:
the four new ones and the four whose text the fixes touch).

- **B1** — fixed in `a0f8bd35`, as sketched: `elab-data.fs`'s `ed-held# ( value key -- n )` counts the keys
  from key to the table's end that value holds; `ed-optional#` is one line on it, and `eqn-data.fs`'s
  `eqd-held#` is `eqd-move-keys elab-held#` (a new face, `synonym elab-held# ed-held#`), without its loop of
  return-stack operations. Fault `ed-held-counts-all` (every key counted held), caught by
  `tests/front/eqn-data.fs`.
- **M1** — fixed in `a84d0de0` (its comments name no source file since `a5203a73`: a script the Lean cache
  reads may name none, `tests/scripts/test_check_layers.py`). `scripts/export_simp.py`'s `moves_kept` now gives the record's kind too: a
  record of no equations and no `eq_def` whose moves name a constant the export lacks, or that has none, is
  written as `eqns_left_out` (unsupported); `scripts/export_simp.lean`'s `realizeDef` throws for such a
  definition when it measures moves, so `realizeAll` leaves it out as it does a realization that threw
  (`withMoves` false, the export's own run, is unchanged). Init's 4 such records keep their moves, so neither
  Init's data nor the slice's changed and neither was regenerated. Finisher test in
  `tests/front/test_eqn_data.py` (`PEmpty.elim` kept with its moves, left out with a moved constant the slice
  lacks and with none); fault `finisher-some-empty-kept`. The Lean change is elaborated by pinned Lean (`lean
  --run scripts/export_simp.lean` prints its usage) but no test runs its path: catching a fault there needs
  an export in which `callerMoves` gives none for such a definition, which Init does not have.
- **L1** — fixed in `a84d0de0`: `split_cases` in `tests/front/test_eqn_data.py` (a line with all four moves
  members and one with none taken, three of the four refused); fault `finisher-split-partial` (the re-check's
  `rc2-split-partial`), caught.
- **L2** — fixed in `a84d0de0`: `docs/programming/ELABORATION_DATA.md`, "The moves", says a reader from before
  the members refuses data holding them as malformed (error 10), failing closed, with no version bump because
  no released reader reads format 4.2.
- **L3** — fixed in `a84d0de0`: `docs/user/LANGUAGE_REFERENCE.md` adds "or a definition whose moves the data
  could not record (31 of Init's, such as `Array.binSearchAux`)".
- **L4** — not done: running `check_eqn_moves.py` in the daily `reference-simp-init` run and a unit test tying
  its `model()` to the Forth on the slice's data are plan 9.4.8z19, slice 3.
- **L5** — the first half fixed in `a0f8bd35`: one field `eqd-spans` (`/eqd-spans`, `eqd-moves#` spans in
  `eqd-move-keys`'s order) with `eqd-span ( addr k -- span )`; `eqd-spans!` is an `ok-each` over
  `eqd-span-read`, `eqd-unknown` erases `/eqd-spans`, and the `lf-eqns-moves` family reads `eqd-span-of ( d k
  -- a n )`. No raw `2 cells +` or `8 cells` is left. `check-duplicates.py` then counted `eqd-spans!` in the
  false-positive group `20e1dd7452bb` (an `ok-each` loop then `nip nip`, beside `tier-mark` and
  `lf-mcompare-args`), whose baseline entry lists it, its reason unchanged. Fault `eqd-span-overlap` (the spans
  one cell apart), caught; `eqd-moves-unknown-kept` re-pointed. The second half, `eqns.fs`'s `eqs-each` as a
  library `cells-each`, is plan 9.4.8z19, slice 3.
- **End-to-end probes** — `ae6d48ff`: `pow_pred` and `pred_pow` (two definitions in one simp list, both
  orders) as twins in `tests/front/tactics/unfold/counter.lf`, `pow_pred._simp_1_6` and `pred_pow._simp_1_7`,
  each equal to pinned Lean's node for node (`check.py --lean --write-golden`, then `check.py`). The failed
  `first` probes use `List.merge`, which a `.lf` text cannot state yet (its auto-param, 133); `pred_first`
  already pins a failed alternative on the slice. The 99 answers the re-check lists (`foldrm`, a 99 inside
  `first`) are not diagnosed here.
