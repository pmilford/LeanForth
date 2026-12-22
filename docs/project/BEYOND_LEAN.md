# Better than Lean: the improvement list

**The guideline (owner, 2026-12-21): "leanforth should be 100% compatible with lean, but with switches it
should be better."** This page is the running list of ways to be better. It has two parts: the
[improvement list](#the-improvement-list) (speed, size, matching, solving, ease of use) and the
[kernel ledger](#ledger) (places where Lean's kernel rejects, or cannot decide, something true).
Nothing on it is started before LeanForth processes Mathlib files, unless an entry says so.

**Rules.**

1. **Without a switch, LeanForth answers exactly as pinned Lean does.** No entry here changes that.
2. **Lean's way first, the improved way only when Lean's fails.** A better matcher or solver runs as a second
   attempt. So whatever works in Lean gives Lean's own proof term, with or without the switch.
3. **A switch names what it turns on, and the result says so.** One family of options,
   `--beyond-lean=NAME[,NAME]`, off by default. A theorem that needed one is labelled (for example *accepted
   in improved mode; Lean 4.35.0 rejects this*), and so is everything that depends on it.
4. **An improvement that changes no answer needs no switch**: more speed, less memory, more threads.
5. **Trust.** A better tactic, matcher or solver only finds a proof; the unchanged kernel still checks it. An
   entry that changes the kernel itself (K in the list) needs a soundness argument and the full gate: an ADR,
   comparisons with Lean, an independent review and the owner's approval.
6. **Everyone records.** Any agent or person who meets a limit of Lean, or a possible improvement, adds a row
   the same day, with what was run to see it. A row without evidence says "idea".

## The improvement list

"Seen" means run on pinned Lean 4.35.0 on 2026-12-21; the inputs are [below](#the-lean-inputs-behind-the-list).
"Recorded" means measured earlier, in the document named.

| ID | Better at | What Lean 4.35.0 does today | What LeanForth could do | Where LeanForth stands |
| --- | --- | --- | --- | --- |
| BI-1 | speed | Its checker, `leanchecker`, runs on one thread: `Init` in 31.0 s (recorded, [KERNEL_SPEED.md](../development/KERNEL_SPEED.md) section 0) | Check theorems side by side | **Works**: `check --jobs N`. But LeanForth is about 20 times slower a thread, so 10 threads took 129 s. The gain is real only once that gap closes |
| BI-2 | speed | Interprets the tactics that come with Mathlib, and code written in the file itself | Compile each to a Forth word at its first call | Small programs ran 4 to 26 times faster than in Lean's interpreter (recorded, [TRANSLATION_ROUTE.md](../design/TRANSLATION_ROUTE.md)). It helps only that part: at most 14% of Lean's time on the two Mathlib files measured. Prototype only |
| BI-3 | speed | Compiles each module on its own | A better intermediate language: join a compare with its branch, keep single-use values on the stack, inline small runtime words, then inline across modules, since all code is loaded together | The first three gave 1.8 to 2.8 times in the experiment (recorded); none is in the compiler yet. Inlining across modules: idea |
| BI-4 (K) | speed | Its kernel runs heavy computations by unfolding. In `Init`, `omega` proofs are 6% of the declarations and 58% of the kernel's time (recorded, [SCALE_ASSESSMENT.md](SCALE_ASSESSMENT.md)). `native_decide` avoids that by trusting the compiler, as an axiom of its own (seen) | Run closed computations as compiled Forth words, without a new axiom, if the compiled word can be shown to match the definition | Idea. The largest possible gain in checking, and the hardest to justify |
| BI-5 | size | Needs the whole library in memory; one 61.6 GB export is estimated at 150 GB for Lean's kernel (recorded, [PROJECT_PROGRESS.md](PROJECT_PROGRESS.md), Later) | Check a library larger than memory, as a stream with the checked part on disk | Not started; on the Later list |
| BI-6 | size | Reuses work a file at a time: one changed line re-elaborates its file | Re-check only the declarations that changed and those that depend on them; load the library once for many files | Reusing a verdict is designed ([ADR 0020](../adr/0020-checked-snapshot.md)); the rest is plan rows PD10 and PD21 |
| BI-7 | size | Stops at a counted depth: `by decide` fails on the sum of 0 to 199, "maximum recursion depth" (seen; `decide +kernel` succeeds) | Go on until memory or fuel runs out | The kernel already does (BL-9). The elaborator will have Lean's limit, so it needs a switch |
| BI-8 | matching | `rw [h]` with `h : a + b = c` does not find `a + (x + b)`; nor does `simp only [h]` (seen) | Match up to reordering and regrouping of `+`, `*` and other operations known to allow it | Idea |
| BI-9 | matching | Two ways of deciding the same proposition do not match. A hypothesis about `if p then 1 else 0` fails with `exact`, `rw` and `simp` when only the hidden decision procedure differs (seen) | Treat them as equal and insert the proof: all decisions of one proposition are equal | Idea; small, and a well-known nuisance for Lean users |
| BI-10 | matching | `rw` and `simp only` do not see `n + n` inside `dbl n` when `dbl n := n + n`, though `exact` accepts the same goal (seen) | On failure, look again through definitions, within a budget, and say which one was opened | Idea |
| BI-11 | matching | Rewriting something that a later type depends on stops with "motive is not type correct" (seen, two goals) | Rewrite the dependent parts too, inserting the conversions | Idea |
| BI-12 | matching | `congrArg _ h` does not prove `a + a = b + b` from `h : a = b`: Lean guesses one function for the hole and does not try another (failure seen; the reason is our reading) | Try the other candidates, within a budget | Idea |
| BI-13 | solving | `omega` leaves out part of its method and fails on true statements, such as Pugh's example (seen) | Add the missing steps, the "dark" and "grey" shadows | Approved behind a switch (owner, 2026-11-12); not started |
| BI-14 | solving | `simp` runs one way until it succeeds, fails or loops: with `a = b` and `b = a` it ends in an error (seen) | Notice the loop, name the two lemmas, and go on without one of them | Idea |
| BI-15 | solving | Tries tactics one after another | Run several (`simp`, `omega`, `ring`, `linarith`, `grind`) at once on separate threads and keep the first proof | Plan row PD11; needs the job pool, which exists |
| BI-16 (K) | deciding | Its kernel rejects some statements that are true by definition: equal universe levels, pairs of trivial values and others | Decide them completely | Seven entries, BL-1 and BL-3 to BL-8, [below](#ledger) |
| BI-17 | safety | When the kernel refuses a theorem, Lean reports the error and also tries to add the statement as an axiom, so later theorems can build on it (recorded, [BRIDGE.md](../development/BRIDGE.md)) | A strict switch: stop there, or mark everything that depends on it | Idea; small |
| BI-18 | ease of use | Says that a tactic failed, rarely why a lemma did not apply | On request, name the lemma that nearly matched and the exact place where it differed | Begun in the older front end, for `rfl` only. Also what BI-8 to BI-12 need to report what they did |
| BI-19 | ease of use | Prints proof terms, not explanations | Explain each proof line in English, warn about contradictory or unused hypotheses, search small counterexamples | Plan rows 8.6.12, PD5 and PD6 |
| BI-20 | reach | Proves things about Lean programs | Proves things about Forth programs that then run as they are | The project's second product; parked while the Mathlib route is built |
| BI-21 | trust | Its import keeps the later of two modules' theorems of one name and one statement, and drops the earlier one's proof without looking at it | Check both proofs when two modules hold the same theorem, with a switch | Seen 2026-12-21 in the Forth review of slice 6d (probe TwBad1): a wrong proof in the earlier module, a right one in the later: Lean's rule keeps the later, and `check --olean`, which follows it, ends with exit 0. The report now says how many earlier proofs were not checked; the switch is not started |
| BI-23 | trust | Trusts every imported proof: a module file holding a false theorem proves `1 = 2` in the file that imports it, exit 0, and `#print axioms` shows nothing | Check the imported declarations a theorem depends on, and refuse the theorem when one is wrong (the default of `elab`, owner 2026-12-21) | Seen 2026-12-21 on pinned Lean in the design of slice K; `elab` is being built (plan 9.4.9, slice 6a2) |
| BI-24 | reach | A `partial def` runs, but nothing can be proved about what it computes: with `partial def count (n : Nat) : Nat := if n > 100 then n else count (n + 1)`, `#eval count 0` prints 101, and `count 200 = 200` fails by `unfold`, `simp`, `rfl` and `decide`. `#print axioms count` says "does not depend on any axioms", without a word that it is partial | Lean's relaxed check stays the default (owner, 2026-12-21: "as lean does"). With a switch: look for a proof that a `partial` definition ends, and when one is found treat it as an ordinary definition, checked in full, so that theorems about it are possible; and a strict switch that ends with a failing status when a file holds a relaxed definition | Seen 2026-12-21 on pinned Lean (`lean A.lean`, the lines at the left). The relaxed check is on branch `tr-6b` (plan 9.4.9, slice 6b), whose report says "checked, proves nothing"; both switches: idea |
| BI-25 | trust | `@[implemented_by g] def f` proves things about `f` and runs `g`, and nothing compares the two: with `f n := n + 1` and an unsafe `g n := n + 2`, `f n = n + 1` is proved by `rfl`, `#print axioms` shows nothing, and `#eval f 1` prints 3 | Name each such replacement that a run used, and with a switch require a proof that `g` equals `f`, or run `f` itself | Seen 2026-12-21 on pinned Lean (`lean B.lean`, the lines at the left). Idea |

**What is worth doing first, once Mathlib files run.** BI-2 comes with the Mathlib work itself. After it: BI-3
(measured gain, no switch needed), BI-9 and BI-13 (small, sound, and users meet them), then BI-8 and BI-10.
BI-4 has the largest possible gain and deserves a study of its own.

### The Lean inputs behind the list

Each `example` fails on pinned Lean 4.35.0 (run 2026-12-21), except where a comment says otherwise.

```lean
-- BI-7: maximum recursion depth. `decide +kernel` succeeds.
example : (List.range 200).foldl (· + ·) 0 = 19900 := by decide
-- BI-8
example (a b c x : Nat) (h : a + b = c) : a + (x + b) = x + c := by rw [h]
-- BI-9: `rw [h]` and `simp [h]` fail too
example (p : Prop) [Decidable p] (h : @ite Nat p (Classical.propDecidable p) 1 0 = 7) :
    (if p then 1 else 0) = 7 := by exact h
-- BI-10: `simp only [h]` fails too; `exact h` succeeds
def dbl (n : Nat) : Nat := n + n
example (f : Nat → Nat) (n : Nat) (h : f (n + n) = 0) : f (dbl n) = 0 := by rw [h]
-- BI-11: motive is not type correct
example (n m : Nat) (h : n = m) (v : Fin n) (P : (k : Nat) → Fin k → Prop) (hp : P n v) :
    P m (h ▸ v) := by rw [← h]; exact hp
-- BI-12
example (a b : Nat) (h : a = b) : a + a = b + b := congrArg _ h
-- BI-13: Pugh's example
example (x y : Int) (h1 : 27 ≤ 11*x + 13*y) (h2 : 11*x + 13*y ≤ 45)
    (h3 : -10 ≤ 7*x - 9*y) (h4 : 7*x - 9*y ≤ 4) : False := by omega
-- BI-14
example (a b : Nat) (P : Nat → Prop) (h : a = b) (h' : b = a) (hp : P a) : P b := by
  simp [h, h']; exact hp
-- BI-4: succeeds; `#print axioms t` lists t._native.native_decide.ax_1_1
theorem t : (List.range 100000).foldl (· + ·) 0 = 4999950000 := by native_decide
```

When an entry is designed, its input becomes a pinned reference test with a wrong twin.

## Ledger

Kernel cases (BL). The purpose, in the owner's words of 2026-11-03: "we need 100% compatibility with lean, but,
also, if we can have an improved solver mode, that would be great!"
([decisions](OWNER_DECISIONS.md#gate-answers-and-working-guidelines-2026-11-03)). Each entry records a
Lean-checked reproducer and why accepting more would be sound.

| ID | Found | What Lean 4.35.0 does | What could be decided instead | Why it would be sound | Evidence | Status |
| --- | --- | --- | --- | --- | --- | --- |
| BL-1 | 2026-11-03, review of the declaration check | Lean builds universe levels with simplifying constructors (`mk_max`, `mk_imax`) and compares levels by structure, or by structure after its `normalize`. That comparison is incomplete: it rejects levels that are equal for every value of their parameters, for example a declared `Sort (imax 1 (u+1))` against an inferred sort Lean simplifies differently; Lean reports `declTypeMismatch` or `appTypeMismatch` for declarations its own elaborator produced | Decide level equality completely: two levels built from `0`, `+1`, `max`, `imax` and parameters are equal for all parameter values exactly when they agree after splitting each parameter into zero and non-zero, a finite check | Universe levels denote natural numbers; levels that are equal for every assignment denote the same universe in every model, so identifying them adds no new provable statement about ordinary mathematics | Lean-checked rows of `tests/reference/universe-scope-terms.lean` (ADR 0011 Amendment 1): the review's `pi-imax-swapped` (T1), `pi-imax-prop-domain` (T4), `app-imax` (th) and `instance-imax-nonzero` (d); and, found by agent LV with the same cause — `normalize` gives an `imax` the `mk_imax` of its normalized sides and never re-sorts or re-normalizes the `max` that makes, so the other side's sorted, subsumed form differs — `zero-rewrite-gone` (`max 0 (imax 1 (u+1))` against `imax 1 (u+1)`, under `+1`), its reverse, `instance-imax-order` (`T.{w+1, 1}` against `imax (w+1) 1`) and `instance-swapped-imax`; every pair has equal values for all parameters. `make test-universe-scope-differential` checks Lean's verdict on each | Compatibility fix done (agent LV, ADR 0011 Amendment 1): LeanForth rejects these exactly as Lean does; improved mode not started |
| BL-3 | 2026-11-03, agent LV (ADR 0011 Amendment 1, rule K6) | Lean's verdict on a declaration can depend on how its objects share memory, which no export or text records: specializing a constant whose stored type holds a level that `mk_max`/`mk_imax` would simplify (`imax 1 (u+1)`), the kernel keeps it when the universe argument is the very object of the stored type (`update_max`'s pointer test, `level.cpp` 308-315) and simplifies it otherwise, so the same text is accepted or rejected (`declTypeMismatch`). LeanForth answers *unknown* there | Decide such a declaration by level values (BL-1), so that both memory layouts get the same answer | As BL-1: the two levels Lean may build have the same value for every assignment | `universe.shared-object`, `fresh-object`, `shared-object-max`, `fresh-object-max` in `tests/reference/universe-scope-terms.lean` (two verdicts each pair, checked by the file); probe `.claude/work/LV/probes/sharing.lean` | Compatibility: *unknown* (K6); improved mode not started |
| BL-4 | 2026-11-03, agent DQ (ADR 0014, rule K7) | Lean's kernel recognises `Nat.zero`, `Nat.succ`, fourteen `Nat` operations, `Bool.true`, `String.ofList` and `eagerReduce` **by name**, whatever the environment declares under those names (`type_checker.cpp` 29–52, 672–703, 1025–1066, 1142–1146, 1283–1303). In an environment that defines such a name itself: comparing `Nat.succ A` with `Nat.succ B` compares only `A` with `B` (`is_def_eq_offset`), so a claim that is true by unfolding a `Nat.succ` that ignores its argument is rejected (`declTypeMismatch`); and `Nat.succ Nat.zero` is computed to the literal `1`, whose type `Nat` may not exist, so the check fails with `unknownConstant Nat` although the claim is true by unfolding. In Lean's own library the names are the real constructors and functions, and the rules are correct | Apply these rules only to the declarations Lean's library gives those names (identified by their content or by the library's own `Nat`), and unfold any other constant like an ordinary definition | Unfolding a definition is its meaning; the special rules are shortcuts that are correct only for Lean's `Nat`, `Bool` and `String` | Rows `names.nat-succ-matched-by-name` and `names.nat-zero-becomes-a-literal` of `tests/reference/definitional-equality.lean` (Lean's verdicts checked by `make reference-definitional-equality`); the same declarations under other names (`names.ordinary-name-twin`, `names.ordinary-zero-twin`) are accepted | Compatibility: *unknown* in phase 4 (ADR 0014 rule K7); exact port with literals in phase 5; improved mode not started |
| BL-5 | 2026-11-03, agent IT (ADR 0015, rule C1) | An inductive declaration is rejected when a constructor uses the type being declared applied to an argument that is only *definitionally* its parameter: `T (id α)` where `T α` is required (`check_uniform_ind_occs`, `inductive.cpp` 134–164, compares the arguments with the parameters' bound variables syntactically; "invalid occurrence of datatype … must be applied to the parameters") | Reduce each argument in a parameter position (`whnf`) before the test, so `T (id α)` counts as `T α` | `T (id α)` and `T α` are definitionally equal types everywhere, so the declaration means exactly the one with `T α`, which Lean accepts; the generated recursor is that declaration's | Row `uniform.definitionally-equal-argument` of `tests/reference/inductive-expected.lean` (Lean: `nonUniformOccurrence`), against `uniform.other-argument` (`T Nat`, rightly rejected) | Compatibility: LeanForth rejects as Lean does (task 5.2.1b); improved mode not started |
| BL-6 | 2026-11-03, agent IT (ADR 0015, rule E1) | A mutual block of propositions eliminates only into `Prop`, even when each of its types alone would eliminate into every universe (`elim_only_at_universe_zero`, `inductive.cpp` 529–532: "Mutually recursive inductive predicates only eliminate into Prop"). Two `True`-like propositions declared together get recursors without a motive universe; declared alone, each gets one | Apply the single-type test (one constructor, every field a proof or in the result's indices) to each type of the block | Candidate, argument to be reviewed: the standard justification of large elimination for a single type (a "syntactic subsingleton": at most one constructor, nothing but proofs in it, so no information beyond the type is revealed) is made type by type and does not use that the block has one type. A review must confirm it for blocks whose types refer to each other | Rows `mutual.single-ctor-props` (both `elim=Prop`) and `ind.true` (`elim=any`, the same type alone) | Compatibility: as Lean (task 5.2.5); improved mode not started |
| BL-7 | 2026-11-03, agent IT (ADR 0015, rules R4, R5) | Two variables of a structure whose fields all have unit-like types are not equal by definition: `∀ x y : PUnit × PUnit, x = y` by `rfl` is rejected (`declTypeMismatch`). Structure eta (`try_eta_struct_core`, `type_checker.cpp` 856–872) needs one side to be a constructor application, and the unit-like rule (`is_def_eq_unit_like`, 1119–1130) only a structure with no fields | Expand both sides by structure eta when their type is a structure all of whose fields are unit-like (recursively), then compare fieldwise | Each step is a rule Lean already has: `x ≡ (x.1, x.2)` by structure eta, `x.1 ≡ y.1` and `x.2 ≡ y.2` by the unit-like rule, so `x ≡ y` follows; Lean only does not search for it | Row `unit.pair-of-units` (Lean: `declTypeMismatch`), against `unit.punit` (accepted) | Compatibility: as Lean (task 5.2.2); improved mode not started |
| BL-8 | 2026-11-03, agent IT (ADR 0015, rule R3) | A recursor applied to a variable proof of a structure in `Prop` does not reduce: `And.rec (fun _ _ => 5) h = 5` for a variable `h : a ∧ b` is rejected (`declTypeMismatch`), because the structure eta of iota excludes propositions (`to_cnstr_when_structure`, `inductive.h` 62–74, `is_prop` test at 71), while the same rule reduces for data (`Prod.rec … p`) | Allow the expansion `h ↦ And.intro h.1 h.2` for a non-recursive structure in `Prop` whose recursor eliminates into every universe | By proof irrelevance `h ≡ And.intro h.1 h.2` (both prove `a ∧ b`), and iota on the constructor gives `5`. The exclusion may protect decidability of Lean's comparison for other `Prop` types (as with K-like reduction on `Acc`); an improved rule must be limited to cases shown safe | Row `iota.prop-structure-stuck` (Lean: `declTypeMismatch`), against `iota.structure-eta` (accepted for `Prod`) | Compatibility: as Lean (task 5.2.2); improved mode not started |
| BL-9 | 2026-11-04, agent KC (plan task 6.2.0, part (b)) | Lean's kernel refuses a term whose checking recurses too deep with `deepRecursion`. The limit is a counted depth, not the stack: `addDeclCore`'s `maxRecDepth` argument (the `maxRecDepth` option, default 512 in Lean's own `addDecl`), counted by `scope_rec_depth` in `infer_type_core`, `whnf_core` and `is_def_eq_core` (`type_checker.cpp` 329, 469, 1133). Pinned 4.35.0 on the development machine, 2026-11-04: Lean counts recursive calls shape by shape, so no single depth bound reproduces it. `(fun x => x)` applied n deep to `h : P` is accepted up to n = 16 × maxRecDepth − 2 and refused from 16 × maxRecDepth − 1 (1,598 / 1,599 at 100; 8,190 / 8,191 at 512; 15,998 / 15,999 at 1,000, the project's reference setting; 31,998 / 31,999 at 2,000); an application spine `f x … x` is refused from 8,191 arguments at 512, and Pis nested in domain position (`T(k+1) = T(k) → Prop`) from 8,192 at 512 (review rvKC B-L4), the same in repeated runs and with `lean --tstack=1048576` (1 GiB), `--tstack=8388608` (8 GiB; n = 1,000,000) and `ulimit -s unlimited` with `-j1`; with maxRecDepth 2,000 n = 20,000 is accepted, with 10,000 n = 100,000; with 100,000, n = 1,000,000 gave no verdict within 600 s (with the default stack and with `--tstack=8388608`; at maxRecDepth 1,000 it is refused in 0.5 s). Not counted at all: lambda chains (`infer_lambda` loops over a telescope), accepted at 100,000 even at maxRecDepth 1,000 (6.9 s), successor chains `Sort (u+n)`, and Sorts of max chains, accepted 100,000 deep at 512 | Check at any depth: LeanForth has no such counter; it refuses a term only when the heap or the fuel runs out (*full*, *exhausted*) | Nothing is accepted that Lean's typing rules reject: the answer is Lean's own with a large enough `maxRecDepth`, a resource option like `maxHeartbeats` (which LeanForth's fuel stands for); an export does not record either option | `tests/reference/deep-recursion.lean` (`make reference-deep-recursion`, part of `make check`): pinned Lean's verdicts at the limits above; `tests/reference/depth-terms.lean` (2,000 and 10,000 at maxRecDepth 1,000); probes `.claude/work/KC/deep-probe3.lean`, `bisect-rd.sh`, `stack-probe.sh` | Confirmed by the owner, 2026-11-04 ([resource settings are not verdicts](OWNER_DECISIONS.md#checker-on-the-large-store-approved-resource-settings-2026-11-04-late)): Lean's `maxRecDepth` refusals are resource refusals, as LeanForth's fuel (*exhausted*) and memory (*full*) are, so LeanForth gives Lean's verdict with enough `maxRecDepth` and does not copy Lean's counter; an option that emulates it would be a later opt-in flag, never the default |
| BL-2 | 2026-11-02, big-number library | Lean's kernel computes `Nat.add`, `Nat.mul`, `Nat.pow` and eleven other `Nat` operations on literals directly (GMP), but not `Nat.log2`, which it evaluates by unfolding its definition, very slowly on large numbers | Compute `Nat.log2` (and possibly other `Nat` functions with simple specifications) directly | The computed value equals the definition's; it would need a proof that the fast computation matches the definition, as for the existing operations | `src/lib/bignum.fs` header (Lean's `type_checker.cpp` calls no log2) | Candidate; speed only, not more theorems |

## Related plan items

- Proof-development features beyond Lean (opt-in, long term; plan rows PD2–PD15,
  [research note](../design/PROOF_DEVELOPMENT.md) §4): none changes the verdict on a declaration the text contains; each gets a row here when it is
  designed. Lean's own `sorry` (PD1) is Lean behaviour, not an entry.
- Plan [W8, the improved mode](PLAN_DRAFT.md#w8-improved-mode-beyond-lean):
  designed only after the compatibility checker covers Mathlib (phase 6),
  so that compatibility is never delayed.
- The level comparison itself: ADR 0011's amendment for levels (agent LV)
  and plan tasks 4.1.2 and 4.2.1.
- Lean's definitional-equality procedure, which LeanForth copies with its
  gaps: [ADR 0014](../adr/0014-definitional-equality.md); Lean's own
  comment calls it "a sound but incomplete semi-decision procedure"
  (`type_checker.h` 33–39).
