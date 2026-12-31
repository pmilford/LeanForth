# Hand-translated Lean proofs

Plan row 9.4.8z20 (owner, 2026-12-04): significant proofs of Lean's own
library, translated into LeanForth text by hand, tactic by tactic, as a
second kind of test beside the generated ones; one comes with every
feature batch. Each `NAME.lf` has its Lean text beside it in `NAME.lean`,
which pinned Lean 4.35.0 accepts, and each accepted one has a wrong twin,
`NAME-wrong.lf` and `NAME-wrong.lean`, with one step changed so that Lean
refuses it; the expected refusal is in the twin's first comment. LeanForth
checks the hand-written `.lf` text and hands the resulting term to its
kernel, which checks it; a run that stops shows what the front end cannot
do yet.

| Proof | Lean | Tactic steps | Result (2026-12-13, batch 11: `make reference-hand-init`) |
|---|---|---|---|
| `zipidx_eq_append_iff.lf` | `List.zipIdx_eq_append_iff`, Init/Data/List/Nat/Range.lean:399 | 13 | accepted; axioms propext, Quot.sound; type, term and helper theorems equal to Lean's |
| `le_sub_of_add_le.lf` | `Nat.le_sub_of_add_le`, Init/Data/Nat/Basic.lean:1079 | 5 (and the simp of its have) | accepted; axioms propext; type, term and helper theorems equal to Lean's |
| `add_lt_of_lt_sub.lf` | `Nat.add_lt_of_lt_sub`, Init/Data/Nat/Basic.lean:1087 | 9 | accepted; axioms propext; type, term and helper theorems equal to Lean's |
| `findidx_lt_length.lf` | `List.findIdx_lt_length`, Init/Data/List/Find.lean:615 | 5 (9 rewrites and simp rules); uses `@ NAME` | accepted; axioms propext, Classical.choice, Quot.sound; type, term and helper theorems equal to Lean's |
| `add_sub_of_le.lf` | `Nat.add_sub_of_le`, Init/Data/Nat/Basic.lean:980 | 6 | accepted (batch 10); axioms propext; type, term and helper theorems equal to Lean's |
| `ofNat_max_zero.lf` | `Int.ofNat_max_zero`, Init/Data/Int/Order.lean:508 | 1 (a rewrite), two coercions in its statement | accepted (batch 13, 2026-12-14); axioms propext; type and term equal to Lean's |
| `zero_pow_of_pos.lf` | `Nat.zero_pow_of_pos`, Init/Data/Nat/Basic.lean:820 | 3: `cases n with`, a `cases h` on `0 < 0` that its index equations close, `simp [Nat.pow_succ]` | accepted (prover batch A's fix round, 2026-12-16); axioms propext; type, term and helper theorems equal to Lean's |
| `sub_le_succ_sub.lf` | `Nat.sub_le_succ_sub`, Init/Data/Nat/Basic.lean:952 | 5: `cases i with`, `apply` twice, `rw` and `apply` | accepted (prover batch A's fix round, 2026-12-16); axioms none; type, term and helper theorems equal to Lean's |
| `pred_mul.lf` | `Nat.pred_mul`, Init/Data/Nat/Basic.lean:1184 | 3: `cases n with`, `simp`, `rw` of three rules | accepted (prover batch A's fix round, 2026-12-16); axioms propext; type, term and helper theorems equal to Lean's |
| `sub_one_mul.lf` | `Nat.sub_one_mul`, Init/Data/Nat/Basic.lean:1189; its rewrite split into a `(t; t')` block (`by-paren`) | 4: `cases n with`, `simp`, `(rw [..]; rw [..])` | accepted (prover batch A's fix round, 2026-12-16); axioms propext; type, term and helper theorems equal to Lean's |
| `length_set.lf` | `List.length_set`, Init/Data/List/Basic.lean:94 | 5: `induction as generalizing i with`, `cases i with` in its step, `rfl` twice, `simp [List.set, ih]` | accepted (prover batch A's fix round, 2026-12-16); axioms propext; type, term and helper theorems equal to Lean's |
| `length_cons.lf` | the statement of `List.length_cons`, Init/Data/List/Basic.lean (proof rfl), proved by `rw [List.length]`, a definition's equation theorems | 1 | accepted (prover batch A's fix round, 2026-12-16); axioms none; type, term and helper theorems equal to Lean's |
| `le_iff_toBitVec32_le.lf` | `USize.le_iff_toBitVec32_le`, Init/Data/UInt/IntToBitVec.lean:23; its last step, `rfl`, written `simp only [BitVec.cast_eq]` (LeanForth's `by-rfl` stops there with 93) | 4: `simp only`, `generalize 32 = x at *`, `subst h`, `simp only` | accepted (prover batch A's fix round, 2026-12-16); axioms propext; type, term and helper theorems equal to Lean's |
| `setwidth_prime_eq.lf` | `BitVec.setWidth'_eq`, Init/Data/BitVec/Lemmas.lean:995 | 4: `apply`, `rw` of two rules, `rw [Nat.mod_eq_of_lt]` whose premise is a side goal after the rewritten one, `exact` of it | accepted (prover batch B, 2026-12-17) |
| `addnat_zero.lf` | `Fin.addNat_zero`, Init/Data/Fin/Lemmas.lean:659 | 2: `ext` (Fin.ext), `simp` | accepted (prover batch B) |
| `pow_zero_fin.lf` | `Fin.pow_zero`, Init/Data/Fin/Lemmas.lean:1235 | 2: `ext`, `exact` | accepted (prover batch B) |
| `subnat_zero.lf` | `Fin.subNat_zero`, Init/Data/Fin/Lemmas.lean:828 | 2: `ext`, `simp` | accepted (prover batch B) |
| `iff_symm_cases.lf` | the statement of `Iff.symm`, Init/Core.lean:1059 (proof a term), proved by `cases h with \| intro mp mpr => exact Iff.intro mpr mp` | 2 | accepted (prover batch B) |
| `reverse_reverse_eq.lf` | `BitVec.reverse_reverse_eq`, Init/Data/BitVec/Lemmas.lean:6228 | 2: `ext k hk` (BitVec's eq_of_getElem_eq, two names), `rw` of three rules | accepted (prover batch B) |
| `getelem_take.lf` | `List.getElem?_take`, Init/Data/List/Nat/TakeDrop.lean:68 | 3: `split`, `next h => exact ..` twice | accepted (prover batch C, 2026-12-17); type and term equal to Lean's |
| `mul_nonneg.lf` | `Lean.Grind.Linarith.Poly.mul_Nonneg`, Init/Grind/Module/NatModuleNorm.lean:143 | 5: `simp [mul]`, `intro h`, `split`, `next => constructor`, `next => simp [.., *]` | accepted (prover batch C); type, term and helper theorems equal to Lean's |
| `filter_cons.lf` | `List.filter_cons`, Init/Data/List/Lemmas.lean:1267 | 1: `split <;> simp [*]` | accepted (prover batch C); type and term equal to Lean's |
| `countp_replicate.lf` | `List.countP_replicate`, Init/Data/List/Count.lean:124 | 2: `simp only [..]`, `split <;> simp` | accepted (prover batch C); type and term equal to Lean's |
| `insert_zero.lf` | `List.getElem?_insert_zero`, Init/Data/List/Lemmas.lean:3583 | 2: `simp only [List.insert_eq]`, `split <;> simp` | accepted (prover batch C); type and term equal to Lean's |
| `insert_succ.lf` | `List.getElem?_insert_succ`, Init/Data/List/Lemmas.lean:3588 | 2: `simp only [List.insert_eq]`, `split <;> simp` | accepted (prover batch C); type and term equal to Lean's |

Each wrong twin is refused by both (exit 4 here, exit 1 from Lean), with
the same message.

**Prover batch C** (2026-12-17): six Init proofs that use `split` on an
if-then-else (`by-split`; the last six rows). Their comparison with pinned
Lean (the harness's compare on these six alone): all six K, node for node;
each wrong twin is refused by both: getelem_take 222 (the cases' proofs
swapped: "Application type mismatch"), mul_nonneg 672 (a second `split`
where no if-then-else is left: split's own error), filter_cons,
insert_zero and insert_succ 500 ("`simp` made no progress"),
countp_replicate 89 (unsolved goals). Init proofs tried and not
translated: Nat.compare_eq_ite_le and Int.compare_eq_ite_le (split
right, then simp [Nat.le_of_lt hlt, ..] stops: 99), List.getElem?_dropLast
(rw's side goals: 99), Array.size_swapAt! (139), ByteArray.getElem!_set!
and BitVec.getLsbD_eq_getElem?_getD (their statements: 117),
Array.size_replace and Array.eraseP_replicate (simp only before the
split: 99); each stops at a step other than split.

**Prover batch B** (2026-12-17): six texts for the batch's words,
`by-ext` and `by-ext[ x .. ]`, `rw`'s side goals and `cases` on an `Iff`
hypothesis (the last six rows). `make reference-hand-init`: exit 0, all
19 proofs K (type, term and helper theorems node for node pinned Lean's);
each wrong twin is refused by both:
setwidth_prime_eq 89 (rw's side goal left open), addnat_zero and
reverse_reverse_eq 89 (unsolved goals), pow_zero_fin 96 (exact's "Type
mismatch"), subnat_zero 90 ("No goals to be solved", a second ext),
iff_symm_cases 206 ("Invalid alternative name `mk`: Expected `intro`").
Init proofs tried and not translated, each stopping with "not supported
yet": Fin.ofNat_val_eq_self (`rw [val_ofNat, ..]`, 99 at its first rule),
Fin.pow_succ (exact's term, 139), Fin.last_zero, BitVec.or_self,
BitVec.not_not and BitVec.append_zero_width (`simp` after `ext`, 99).

**Prover batch A's fix round** (2026-12-16): seven texts for the batch's
forms, `by-cases`, `by-cases-with`, `generalizing[ ]`, `by-paren`, `rw`
with a definition's name and `by-generalize: .. at[ * ]` (the last seven
rows). `make reference-hand-init`: exit 0, all 13 proofs K (type, term
and helper theorems node for node pinned Lean's), each wrong twin
refused by both: zero_pow_of_pos 207 (an alternative left out),
sub_le_succ_sub 208 (too many names), pred_mul, sub_one_mul and
length_set 89 (unsolved goals), length_cons 647 (no equation theorem of
`List.reverse` applies), le_iff_toBitVec32_le 500 (`simp` made no
progress without the `subst`). One gap: `rfl` on `BitVec.cast rfl x ≤ ..`
is not supported yet (93), so le_iff_toBitVec32_le ends with `simp only
[BitVec.cast_eq]` in both texts.

**Batch 9, task A** (2026-12-12): `rw` with an `↔` rule, `intro` on `¬p`
and `have h := e` (`e by-have:= h`) are ported (gaps 1, 3 and 10), so the
texts went back to Lean's own spelling where those gaps had changed it:
the `↔` rewrite rules of zipidx_eq_append_iff and findidx_lt_length are
plain again (no `propext`), le_sub_of_add_le's second `have hd` states no
type, and add_lt_of_lt_sub has no `show`. All four were run again with
the command below: each accepted with the same axioms as before, each
wrong twin refused (exit 4), and pinned Lean accepts each `.lean` text
and refuses each wrong twin with the same message. The terms were not
compared again (gaps, 9): those of round 2 were compared with the old
spellings, and Lean's rewrite makes of an `↔` rule exactly the `propext`
proof the old spelling wrote (Rewrite.lean:96-100), as LeanForth's does
now.

**Batch 9, task B** (2026-12-12): a library name whose conclusion is
headed by a definition (`≤ < ≠ ¬`) takes the arguments its type shows
(gap 2), so add_lt_of_lt_sub and its wrong twin write `hgt Nat.le_of_lt`
and `hle h Nat.add_le_of_le_sub` as Lean does, and add_sub_of_le `h
Nat.le_of_succ_le`. Run again with the command below:
add_lt_of_lt_sub accepted, axioms propext, its type and value printed by
`cli-dump` equal to those of the text before the change, line for line;
its wrong twin refused (exit 4, error 94, Lean's text); add_sub_of_le
stops where it did (exit 2, error 133 at line 23).

**Batch 10** (2026-12-12): induction generalizes the hypotheses that
depend on its variable (gap 7), so add_sub_of_le is Lean's own spelling
again (no `revert h`, no `intro h` in the cases), and it is accepted
(axioms propext, Lean's the same); its wrong twin (`ih h` for `ih this`)
is refused by both with "Application type mismatch" (error 222, new in
batch 10: a missing coercion is Lean's type mismatch). The other four
texts did not change.

**Batch 11** (2026-12-13): with Init's format-4.3 data a `¬` or `≠`
lemma applied to its proof reads as Lean's application (gap 4, closed:
the merged-binder list of batch 10 gives the unfolded binder its own
kind), so add_lt_of_lt_sub is Lean's own text again (`apply
Nat.not_lt_zero a`, `rw [..] at h`) and add_sub_of_le's `have hne : b -
a ≠ 0 := Nat.sub_ne_zero_of_lt h` is too; their wrong twins changed the
same way. `make reference-hand-init`: all five K, their terms node for
node pinned Lean's, and each wrong twin refused by both with the error
of before (94, 222, 500, 89, 89).

## How to run

The proofs use Init's lemmas, so they run against Init's export with its
equation layer and that export's snapshot, which are machine-local (not
in the repository): `tests/front/simp-init.sh` with `SIMP_INIT_EQNS=1`
writes the export and its elaboration data, `make parallel-init` the
snapshot. On the development machine the files of 2026-12-12 are under
`.claude/work/simp-e/`:

```sh
GFORTH=.tools/gforth-1.0.2/bin/gforth bin/leanforth check --jobs 2 \
  --snapshot .claude/work/simp-e/init-eqns.lfsn \
  --elab-data .claude/work/simp-e/init-eqns.elab.ndjson \
  tests/front/hand/zipidx_eq_append_iff.lf
.tools/elan/toolchains/leanprover--lean4---v4.35.0/bin/lean \
  tests/front/hand/zipidx_eq_append_iff.lean
```

A run takes about 20 seconds (the snapshot's load). An accepted text
prints a line `hand_NAME: accepted (checked in this run, ...); axioms:
...` among the snapshot's lines and exits 0.

All of them at once, with their terms (batch 10): `make
reference-hand-init GFORTH=... LEAN=...`, part of `make daily`
(`tests/front/check_hand_init.py`; about 3 minutes). Pinned Lean
elaborates each `.lean` text on Init alone (`tests/front/hand-terms.lean`
after the shared printer `tests/front/sx-print.lean`), LeanForth checks
each `.lf` text against the snapshot, and each proof must be accepted
with Lean's type, term and helper theorems node for node; each wrong twin
must be refused by Lean and stopped by LeanForth with the error its table
names. Its inputs are the files above (`HAND_SNAPSHOT=`, `HAND_ELAB=`);
without them a user's run says SKIPPED, NOT RUN and exits 0.

**Terms compared.** For each accepted proof the theorem's type and value
(and its helper theorems') were printed as S-expressions on both sides and
compared, node for node: LeanForth's by `tests/front/elab-dump.fs`'s
`cli-dump` (`gforth src/main.fs tests/front/elab-dump.fs -e "cli-dump
(bye)" check --snapshot ... --elab-data ... FILE.lf`), pinned Lean's by
`tests/front/simp-init.lean`'s printer (with `let-nd` for a `have`, as
elab-dump prints it) in a one-off program run with `lean --run` that
elaborates the `.lean` file in an environment of Init alone. That program
is not in the repository (gaps, 9), so the comparison is a record of
2026-12-12, not a test. Lean's axioms are `#print axioms` of each theorem.

## The proofs

### zipidx_eq_append_iff

`List.zipIdx_eq_append_iff`, Init/Data/List/Nat/Range.lean:399.

**Accepted** (2026-12-12): `hand_zipIdx_eq_append_iff: accepted`; axioms
propext, Quot.sound, Lean's `#print axioms` the same. Type and value equal
pinned Lean's node for node. Wrong twin: the third witness of the second
case is `range' k l₂'.length`; both refuse it with "unsolved goals", case
mpr, the same goal left (error 89 at the closing `}`).

Its two rewrite rules that are `↔` theorems are written as Lean writes
them since batch 9: line 24, `by-rw[ ' List.zipIdx_eq_zip_range'
' List.zip_eq_append_iff ]` (Lean `rw [zipIdx_eq_zip_range',
zip_eq_append_iff]`), and line 29, `' List.range'_eq_append_iff` (Lean
`rw [range'_eq_append_iff] at h'`). From round 2 until batch 9 both texts
wrote them `propext` of the theorem, because LeanForth stopped at line 24
with error 99 (not supported yet): Lean's `Lean.MVarId.rewrite`
(Lean/Meta/Tactic/Rewrite.lean:96-100, `match heqType.iff? with | some
(lhs, rhs) => ... mkApp3 (mkConst ``propext) lhs rhs heq`) makes the
equation `a = b` of an `a ↔ b` rule, with the proof `propext heq`;
`src/front/meta-tactic/rewrite.fs` now does the same (gaps, 1). With that
the whole proof runs: constructor, both rintro patterns with `rfl`, rw at,
obtain with `-` and `rfl`, simp only at, refine with `?_`, simp with
lemmas and the default simp set.

Until simp batch 3 task D it stopped at the statement: error 139 at
`Prod` in `α Nat Prod List implicit: l₁` (the type `List (α × Nat)` of
l₁ and l₂): Prod's sort is stored as `Sort (max (u+1) (v+1))`, and Lean's
level `solve` compares `?w` with `decLevel?` of the max, `max ?u ?v`
(Meta/LevelDefEq.lean, Meta/DecLevel.lean), which task D ported
(`tests/front/tactics/universes/un-prod-args.lf`). Lean's source writes no
type for l₁ and l₂ (auto-bound implicits); both texts write them as Lean
elaborates them.

### le_sub_of_add_le

`Nat.le_sub_of_add_le`, Init/Data/Nat/Basic.lean:1079: from a + b ≤ c,
a ≤ c - b.

**Accepted**: `hand_le_sub_of_add_le: accepted`; axioms propext, Lean's
the same. Type and value equal pinned Lean's node for node. Wrong twin:
the simp of the first `have` lacks `← hd`; both refuse it with "unsolved
goals", the goal left `⊢ a + (b + d) = c` (error 89 at
`by-have-by:`).

What changed, in both texts (each spelling accepted by Lean):
- Init's names in full (`Nat.le.dest`; the source is inside
  `namespace Nat`).
- The tactic `match le.dest h with | ⟨d, hd⟩ => ...` is `obtain ⟨d, hd⟩ :=
  Nat.le.dest h` (`' h Nat.le.dest by-obtain[ << d hd >> ]`): LeanForth has
  no tactic `match`; obtain takes the same proof of `∃ k, a + b + k = c`
  apart.
- `apply @le.intro _ _ d` is `apply Nat.le.intro`, its `k` left open and
  fixed by the last `exact`. The first spelling,
  `_ _ d ?_ @ Nat.le.intro by-apply`, stopped with error 73 at
  `Nat.le.intro` until batch 9: its conclusion `n ≤ m` is headed by
  `LE.le`, a definition (gaps, 2); it reads since then (not run again;
  `@` takes all four binders, where Lean's `@le.intro _ _ d` gives three).
- `have hd := Nat.sub_eq_of_eq_add hd.symm` is written as Lean writes it
  since batch 9, `hd Eq.symm Nat.sub_eq_of_eq_add by-have:= hd`; until
  then it stated its type, `have hd : c - b = a + d := ...`, as `by-have:`
  takes a type and `by-have` alone names the hypothesis `this` (gaps, 10).

The steps: obtain, apply, have by simp with `← hd` and the commutativity
lemmas, have, exact.

### add_lt_of_lt_sub

`Nat.add_lt_of_lt_sub`, Init/Data/Nat/Basic.lean:1087: from a < c - b,
a + b < c.

**Accepted**: `hand_add_lt_of_lt_sub: accepted`; axioms propext, Lean's
the same. Type and value equal pinned Lean's node for node (round 2, with
the `show` below). Wrong twin: the inner `have` starts with `apply
Nat.le_of_lt`, so the goal is `b < c`, which whnf unfolds to `Nat.le (b +
1) c`; both refuse the `intro` that follows, "Tactic `introN` failed:
There are no additional binders or `let` bindings in the goal to
introduce" (error 94; until batch 9 the twin kept the `show` and both
refused it there, error 444).

Library theorems concluding `≤`, `<` or `¬` take their arguments as Lean
writes them since batch 9 (`hgt Nat.le_of_lt`, `hle h
Nat.add_le_of_le_sub`); until then they were written through `'` and `$`
(`' Nat.le_of_lt hgt $`), the bare name with arguments error 73 (gaps,
2). What changed, in both texts (each spelling accepted by Lean), with
the refusal each answers:
- Until batch 9 `show c < b → False` was added before `intro hgt`:
  without it `intro hgt` on the goal `¬c < b` stopped with error 93 at
  `by-intro:`, where Lean's intro unfolds `¬` to find the binder (gaps,
  3). Since batch 9 the text has no `show`, as Lean's.
- Until batch 11 `apply Nat.not_lt_zero a` was `apply Nat.not_lt_zero`,
  its `n` fixed by `exact h`: `a Nat.not_lt_zero by-apply` stopped with
  error 136 at `by-apply` ("a binder whose kind the declaration's type
  does not give"), the type `¬a < 0` of the application unfolding to a
  function type (gaps, 4). Since batch 11 the text is Lean's,
  `a Nat.not_lt_zero by-apply`.
- Until batch 11 `rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hgt)] at h` was
  `rewrite [..] at h`: after `apply Nat.not_lt_zero` the main goal is
  `?n < 0`, and rw's `try (with_reducible rfl)` on it stopped with error
  93 at `by-rw[` (the goal printed `0 < 0`), where Lean's rfl fails and is
  undone (gaps, 5). With `apply Nat.not_lt_zero a` the goal is `a < 0`,
  whose rfl fails as Lean's does, so the text is `rw` again.

The steps: have by (apply, intro, apply, rewrite at, exact), have, simp
with a lemma at the hypothesis, exact.

### findidx_lt_length

`List.findIdx_lt_length`, Init/Data/List/Find.lean:615: the index of the
first element satisfying p is below the length exactly when some element
satisfies p. Its second step uses the explicit application of batch 8:
`' p xs List.findIdx  xs List.length  @ Nat.le_antisymm_iff  by-have`
(Lean `have := @Nat.le_antisymm_iff (xs.findIdx p) xs.length`).

**Accepted**: `hand_findIdx_lt_length: accepted`, with helper theorems
`hand_findIdx_lt_length._simp_1_1` and `._simp_1_2`, each accepted; axioms
propext, Classical.choice, Quot.sound, Lean's the same. Type and value
equal pinned Lean's node for node once the helper theorems' names are
mapped: Lean names them `._simp_1` and `._simp_2` (gaps, 11); their types
and values are equal too. Wrong twin: the last `simp only` lacks
`not_and`; both refuse it with "`simp` made no progress" (error 500).

What changed, in both texts (each spelling accepted by Lean):
- α is written as Lean elaborates the auto-bound implicit,
  `{α : Type u_1}`; `∃ x ∈ xs, p x` is its expansion `∃ x, x ∈ xs ∧ p x =
  true`.
- Every `↔` rewrite rule is written as Lean writes it since batch 9
  (`← this`, `Nat.not_lt`, `findIdx_eq_length`, `not_exists`); from round
  2 until then each was `propext` of it, as in zipidx_eq_append_iff
  (gaps, 1).
- `← Decidable.not_iff_not` is `← @Decidable.not_iff_not _ _ _
  (Classical.propDecidable _)`, the second instance given
  (`_ _ _  _ Classical.propDecidable  @ Decidable.not_iff_not <-`).
  With both instances left to instance search it stops with error 117 at
  `by-rw[` ("an instance problem whose type is a function type"): Lean
  finds `Decidable (∃ x ∈ xs, p x)` as `List.decidableBEx`, whose
  argument `DecidablePred fun x => p x = true` is a function type (gaps,
  6). This change is why Classical.choice is among the axioms: the
  instance is classical where Lean's is `List.decidableBEx`; it occurs
  only inside the proof.

### add_sub_of_le

`Nat.add_sub_of_le`, Init/Data/Nat/Basic.lean:980: from a ≤ b,
a + (b - a) = b, by induction on a.

**Accepted** (batch 10, 2026-12-12): `hand_add_sub_of_le: accepted`;
axioms propext, Lean's `#print axioms` the same; type and value equal
pinned Lean's node for node (batch 11). Wrong twin: the last rewrite's rule is `ih h` (h : a
+ 1 ≤ b) for `ih this`; both refuse it with "Application type mismatch:
The argument h" (error 222 at `by-rw[`, exit 4).

The induction is Lean's own: h depends on a, so `induction a with`
generalizes it (Lean's `generalizeVars`, Elab/Tactic/Induction.lean:604)
and each case has it back by name. Until batch 10 both texts wrote
`revert h` before the induction and `intro h` in each case, because
LeanForth stopped with error 99 there (gaps, 7); and until batch 9's
last merges the text stopped at its last line with error 133 (the rule
`hne Nat.succ_pred`, gaps, 8). Until batch 11 `have hne : b - a ≠ 0 :=
Nat.sub_ne_zero_of_lt h` was proved by `apply Nat.sub_ne_zero_of_lt;
exact h` in both texts, since the application met gap 4; since batch 11
it is Lean's, `b a - 0 ≠  h Nat.sub_ne_zero_of_lt  by-have: hne`, and
the terms are compared (`make reference-hand-init`: equal node for node).

### ofNat_max_zero

`Int.ofNat_max_zero`, Init/Data/Int/Order.lean:508: for n : Nat,
max ↑n 0 = ↑n in Int, by one rewrite with Int.max_eq_left. Batch 13's
proof (Lean's `expandCoe`): both coercions of its statement, `n Int :`
(Lean's `(n : Int)`) and the right side `n` coerced by binrel%'s
analysis, are `@Nat.cast Int instNatCastInt n`. It was picked from
Init's Int lemmas whose statement holds a coercion and whose proof is a
tactic block (most such lemmas are `rfl` or `⟨_⟩` terms).

**Accepted** (batch 13, 2026-12-14): `hand_ofNat_max_zero: accepted`;
axioms propext; type and value equal pinned Lean's node for node (`make
reference-hand-init`: six proofs K, each wrong twin refused by both). Wrong twin: the rule `Int.max_eq_right`, whose pattern
max 0 ↑n the goal does not hold; both refuse it with "Tactic `rewrite`
failed: Did not find an occurrence of the pattern" (error 215 at
`by-rw[`, exit 4).

### The alternative: List.find?_flatten_eq_some_iff

`Init/Data/List/Find.lean:382`, 30 tactic lines. Its statement elaborated
against Init on 2026-12-09 (with `by-sorry`: exit 0, one open part; not
run again since, the type not yet compared with Lean's); the proof is not
translated yet. Lean's coercions of `p a` and `!p x` to propositions are
written as Lean elaborates them (`= Bool.true`; `!` is `Bool.not`):

```forth
theorem hand_find?_flatten_eq_some_iff
  universe u_1
  u_1 Type implicit: α
  α List List implicit: xs
  α Bool → implicit: p
  α implicit: a
  ' p xs List.flatten List.find?  a Option.some =
    a p Bool.true =
    α List List explicit: as  α List explicit: ys  α List explicit: zs
    α List List explicit: bs
      xs  as  ys a zs List.cons HAppend.hAppend  bs List.cons  HAppend.hAppend =
      α List explicit: l  as l Membership.mem
        α explicit: x  l x Membership.mem  x p Bool.not Bool.true =  →  ∀  →  ∀
      α explicit: x  ys x Membership.mem  x p Bool.not Bool.true =  →  ∀
      ∧ ∧
    ∃ ∃ ∃ ∃
    ∧
  ↔
:= by
  by-sorry
end hand_find?_flatten_eq_some_iff
```

## Gaps found

Each is a candidate plan row; the smallest Lean text shows it (pinned
Lean accepts each; the LeanForth translation of 1-4, 7 and 8 was run on
2026-12-12 and stops with the code given). Gap 7 is closed by batch 10;
gap 8's text no longer stops. Gaps 1, 3 and 10 are closed
by batch 9, task A, gap 2 by task B; gap 4 by batch 11 (with format-4.3
data); gap 5 by batch 12 (with format-4.4 data).

1. **rw with an `↔` rule** (was error 99 at `by-rw[`): Lean's
   `MVarId.rewrite` rewrites with `propext h` (Rewrite.lean:96-100).
   `example (p q : Prop) (h : p ↔ q) (hq : q) : p := by rw [h]; exact hq`.
   Closed by batch 9: its translation is accepted (axioms propext).
2. **A library name with arguments whose conclusion is headed by a
   definition** (`≤`, `<`, `≠`, `¬`; error 73, by name and after `@`):
   Lean's elabAppArgs takes the arguments given and needs no count.
   `example (a b : Nat) (h : a < b) : a ≤ b := Nat.le_of_lt h`.
   Closed by batch 9, task B: such a name takes the arguments its type
   shows, further ones with `$` (`tests/front/tactics/name-args/`); for a
   `¬` or `≠` conclusion the text reads, and its term is accepted with
   format-4.3 data (batch 11; with older data it stops where gaps 4 and 8
   say, 136 and 133).
3. **intro on `¬p`** (was error 93 at `by-intro:`): Lean's intro unfolds
   the target to find a binder (whnf, Intro.lean:66-74).
   `example (a : Nat) : ¬ a < 0 := by intro h; exact Nat.not_lt_zero a h`.
   Closed by batch 9: the intro runs; the translation then stops at its
   `exact`, `' Nat.not_lt_zero a h $ by-exact`, with error 87 ("how many
   values a hypothesis takes is known when tactics run"), exit 2.
4. **An application whose type unfolds to a function type** (error 136):
   `example (a : Nat) (h : a < 0) : False := Nat.not_lt_zero a h`.
   Closed by batch 11 on Init's format-4.3 data, whose merged-binder list
   gives the unfolded binder its own kind (`a Nat.not_lt_zero h $`,
   `tests/front/simp-init-cases/not_lt_zero_app.lf`, its term compared
   with pinned Lean's by the Init harness, with a wrong twin); with older
   data, such as the test slices', still 136.
5. **rw's closing `try (with_reducible rfl)` on a goal with an open
   metavariable** stops (error 93) where Lean's rfl fails and is undone:
   `apply Nat.not_lt_zero` then `rw [..] at h` (add_lt_of_lt_sub until
   batch 11, above, whose text no longer meets it). Closed by batch 12 on
   format-4.4 data, which lists Lean's `@[refl]` lemmas: rfl on `?n < 0`
   fails with Lean's error 529 (no `@[refl]` lemma for `LT.lt`), which
   rw's `try` undoes (`tests/front/simp-init-cases/not_lt_zero_rw.lf`, the
   text of `apply Nat.not_lt_zero` without `a`, its term compared with
   pinned Lean's by the Init harness); with older data, still 93. The hand
   text is Lean's own already (`apply Nat.not_lt_zero a`), so it does not
   change.
6. **An instance problem of function type** (error 117), such as
   `DecidablePred` under `List.decidableBEx`:
   `example {xs : List Nat} {p : Nat → Bool} : Decidable (∃ x ∈ xs, p x)
   := inferInstance` (seen in findidx_lt_length; this text not run).
7. **induction on a variable a hypothesis depends on** (error 99 at
   `by-induction-with`; Lean's `generalizeVars`):
   `example (a b : Nat) (h : a ≤ b) : a ≤ b := by induction a with | zero
   => exact h | succ n ih => exact h`.
   Closed by batch 10: `tests/front/simp-init-cases/ind_gen.lf` and
   `ind_gen_plain.lf`, their terms compared with pinned Lean's by the Init
   harness.
8. **An argument whose expected type is `x ≠ y`** (error 133, implicit
   lambda): `example (a : Nat) (h : a ≠ 0) : a.pred.succ = a :=
   Nat.succ_pred h`. Its translation (`h Nat.succ_pred`) is accepted on
   batch 10's branch (2026-12-12, axioms none; not compared with Lean's
   term).
9. **No repository tool compares a hand proof's term with pinned Lean's**
   on Init. Closed by batch 10: `make reference-hand-init`
   (`tests/front/check_hand_init.py`, in `make daily`; How to run).
10. **`have h := e` with a name and no type**: `by-have` names the
    hypothesis `this`, `by-have: h` takes a type (`_` is 99).
    `example (a : Nat) : a = a := by have h := Nat.le_refl a; rfl`.
    Closed by batch 9: `e by-have:= h`; the translation is accepted.
11. **Helper theorem names**: LeanForth names the helper theorems of a
    `simp only [..] at h` with `↔` lemmas `THM._simp_1_1`, `_simp_1_2`;
    Lean `THM._simp_1`, `_simp_2` (findidx_lt_length; the terms are
    otherwise equal).
12. **Wrong steps met as "not supported" instead of Lean's refusal**: in
    the first tries of le_sub_of_add_le's wrong twin, `exact hd` against
    `a + ?k = c - b` stopped with 139 and `have hd : c - b = d + a :=
    Nat.sub_eq_of_eq_add hd.symm` with 131 (a coercion), exit 2, where
    Lean refuses with "Type mismatch"; the twins kept use mutations both
    refuse. Batch 11 (2026-12-13), on Init's format-4.3 data: that `have`
    (`c b - d a + = hd Eq.symm Nat.sub_eq_of_eq_add by-have: hd`) is
    refused with 222, exit 4, and pinned Lean with "Application type
    mismatch" at `hd` in `Eq.symm hd`, the same error; a coercion still
    waiting on a metavariable at the end is that error too now (batch 11).
