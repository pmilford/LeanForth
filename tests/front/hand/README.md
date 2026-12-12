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

| Proof | Lean | Tactic steps | Result (2026-12-12, round 2) |
|---|---|---|---|
| `zipidx_eq_append_iff.lf` | `List.zipIdx_eq_append_iff`, Init/Data/List/Nat/Range.lean:399 | 13 | accepted; axioms propext, Quot.sound; term equal to Lean's |
| `le_sub_of_add_le.lf` | `Nat.le_sub_of_add_le`, Init/Data/Nat/Basic.lean:1079 | 5 (and the simp of its have) | accepted; axioms propext; term equal to Lean's |
| `add_lt_of_lt_sub.lf` | `Nat.add_lt_of_lt_sub`, Init/Data/Nat/Basic.lean:1087 | 10 (Lean's 9 and a show) | accepted; axioms propext; term equal to Lean's |
| `findidx_lt_length.lf` | `List.findIdx_lt_length`, Init/Data/List/Find.lean:615 | 5 (9 rewrites and simp rules); uses `@ NAME` | accepted; axioms propext, Classical.choice, Quot.sound; term equal to Lean's but for two helper names |
| `add_sub_of_le.lf` | `Nat.add_sub_of_le`, Init/Data/Nat/Basic.lean:980 | 8 | stops: error 133 at its last rewrite (exit 2) |

Each wrong twin is refused by both (exit 4 here, exit 1 from Lean), with
the same message.

## How to run

The proofs use Init's lemmas, so they run against Init's export with its
equation layer and that export's snapshot, which are machine-local (not
in the repository): `tests/front/simp-init.sh` with `SIMP_INIT_EQNS=1`
writes the export and its elaboration data, `make parallel-init` the
snapshot. On the development machine the files of 2026-12-12 are under
`.claude/work/simp-e/`:

```sh
GFORTH=.tools/gforth/bin/gforth bin/leanforth check --jobs 2 \
  --snapshot .claude/work/simp-e/init-eqns.lfsn \
  --elab-data .claude/work/simp-e/init-eqns.elab.ndjson \
  tests/front/hand/zipidx_eq_append_iff.lf
.tools/elan/toolchains/leanprover--lean4---v4.35.0/bin/lean \
  tests/front/hand/zipidx_eq_append_iff.lean
```

A run takes about 20 seconds (the snapshot's load). An accepted text
prints a line `hand_NAME: accepted (checked in this run, ...); axioms:
...` among the snapshot's lines and exits 0. Because the inputs are
machine-local, there is no make target and no row in
`tests/test-classes.txt`: these are manual runs.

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

What changed: two rewrite rules that are `↔` theorems are written
`propext` of the theorem, in both texts: line 24,
`by-rw[ ' List.zipIdx_eq_zip_range'  ' List.zip_eq_append_iff propext ]`
(Lean `rw [zipIdx_eq_zip_range', propext zip_eq_append_iff]`), and line
29, `' List.range'_eq_append_iff propext` (Lean `rw [propext
range'_eq_append_iff] at h'`). Why: before the change it stopped at line
24 with `error 99 at line:col 24:3 (token by-rw[): not supported yet: this
case of the tactic`, the second place 24:40, `' List.zip_eq_append_iff`.
The missing case is the `↔` rule of `MVarId.rewrite`: when the rule's type
is no equation but `a ↔ b`, Lean's `Lean.MVarId.rewrite`
(Lean/Meta/Tactic/Rewrite.lean:96-100, `match heqType.iff? with | some
(lhs, rhs) => ... mkApp3 (mkConst ``propext) lhs rhs heq`) makes the
equation `a = b` with the proof `propext heq` and rewrites with that;
`src/front/meta-tactic/rewrite.fs` lists it as "Not supported yet (99,
slice LA): an Iff (propext), either way". Writing `propext h` hands
rewrite the same equation and the same proof term, which is why the term
is still Lean's own, and Lean accepts both spellings. With that the
whole proof runs: constructor, both rintro patterns with `rfl`, rw at,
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
  `_ _ d ?_ @ Nat.le.intro by-apply`, stops with error 73 at
  `Nat.le.intro` ("how many arguments the name takes depends on unfolding
  its type"): its conclusion `n ≤ m` is headed by `LE.le`, a definition
  (gaps, 2).
- `have hd := Nat.sub_eq_of_eq_add hd.symm` states its type, `have hd : c
  - b = a + d := ...`: `by-have:` takes a type and `by-have` alone names
  the hypothesis `this` (gaps, 10).

The steps: obtain, apply, have by simp with `← hd` and the commutativity
lemmas, have, exact.

### add_lt_of_lt_sub

`Nat.add_lt_of_lt_sub`, Init/Data/Nat/Basic.lean:1087: from a < c - b,
a + b < c.

**Accepted**: `hand_add_lt_of_lt_sub: accepted`; axioms propext, Lean's
the same. Type and value equal pinned Lean's node for node. Wrong twin:
the inner `have` starts with `apply Nat.le_of_lt`; both refuse it at the
`show`, "'show' tactic failed, pattern c < b → False is not
definitionally equal to target b < c" (error 444).

Library theorems concluding `≤`, `<` or `¬` take their arguments through
`'` and `$` (`' Nat.le_of_lt hgt $`, `' Nat.add_le_of_le_sub hle $ h $`):
the bare name with arguments is error 73 (gaps, 2). What changed, in both
texts (each spelling accepted by Lean), with the refusal each answers:
- `show c < b → False` is added before `intro hgt`. Without it `intro hgt`
  on the goal `¬c < b` stops with error 93 at `by-intro:` ("a type
  inference, reduction or let binder the tactic needs"): Lean's intro
  unfolds `¬` to find the binder (gaps, 3).
- `apply Nat.not_lt_zero a` is `apply Nat.not_lt_zero`, its `n` fixed by
  `exact h`. `' Nat.not_lt_zero a $ by-apply` stops with error 136 at
  `by-apply` ("a binder whose kind the declaration's type does not give"):
  the type `¬a < 0` of the application unfolds to a function type
  (gaps, 4).
- `rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hgt)] at h` is `rewrite [..] at
  h`. With `rw` the rewrite of h succeeds, and then rw's `try
  (with_reducible rfl)` on the main goal `?n < 0`, whose `n` is still
  open, stops with error 93 at `by-rw[` (the goal printed `0 < 0`), where
  Lean's rfl fails there and is undone (gaps, 5).

The steps: have by (apply, show, intro, apply, rewrite at, exact), have,
simp with a lemma at the hypothesis, exact.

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
- Every `↔` rewrite rule is `propext` of it, as in zipidx_eq_append_iff
  (gaps, 1): `← propext this`, `propext Nat.not_lt`, `propext
  findIdx_eq_length`, `propext not_exists`.
- `← Decidable.not_iff_not` is `← propext (@Decidable.not_iff_not _ _ _
  (Classical.propDecidable _))`, the second instance given
  (`_ _ _  _ Classical.propDecidable  @ Decidable.not_iff_not propext <-`).
  With both instances left to instance search it stops with error 117 at
  `by-rw[` ("an instance problem whose type is a function type"): Lean
  finds `Decidable (∃ x ∈ xs, p x)` as `List.decidableBEx`, whose
  argument `DecidablePred fun x => p x = true` is a function type (gaps,
  6). This change is why Classical.choice is among the axioms: the
  instance is classical where Lean's is `List.decidableBEx`; it occurs
  only inside the proof.

### add_sub_of_le (not yet accepted)

`Nat.add_sub_of_le`, Init/Data/Nat/Basic.lean:980: from a ≤ b,
a + (b - a) = b, by induction on a.

**Stops** at its last line: `error 133 at line:col 23:5 (token by-rw[):
not supported yet: an implicit lambda (plan FE2); see line:col 23:60`,
the rule `hne Nat.succ_pred` (Lean `Nat.succ_pred hne`): the argument's
expected type `?a ≠ 0` is `Ne`, which unfolds to a function type, and
LeanForth cannot tell whether Lean would add an implicit lambda there
(gaps, 8). `b a - hne @ Nat.succ_pred` stops the same way. Lean accepts
`add_sub_of_le.lean`. Everything before it runs: revert, induction with
its two cases, intro, simp, have by apply and exact, have.

What changed, in both texts (each spelling accepted by Lean): `revert h`
before `induction a with` and `intro h` in each case. Without them
`induction a` stops with error 99 at `by-induction-with`: Lean's
induction generalizes the hypotheses that depend on the variable
(`generalizeVars`, Elab/Tactic/Induction.lean; gaps, 7). And `have hne :
b - a ≠ 0 := Nat.sub_ne_zero_of_lt h` is proved by `apply
Nat.sub_ne_zero_of_lt; exact h`, since the application would meet gap 4.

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
2026-12-12 and stops with the code given).

1. **rw with an `↔` rule** (error 99 at `by-rw[`): Lean's
   `MVarId.rewrite` rewrites with `propext h` (Rewrite.lean:96-100).
   `example (p q : Prop) (h : p ↔ q) (hq : q) : p := by rw [h]; exact hq`.
2. **A library name with arguments whose conclusion is headed by a
   definition** (`≤`, `<`, `≠`, `¬`; error 73, by name and after `@`):
   Lean's elabAppArgs takes the arguments given and needs no count.
   `example (a b : Nat) (h : a < b) : a ≤ b := Nat.le_of_lt h`.
3. **intro on `¬p`** (error 93 at `by-intro:`): Lean's intro unfolds the
   target to find a binder.
   `example (a : Nat) : ¬ a < 0 := by intro h; exact Nat.not_lt_zero a h`.
4. **An application whose type unfolds to a function type** (error 136):
   `example (a : Nat) (h : a < 0) : False := Nat.not_lt_zero a h`.
5. **rw's closing `try (with_reducible rfl)` on a goal with an open
   metavariable** stops (error 93) where Lean's rfl fails and is undone:
   `apply Nat.not_lt_zero` then `rw [..] at h` (add_lt_of_lt_sub, above);
   not reduced to a smaller text.
6. **An instance problem of function type** (error 117), such as
   `DecidablePred` under `List.decidableBEx`:
   `example {xs : List Nat} {p : Nat → Bool} : Decidable (∃ x ∈ xs, p x)
   := inferInstance` (seen in findidx_lt_length; this text not run).
7. **induction on a variable a hypothesis depends on** (error 99 at
   `by-induction-with`; Lean's `generalizeVars`):
   `example (a b : Nat) (h : a ≤ b) : a ≤ b := by induction a with | zero
   => exact h | succ n ih => exact h`.
8. **An argument whose expected type is `x ≠ y`** (error 133, implicit
   lambda): `example (a : Nat) (h : a ≠ 0) : a.pred.succ = a :=
   Nat.succ_pred h`.
9. **No repository tool compares a hand proof's term with pinned Lean's**
   on Init: `tests/front/elab-dump.fs`'s `cli-dump` prints LeanForth's
   side; Lean's side needs a program that elaborates a `.lean` file in an
   environment of Init alone and prints `simp-init.lean`'s S-expressions.
10. **`have h := e` with a name and no type**: `by-have` names the
    hypothesis `this`, `by-have: h` takes a type (`_` is 99).
    `example (a : Nat) : a = a := by have h := Nat.le_refl a; rfl`.
11. **Helper theorem names**: LeanForth names the helper theorems of a
    `simp only [..] at h` with `↔` lemmas `THM._simp_1_1`, `_simp_1_2`;
    Lean `THM._simp_1`, `_simp_2` (findidx_lt_length; the terms are
    otherwise equal).
12. **Wrong steps met as "not supported" instead of Lean's refusal**: in
    the first tries of le_sub_of_add_le's wrong twin, `exact hd` against
    `a + ?k = c - b` stopped with 139 and `have hd : c - b = d + a :=
    Nat.sub_eq_of_eq_add hd.symm` with 131 (a coercion), exit 2, where
    Lean refuses with "Type mismatch"; the twins kept use mutations both
    refuse.
