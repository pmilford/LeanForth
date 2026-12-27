# Three real files as LeanForth text, by hand (2026-12-22; in the spellings chosen on 2026-12-27)

To judge the look of [LEANFORTH_TEXT.md](LEANFORTH_TEXT.md) by eye, before any code. The rules are those of its sections 3 and 4, followed exactly,
also where the result reads badly; those lines carry a number, `\ (3)`, and the table below gives a second way to write each.

**What was checked.** No LeanForth program reads this text yet. A throwaway script of about 230 lines (not in the repository) read the three texts by
the rules, with the number of explicit arguments of each library name asked from pinned Lean 4.35.0, and wrote Lean text. Apart from blanks,
parentheses and the arrow of `fun`, it is Lean's file, sign for sign; pinned Lean accepts all 20 theorems of it. Two planted faults (two arguments
swapped, one left out) were found. The short commands at the end were not run through the script. **On 2026-12-27** the owner chose `var: i` and
`by-fact`, and the texts were changed to them: `_ explicit:` became `var:` everywhere, token for token, and three steps (`hS'`, `h_nz`, `h_le`) were
rewritten by hand as `by-fact`. The changed texts were not run through the script again.

**Size.** Without comments and blank lines: 123 lines of Lean, 272 of LeanForth. The difference is `end NAME`, `:=` and brackets on lines of their
own, and one binder group to a line.

## How to read a line

`α Fintype.card` is a word with one value below it: `( α -- n )`. `F ∈: w` opens a variable `w` from the set `F`: `( F "w" -- )`; `∑` closes it around the
value above: `( body -- sum )`. So `F ∈: w  w.length  ∑` is ∑ w ∈ F, length of w. `f a $` applies `f` to `a`: `( f a -- v )`. Wide gaps separate the
operands of the outer sign; they mean nothing to the reader.

## Where it reads badly, and a second way

| | What | Now | Second way | Recommended |
| --- | --- | --- | --- | --- |
| 1 | A variable without a type. 87% of Mathlib's `fun` are so (99,104 of 114,067, a text search) | was `_ explicit: i   v i $ ‖_‖   fun` | `var: i   v i $ ‖_‖   fun`, with `var: ( "name" -- )` | **chosen by the owner, 2026-12-27; used below** |
| 2 | A local function of two arguments | `A k $ j $` | `A k j $$`, with `$$ ( f a b -- v )` | second, `$` stays |
| 3 | The name of a step after everything it is about, 10 lines down | was `T e by-have: h_le` | `by-fact h_le  T := e  end h_le`: a step written as a theorem is; `by-have:` stays for one line | **chosen by the owner, 2026-12-27; used below** for steps over one line |
| 4 | In `calc`, `_` at the left edge and its sign at the far right | `_   A i $ …   =` | `A i $ …   _=`, with `_= ( b -- step )`: the left side is always the line before | second |
| 5 | The same long expression four times. A Forth programmer would make it a word; a proof file defines none | written out | none in the text; Lean's `local notation` in the Lean file | leave |
| 6 | A closing line longer than the proof | `end IsPrefixFree.finsetSum_one_div_card_pow_length_le_one` | `end theorem` allowed as well; the writer uses it for names over 30 characters | second |
| 7 | In a list of rules some names have `'` and some not, since `norm_le_zero_iff` takes nothing and `Pi.zero_apply` one | `' Pi.zero_apply   norm_le_zero_iff <-` | the writer puts `'` before every library name that stands alone in `by-rw[ ]`, `by-simp[ ]`; `'` before a name that takes nothing changes nothing | second |
| 8 | Lean text left over: `conv`, a proof built by `congr(...)`; 2 pieces in 20 theorems | `lean[ conv => … ]lean` | words for `conv` in slice T2; `congr(...)` stays | as said |
| 9 | A long argument first, the theorem it is for last | `h_i … ▸  .trans  ?_ $  by-refine` | a stack comment at each value, `\ ‖v j‖ ≤ ‖v i‖`; `convert --explain` can write it | second, with slice T5 |

With the other second ways too (7 and 9) the hardest step of the third file becomes (by hand, not run through the script):

```text
  by-fact h_le
    var: j   v j $  v i $ ⁻¹  *  ‖_‖   1 ≤   ∀
  := var: j by
      by-rw[ ' norm_mul   ' norm_inv   norm_pos_iff.mpr h_nz $ mul_inv_le_iff₀   ' one_mul ]
      h_i                                      \ how i was chosen: the largest ‖v i‖ is at i
      var: i  v i $ ‖_‖  fun
      j Finset.mem_univ   Finset.le_sup'       \ ‖v j‖ is at most the largest
      ▸  by-exact                              \ so ‖v j‖ ≤ ‖v i‖
    by-end fun
  end h_le
```

## 1. Init: `Init/Data/Nat/Mod.lean`

From `namespace Nat` to the end. `a`, `b`, `c` of the first theorem are declared nowhere; Lean adds them, and the report says so.

```lean
namespace Nat

@[simp] protected theorem mul_lt_mul_left (a0 : 0 < a) : a * b < a * c ↔ b < c := by
  induction a with
  | zero => simp_all
  | succ a ih =>
    cases a
    · simp
    · simp_all [Nat.right_distrib]
      omega
```

```text
namespace Nat

@[ simp ] protected theorem mul_lt_mul_left
  0 a <  explicit: a0
  a b *  a c *  <   b c <   ↔
:= by
  a by-induction-with
  | zero =>  by-simp-all
  | succ a ih =>
    a by-cases
    { by-simp }
    {
      by-simp-all[ ' Nat.right_distrib ]
      by-omega
    }
  by-end
end mul_lt_mul_left
```

```lean
@[simp] protected theorem mul_lt_mul_right (a0 : 0 < a) : b * a < c * a ↔ b < c := by
  rw [Nat.mul_comm b a, Nat.mul_comm c a, Nat.mul_lt_mul_left a0]
```

```text
@[ simp ] protected theorem mul_lt_mul_right
  0 a <  explicit: a0
  b a *  c a *  <   b c <   ↔
:= by
  by-rw[ b a Nat.mul_comm   c a Nat.mul_comm   a0 Nat.mul_lt_mul_left ]
end mul_lt_mul_right
```

```lean
protected theorem lt_of_mul_lt_mul_left {a b c : Nat} (h : a * b < a * c) : b < c := by
  cases a <;> simp_all
```

```text
protected theorem lt_of_mul_lt_mul_left
  Nat implicit:[ a b c ]
  a b *  a c *  <  explicit: h
  b c <
:= by
  a by-cases  <;>  by-simp-all
end lt_of_mul_lt_mul_left
```

```lean
protected theorem lt_of_mul_lt_mul_right {a b c : Nat} (h : b * a < c * a) : b < c := by
  rw [Nat.mul_comm b a, Nat.mul_comm c a] at h
  exact Nat.lt_of_mul_lt_mul_left h
```

```text
protected theorem lt_of_mul_lt_mul_right
  Nat implicit:[ a b c ]
  b a *  c a *  <  explicit: h
  b c <
:= by
  by-rw[ b a Nat.mul_comm   c a Nat.mul_comm ] at[ h ]
  h Nat.lt_of_mul_lt_mul_left  by-exact
end lt_of_mul_lt_mul_right
```

```lean
protected theorem div_lt_of_lt_mul {m n k : Nat} (h : m < n * k) : m / n < k :=
  Nat.lt_of_mul_lt_mul_left <|
    calc
      n * (m / n) ≤ m % n + n * (m / n) := Nat.le_add_left _ _
      _ = m := mod_add_div _ _
      _ < n * k := h
```

```text
protected theorem div_lt_of_lt_mul
  Nat implicit:[ m n k ]
  m  n k *  <  explicit: h
  m n /  k <
:=
  ' Nat.lt_of_mul_lt_mul_left
  calc[
    n  m n /  *     m n %   n  m n /  *   +   ≤     _ _ Nat.le_add_left
    _  m =                                          _ _ mod_add_div                     \ (4)
    _  n k *  <                                     h                                   \ (4)
  ]
  <|                                                                                    \ (9)
end div_lt_of_lt_mul
```

```lean
theorem mod_mul_right_div_self (m n k : Nat) : m % (n * k) / n = m / n % k := by
  rcases Nat.eq_zero_or_pos n with (rfl | hn); simp [mod_zero]
  rcases Nat.eq_zero_or_pos k with (rfl | hk); simp [mod_zero]
  conv => rhs; rw [← mod_add_div m (n * k)]
  rw [Nat.mul_assoc, add_mul_div_left _ _ hn, add_mul_mod_self_left,
    mod_eq_of_lt (Nat.div_lt_of_lt_mul (mod_lt _ (Nat.mul_pos hn hk)))]
```

```text
theorem mod_mul_right_div_self
  Nat explicit:[ m n k ]
  m  n k *  %  n /     m n /  k %   =
:= by
  n Nat.eq_zero_or_pos  by-rcases[ rfl | hn ] ;  by-simp[ ' mod_zero ]
  k Nat.eq_zero_or_pos  by-rcases[ rfl | hk ] ;  by-simp[ ' mod_zero ]
  lean[ conv => rhs; rw [← mod_add_div m (n * k)] ]lean                                 \ (8)
  by-rw[
    ' Nat.mul_assoc
    _ _ hn add_mul_div_left
    ' add_mul_mod_self_left
    _  hn hk Nat.mul_pos  mod_lt   Nat.div_lt_of_lt_mul   mod_eq_of_lt                  \ (9)
  ]
end mod_mul_right_div_self
```

```lean
theorem mod_mul_left_div_self (m n k : Nat) : m % (k * n) / n = m / n % k := by
  rw [Nat.mul_comm k n, mod_mul_right_div_self]
```

```text
theorem mod_mul_left_div_self
  Nat explicit:[ m n k ]
  m  k n *  %  n /     m n /  k %   =
:= by
  by-rw[ k n Nat.mul_comm   ' mod_mul_right_div_self ]
end mod_mul_left_div_self
```

```lean
@[simp]
theorem mod_mul_right_mod (a b c : Nat) : a % (b * c) % b = a % b :=
  Nat.mod_mod_of_dvd a (Nat.dvd_mul_right b c)
```

```text
@[ simp ] theorem mod_mul_right_mod
  Nat explicit:[ a b c ]
  a  b c *  %  b %     a b %   =
:=
  a   b c Nat.dvd_mul_right   Nat.mod_mod_of_dvd
end mod_mul_right_mod
```

```lean
@[simp]
theorem mod_mul_left_mod (a b c : Nat) : a % (b * c) % c = a % c :=
  Nat.mod_mod_of_dvd a (Nat.mul_comm _ _ ▸ Nat.dvd_mul_left c b)
```

```text
@[ simp ] theorem mod_mul_left_mod
  Nat explicit:[ a b c ]
  a  b c *  %  c %     a c %   =
:=
  a   _ _ Nat.mul_comm  c b Nat.dvd_mul_left  ▸   Nat.mod_mod_of_dvd
end mod_mul_left_mod
```

```lean
theorem mod_mul {a b x : Nat} : x % (a * b) = x % a + a * (x / a % b) := by
  rw [Nat.add_comm, ← Nat.div_add_mod (x % (a*b)) a, Nat.mod_mul_right_mod,
    Nat.mod_mul_right_div_self]
```

```text
theorem mod_mul
  Nat implicit:[ a b x ]
  x  a b *  %     x a %   a  x a /  b %  *   +   =
:= by
  by-rw[
    ' Nat.add_comm
    x  a b *  %   a   Nat.div_add_mod   <-
    ' Nat.mod_mul_right_mod
    ' Nat.mod_mul_right_div_self
  ]
end mod_mul
```

```lean
theorem mod_pow_succ {x b k : Nat} :
    x % b ^ (k + 1) = x % b ^ k + b ^ k * ((x / b ^ k) % b) := by
  rw [Nat.pow_succ, Nat.mod_mul]
```

```text
theorem mod_pow_succ
  Nat implicit:[ x b k ]
  x   b  k 1 +  ^   %       x  b k ^  %     b k ^   x  b k ^  /  b %   *   +     =
:= by
  by-rw[ ' Nat.pow_succ   Nat.mod_mul ]
end mod_pow_succ
```

```lean
@[simp] theorem two_pow_mod_two_eq_zero {n : Nat} : 2 ^ n % 2 = 0 ↔ 0 < n := by
  cases n <;> simp [Nat.pow_succ]
```

```text
@[ simp ] theorem two_pow_mod_two_eq_zero
  Nat implicit: n
  2 n ^  2 %  0 =    0 n <   ↔
:= by
  n by-cases  <;>  by-simp[ ' Nat.pow_succ ]
end two_pow_mod_two_eq_zero
```

```lean
@[simp] theorem two_pow_mod_two_eq_one {n : Nat} : 2 ^ n % 2 = 1 ↔ n = 0 := by
  cases n <;> simp [Nat.pow_succ]
```

```text
@[ simp ] theorem two_pow_mod_two_eq_one
  Nat implicit: n
  2 n ^  2 %  1 =    n 0 =   ↔
:= by
  n by-cases  <;>  by-simp[ ' Nat.pow_succ ]
end two_pow_mod_two_eq_one
```

```lean
end Nat
```

```text
end Nat
```

## 2. Mathlib: `InformationTheory/Coding/Kraft.lean`

The header (`module`, five `import` lines) is the same in both and is left out here, with the file's description.

```lean
public section

namespace InformationTheory

variable {α : Type*} [Fintype α] [Nonempty α]

/-- **Kraft's inequality.** The Kraft sum of a finite prefix-free code is at most one. -/
theorem IsPrefixFree.finsetSum_one_div_card_pow_length_le_one
    {S : Finset (List α)} (hS : IsPrefixFree (S : Set (List α))) :
    ∑ w ∈ S, (1 / (Fintype.card α : ℝ)) ^ w.length ≤ 1 := by
  by_cases hε : [] ∈ S
  · have hS' : S = {[]} := by
      exact_mod_cast hS.eq_singleton_empty_of_empty_mem hε
    simp [hS']
  · exact (hS.isUniquelyDecodable hε).finsetSum_one_div_card_pow_length_le_one
```

```text
public section _

namespace InformationTheory

variable  Type* implicit: α   α Fintype instance: _   α Nonempty instance: _  end variable

/-- **Kraft's inequality.** The Kraft sum of a finite prefix-free code is at most one. -/
theorem IsPrefixFree.finsetSum_one_div_card_pow_length_le_one
  α List Finset  implicit: S
  S  α List Set :  IsPrefixFree  explicit: hS
  S ∈: w   1  α Fintype.card ℝ :  /   w.length ^   ∑     1 ≤
:= by
  [ ] S ∈  by-cases: hε
  {
    by-fact hS'  S  set[ [ ] ]  =
    := by
      hS.eq_singleton_empty_of_empty_mem hε $  by-exact-mod-cast
    end hS'
    by-simp[ hS' ]
  }
  {
    hS.isUniquelyDecodable hε $  .finsetSum_one_div_card_pow_length_le_one  by-exact
  }
end IsPrefixFree.finsetSum_one_div_card_pow_length_le_one                               \ (6)
```

```lean
private lemma IsPrefixFree.finsetSum_one_div_card_pow_length_of_subtype
    {S : Set (List α)} (hS : IsPrefixFree S) (F : Finset S) :
    ∑ w ∈ F, (1 / (Fintype.card α : ℝ)) ^ (w : List α).length ≤ 1 := by
  classical
  let T : Finset (List α) := F.image Subtype.val
  have hTS : (T : Set (List α)) ⊆ S := by grind
  calc
    ∑ w ∈ F, (1 / (Fintype.card α : ℝ)) ^ (w : List α).length =
        ∑ w ∈ T, (1 / (Fintype.card α : ℝ)) ^ w.length := by simp [T]
    _ ≤ 1 := (hS.anti hTS).finsetSum_one_div_card_pow_length_le_one
```

```text
private lemma IsPrefixFree.finsetSum_one_div_card_pow_length_of_subtype
  α List Set  implicit: S
  S IsPrefixFree  explicit: hS
  S Finset  explicit: F
  F ∈: w   1  α Fintype.card ℝ :  /   w α List :  .length  ^   ∑     1 ≤
:= by
  by-classical
  α List Finset   F.image ' Subtype.val $   by-let: T
  T  α List Set :  S ⊆   by-have-by: hTS  by-grind  by-end
  by-calc[
    F ∈: w   1  α Fintype.card ℝ :  /   w α List :  .length  ^   ∑                      \ (5)
      T ∈: w   1  α Fintype.card ℝ :  /   w.length ^   ∑   =                            \ (4) (5)
        by  by-simp[ T ]  by-end
    _ 1 ≤
        hS.anti hTS $  .finsetSum_one_div_card_pow_length_le_one
  ]
end IsPrefixFree.finsetSum_one_div_card_pow_length_of_subtype                           \ (6)
```

```lean
/-- The Kraft sum of an arbitrary prefix-free code is summable. -/
theorem IsPrefixFree.summable_one_div_card_pow_length
    {S : Set (List α)} (hS : IsPrefixFree S) :
    Summable (fun w : S ↦ (1 / (Fintype.card α : ℝ)) ^ (w : List α).length) :=
  summable_of_sum_le (fun _ ↦ by positivity) hS.finsetSum_one_div_card_pow_length_of_subtype
```

```text
/-- The Kraft sum of an arbitrary prefix-free code is summable. -/
theorem IsPrefixFree.summable_one_div_card_pow_length
  α List Set  implicit: S
  S IsPrefixFree  explicit: hS
  S explicit: w   1  α Fintype.card ℝ :  /   w α List :  .length  ^   fun   Summable
:=
  var: _   by  by-positivity  by-end   fun
  hS.finsetSum_one_div_card_pow_length_of_subtype
  summable_of_sum_le
end IsPrefixFree.summable_one_div_card_pow_length
```

```lean
/-- **Kraft's inequality for arbitrary codes.** The Kraft sum of an arbitrary prefix-free code is
at most one. -/
theorem IsPrefixFree.tsum_one_div_card_pow_length_le_one
    {S : Set (List α)} (hS : IsPrefixFree S) :
    ∑' w : S, (1 / (Fintype.card α : ℝ)) ^ (w : List α).length ≤ 1 :=
  hS.summable_one_div_card_pow_length.tsum_le_of_sum_le
    hS.finsetSum_one_div_card_pow_length_of_subtype
```

```text
/-- **Kraft's inequality for arbitrary codes.** The Kraft sum of an arbitrary prefix-free code is
at most one. -/
theorem IsPrefixFree.tsum_one_div_card_pow_length_le_one
  α List Set  implicit: S
  S IsPrefixFree  explicit: hS
  S explicit: w   1  α Fintype.card ℝ :  /   w α List :  .length  ^   ∑'     1 ≤
:=
  hS.summable_one_div_card_pow_length.tsum_le_of_sum_le
  hS.finsetSum_one_div_card_pow_length_of_subtype  $
end IsPrefixFree.tsum_one_div_card_pow_length_le_one
```

```lean
end InformationTheory
```

```text
end InformationTheory
```

## 3. Mathlib: `LinearAlgebra/Matrix/Gershgorin.lean`

The hardest of the three: norms, sums inside a chain of five steps, proofs inside arguments. Header left out as above.

```lean
public section

variable {K n : Type*} [NormedField K] [Fintype n] [DecidableEq n] {A : Matrix n n K}

/-- **Gershgorin's circle theorem**: for any eigenvalue `μ` of a square matrix `A`, there exists an
index `k` such that `μ` lies in the closed ball of center the diagonal term `A k k` and of
radius the sum of the norms `∑ j ≠ k, ‖A k j‖`. -/
theorem eigenvalue_mem_ball {μ : K} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    ∃ k, μ ∈ Metric.closedBall (A k k) (∑ j ∈ Finset.univ.erase k, ‖A k j‖) := by
  cases isEmpty_or_nonempty n
  · exfalso
    exact hμ Submodule.eq_bot_of_subsingleton
  · obtain ⟨v, h_eg, h_nz⟩ := hμ.exists_hasEigenvector
    obtain ⟨i, -, h_i⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => ‖v i‖)
    have h_nz : v i ≠ 0 := by
      contrapose h_nz
      ext j
      rw [Pi.zero_apply, ← norm_le_zero_iff]
      refine (h_i ▸ Finset.le_sup' (fun i => ‖v i‖) (Finset.mem_univ j)).trans ?_
      exact norm_le_zero_iff.mpr h_nz
    have h_le : ∀ j, ‖v j * (v i)⁻¹‖ ≤ 1 := fun j => by
      rw [norm_mul, norm_inv, mul_inv_le_iff₀ (norm_pos_iff.mpr h_nz), one_mul]
      exact h_i ▸ Finset.le_sup' (fun i => ‖v i‖) (Finset.mem_univ j)
    simp_rw [mem_closedBall_iff_norm']
    refine ⟨i, ?_⟩
    calc
      _ = ‖(A i i * v i - μ * v i) * (v i)⁻¹‖ := by congr; field
      _ = ‖(A i i * v i - ∑ j, A i j * v j) * (v i)⁻¹‖ := by
                rw [show μ * v i = ∑ x : n, A i x * v x by
                  rw [← dotProduct, ← Matrix.mulVec]
                  exact congr($(Module.End.mem_eigenspace_iff.mp h_eg) i).symm]
      _ = ‖(∑ j ∈ Finset.univ.erase i, A i j * v j) * (v i)⁻¹‖ := by
                rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), ← neg_sub, neg_mul, norm_neg]
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j * (v i)⁻¹‖ := by
                rw [Finset.sum_mul]
                exact (norm_sum_le _ _).trans (le_of_eq (by simp_rw [mul_assoc, norm_mul]))
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ :=
                (Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (norm_nonneg _) (h_le j))
```

```text
public section _

variable
  Type* implicit:[ K n ]
  K NormedField instance: _   n Fintype instance: _   n DecidableEq instance: _
  n n K Matrix  implicit: A
end variable

/-- **Gershgorin's circle theorem**: for any eigenvalue `μ` of a square matrix `A`, there exists an
index `k` such that `μ` lies in the closed ball of center the diagonal term `A k k` and of
radius the sum of the norms `∑ j ≠ k, ‖A k j‖`. -/
theorem eigenvalue_mem_ball
  K implicit: μ
  Matrix.toLin' A $  μ Module.End.HasEigenvalue  explicit: hμ
  var: k
    μ
    A k $ k $                                                                           \ (2)
    Finset.univ.erase k $ ∈: j   A k $ j $ ‖_‖   ∑
    Metric.closedBall  ∈
  ∃
:= by
  n isEmpty_or_nonempty  by-cases
  {
    by-exfalso
    hμ Submodule.eq_bot_of_subsingleton $  by-exact
  }
  {
    hμ.exists_hasEigenvector  by-obtain[ << v h_eg h_nz >> ]
    Finset.univ_nonempty   var: i  v i $ ‖_‖  fun   Finset.exists_mem_eq_sup'
      by-obtain[ << i - h_i >> ]
    by-fact h_nz  v i $  0 ≠
    := by
      h_nz by-contrapose
      by-ext[ j ]
      by-rw[ ' Pi.zero_apply   norm_le_zero_iff <- ]                                    \ (7)
      h_i
        var: i  v i $ ‖_‖  fun   j Finset.mem_univ   Finset.le_sup'
        ▸  .trans  ?_ $   by-refine                                                     \ (9)
      norm_le_zero_iff.mpr h_nz $  by-exact
    end h_nz
    by-fact h_le
      var: j   v j $  v i $ ⁻¹  *  ‖_‖   1 ≤   ∀
    := var: j by
        by-rw[ ' norm_mul   ' norm_inv   norm_pos_iff.mpr h_nz $ mul_inv_le_iff₀   ' one_mul ]  \ (7)
        h_i
          var: i  v i $ ‖_‖  fun   j Finset.mem_univ   Finset.le_sup'
          ▸   by-exact
      by-end fun
    end h_le
    by-simp-rw[ mem_closedBall_iff_norm' ]
    << i ?_ >> by-refine
    by-calc[
      _   A i $ i $  v i $ *   μ  v i $ *   -   v i $ ⁻¹  *  ‖_‖   =                    \ (2) (4)
          by  by-congr ;  by-field  by-end
      _   A i $ i $  v i $ *   var: j  A i $ j $  v j $ *  ∑   -   v i $ ⁻¹  *  ‖_‖   =  \ (2) (4)
          by
            by-rw[
              μ  v i $ *     n explicit: x  A i $ x $  v x $ *  ∑   =                   \ (2)
              by
                by-rw[ ' dotProduct <-   ' Matrix.mulVec <- ]
                lean[ exact congr($(Module.End.mem_eigenspace_iff.mp h_eg) i).symm ]lean  \ (8)
              by-end
              show
            ]
          by-end
      _   Finset.univ.erase i $ ∈: j  A i $ j $  v j $ *  ∑   v i $ ⁻¹  *  ‖_‖   =      \ (4)
          by
            by-rw[ i Finset.mem_univ Finset.sum_erase_eq_sub   ' neg_sub <-   ' neg_mul   ' norm_neg ]
          by-end
      _   Finset.univ.erase i $ ∈: j   A i $ j $ ‖_‖   v j $  v i $ ⁻¹  *  ‖_‖   *   ∑   ≤  \ (4)
          by
            by-rw[ ' Finset.sum_mul ]
            _ _ norm_sum_le .trans
              by  by-simp-rw[ ' mul_assoc   ' norm_mul ]  by-end  le_of_eq              \ (9)
              $  by-exact
          by-end
      _   Finset.univ.erase i $ ∈: j   A i $ j $ ‖_‖   ∑   ≤                            \ (4)
          var:[ j _ ]   _ norm_nonneg   h_le j $   mul_le_of_le_one_right   fun
          Finset.sum_le_sum
    ]
  }
end eigenvalue_mem_ball
```

```lean
/-- If `A` is a row strictly dominant diagonal matrix, then its determinant is nonzero. -/
theorem det_ne_zero_of_sum_row_lt_diag (h : ∀ k, ∑ j ∈ Finset.univ.erase k, ‖A k j‖ < ‖A k k‖) :
    A.det ≠ 0 := by
  contrapose! h
  suffices ∃ k, 0 ∈ Metric.closedBall (A k k) (∑ j ∈ Finset.univ.erase k, ‖A k j‖) by
    exact this.imp (fun a h ↦ by rwa [mem_closedBall_iff_norm', sub_zero] at h)
  refine eigenvalue_mem_ball ?_
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_zero, ne_comm]
  exact ne_of_lt (LinearMap.bot_lt_ker_of_det_eq_zero (by rwa [LinearMap.det_toLin']))
```

```text
/-- If `A` is a row strictly dominant diagonal matrix, then its determinant is nonzero. -/
theorem det_ne_zero_of_sum_row_lt_diag
  var: k   Finset.univ.erase k $ ∈: j  A k $ j $ ‖_‖  ∑   A k $ k $ ‖_‖  <   ∀   explicit: h  \ (2)
  A.det 0 ≠
:= by
  h by-contrapose!
  var: k
    0
    A k $ k $                                                                           \ (2)
    Finset.univ.erase k $ ∈: j   A k $ j $ ‖_‖   ∑
    Metric.closedBall  ∈
  ∃
  by-suffices-by
    this.imp
      var:[ a h ]  by  by-rwa[ mem_closedBall_iff_norm'   ' sub_zero ] at[ h ]  by-end  fun
      $  by-exact
  by-end
  ?_ eigenvalue_mem_ball  by-refine
  by-rw[ Module.End.hasEigenvalue_iff   ' Module.End.eigenspace_zero   ne_comm ]
  by  by-rwa[ ' LinearMap.det_toLin' ]  by-end
    LinearMap.bot_lt_ker_of_det_eq_zero  ne_of_lt  by-exact                             \ (9)
end det_ne_zero_of_sum_row_lt_diag
```

```lean
/-- If `A` is a column strictly dominant diagonal matrix, then its determinant is nonzero. -/
theorem det_ne_zero_of_sum_col_lt_diag (h : ∀ k, ∑ i ∈ Finset.univ.erase k, ‖A i k‖ < ‖A k k‖) :
    A.det ≠ 0 := by
  rw [← Matrix.det_transpose]
  exact det_ne_zero_of_sum_row_lt_diag (by simp_rw [Matrix.transpose_apply]; exact h)
```

```text
/-- If `A` is a column strictly dominant diagonal matrix, then its determinant is nonzero. -/
theorem det_ne_zero_of_sum_col_lt_diag
  var: k   Finset.univ.erase k $ ∈: i  A i $ k $ ‖_‖  ∑   A k $ k $ ‖_‖  <   ∀   explicit: h  \ (2)
  A.det 0 ≠
:= by
  by-rw[ ' Matrix.det_transpose <- ]
  by  by-simp-rw[ ' Matrix.transpose_apply ] ;  h by-exact  by-end
    det_ne_zero_of_sum_row_lt_diag  by-exact
end det_ne_zero_of_sum_col_lt_diag
```

## 4. Five short commands of other kinds

By the same rules, not run through the script. The axioms named are pinned Lean's.

**A theorem with a notation of Mathlib's** (`Mathlib/Data/Nat/Factorial/Basic.lean`; `n !` is the factorial; axioms: `propext`).

```lean
theorem mul_factorial_pred (hn : n ≠ 0) : n * (n - 1)! = n ! :=
  Nat.sub_add_cancel (one_le_iff_ne_zero.mpr hn) ▸ rfl
```

```text
theorem mul_factorial_pred
  n 0 ≠  explicit: hn
  n   n 1 - !   *     n !   =
:=
  one_le_iff_ne_zero.mpr hn $     \ 1 ≤ n
  Nat.sub_add_cancel              \ n - 1 + 1 = n
  rfl ▸                           \ rewritten with it, both sides are the same
end mul_factorial_pred
```

**A class** (`Mathlib/Order/Defs/PartialOrder.lean`:43, doc comment left out). `field NAME` opens a field shaped as a theorem is; the next `field` or
`end` closes it.

```lean
class Preorder (α : Type*) extends LE α, LT α where
  protected le_refl : ∀ a : α, a ≤ a
  protected le_trans : ∀ a b c : α, a ≤ b → b ≤ c → a ≤ c
  lt := fun a b => a ≤ b ∧ ¬b ≤ a
  protected lt_iff_le_not_ge : ∀ a b : α, a < b ↔ a ≤ b ∧ ¬b ≤ a := by intros; rfl
```

```text
class Preorder
  Type* explicit: α
  extends[ α LE   α LT ]
where
  protected field le_refl
    α explicit: a   a a ≤   ∀
  protected field le_trans
    α explicit:[ a b c ]   a b ≤   b c ≤   a c ≤   → →   ∀
  field lt
    :=  var:[ a b ]   a b ≤   b a ≤ ¬   ∧   fun
  protected field lt_iff_le_not_ge
    α explicit:[ a b ]   a b <     a b ≤   b a ≤ ¬   ∧   ↔   ∀
    := by  by-intros ;  by-rfl  by-end
end Preorder
```

**An instance** (`Mathlib/Order/Nat.lean`; no axioms), **a data type** (`Init/Prelude.lean`:3108) **and a notation** (`Mathlib/Order/Basic.lean`). `List` takes
one value inside its own declaration, as its own header says.

```lean
instance instNoMaxOrder : NoMaxOrder ℕ where
  exists_gt n := ⟨n + 1, n.lt_succ_self⟩

inductive List (α : Type u) where
  | nil : List α
  | cons (head : α) (tail : List α) : List α

@[inherit_doc] infixl:80 " ⁻¹'o " => Order.Preimage
```

```text
instance instNoMaxOrder
  ℕ NoMaxOrder
where
  field exists_gt   var: n   :=  << n 1 +   n.lt_succ_self >>
end instNoMaxOrder

inductive List
  u Type explicit: α
where
  | nil    α List
  | cons   α explicit: head   α List explicit: tail   α List
end List

@[ inherit_doc ] infixl:80 s"  ⁻¹'o " =>  ' Order.Preimage  end infixl
```

