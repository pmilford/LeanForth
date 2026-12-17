-- The Lean twins of tests/front/tactics/unfold/unfold.lf (simp family slice 2, plan row
-- 9.4.8z19): each declaration's type and value as S-expressions (tests/front/tactics/
-- goal-layer.lean's printer), which tactic_check.py compares with LeanForth's
-- (tests/front/elab-dump.fs's eqns-dump) and keeps in unfold.golden.
import Lean
open Lean Meta Elab Tactic
set_option linter.unusedVariables false

def dbl (n : Nat) : Nat := n + n
def tpl (n : Nat) : Nat := n + n + n
theorem uf_target (n : Nat) : dbl n = n + n := by
  unfold dbl
  rfl
theorem uf_at (n m : Nat) (k : dbl n = m) : n + n = m := by
  unfold dbl at k
  exact k
theorem uf_two (n : Nat) (k : dbl n = tpl n) : dbl n = tpl n := by
  unfold dbl tpl at k ⊢
  exact k
theorem uf_lib {α : Type} [i : BEq α] (a b : α) : bne a b = bne b a → True := by
  unfold bne
  intro h
  trivial
theorem uf_intro (n : Nat) : dbl n = n → True := by
  intro k
  unfold dbl at k
  trivial
theorem uf_rec (n : Nat) : Nat.add n n = Nat.add n n := by
  unfold Nat.add
  rfl
theorem uf_rec_at (n m : Nat) (k : Nat.add n Nat.zero = m) : n = m := by
  unfold Nat.add at k
  exact k
theorem uf_let (n m : Nat) : n + m = n + m := by
  let x : Nat := n + m
  show x = n + m
  unfold x
  rfl
theorem uf_let_at (n m : Nat) (h : n + m = n) : n + m = n := by
  let x : Nat := n + m
  have k : x = n := h
  unfold x at k
  exact k
theorem uf_eq_def (n : Nat) : Int.natAbs (Int.ofNat n) = n := by
  unfold Int.natAbs
  rfl
-- counter.lf's twins (review simp-family-2 B4): the helper counter after
-- equation realizations.
theorem uf2h (n m : Nat) (h : Nat.add n Nat.zero = m) (k : Nat.add m Nat.zero = n) : n = m := by
  unfold Nat.add at h k
  exact h
theorem cnt2h (n m : Nat) (h : Nat.add n Nat.zero = m) (k : Nat.add m Nat.zero = n) :
    (Nat.succ n = Nat.zero) = False := by
  unfold Nat.add at h k
  simp only [Nat.succ_ne_zero]
theorem cnt1 (n : Nat) (h : Nat.add n Nat.zero = n) : (Nat.succ n = Nat.zero) = False := by
  unfold Nat.add at h
  simp only [Nat.succ_ne_zero]
theorem cnt1_again (n : Nat) (h : Nat.add n Nat.zero = n) : (Nat.succ n = Nat.zero) = False := by
  unfold Nat.add at h
  simp only [Nat.succ_ne_zero]
theorem cnt3 (n : Nat) (h : Nat.add n Nat.zero = n) : (Nat.succ n = Nat.zero) = False := by
  simp only [Nat.add] at h
  simp only [Nat.succ_ne_zero]
theorem cnt6 (n : Nat) (h : Nat.add n Nat.zero = n) : (Nat.succ n = Nat.zero) = False := by
  first | (unfold Nat.add at h; done) | skip
  simp only [Nat.succ_ne_zero]
theorem cnt6_again (n : Nat) (h : Nat.add n Nat.zero = n) : (Nat.succ n = Nat.zero) = False := by
  first | (unfold Nat.add at h; done) | skip
  unfold Nat.add at h
  simp only [Nat.succ_ne_zero]
theorem cnt8 (n m : Nat) (h : Nat.pow n (Nat.succ m) = n) : (Nat.succ n = Nat.zero) = False := by
  simp only [Nat.pow] at h
  simp only [Nat.succ_ne_zero]
theorem cnt9 (n m : Nat) (h : Nat.pow n (Nat.succ m) = n) : (Nat.succ n = Nat.zero) = False := by
  unfold Nat.pow at h
  simp only [Nat.succ_ne_zero]
theorem cnt4 (n : Nat) (h : Nat.pred (Nat.succ n) = n) : (Nat.succ n = Nat.zero) = False := by
  simp only [Nat.pred] at h
  simp only [Nat.succ_ne_zero]
theorem brought (n m : Nat) (h1 : Nat.pow n (Nat.succ m) = n) (h2 : Nat.pred (Nat.succ n) = n) :
    (Nat.succ n = Nat.zero) = False := by
  unfold Nat.pow at h1
  simp only [Nat.pred] at h2
  simp only [Nat.succ_ne_zero]
theorem pred2 (n : Nat) (h1 : Nat.pred (Nat.succ n) = n) (h2 : Nat.pred (Nat.succ n) = n) :
    (Nat.succ n = Nat.zero) = False := by
  simp only [Nat.pred] at h1
  simp only [Nat.pred] at h2
  simp only [Nat.succ_ne_zero]
theorem pred_first (n : Nat) (h : Nat.pred (Nat.succ n) = n) : (Nat.succ n = Nat.zero) = False := by
  first | (simp only [Nat.pred] at h; done) | skip
  simp only [Nat.pred] at h
  simp only [Nat.succ_ne_zero]
theorem pow_pred (n : Nat) : (Nat.succ n = Nat.zero) = False := by
  simp only [Nat.pow, Nat.pred, Nat.succ_ne_zero]
theorem pred_pow (n : Nat) : (Nat.succ n = Nat.zero) = False := by
  simp only [Nat.pred, Nat.pow, Nat.succ_ne_zero]

-- dsimp after unfold (re-check review H1's probe), after the counter's twins.
theorem uf_dsimp (n : Nat) : Nat.pred (Nat.succ n) = Int.natAbs (Int.ofNat n) := by
  unfold Int.natAbs
  dsimp only [Nat.pred]

def pl (l : Level) : String := match l.toNat with
  | some n => toString n
  | none => "?l"

partial def sx : Expr → MetaM String
  | .bvar i => return s!"#{i}"
  | .const n us => return n.toString ++ ".{" ++ String.intercalate "," (us.map pl) ++ "}"
  | .app f a => return s!"(app {← sx f} {← sx a})"
  | .lam _ t b _ => return s!"(lam {← sx t} {← sx b})"
  | .forallE _ t b _ => return s!"(pi {← sx t} {← sx b})"
  | .letE _ t v b nd => return s!"({if nd then "let-nd" else "let"} {← sx t} {← sx v} {← sx b})"
  | .sort l => return "Sort " ++ pl l
  | .lit (.natVal n) => return toString n
  | .mdata _ e => sx e
  | e => return s!"?? {e}"

def dump (n : Name) : MetaM Unit := do
  let some i := (← getEnv).find? n | IO.println s!"{n} ??"
  IO.println s!"{n} type {← sx i.type}"
  let some v := i.value? (allowOpaque := true) | IO.println s!"{n} value ??"
  IO.println s!"{n} value {← sx v}"

#eval do
  for n in [``dbl, ``tpl, ``uf_target, ``uf_at, ``uf_two, ``uf_lib, ``uf_intro, ``uf_rec, ``uf_rec_at,
            ``uf_let, ``uf_let_at, ``uf_eq_def, ``uf2h, ``cnt2h, `cnt2h._simp_1_2, ``cnt1,
            `cnt1._simp_1_2, ``cnt1_again,
            `cnt1_again._simp_1_2, ``cnt3, `cnt3._simp_1_4, ``cnt6, `cnt6._simp_1_2, ``cnt6_again,
            `cnt6_again._simp_1_3, ``cnt8,
            `cnt8._simp_1_4, ``cnt9, `cnt9._simp_1_2, ``cnt4, `cnt4._simp_1_4, ``brought,
            `brought._simp_1_4, ``pred2, `pred2._simp_1_4, ``pred_first,
            `pred_first._simp_1_7, ``pow_pred, `pow_pred._simp_1_6, ``pred_pow,
            `pred_pow._simp_1_7, ``uf_dsimp] do
    dump n
