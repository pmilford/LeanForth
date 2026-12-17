-- The Lean twins of tests/front/tactics/prover-b/*.lf (prover batch B: ext, rw's side goals,
-- split): each theorem's type and value as S-expressions (prover-a.lean's printer), which
-- tactic_check.py compares with LeanForth's and keeps in prover-b.golden.
import Lean
open Lean Meta
set_option linter.unusedVariables false

theorem ex_fun (f g : Nat → Nat) (h : ∀ x, f x = g x) : f = g := by
  ext y
  exact h y
theorem ex_nested (f g : Nat → Nat × Nat) (h1 : ∀ x, (f x).1 = (g x).1)
    (h2 : ∀ x, (f x).2 = (g x).2) : f = g := by
  ext x
  · exact h1 x
  · exact h2 x
theorem ex_prod (p q : Nat × Nat) (h1 : p.1 = q.1) (h2 : p.2 = q.2) : p = q := by
  ext
  · exact h1
  · exact h2
theorem ex_prop (p q : Prop) (hpq : p → q) (hqp : q → p) : p = q := by
  ext
  exact Iff.intro hpq hqp
theorem ex_intros (f g : Nat → Nat → Nat) (h : ∀ x y, f x y = g x y) : f = g := by
  ext
  apply h
theorem rw_side (n m : Nat) (h : m ≤ n) : n - m + m = n := by
  rw [Nat.sub_add_cancel]
  exact h
theorem rw_two (n m k j : Nat) (h1 : m ≤ n) (h2 : j ≤ k) :
    n - m + m + (k - j + j) = n + k := by
  rw [Nat.sub_add_cancel, Nat.sub_add_cancel]
  · exact h2
  · exact h1
theorem rw_hole (n m : Nat) (h : m ≤ n) : n - m + m = n := by
  rw [Nat.sub_add_cancel ?_]
  exact h
theorem rw_at (n m k : Nat) (h : m ≤ n) (e : n - m + m = k) : n = k := by
  rw [Nat.sub_add_cancel] at e
  · exact e
  · exact h
theorem rw_holes (n m k j : Nat) (h1 : m ≤ n) (h2 : j ≤ k)
    (e : m ≤ n → j ≤ k → n - m + m = n) : n - m + m = n := by
  rw [e ?_]
  · exact h2
  · exact h1
theorem rw_holes_at (n m k j i : Nat) (h1 : m ≤ n) (h2 : j ≤ k)
    (e : m ≤ n → j ≤ k → n - m + m = n) (f : n - m + m = i) : n = i := by
  rw [e ?_] at f
  · exact f
  · exact h2
  · exact h1
theorem rw_holes_two (n m k j : Nat) (h1 : m ≤ n) (h2 : j ≤ k)
    (e : m ≤ n → j ≤ k → n - m + m = n) :
    n - m + m + (k - j + j) = n + k := by
  rw [e ?_, Nat.sub_add_cancel]
  · exact h2
  · exact h2
  · exact h1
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
  let some (.thmInfo i) := (← getEnv).find? n | IO.println s!"{n} ??"
  IO.println s!"{n} type {← sx i.type}"
  IO.println s!"{n} value {← sx i.value}"

#eval do
  for n in [``ex_fun, ``ex_nested, ``ex_prod, ``ex_prop, ``ex_intros, ``rw_side, ``rw_two, ``rw_hole, ``rw_at, ``rw_holes, ``rw_holes_at, ``rw_holes_two] do
    dump n
