-- Pinned Lean twins of tests/front/tactics/local-instances/*.lf (statement slice D: local
-- instances in instance search): tactic_check.py --lean writes local-instances.golden from
-- this file's terms, which LeanForth's must equal node for node, each binder's name and kind
-- included.
import Lean
open Lean Meta Elab Tactic
set_option linter.unusedVariables false

theorem li_beq {α : Type} [i : BEq α] (a : α) (h : (a == a) = true) : (a == a) = true := by
  exact h
theorem li_dec (p : Prop) [d : Decidable p] (h : decide p = true) : decide p = true := by
  exact h
theorem li_default {α : Type} [i : Inhabited α] : (default : α) = default := rfl
theorem li_shadow [i : Add Nat] (a : Nat) : a + a = a + a := rfl
theorem li_two [i1 : Add Nat] [i2 : Add Nat] (a : Nat) : a + a = a + a := rfl
theorem li_through {α : Type} [i : Add α] (a b : α) (h : a + b = b) : a + b = b := by
  exact h
theorem li_deq {α : Type} [d : DecidableEq α] (a b : α) (h : decide (a = b) = true) :
    decide (a = b) = true := by
  exact h
theorem li_pi_local (h : ∀ [i : Inhabited Nat], Add Nat) (j : Inhabited Nat) (a : Nat) :
    a + a = a + a := rfl
theorem d_pi_two (h : ∀ [i : Inhabited Nat] [j : BEq Nat], Add Nat) (k : Inhabited Nat)
    (m : BEq Nat) (a : Nat) : a + a = a + a := rfl
theorem li_forall : ∀ {α : Type} [i : Add α] (a : α), a + a = a + a := by
  intro α i a
  rfl
theorem li_fun : (fun (i : Add Nat) (a : Nat) => a + a) = (fun (i : Add Nat) (a : Nat) => a + a) :=
  rfl
theorem li_intro (p : Prop) : ∀ [d : Decidable p], decide p = decide p := by
  intro d
  exact Eq.refl (decide p)
theorem li_have (a b : Nat) [d : Decidable (a = b)] (h : a = b) : a = b := by
  have e : Decidable (a = b) := by infer_instance
  exact h
theorem li_explicit (d : Decidable True) : True = True := by
  have e : Decidable True := by infer_instance
  rfl
theorem li_hygiene (a b : Nat) (inferInstance : Decidable (a = b)) (h : a = b) : a = b := by
  have d : Decidable (a = b) := by infer_instance
  exact h
theorem li_have_have (a : Nat) (h : a = a) : a = a := by
  have e : Decidable (a = a) := Nat.decEq a a
  have f : Decidable (a = a) := by infer_instance
  exact h
theorem li_rw {α : Type} [i : Add α] (a b : α) (h : a + b = b) : a + b = b := by
  rw [h]
theorem li_exact (p : Prop) [d : Decidable p] : decide p = decide p := by
  exact Eq.refl (decide p)

def pl (l : Level) : String := match l.toNat with
  | some n => toString n
  | none => match l with
    | .param n => n.toString
    | .succ a => s!"(succ {pl a})"
    | .max a b => s!"(max {pl a} {pl b})"
    | .imax a b => s!"(imax {pl a} {pl b})"
    | _ => "?l"

def univs (ls : List Name) : String :=
  if ls.isEmpty then "" else ".{" ++ ",".intercalate (ls.map toString) ++ "} "

def bk : BinderInfo → String
  | .default => "d"
  | .implicit => "i"
  | .strictImplicit => "s"
  | .instImplicit => "c"

partial def sx : Expr → MetaM String
  | .bvar i => return s!"#{i}"
  | .const n us => return n.toString ++ ".{" ++ String.intercalate "," (us.map pl) ++ "}"
  | .app f a => return s!"(app {← sx f} {← sx a})"
  | .lam n t b bi => return s!"(lam {n}:{bk bi} {← sx t} {← sx b})"
  | .forallE n t b bi => return s!"(pi {n}:{bk bi} {← sx t} {← sx b})"
  | .letE _ t v b nd => return s!"({if nd then "let-nd" else "let"} {← sx t} {← sx v} {← sx b})"
  | .sort l => return "Sort " ++ pl l
  | .lit (.natVal n) => return toString n
  | .mdata _ e => sx e
  | e => return s!"?? {e}"

def dump (n : Name) : MetaM Unit := do
  let some (.thmInfo i) := (← getEnv).find? n | IO.println s!"{n} ??"
  IO.println s!"{n} type {univs i.levelParams}{← sx i.type}"
  IO.println s!"{n} value {← sx i.value}"

#eval do
  for n in [``li_beq, ``li_dec, ``li_default, ``li_shadow, ``li_two, ``li_through, ``li_deq,
            ``li_pi_local, ``d_pi_two,
            ``li_forall, ``li_fun, ``li_intro, ``li_have, ``li_explicit, ``li_hygiene,
            ``li_have_have, ``li_rw, ``li_exact] do
    dump n
