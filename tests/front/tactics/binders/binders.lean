-- Pinned Lean twins of tests/front/tactics/binders/*.lf (statement slice B: ∀, fun, ∃ and
-- the arrow inside terms): tactic_check.py --lean writes binders.golden from this file's
-- terms, which LeanForth's must equal node for node, each binder's name and kind included
-- ((pi NAME:K T B), (lam NAME:K T B), K one of d i s c: default, implicit, strict implicit,
-- instance implicit) and the universe parameters' names.
import Lean
open Lean Meta Elab Tactic
set_option linter.unusedVariables false
set_option autoImplicit false

theorem bd_forall : ∀ n : Nat, n + 0 = n := by intro n; rfl
theorem bd_nested : ∀ a : Nat, ∀ b : Nat, a = b → b = a := by
  intro a; intro b; intro h; exact Eq.symm h
theorem bd_arrows (p q : Prop) : (p → q) → p → q := by intro f; intro hp; apply f; exact hp
theorem bd_right (p q : Prop) : p → q → p := by intro hp; intro hq; exact hp
theorem bd_shadow : ∀ n : Nat, ∀ n : Nat, n = n := by intro a; intro b; rfl
theorem bd_sort.{u} : ∀ (α : Sort u) (a : α), a = a := by intro α; intro a; rfl
theorem bd_type : ∀ α : Type, (α → α) = (α → α) := by intro α; rfl
theorem bd_instance (h : ∀ (p : Prop) [d : Decidable p], p = p) : h = h := rfl
theorem bd_default_instance : ∀ k : Nat, 0 = 0 := by intro k; rfl

theorem bd_fn (f : Nat → Nat) : f 0 = f 0 := rfl
theorem bd_fn2 (g : Nat → Nat → Nat) : g 1 2 = g 1 2 := rfl
theorem bd_dep (h : ∀ n : Nat, n + 0 = n) : 5 + 0 = 5 := h 5
theorem bd_implicit (h : ∀ {n : Nat}, n = n) : 3 = 3 := h
theorem bd_strict (k : Nat) (h : k = 0) (f : ∀ ⦃n : Nat⦄, n = 0 → Nat) : f h = f h := rfl
theorem bd_header_kinds {α : Type} ⦃n : Nat⦄ [d : Decidable True] (a : α) : a = a := rfl

theorem bd_fun : (fun x : Nat => x + 1) = (fun y : Nat => y + 1 + 0) := rfl
theorem bd_fun_implicit : (fun {n : Nat} => n) = (fun {m : Nat} => m + 0) := rfl
theorem bd_exists : ∃ x : Nat, x + x = 4 := ⟨2, rfl⟩
theorem bd_instance_fun : ∀ [d : Decidable True], True = True :=
  fun [d : Decidable True] => rfl
-- A term against a pi of an explicit binder: no implicit lambda (simp batch 7).
theorem u_term_against_pi (h : ∀ n : Nat, n + 0 = n) : ∀ n : Nat, n + 0 = n := h
theorem u_exact_arrow (p q : Prop) (h : p → q) : p → q := by exact h

def pl (l : Level) : String := match l.toNat with
  | some n => toString n
  | none => match l with
    | .param n => n.toString
    | .succ x => s!"(succ {pl x})"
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
  | .sort l => return "Sort " ++ pl l
  | .lit (.natVal n) => return toString n
  | .mdata _ e => sx e
  | e => return s!"?? {e}"

def dump (n : Name) : MetaM Unit := do
  let some (.thmInfo i) := (← getEnv).find? n | IO.println s!"{n} ??"
  IO.println s!"{n} type {univs i.levelParams}{← sx i.type}"
  IO.println s!"{n} value {← sx i.value}"

#eval do
  for n in [``bd_forall, ``bd_nested, ``bd_arrows, ``bd_right, ``bd_shadow, ``bd_sort,
            ``bd_type, ``bd_instance, ``bd_default_instance, ``bd_fn, ``bd_fn2, ``bd_dep,
            ``bd_implicit, ``bd_strict, ``bd_header_kinds,
            ``bd_fun, ``bd_instance_fun,
            ``bd_fun_implicit, ``bd_exists, ``u_term_against_pi, ``u_exact_arrow] do
    dump n
