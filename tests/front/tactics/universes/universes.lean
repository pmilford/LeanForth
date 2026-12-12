-- Pinned Lean twins of tests/front/tactics/universes/*.lf (statement slice A: universe
-- levels read by position, levelMVarToParam's names): tactic_check.py --lean writes
-- universes.golden from this file's terms, which LeanForth's must equal node for node,
-- universe parameters' names and order included. A level that is no number prints as its
-- shape: a parameter's name, (succ L), (max L M), (imax L M).
import Lean
open Lean Meta Elab Tactic
set_option linter.unusedVariables false
set_option autoImplicit false

theorem un_declared.{u} {α : Sort u} (a : α) : a = a := rfl
theorem un_auto {α : Sort _} {β : Sort _} (a : α) (b : β) : a = a := rfl
theorem un_mixed.{u} {α : Sort u} {β : Sort _} {γ : Type _} (a : α) (c : γ) (b : β) :
    a = a := rfl
theorem un_skip.{u_1} {β : Sort _} {α : Sort u_1} (a : α) (b : β) : a = a := rfl
theorem un_order.{v, u} {α : Sort u} {β : Sort v} (a : α) (b : β) : a = a := rfl
theorem un_const_args (x : PProd PUnit PUnit) (β : Sort _) : x = x := rfl
theorem un_const_level.{u} (α : Sort u) (x : PUnit) (β : Sort _) (a : α) : x = x := rfl
theorem un_const_max.{u} (p : Prop) (h : p) (y : PUnit) (α : Sort (max u _)) (a : α) :
    y = y := rfl

theorem un_max.{u, v} (α : Sort (max u v)) (a : α) : a = a := rfl
theorem un_imax.{u, v} (α : Sort (imax u v)) (β : Sort (imax u 1)) (a : α) (b : β) :
    a = a := rfl
theorem un_succ.{u} (α : Type (u + 1)) (a : α) : a = a := rfl
theorem un_max_hole.{u} (α : Sort (max u _)) (a : α) : a = a := rfl
theorem un_offsets.{u} (α : Sort (max u 1 + 2)) (β : Sort (_ + 1)) (a : α) (b : β) :
    a = a := rfl

theorem un_prop (p : Prop) (h : p) : p := h
theorem un_type (α : Type) (a : α) : a = a := rfl
theorem un_sort0 (p : Sort) (h : p) : p := h
theorem un_sort_eq : Prop = Prop := rfl
theorem un_type_eq.{u} : Type u = Type u := rfl

-- Levels instantiated (review N1, 2026-12-02): instantiateMVars's C++ mk_max (lmv_types,
-- lmv_pprod, lmv_succ: max 1 (succ w), where mkLevelMax' would give succ w),
-- levelMVarToParam's updateIMax! (lmv_imax_hole), a constant's level a max (lmv_param_max).
set_option linter.checkUnivs false
theorem lmv_types (x : Type) (h : Prod x Type = Prod x Type) : h = h := rfl
theorem lmv_pprod (h : PProd Nat True = PProd Nat True) : h = h := rfl
theorem lmv_succ.{w} (h : PProd (Sort w) Nat = PProd (Sort w) Nat) : h = h := rfl
theorem lmv_param_max.{u, v} (x : PProd (Sort (max u v)) Nat) : x = x := rfl
theorem lmv_imax_hole.{u} (α : Sort (imax u _)) (a : α) : a = a := rfl
-- The closed header rebuilt by levelMVarToParam, binders included (second re-check of
-- 2026-12-02, B1 and B2): h's PProd.{succ w, u_1} and Eq's Sort (succ u_1).
theorem lmv_binder.{w} (A : Sort (w+1)) (Y : Sort _) (h : PProd (PProd A True) Y) : True :=
  True.intro
theorem lmv_binder_eq.{w} (A : Sort (w+1)) (Y : Sort _) (h : PProd (PProd A True) Y) :
    h = h := rfl
theorem lmv_binder_by.{w} (A : Sort (w+1)) (Y : Sort _) (h : PProd (PProd A True) Y) :
    h = h := by rfl
theorem lmv_binder_type (α : Type _) (h : Prod α Nat = Prod α Nat) : h = h := rfl
-- A binder's type annotations (third re-check R1): kept in the type, cleaned in the value's
-- lambdas (elabFunValues' forallBoundedTelescope, cleanupAnnotations := true).
theorem un_opt_param (x : optParam Nat 5) : True := True.intro
theorem un_out_param (α : Type _) (a : outParam α) : True := True.intro
theorem un_out_param_by (α : Type) (a : outParam α) : True := by trivial
theorem un_opt_param_by (x : optParam Nat 5) : True := by exact True.intro
theorem un_out_opt_param (x : optParam (outParam Nat) 5) : True := True.intro
-- Used in the statement (it stopped with error 73 until batch 9 item 2).
theorem un_opt_eq (x : optParam Nat 5) : x = x := Eq.refl x
-- Holes and numerals as a level's max and imax operands (plan 9.4.8z17 (h)).
theorem un_max_one_hole (α : Sort (max 1 _)) (a : α) : a = a := rfl
theorem un_imax_one_hole (α : Sort (imax 1 _)) (a : α) : a = a := rfl
theorem un_max_hole_one (α : Sort (max _ 1)) (a : α) : a = a := rfl
theorem un_imax_hole_one (α : Sort (imax _ 1)) (a : α) : a = a := rfl
theorem un_imax_holes (α : Sort (imax _ _)) (a : α) : a = a := rfl
theorem un_nested_holes (α : Type (imax (max 1 _) _ + 1)) (a : α) : a = a := rfl
theorem un_max_numerals (α : Sort (max 1 2)) (a : α) : a = a := rfl
-- A Prod as a universe-polymorphic type's argument (simp batch 3, task D): solve's
-- decLevel? of Prod's Sort (max (u+1) (v+1)).
theorem un_list_prod (p : List (Prod Nat Nat)) : p = p := rfl
theorem un_prod_prod (p : Prod (Prod Nat Nat) Nat) : p = p := rfl
theorem un_list_prod_poly.{u} {α : Type u} (l : List (Prod α Nat)) : l = l := rfl
theorem un_list_list_prod.{u, v} {α : Type u} {β : Type v} (l : List (List (Prod α β))) :
    l = l := rfl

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
  IO.println s!"{n} type {univs i.levelParams}{← sx i.type}"
  IO.println s!"{n} value {← sx i.value}"

#eval do
  for n in [``un_declared, ``un_auto, ``un_mixed, ``un_skip, ``un_order, ``un_const_args,
            ``un_const_level, ``un_const_max, ``un_max, ``un_imax,
            ``un_succ, ``un_max_hole, ``un_offsets, ``un_prop, ``un_type, ``un_sort0, ``un_sort_eq,
            ``un_type_eq, ``lmv_types, ``lmv_pprod, ``lmv_succ, ``lmv_param_max,
            ``lmv_imax_hole, ``lmv_binder, ``lmv_binder_eq, ``lmv_binder_by,
            ``lmv_binder_type, ``un_opt_param, ``un_out_param, ``un_out_param_by,
            ``un_opt_param_by, ``un_out_opt_param, ``un_max_one_hole, ``un_imax_one_hole,
            ``un_max_hole_one, ``un_imax_hole_one, ``un_imax_holes, ``un_nested_holes,
            ``un_max_numerals, ``un_list_prod, ``un_prod_prod, ``un_list_prod_poly,
            ``un_list_list_prod, ``un_opt_eq] do
    dump n
