-- Pinned Lean's terms of the accepted fixed cases of the Init harness
-- (tests/front/check_simp_init.py, item 5): regenerate lean-terms.txt with
--   LEAN tests/front/simp-init-cases/twins.lean > tests/front/simp-init-cases/lean-terms.txt
-- (LEAN the pinned binary). The wrong twins are in twins-wrong.lean.
import Lean
open Lean Meta
set_option linter.unusedVariables false

theorem case_u8_add : (255 : UInt8) + 1 = 0 := by simp
theorem case_u8_lt : (3 : UInt8) < 200 := by simp
theorem case_u8_le_f : ¬ ((200 : UInt8) ≤ 3) := by simp
theorem case_i8_add : (127 : Int8) + 1 = -128 := by simp
theorem case_u8_lit300 : (300 : UInt8) = 44 := by simp
theorem case_i8_lit200 : (200 : Int8) = -56 := by simp
theorem case_int_bmod : Int.bmod 7 4 = -1 := by simp
theorem case_isize_toint : (5 : ISize).toInt = 5 := by simp
theorem case_u8_and_perm (a b : UInt8) : b &&& a = a &&& b := by simp only [UInt8.and_comm]
theorem case_u16_or_perm (a b : UInt16) : ~~~a ||| (b ||| a) = (a ||| b) ||| ~~~a := by
  simp only [UInt16.or_comm]
-- simp batch 4, F (Lean's getFunInfo): Init goals under `a ∈ l` and Coeffs.ofList.
theorem case_mem_range_succ {v1 : Nat} : v1 ∈ List.range (v1 + 1) := by simp
theorem case_coord_eval_0 {v1 : Int} {v2 : List Int} :
    (Lean.Omega.LinearCombo.coordinate 0).eval (Lean.Omega.Coeffs.ofList (v1 :: v2)) = v1 := by
  simp
-- simp batch 5, A: mkCongrFun's general build (addExtraArgs) and an Iff congruence lemma.
theorem case_option_map_id (x : Option Nat) : Option.map id x = x := by simp
theorem case_exists_prop_congr {a b : Nat} :
    (∃ _ : a = b, b * 1 = a) ↔ ∃ _ : a = b, b = a := by simp
-- simp batch 5, B: Init's unification hint, isDefEqProjInst, first-order approximation's
-- unfolding.
theorem case_div_ne_zero_iff {v1 v2 : Nat} : v1 / v2 ≠ 0 ↔ v2 ≠ 0 ∧ v2 ≤ v1 := by simp
theorem case_castAdd_lt {v1 : Nat} (v2 : Nat) (v3 : Fin v1) : (Fin.castAdd v2 v3).val < v1 := by
  simp
theorem case_i8_le_antisymm {v1 v2 : Int8} : v1 ≤ v2 → v2 ≤ v1 → v1 = v2 := by
  simpa using Int8.le_antisymm_iff.2
-- simp batch 5, C: a GetElem? lookup (getFunInfo's higher-order out-parameter, compared last
-- by isDefEqArgs).
theorem case_getelem_add_zero (l : List Nat) (i : Nat) : l[i + 0]? = l[i]? := by simp
-- Review of simp batch 5, B1: getElem?_pos's side condition discharged by a nested simp whose
-- proof's type is compared at implicit transparency (List.length's smart unfolding).
theorem case_getd_cons_zero {v1 : Int} {v2 : List Int} : (v1 :: v2)[0]?.getD 0 = v1 := by simp
theorem case_getd_cons_zero_only {v1 : Int} {v2 : List Int} : (v1 :: v2)[0]?.getD 0 = v1 := by
  simp only [getElem?_pos, List.length_cons, Nat.zero_lt_succ, List.getElem_cons_zero, Option.getD_some]
-- simp batch 6: a local function's binder kinds (A1), a cast argument (A2; not supported
-- yet, its terms kept for the day it is) and a rule under two binders (B).
theorem case_dep_local {v1 : Sort u} (v2 : v1 → Prop) (v3 : (a : v1) → v2 a → Prop) :
    (¬ ∃ a, ∃ h : v2 a, v3 a h) = ∀ a (h : v2 a), ¬ v3 a h := by simp
theorem case_ofnatlt_cast (n : Nat) (h : n + 0 < UInt8.size) (h' : n < UInt8.size) :
    UInt8.ofNatLT (n + 0) h = UInt8.ofNatLT n h' := by simp
theorem case_cond_or : ∀ (b0 b1 : Bool), cond b0 true b1 = (b0 || b1) := by simp
-- simp batch 6, D1: Nat.reduceLeDiff (Nat.Simproc.add_le_le).
theorem case_le_diff {v1 : Nat} : (v1 + 2 ≤ 5 ↔ v1 ≤ 3) := by simp
-- simp batch 7, A: statements whose sides' types are uncomparable (hasCoe both ways stuck).
theorem case_coe_finrange : List.finRange 0 = [] := by decide
theorem case_coe_flatmap_nil {α : Type u} {β : Type v} (f : α → List β) :
    List.flatMap f [] = [] := by simp [List.flatMap]
-- simp batch 7, B: arguments whose expected type is a pi of an explicit binder (no implicit
-- lambda).
theorem case_lam_head {α : Type u_1} {a : α} : [a].head (List.cons_ne_nil a []) = a := by rfl
theorem case_lam_foldl {α : Type u_1} {β : Type u_2} {l : List α} {f : β → α → β} {b : β} :
    List.foldl f b l = List.foldr (fun x y => f y x) b l.reverse := by simp
-- simp batch 7, C: the item * as the writer spells it ('*).
theorem case_star_mul_zero (a b : Int) (h : a = 0) : a * b = 0 := by simp [*]
-- batch 10, item 2: induction generalizing the hypotheses that depend on its variable.
theorem case_ind_gen (a b : Nat) (h : a ≤ b) (hb : 0 < b) (h2 : a < b + 1) : a ≤ b := by
  induction a with
  | zero => exact h
  | succ n ih => exact h
theorem case_ind_gen_plain (a b : Nat) (h : a ≤ b) : a ≤ b := by
  induction a <;> exact h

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
-- A type's binders with their kinds after the tag, (pi K T B), as simp-init.lean's sxk and
-- elab-dump.fs's cli-dump-kinds print a statement; a value's without.
def bk : BinderInfo → String
  | .default => "d" | .implicit => "i" | .strictImplicit => "s" | .instImplicit => "c"
partial def sx (kinds : Bool := false) : Expr → MetaM String
  | .bvar i => return s!"#{i}"
  | .const n us => return n.toString ++ ".{" ++ String.intercalate "," (us.map pl) ++ "}"
  | .app f a => return s!"(app {← sx kinds f} {← sx kinds a})"
  | .lam _ t b bi => return s!"(lam {kd bi}{← sx kinds t} {← sx kinds b})"
  | .forallE _ t b bi => return s!"(pi {kd bi}{← sx kinds t} {← sx kinds b})"
  | .letE _ t v b nd =>
    return s!"({if nd then "let-nd" else "let"} {← sx kinds t} {← sx kinds v} {← sx kinds b})"
  | .sort l => return "Sort " ++ pl l
  | .lit (.natVal n) => return toString n
  | .mdata _ e => sx kinds e
  | e => return s!"?? {e}"
where kd (bi : BinderInfo) : String := if kinds then bk bi ++ " " else ""
def dump (n : Name) : MetaM Unit := do
  let some (.thmInfo i) := (← getEnv).find? n | IO.println s!"{n} ??"
  IO.println s!"{n} type {univs i.levelParams}{← sx true i.type}"
  IO.println s!"{n} value {← sx false i.value}"
-- Each case's helper theorems too, CASE._simp_1_k (k = 1, 2, ...), as simp-init.lean's
-- helperDecls prints them: the harness compares the ones a case's text hands to the kernel.
def dumpHelpers (n : Name) : MetaM Unit := do
  for k in List.range 64 do
    let h := n ++ Name.mkSimple s!"_simp_1_{k + 1}"
    if (← getEnv).contains h then dump h
#eval do
  for n in [`case_u8_add, `case_u8_lt, `case_u8_le_f, `case_i8_add, `case_u8_lit300, `case_i8_lit200, `case_int_bmod, `case_isize_toint,
      `case_u8_and_perm, `case_u16_or_perm, `case_mem_range_succ, `case_coord_eval_0,
      `case_option_map_id, `case_exists_prop_congr, `case_div_ne_zero_iff, `case_castAdd_lt,
      `case_i8_le_antisymm, `case_getelem_add_zero, `case_getd_cons_zero,
      `case_getd_cons_zero_only, `case_dep_local, `case_ofnatlt_cast, `case_cond_or,
      `case_le_diff, `case_coe_finrange, `case_coe_flatmap_nil, `case_lam_head,
      `case_lam_foldl, `case_star_mul_zero, `case_ind_gen, `case_ind_gen_plain] do
    dump n
    dumpHelpers n
