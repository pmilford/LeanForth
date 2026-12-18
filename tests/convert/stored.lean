/-
Stored statements whose binders the converter writes as natural LeanForth
when a theorem's text leaves them to Lean (an auto-bound implicit or a
section variable; src/cli/convert-stored.fs, tests/convert/library.fs).
Each theorem's last explicit binder is the one a text writes; the binders
before it are what the converter adds from the stored type: every sort
and level form it writes (lv), arrows, a local and a constant applied
(ar), an instance with a hygienic name (hy), and one binder each that it
cannot write and refuses (z0 a level built on 0, dep a dependent arrow,
ib an implicit inner binder, lm a lambda, wc a constant applied to fewer
arguments than its binders, lh a let, hb a lambda applied, built by
meta code since the elaborator reduces it, deep a type nested past 64);
au has two universes Lean leaves to elaboration (the auto-bound α and
β, named u_1 and u_2 after their max was ordered while they were still
metavariables), av one of them from a section variable, ah two hidden
ones (the types Lean gave a and b), am an auto-bound α of Sort (max 1
u_2 u_3), and a1 a theorem of one such universe, which no order can
change (converter batch 1g); af an auto-bound m of Type u_1 → Type u_2,
no sort but holding two such universes, and ag an auto-bound g of Nat →
Type u_1, such a universe only in its body; OP, PD, PF and LD the binder
types a named argument's dependence is read from: an optParam, a binder
mentioning an earlier one under its own, one mentioning
another one under its own, and a let (converter batch 1h).
lean4export writes one node for expressions equal up to binder names
(Expr.eqv), so the theorems end in lv's {ζ : Prop} (h : ζ) : ζ, whose names
they share; mg shows the converter refusing a text whose names a shared
node does not hold (mg's statement is that node, named ζ and h). Made
with the pinned toolchain's lean and leanexport, as scripts/export.sh
does:
  lean -o Stored.olean stored.lean   (as module Stored)
  LEAN_PATH=.:<toolchain>/lib/lean leanexport Stored -- C G lv z0 ar hy mg dep ib lm wc lh hb \
    deep au av ah am a1 MT af NT ag OP PD PF LD > stored.ndjson
  python3 scripts/export_manifest.py stored.ndjson
-/
import Lean
set_option linter.unusedVariables false
universe u v

def C (p : Prop) : Prop := p
def G (f : Prop → Prop) : Prop := ∀ p, f p

theorem lv {α : Sort (max u v)} {β : Sort (imax u v)} {γ : Sort (u + 2)} {δ : Type}
  {ε : Type u} {ζ : Prop} (h : ζ) : ζ := h
theorem z0 {α : Sort (max 1 u)} {ζ : Prop} (h : ζ) : ζ := h
theorem ar {P : Prop} {f : P → P} {F : Prop → Prop} {g : F P} {c : C P} (h : P) : P := h
set_option checkBinderAnnotations false in
theorem hy {P : Prop} [C P] (h : P) : P := h
theorem mg {P : Prop} (h : P) : P := h
theorem dep {f : ∀ P : Prop, P} {ζ : Prop} (h : ζ) : ζ := h
theorem ib {f : ∀ {P : Prop}, P → P} {ζ : Prop} (h : ζ) : ζ := h
theorem lm {g : G (fun x : Prop => x)} {ζ : Prop} (h : ζ) : ζ := h
theorem wc {g : G C} {ζ : Prop} (h : ζ) : ζ := h
theorem lh {g : (let f := G; f) C} {ζ : Prop} (h : ζ) : ζ := h
-- hb: ∀ {ζ : Prop} {g : (fun x : Prop => x) ζ} (h : ζ), ζ, its beta-redex
-- kept (the elaborator would reduce it).
open Lean in
#eval show CoreM Unit from do
  let ty : Expr := .forallE `ζ (.sort 0) (.forallE `g (.app (.lam `x (.sort 0) (.bvar 0) .default)
    (.bvar 0)) (.forallE `h (.bvar 1) (.bvar 2) .default) .implicit) .implicit
  let value : Expr := .lam `ζ (.sort 0) (.lam `g (.app (.lam `x (.sort 0) (.bvar 0) .default) (.bvar 0))
    (.lam `h (.bvar 1) (.bvar 0) .default) .implicit) .implicit
  addDecl (.thmDecl { name := `hb, levelParams := [], type := ty, value })
theorem deep {ζ : Prop} {d : C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C
  (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C
  (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C
  ζ)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))}
  (h : ζ) : ζ := h
theorem au (x : PSum α β) : x = x := rfl
section
variable {α : Sort _}
theorem av (x : PSum α β) : x = x := rfl
end
theorem ah (h : a = a) (k : b = b) : True := trivial
theorem am (h : α = PSum β γ) : True := trivial
theorem a1 (x : Option α) : x = x := rfl
def MT (m : Type u → Type v) (α : Type u) : Type v := m α
theorem af (x : MT m α) : x = x := rfl
def NT (g : Nat → Type u) : Type u := g 0
theorem ag (x : PSum (NT g) β) : x = x := rfl
def OP (n : Nat) (k : Nat := n) : Nat := k
theorem PD (n : Nat) (h : ∀ m : Nat, m = n) : True := trivial
theorem PF (n p : Nat) (h : ∀ m : Nat, m = n) : True := trivial
theorem LD (n : Nat) (h : (let x := n; x) = n) : True := trivial
