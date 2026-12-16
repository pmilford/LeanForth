/-
Stored statements whose binders the converter writes as natural LeanForth
when a theorem's text leaves them to Lean (an auto-bound implicit or a
section variable; src/cli/convert-stored.fs, tests/convert/library.fs).
Each axiom's last explicit binder is the one a text writes; the binders
before it are what the converter adds from the stored type: every sort
and level form it writes (lv), arrows, a local and a constant applied
(ar), an instance with a hygienic name (hy), and one binder each that it
cannot write and refuses (z0 a level built on 0, dep a dependent arrow,
ib an implicit inner binder, lm a lambda, wc a constant applied to fewer
arguments than its binders, lh a let, hb a lambda applied, built by
meta code since the elaborator reduces it, deep a type nested past 64).
lean4export writes one node for expressions equal up to binder names
(Expr.eqv), so the axioms end in lv's {ζ : Prop} (h : ζ) : ζ, whose names
they share; mg shows the converter refusing a text whose names a shared
node does not hold (mg's statement is that node, named ζ and h). Made
with the pinned toolchain's lean and leanexport, as scripts/export.sh
does:
  lean -o Stored.olean stored.lean   (as module Stored)
  LEAN_PATH=.:<toolchain>/lib/lean leanexport Stored -- C G lv z0 ar hy mg dep ib lm wc lh hb \
    deep > stored.ndjson
  python3 scripts/export_manifest.py stored.ndjson
-/
import Lean
universe u v

axiom C : Prop → Prop
axiom G : (Prop → Prop) → Prop

axiom lv {α : Sort (max u v)} {β : Sort (imax u v)} {γ : Sort (u + 2)} {δ : Type}
  {ε : Type u} {ζ : Prop} (h : ζ) : ζ
axiom z0 {α : Sort (max 1 u)} {ζ : Prop} (h : ζ) : ζ
axiom ar {P : Prop} {f : P → P} {F : Prop → Prop} {g : F P} {c : C P} (h : P) : P
set_option checkBinderAnnotations false in
axiom hy {P : Prop} [C P] (h : P) : P
axiom mg {P : Prop} (h : P) : P
axiom dep {f : ∀ P : Prop, P} {ζ : Prop} (h : ζ) : ζ
axiom ib {f : ∀ {P : Prop}, P → P} {ζ : Prop} (h : ζ) : ζ
axiom lm {g : G (fun x : Prop => x)} {ζ : Prop} (h : ζ) : ζ
axiom wc {g : G C} {ζ : Prop} (h : ζ) : ζ
axiom lh {g : (let f := G; f) C} {ζ : Prop} (h : ζ) : ζ
-- hb: ∀ {ζ : Prop} {g : (fun x : Prop => x) ζ} (h : ζ), ζ, its beta-redex
-- kept (the elaborator would reduce it).
open Lean in
#eval show CoreM Unit from do
  let ty : Expr := .forallE `ζ (.sort 0) (.forallE `g (.app (.lam `x (.sort 0) (.bvar 0) .default)
    (.bvar 0)) (.forallE `h (.bvar 1) (.bvar 2) .default) .implicit) .implicit
  addDecl (.axiomDecl { name := `hb, levelParams := [], type := ty, isUnsafe := false })
axiom deep {ζ : Prop} {d : C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C
  (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C
  (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C (C
  ζ)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))}
  (h : ζ) : ζ
