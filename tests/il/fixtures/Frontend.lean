/-
Lean's front end run by bin/leanforth run on the seeds of Init, Std and Lean (part P3c of the
translation route): `frontend k` runs Lean.Elab.runFrontend on input k of `inputs`, as `lean`
runs a file (enableInitializersExecution first, as Lean's main does), and gives "ok" when it
returned an environment, "failed" when not, or the IO error.
The messages (#check's output) print as Lean prints them. The argument enters the call, so that
it is no closed term.
-/
import Lean
open Lean

/-- The inputs: #check of a sort, of Prop, of Nat (which needs `import Init`), of a lambda, a
definition, an axiom, an arrow; then (7 on, slice 4a: the declarations LeanForth's kernel checks)
axioms, definitions, theorems, opaque constants and examples, with universe parameters, several
in one input, and wrong ones (each refused by the elaborator before the kernel); 29 and 30 an
inductive type and a structure; then (31 on) inputs that import Init (slice 5b): #check of a
theorem, #eval, simp and decide, a theorem and a definition (which reach the kernel's
add-decl), #print, #reduce, a proposition; 41 a theorem whose value names Nat, which LeanForth's kernel refuses while Init is not checked, and then takes as an
axiom (Lean's addDecl falls back to addAsAxiom), as a later theorem shows; then (42 on, slice
4b-1) a nested type, an indexed family with a theorem by its recursor, a mutual block, and a type
only the kernel refuses (not positive); 46 a proposition with `@&` in an
index; 47 to 51 unsafe definitions, checked in Lean's relaxed mode (ADR 0023), and safe ones that use
them, refused. The inputs that
LeanForth runs differently are listed, with the reason, in frontend.differences. -/
def inputs : Array String := #["prelude\n#check Type", "prelude\n#check Prop", "#check Nat",
  "prelude\n#check fun (α : Type) (a : α) => a", "prelude\ndef T : Type 1 := Type\n#check T",
  "prelude\naxiom A : Prop\n#check A", "prelude\n#check Type 3 → Prop",
  "prelude\naxiom B : Prop\naxiom b : B\n#check b",
  "prelude\nuniverse u\ndef id1 (α : Sort u) (a : α) : α := a\n#check @id1",
  "prelude\nuniverse u v\ndef K (α : Sort u) (β : Sort v) (a : α) (b : β) : α := a\n#check @K",
  "prelude\naxiom P : Prop\ntheorem tp (h : P) : P := h\n#check tp",
  "prelude\naxiom P : Prop\naxiom Q : Prop\ntheorem tq (h : P) : Q := h",
  "prelude\nopaque O : Type := Prop\n#check O",
  "prelude\ntheorem t1 : Prop := Prop",
  "prelude\naxiom A : Prop\naxiom A : Prop",
  "prelude\nexample : Type := Prop",
  "prelude\nexample : Prop := Type",
  "prelude\nuniverse u v\ndef arr (α : Sort u) (β : Sort v) : Sort (imax u v) := α → β\n#check @arr",
  "prelude\ndef twice (f : Prop → Prop) (p : Prop) : Prop := f (f p)\n#check twice",
  "prelude\nnoncomputable def nc : Type := Prop\n#check nc",
  "prelude\ndef bad : Prop := fun x => x",
  "prelude\naxiom A : Prop\ndef ff : A → A := fun a => a\n#check ff",
  "prelude\nabbrev AB : Type := Prop\n#check AB",
  "prelude\ntheorem th2 (P : Prop) (h : P) : P := h\n#check @th2",
  "prelude\naxiom Ax.{w} : Sort w\n#check Ax.{0}",
  "prelude\naxiom Bx : Prop\n#check Bx.{0}",
  "prelude\naxiom C : Type\naxiom c : C\nopaque oc : C := c\ntheorem tc (P : Prop) (p : P) : P := p\n#check oc\n#check tc",
  "prelude\ndef d1 : Type := Prop\ndef d2 : Type := d1\ndef d3 (x : d2) : d1 := x\n#check d3",
  "prelude\naxiom F : Prop → Prop\naxiom fp : (p : Prop) → F p\ntheorem tf : F Prop := fp Prop",
  "prelude\ninductive N : Type where\n  | z : N\n  | s : N → N\n#check N.s",
  "prelude\nstructure Pt : Type where\n  x : Prop\n  y : Prop\n#check Pt.x",
  "#check Nat.add_comm", "#eval 2 + 2", "#check (by simp : 2 + 2 = 4)",
  "example : 2 + 2 = 4 := by decide", "theorem two : 2 + 2 = 4 := rfl",
  "def f (n : Nat) : Nat := n + 1\n#eval f 2", "#check (fun x => x + 1 : Nat → Nat)",
  "#print Nat.add", "#reduce 2 + 2", "#check ∀ n : Nat, n + 0 = n",
  "axiom P : Prop\naxiom p : P\ntheorem t : P := (fun (_ : Nat) => p) 0\ntheorem u : P := t\n#check u",
  "prelude\nuniverse u\ninductive Ls (α : Type u) : Type u where\n  | nil : Ls α\n  | cons (a : α) (l : Ls α) : Ls α\ninductive Tr : Type where\n  | mk (ts : Ls Tr) : Tr\n#check @Tr.rec",
  "prelude\nuniverse u\ninductive Eqq {α : Sort u} (a : α) : α → Prop where\n  | refl : Eqq a a\ntheorem sy {α : Sort u} {a b : α} (h : Eqq a b) : Eqq b a :=\n  Eqq.rec (motive := fun x _ => Eqq x a) Eqq.refl h\n#check @sy",
  "prelude\nmutual\ninductive Ev : Type where\n  | z : Ev\n  | s (o : Od) : Ev\ninductive Od : Type where\n  | s (e : Ev) : Od\nend\n#check @Ev.rec",
  "prelude\ninductive Bad : Type where\n  | mk (f : Bad → Prop) : Bad\n#check Bad",
  "prelude\ninductive N : Type where\n  | z : N\ninductive R : N → Prop where\n  | mk (n : N) : R (@& n)\nnoncomputable def toN (m : N) (h : R m) : N :=\n  R.rec (motive := fun _ _ => N) (fun n => n) h\n#check @R.rec\n#check @toN",
  "prelude\naxiom P : Prop\nunsafe def u : P := u\nunsafe def v : P := u\naxiom p : P\ntheorem t : P := p\n#check v\n#check t",
  "prelude\naxiom P : Prop\nmutual\nunsafe def a : P := b\nunsafe def b : P := a\nend\n#check a\n#check b",
  "prelude\naxiom P : Prop\nunsafe def u : P := u\ntheorem t : P := u\n#check t",
  "prelude\naxiom P : Prop\nunsafe def u : P := u\ndef d : P := u\n#check d",
  "prelude\naxiom P : Prop\nunsafe axiom ua : P\nopaque o : P := ua\n#check o"]

/-- runFrontend on input k, the search path first set from LEAN_PATH when `path`. -/
unsafe def frontendOf (path : Bool) (k : Nat) : String :=
  match unsafeIO (do
    enableInitializersExecution
    if path then searchPathRef.set (← addSearchPathFromEnv {})
    let env? ← Elab.runFrontend inputs[k]! {} "<input>" `Frontend
    return if env?.isSome then "ok" else "failed") with
  | .ok s => s
  | .error e => "error: " ++ toString e

unsafe def frontend (k : Nat) : String := frontendOf false k
/-- An input that imports (Init): its .olean files are found on LEAN_PATH. -/
unsafe def frontendImports (k : Nat) : String := frontendOf true k

-- run: frontend 0
-- run: frontend 1
-- run: frontend 3
-- run: frontend 4
-- run: frontend 5
-- run: frontend 6
-- run: frontend 7
-- run: frontend 8
-- run: frontend 9
-- run: frontend 10
-- run: frontend 11
-- run: frontend 12
-- run: frontend 13
-- run: frontend 14
-- run: frontend 15
-- run: frontend 16
-- run: frontend 17
-- run: frontend 18
-- run: frontend 19
-- run: frontend 20
-- run: frontend 21
-- run: frontend 22
-- run: frontend 23
-- run: frontend 24
-- run: frontend 25
-- run: frontend 26
-- run: frontend 27
-- run: frontend 28
-- run: frontend 29
-- run: frontend 30
-- run: frontend 42
-- run: frontend 43
-- run: frontend 44
-- run: frontend 45
-- run: frontend 46
-- run: frontend 47
-- run: frontend 48
-- run: frontend 49
-- run: frontend 50
-- run: frontend 51
-- run: frontendImports 2
-- run: frontendImports 31
-- run: frontendImports 32
-- run: frontendImports 33
-- run: frontendImports 34
-- run: frontendImports 35
-- run: frontendImports 36
-- run: frontendImports 37
-- run: frontendImports 38
-- run: frontendImports 39
-- run: frontendImports 40
-- run: frontendImports 41
