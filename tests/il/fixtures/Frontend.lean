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
inductive type and a structure, which LeanForth's kernel does not take yet (no run line: their
chains are followed with bin/leanforth run --trace-stop, docs/development/BRIDGE.md). -/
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
  "prelude\nstructure Pt : Type where\n  x : Prop\n  y : Prop\n#check Pt.x"]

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
