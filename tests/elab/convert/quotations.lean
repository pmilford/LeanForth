import Lean
open Lean

/-! Pieces of syntax as data for a program: in words, and as pictures (docs/user/LF_PROGRAMS.md, "Quotations"). -/

syntax "foo!" term : term
syntax "bar!" ident* : tactic

def one (e : Term) : MacroM Term := `($e + 1)
def two (e : Term) : MacroM (TSyntax `tactic) := `(tactic| exact $e)
def three (e : Term) : MacroM Term := `(fun x => x + $e)
def four (x : Ident) : MacroM (TSyntax `tactic) := `(tactic| bar! $x y)
def five (es : TSyntaxArray `term) : MacroM Term := `(foo $es*)
def six (es : Syntax.TSepArray `term ",") : MacroM (TSyntax `tactic) := `(tactic| refine ⟨$es,*, ?_⟩)
def seven (e : Term) : MacroM Term := `($(quote 3) + $e)
def eight : MacroM (TSyntax ``Lean.Parser.Tactic.tacticSeq) :=
  `(tacticSeq| intro x
               exact x)
def nine (s : Term) : MacroM (TSyntax `tactic) := `(tactic| (simp; exact $s))
def nine' (s : Term) : MacroM (TSyntax `tactic) := `(tactic| (simp
                                                              exact $s))
def ten (s : Term) : MacroM Syntax := `(tactic| simp; exact $s)
def eleven (stx : Term) : MacroM Term :=
  match stx with
  | `(foo! $succ) => `($succ + succ)
  | `($a:ident + $_) => `($a)
  | `(tactic| bar! $[$xs]*) => `(f $xs*)
  | _ => `(0)
def twelve : MacroM Command := `(def f := 1)
def thirteen : MacroM (TSyntax `doElem) := `(doElem| let x := 1)
def ident (x : Ident) (t : Term) : MacroM Term := `(let $x : $t := 1; $x)
def commented : MacroM Term := `(1 + -- a
   2)
def withProgram (e : Term) (s : String) : MacroM Term := `($e + $(quote s.length) * $(mkIdent `succ))
def programInPicture (s : String) : MacroM (TSyntax `tactic) := `(tactic| bar! $(mkIdent s.toName))
def rows (xs : Array Ident) (b : Term) : MacroM Term := `(fun $xs* => ($b, [$[$xs],*]))
def located (loc : Option (TSyntax `Lean.Parser.Tactic.location)) : MacroM (TSyntax `tactic) :=
  `(tactic| rw [Nat.succ_eq_add_one] $[$loc]?)
/-- A name of the program is none in the quotation, and one again behind it. -/
def inside (succ : Term) : MacroM Term := do
  let t ← `(Nat.succ succ + $succ)
  return ← `($succ + $t)
def shapes (stx : Syntax) : MacroM Nat := do
  match stx with
  | `(tactic| exact $_) => return 1
  | `(tactic| (skip; $two:tactic)) => return two.raw.getNumArgs
  | `(term| ($a : $type)) => return a.raw.getNumArgs + type.raw.getNumArgs
  | _ => return 0
-- A name that the program fills in, where the words have a name alone: convert once ended with an internal fault there.
def argumentFilled (x : Ident) : MacroM Term := `(two ($x := 1))
def caseFilled (h : Ident) : MacroM (TSyntax `tactic) := `(tactic| by_cases $h : True)
