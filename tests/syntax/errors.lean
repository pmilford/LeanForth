/-
Parse errors for the parser measure (tests/syntax/check_parse.py hand):
Lean's message positions and its recovery after each one, against
LeanForth's. Not meant to compile.
-/
theorem good : 1 = 1 := by
  rfl

theorem open_paren : (1 = 1 := rfl

theorem dangling : 1 = 1 := by exact (

#check 1 +

theorem after_errors (n : Nat) : n + 0 = n := by
  simp

example : 2 = 2 := by simp [

theorem «weird name» : True := trivial

theorem bad_char : 'ab' = 'a' := rfl

theorem no_token : 1 = ¤ := rfl

theorem unicode_ok (α : Type) (a : α) : a = a := rfl

namespace Foo
theorem in_ns : 0 = 0 := rfl
end Foo

-- checkColGe in a tactic block (review probe r04): the second tactic
-- left of the first ends the block.
theorem col_ge : True ∧ True := by
    constructor;
  trivial

-- A string with a newline and a tab in it (review probe r01).
theorem str_nl : "a
b	c" = "a\nb\tc" := rfl

-- The last command's error recovers to the end of the file: Lean's
-- message must still be compared.
theorem last : "abc = "abc" := rfl
