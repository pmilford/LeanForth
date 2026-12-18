-- A converter wrong text (re-check 3 of converter batch 1i, M2; tests/convert/check_convert_hand.py):
-- Prod.mk.injEq inside namespace Foo is the structure Foo.Prod's own Foo.Prod.mk.injEq.
-- Pinned Lean refuses it (Type mismatch or rfl failing); bin/leanforth convert must stop it.
structure Foo.Prod where
  mk ::
  a : Nat
namespace Foo
theorem t : ((1, 2) = (1, 2)) = (1 = 1 ∧ 2 = 2) := by
  exact Prod.mk.injEq 1 2 1 2
end Foo
