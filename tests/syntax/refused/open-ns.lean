-- `open List` inside a namespace: Lean resolves it to Foo.List when that
-- namespace exists, which the syntax data cannot tell; LeanForth stops (exit 2).
namespace Foo
theorem inside : 0 = 0 := rfl
open List
theorem after : [1] ++ [] = [1] := rfl
end Foo
