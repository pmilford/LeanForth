/- A file with a `module` header: private names, sections, what importers see. -/
module

prelude
public import Init.Core

public section
/-- Hidden from importers but for its type. -/
def told : Nat := 3
private def kept : Nat := 4
@[expose] def shown : Nat := 5
private theorem of_private : kept = 4 := rfl
end
