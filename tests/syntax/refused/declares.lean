-- A file that declares syntax: LeanForth stops at the notation (exit 2),
-- since the commands after it may use what it declares.
theorem before : 1 + 1 = 2 := rfl

notation "twice " x => x + x

theorem after : twice 1 = 2 := rfl
