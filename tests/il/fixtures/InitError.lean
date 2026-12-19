/-
An initialiser that fails with an IO error (part P3a of the translation route): as Lean's main
prints an initialiser's error (`uncaught exception: boom`, lean_io_result_show_error) and stops
before user code, bin/leanforth run must print the same line on standard error and stop with
status 5 before NAME. The `initialize` declarations of a file are its N records (an IO Unit
initialiser has no init function: `N init DECL %`), in the order they were declared; the first
records 1 in `trail` and the second fails, so `trail` is never read. Made into
init-error.seed and init-error.expected by scripts/il_fixtures.py.
-/
initialize trail : IO.Ref Nat ← IO.mkRef 1
initialize do throw (IO.userError "boom")
def answer (n : Nat) : Nat := n + 1
-- run: answer 1 -- status 5
