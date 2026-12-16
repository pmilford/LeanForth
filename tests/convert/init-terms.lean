-- Pinned Lean's type and value of Init's own theorems, for tests/convert/check_convert_init.py,
-- which runs it after the shared printer tests/front/sx-print.lean (the imports and `dump`):
--   cat tests/front/sx-print.lean tests/convert/init-terms.lean > WORK/init-terms.lean
--   LEAN --run WORK/init-terms.lean NAMES
-- NAMES lists the user names (one a line; a private theorem by the name it was written with).
-- Each is printed as a line "== NAME CONSTANT" then sx-print.lean's dump and helper dump
-- of the constant, so that the harness can name the lines after the converted text.

unsafe def initTerms (names : String) : IO Unit := do
  enableInitializersExecution
  let wanted : Std.HashSet String := Std.HashSet.ofList (names.splitOn "\n" |>.filter (· ≠ ""))
  let env ← importModules #[{ module := `Init }] {} (loadExts := true)
  for data in env.header.moduleData do
    for n in data.constNames do
      let user := (privateToUserName? n).getD n
      unless wanted.contains user.toString do continue
      let some (.thmInfo _) := env.find? n | continue
      IO.println s!"== {user} {n}"
      discard <| (do dump n; dumpHelpers n).toIO { fileName := "<terms>", fileMap := default } { env := env }

unsafe def main : List String → IO UInt32
  | [path] => do
    let some root := (← IO.appDir).parent | throw (IO.userError "no toolchain root")
    initSearchPath root
    initTerms (← IO.FS.readFile path)
    return 0
  | _ => do IO.eprintln "usage: init-terms.lean NAMES"; return 2
