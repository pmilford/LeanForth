/-
Pinned Lean's own reading of module files, for tests/rt/region_fixture.py: each argument a group of
parts separated by commas (a module's main part, then its server and private parts), read as
readModuleDataPartsOfMod reads them (`readModuleDataParts`: each part with the earlier ones as its
dependencies); one line per group, "ok" or Lean's error, the parts' paths as given.
-/
import Lean
open Lean

def main (args : List String) : IO Unit := do
  for group in args do
    let parts := (group.splitOn ",").toArray.map System.FilePath.mk
    try
      let _ ← readModuleDataParts parts
      IO.println "ok"
    catch e => IO.println (toString e)
