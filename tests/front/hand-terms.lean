-- Pinned Lean's terms of the hand-translated proofs (tests/front/hand/; batch 10, item 5,
-- gap 9 of its README), for tests/front/check_hand_init.py, which runs it after
-- tests/front/sx-print.lean (the printer, with the imports):
--   cat tests/front/sx-print.lean tests/front/hand-terms.lean > WORK/hand-terms.lean
--   LEAN --run WORK/hand-terms.lean FILE NAME
-- FILE (a tests/front/hand/*.lean text, no import line: Init alone, as LeanForth checks it
-- against Init's export) is elaborated by Lean's own front end, its
-- messages printed; then its theorem NAME as sx-print.lean's dump prints it, with its helper
-- theorems NAME._simp_1_k (dumpHelpers), or the line
-- "NAME refused" when Lean did not make it or made it with sorry (an error, recovered from).

unsafe def handTerms (path name : String) : IO Unit := do
  let text ← IO.FS.readFile path
  let some env ← Elab.runFrontend text {} path `HandTerms
    | IO.println s!"{name} refused"
  let n := name.toName
  match env.find? n with
  | some (.thmInfo i) =>
    if i.value.hasSorry then IO.println s!"{name} refused" else
    discard <| (do dump n; dumpHelpers n).toIO { fileName := path, fileMap := default } { env := env }
  | _ => IO.println s!"{name} refused"

-- One FILE NAME a run: a second front end in the same process refuses its import (Lean's
-- runInitAttrs, Compiler/InitAttr.lean:200), so the harness starts one run a file.
unsafe def main : List String → IO UInt32
  | [path, name] => do
    -- The running binary's toolchain, never a `lean` found on PATH.
    let some root := (← IO.appDir).parent | throw (IO.userError "no toolchain root")
    initSearchPath root
    enableInitializersExecution
    handTerms path name
    return 0
  | _ => do IO.eprintln "usage: hand-terms.lean FILE NAME"; return 2
