import Lean
open Lean

/-! The library as Lean's own build saw it before a theorem: what
tests/convert/check_convert_init.py needs to re-check a converted theorem
T with simp's default set as it was in T's file (check --simp-hide,
src/front/simp/hidden.fs). Lean proved T in its module with only the
modules that module imports and the declarations of its own file above T;
the export holds no such order (an olean's constants are in hash order),
so this program reads it from the build: each module's direct imports,
and for each name asked its module and the line its declaration starts at
(Lean's declaration ranges, the `.olean.server` data).

Input: a file of request lines, `T MODULE NAME` for a theorem (NAME as a
user writes it; a private theorem's full name found in MODULE) and
`N JSON` for a declaration named by its elaboration-data name array.
Output: `M I MODULE` per module, `I I J` per direct import of module I,
`T NAME MODULE I LINE FULL` per theorem found, `N JSON I LINE` per name
(I -1 for a name Init lacks, LINE -1 for one without a range, as an
equation lemma or an instance made by deriving). Test-only: nothing
here ships. Run as `lean --run tests/convert/init-before.lean REQUESTS`. -/

def nameOf (j : Json) : Option Name := do
  let parts ← j.getArr?.toOption
  parts.foldlM (init := Name.anonymous) fun n p =>
    match p with
    | .str s => some (n.str s)
    | .num k => some (n.num k.mantissa.toNat)
    | _ => none

unsafe def before (request : String) : IO Unit := do
  enableInitializersExecution
  let env ← importModules #[{ module := `Init }] {} (loadExts := true)
  let mods := env.header.moduleNames
  for h : i in [0 : mods.size] do
    IO.println s!"M {i} {mods[i]}"
    for imp in env.header.moduleData[i]!.imports do
      if let some j := env.getModuleIdx? imp.module then IO.println s!"I {i} {j}"
  let lineOf (n : Name) : IO Int := do
    let (r, _) ← (findDeclarationRanges? n : CoreM _).toIO
      { fileName := "<before>", fileMap := default } { env := env }
    return match r with
      | some r => r.range.pos.line
      | none => -1
  for l in request.splitOn "\n" do
    if l.startsWith "N " then
      let text := (l.drop 2).toString
      let some n := (Json.parse text).toOption >>= nameOf | continue
      let i : Int := match env.getModuleIdxFor? n with
        | some i => i.toNat
        | none => -1
      IO.println s!"N {text} {i} {← lineOf n}"
    else if l.startsWith "T " then
      let some (mod, user) := (match (l.drop 2).toString.splitOn " " with
        | [m, u] => some (m, u)
        | _ => none) | continue
      let some i := env.getModuleIdx? mod.toName | continue
      for n in env.header.moduleData[i.toNat]!.constNames do
        if ((privateToUserName? n).getD n).toString == user then
          IO.println s!"T {user} {mod} {i.toNat} {← lineOf n} {n}"

unsafe def main : List String → IO UInt32
  | [path] => do
    let some root := (← IO.appDir).parent | throw (IO.userError "no toolchain root")
    initSearchPath root
    before (← IO.FS.readFile path)
    return 0
  | _ => do IO.eprintln "usage: init-before.lean REQUESTS"; return 2
