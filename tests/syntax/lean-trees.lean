/-
The Lean side of LeanForth's parser measure (converter slice 1a; make
reference-parse-hand, make reference-parse-init; tests/syntax/check_parse.py):
pinned Lean 4.35.0's syntax tree of each command, printed in the form
`bin/leanforth parse --all` prints (docs/user/PARSE.md):

  command LINE:COL           the command's first token (line from 1, column from 0)
  node KIND                  then its children, two spaces deeper
  atom "TEXT" @BYTE          an atom, its text a JSON string (Lean's Json.compress), its start
  ident "RAW" @BYTE          an identifier as written, the same
  missing

  lean --run tests/syntax/lean-trees.lean file PATH...
      every command of each file, as Lean's front end reads it (its `open`
      and `namespace` commands elaborated, so scoped syntax is active),
      after a line `file PATH`
  lean --run tests/syntax/lean-trees.lean corpus OUT
      writes OUT: every theorem of Init proved by a `by` block of two or
      more tactics whose command pinned Lean parses alone (as
      tests/front/proofs-init.lean's scan selects them), one after the other,
      a blank line between; then prints the trees of OUT read by Lean's module
      parser (Init imported, no namespace open) and, on standard error, the count.
  lean --run tests/syntax/lean-trees.lean list OUT
      writes OUT: the same theorems, in the same order, one JSON object a line
      (name, module, file, line, size of the command), for
      tests/convert/check_convert_init.py, which converts their source files.
Untrusted test tooling: it only prints what Lean parsed.
-/
import Lean
open Lean Elab Parser

def esc (s : String) : String := (toJson s).compress

def posText (info : SourceInfo) : String :=
  match info.getPos? with
  | some p => s!" @{p.byteIdx}"
  | none => ""

partial def pr (out : IO.FS.Stream) (d : Nat) : Syntax → IO Unit
  | .missing => out.putStrLn ("".pushn ' ' (2 * d) ++ "missing")
  | .atom info v => out.putStrLn s!"{"".pushn ' ' (2 * d)}atom {esc v}{posText info}"
  | .ident info raw _ _ => out.putStrLn s!"{"".pushn ' ' (2 * d)}ident {esc raw.toString}{posText info}"
  | .node _ k args => do
    out.putStrLn s!"{"".pushn ' ' (2 * d)}node {k}"
    for a in args do pr out (d + 1) a

def printCommand (out : IO.FS.Stream) (fm : FileMap) (stx : Syntax) : IO Unit := do
  let p := fm.toPosition (stx.getPos?.getD 0)
  out.putStrLn s!"command {p.line}:{p.column}"
  pr out 0 stx

/-- One command as Lean's front end reads it (Frontend.processCommand): parsed
with the scopes of the commands before it, printed, or its first parse error's
position (also when the parse recovered to the end of the file, so that the
command is the end of input), then elaborated, so that `open` activates
scoped syntax. -/
partial def fileLoop (out : IO.FS.Stream) : Frontend.FrontendM Unit := do
  Frontend.updateCmdPos
  let cmdState ← Frontend.getCommandState
  let ictx ← Frontend.getInputContext
  let scope := cmdState.scopes.head!
  let pmctx := { env := cmdState.env, options := scope.opts,
                 currNamespace := scope.currNamespace, openDecls := scope.openDecls }
  let (cmd, ps, msgs) := parseCommand ictx pmctx (← Frontend.getParserState) {}
  Frontend.setParserState ps
  match msgs.toList.head? with
  | some m => out.putStrLn s!"error {m.pos.line}:{m.pos.column} {← m.data.toString}"
  | none => unless cmd.isOfKind ``Command.eoi do printCommand out ictx.fileMap cmd
  Frontend.elabCommandAtFrontend cmd
  unless isTerminalCommand cmd do fileLoop out

unsafe def fileMode (path : String) : IO Unit := do
  enableInitializersExecution
  let text ← IO.FS.readFile path
  let ictx := mkInputContext text path
  let (header, ps, msgs) ← parseHeader ictx
  let (env, msgs) ← processHeader header {} msgs ictx
  let st : Frontend.State := { commandState := Command.mkState env msgs {}, parserState := ps, cmdPos := ps.pos }
  discard <| ((fileLoop (← IO.getStdout)).run { inputCtx := ictx }).run st

def modulePath (root : System.FilePath) (mod : Name) : System.FilePath :=
  (mod.components.foldl (fun (p : System.FilePath) c => p / c.toString) (root / "src" / "lean")).addExtension "lean"

partial def countTactics (tac : SyntaxNodeKindSet) : Syntax → Nat
  | .node _ k args => (if tac.contains k then 1 else 0) + args.foldl (· + countTactics tac ·) 0
  | _ => 0

partial def findKind (k : SyntaxNodeKind) : Syntax → Option Syntax
  | s@(.node _ k' args) => if k' == k then some s else args.findSome? (findKind k)
  | _ => none

/-- The command's text: from its first line's start to its end. -/
def slice (ls : Array String) (a b : Position) : String :=
  let body := (ls.extract (a.line - 1) b.line).toList
  match body.reverse with
  | [] => ""
  | last :: rest => "\n".intercalate ((last.take b.column).toString :: rest).reverse

/-- A theorem of the corpus: proved by `by` with two or more tactics. -/
def selected (env : Environment) (tac : SyntaxNodeKindSet) (cmd : String) : Bool :=
  match runParserCategory env `command cmd with
  | .error _ => false
  | .ok stx => match findKind ``Command.declValSimple stx with
    | some v => v[1].getKind == ``Term.byTactic && countTactics tac v[1] ≥ 2
    | none => false

/-- One theorem of the corpus: its user name, its module, the line its command starts at and its text. -/
structure Entry where
  name : Name
  module : Name
  line : Nat
  cmd : String

/-- The corpus in the order of Init's modules (the order of the corpus file). -/
unsafe def corpusEntries (env : Environment) (root : System.FilePath) : IO (Array Entry) := do
  let tac := ((parserExtension.getState env).categories.find? `tactic).get!.kinds
  let ctx : Core.Context := { fileName := "<corpus>", fileMap := default }
  let mut found : Array Entry := #[]
  for h : idx in [0 : env.header.moduleNames.size] do
    let mod := env.header.moduleNames[idx]
    if mod.getRoot != `Init then continue
    let some text ← (do return some (← IO.FS.readFile (modulePath root mod))) <|> pure none | continue
    let ls := (text.splitOn "\n").toArray
    for n in env.header.moduleData[idx]!.constNames do
      let some (.thmInfo _) := env.find? n | continue
      let user := (privateToUserName? n).getD n
      if user.isInternal then continue
      let (r, _) ← (findDeclarationRanges? n : CoreM _).toIO ctx { env }
      let some rs := r | continue
      let cmd := slice ls ⟨rs.range.pos.line, 0⟩ rs.range.endPos
      if selected env tac cmd then found := found.push ⟨user, mod, rs.range.pos.line, cmd⟩
  return found

/-- OUT: one JSON object a line for each theorem of the corpus (tests/convert/check_convert_init.py). -/
unsafe def listMode (outPath : String) : IO Unit := do
  let some root := (← IO.appDir).parent | throw (IO.userError "no toolchain root")
  enableInitializersExecution
  let env ← importModules #[{ module := `Init }] {} (loadExts := true)
  let entries ← corpusEntries env root
  let line (e : Entry) := (Json.mkObj [("name", toJson e.name.toString), ("module", toJson e.module.toString),
    ("file", toJson (modulePath root e.module).toString), ("line", toJson e.line),
    ("size", toJson e.cmd.length)]).compress
  IO.FS.writeFile outPath ("\n".intercalate (entries.toList.map line) ++ "\n")
  IO.eprintln s!"lean-trees: {entries.size} theorems listed"

unsafe def corpusMode (outPath : String) : IO Unit := do
  let some root := (← IO.appDir).parent | throw (IO.userError "no toolchain root")
  enableInitializersExecution
  let env ← importModules #[{ module := `Init }] {} (loadExts := true)
  let cmds := (← corpusEntries env root).map (·.cmd)
  let text := "\n\n".intercalate cmds.toList ++ "\n"
  IO.FS.writeFile outPath text
  -- Lean's module parser over the corpus, as for a file of these commands
  let ictx := mkInputContext text outPath
  let out ← IO.getStdout
  let mut mps : ModuleParserState := {}
  let mut errors := 0
  repeat
    let (stx, mps', msgs') := parseCommand ictx { env, options := {} } mps {}
    mps := mps'
    match msgs'.toList.head? with
    | some m => out.putStrLn s!"error {m.pos.line}:{m.pos.column}"; errors := errors + 1
    | none => unless stx.isOfKind ``Command.eoi do printCommand out ictx.fileMap stx
    if stx.isOfKind ``Command.eoi then break
  IO.eprintln s!"lean-trees: {cmds.size} commands, {errors} parse errors"

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match args with
  | "file" :: paths@(_ :: _) => for p in paths do IO.println s!"file {p}"; fileMode p
  | ["corpus", out] => corpusMode out
  | ["list", out] => listMode out
  | _ => IO.eprintln "usage: lean-trees.lean (file PATH... | corpus OUT | list OUT)"; return 2
  return 0
