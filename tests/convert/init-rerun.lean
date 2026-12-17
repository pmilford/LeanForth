-- Pinned Lean's own run of an Init theorem's text on the whole library, as `leanforth check`
-- sees it, for tests/convert/check_convert_init.py's class S (converter batch 1d). Init's stored
-- term was made in its own file, at its place: with the simp lemmas and instances declared
-- before it, the aux lemmas its file had made (AuxLemma.lean:36, a cache no .olean keeps), and
-- its file a module, whose proofs' helpers are private (CoreM.lean:123). A converted text is
-- checked alone, on all of Init. This program gives pinned Lean the same footing: each theorem's
-- own file read again with Init whole imported and no module, its scope commands (namespace,
-- section, end, open, variable, universe, set_option, include, omit) run as written, every
-- other command before it skipped (its constants are Init's), and the theorem itself run under
-- the converted text's name (the last part of its name replaced), then printed by
-- tests/front/sx-print.lean's dump, which a run concatenates first:
--   cat tests/front/sx-print.lean tests/convert/init-rerun.lean > WORK/init-rerun.lean
--   LEAN --run WORK/init-rerun.lean WANTED
-- WANTED has a line "ALIAS LINE FILE" a theorem (its command starts at LINE of FILE). Each is
-- printed as "== ALIAS NAME" (NAME the constant made) then dump's lines, or "== ALIAS error
-- MESSAGE" (the first error of its command) or "== ALIAS missing" (no command starts there).
-- Not modelled: a command's local effects (local notation, attribute [local simp], a private
-- definition the theorem uses), which leave its run failing or different: it stays a bug.
open Lean Elab Parser

def scopeKinds : List SyntaxNodeKind :=
  [``Lean.Parser.Command.namespace, ``Lean.Parser.Command.section, ``Lean.Parser.Command.end,
   ``Lean.Parser.Command.open, ``Lean.Parser.Command.variable, ``Lean.Parser.Command.universe,
   ``Lean.Parser.Command.set_option, ``Lean.Parser.Command.include, ``Lean.Parser.Command.omit]

/-- The command with its first declaration name's last part made ALIAS. -/
partial def renamed (alias : String) : Syntax → Syntax
  | s@(.node info k args) =>
    if k == ``Lean.Parser.Command.declId then
      let id := args[0]!
      let n := id.getId
      let n' := match n with | .str p _ => Name.str p alias | _ => Name.mkSimple alias
      .node info k (args.set! 0 (mkIdentFrom id n'))
    else
      let i? := args.findIdx? (fun a => (findDeclId a).isSome)
      match i? with
      | some i => .node info k (args.set! i (renamed alias args[i]!))
      | none => s
  | s => s
where findDeclId : Syntax → Option Syntax
  | s@(.node _ k args) => if k == ``Lean.Parser.Command.declId then some s else args.findSome? findDeclId
  | _ => none

/-- The theorem made in this file whose name's last part is ALIAS. -/
def madeNamed (env : Environment) (alias : String) : Option Name :=
  env.toKernelEnv.constants.foldStage2 (fun found n _ =>
    found <|> match (privateToUserName? n).getD n with
      | .str _ s => if s == alias then some n else none
      | _ => none) none

def errorsOf (msgs : MessageLog) : List Message := msgs.toList.filter (·.severity == .error)

/-- The wanted theorem whose command CMD is: it starts at its line, or CMD is an `X in` around it. -/
def wantedAt (fm : FileMap) (wanted : List (Nat × String)) (cmd : Syntax) : Option (Nat × String) :=
  let a := (fm.toPosition (cmd.getPos?.getD 0)).line
  let b := (fm.toPosition (cmd.getTailPos?.getD 0)).line
  wanted.find? fun (l, _) => l == a || (cmd.getKind == ``Lean.Parser.Command.in && a ≤ l && l ≤ b)

partial def fileLoop (wanted : List (Nat × String)) (seen : IO.Ref (List String)) (out : IO.FS.Stream) :
    Frontend.FrontendM Unit := do
  Frontend.updateCmdPos
  let cmdState ← Frontend.getCommandState
  let ictx ← Frontend.getInputContext
  let scope := cmdState.scopes.head!
  let pmctx := { env := cmdState.env, options := scope.opts,
                 currNamespace := scope.currNamespace, openDecls := scope.openDecls }
  let (cmd, ps, _) := parseCommand ictx pmctx (← Frontend.getParserState) {}
  Frontend.setParserState ps
  match wantedAt ictx.fileMap wanted cmd with
  | some (_, alias) =>
    seen.modify (alias :: ·)
    let before := (errorsOf cmdState.messages).length
    let tasks := cmdState.snapshotTasks.size
    Frontend.elabCommandAtFrontend (renamed alias cmd)
    let st ← Frontend.getCommandState
    -- the proof's own messages, from the tasks it was elaborated in
    let later := (st.snapshotTasks.extract tasks st.snapshotTasks.size).toList.flatMap fun t =>
      t.task.get.getAll.toList.flatMap (errorsOf ·.diagnostics.msgLog)
    match (errorsOf st.messages).drop before ++ later with
    | m :: _ => out.putStrLn s!"== {alias} error {(← m.data.toString).replace "\n" " "}"
    | [] => match madeNamed st.env alias with
      | none => out.putStrLn s!"== {alias} error no constant made"
      | some n =>
        out.putStrLn s!"== {alias} {n}"
        discard <| (do dump n; dumpHelpers n).toIO { fileName := "<rerun>", fileMap := default }
          { env := st.env }
  | none => if scopeKinds.contains cmd.getKind then Frontend.elabCommandAtFrontend cmd
  unless isTerminalCommand cmd do fileLoop wanted seen out

/-- FILE's theorems WANTED (line, alias) run on ENV, Init whole. -/
unsafe def rerunFile (env : Environment) (path : String) (wanted : List (Nat × String)) : IO Unit := do
  let text ← IO.FS.readFile path
  let ictx := mkInputContext text path
  let (_, ps, msgs) ← parseHeader ictx
  -- A theorem's proof elaborated apart, as the command line's lean does (Elab.async, MutualDef.lean:
  -- 1237): its helpers are THEOREM._simp_1_k, the child index 1 (CoreM.lean:127), as LeanForth's.
  let opts := ({} : Options).setBool `Elab.async true
  let st : Frontend.State := { commandState := Command.mkState env msgs opts, parserState := ps, cmdPos := ps.pos }
  let out ← IO.getStdout
  let seen ← IO.mkRef []
  discard <| ((fileLoop wanted seen out).run { inputCtx := ictx }).run st
  for (_, alias) in wanted do
    unless (← seen.get).contains alias do out.putStrLn s!"== {alias} missing"

unsafe def main : List String → IO UInt32
  | [path] => do
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let env ← importModules #[{ module := `Init }] {} (loadExts := true)
    let mut files : Std.HashMap String (List (Nat × String)) := {}
    for l in (← IO.FS.readFile path).splitOn "\n" do
      match l.splitOn " " with
      | [alias, line, file] => files := files.insert file ((line.toNat!, alias) :: files.getD file [])
      | _ => pure ()
    for (file, wanted) in files.toList do rerunFile env file wanted
    return 0
  | _ => do IO.eprintln "usage: init-rerun.lean WANTED"; return 2
