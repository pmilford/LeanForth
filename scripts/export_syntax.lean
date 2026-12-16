/-
LeanForth's syntax-data exporter, its Lean part (converter slice 1a,
docs/programming/SYNTAX_DATA.md). A development tool, run with pinned Lean
4.35.0 when a library is exported; scripts/export-syntax.sh runs it and adds
the header. A user of `bin/leanforth parse` needs neither Lean nor Python.

Usage: lean --run scripts/export_syntax.lean MODULE...

It imports the modules (for Init: Init alone) and writes, on standard output,
one JSON object per line, the grammar `Lean.Parser.runParserCategory` and the
module parser use with those modules imported and no namespace open:

  token     every token of the token table (`Parser.getTokenTable`), the header's
            own (Lean's parseHeader adds them for the header alone: scope
            Lean.Parser.Module.header), and each
            scoped token of the modules with the namespace that activates it
  category  every parser category: its name and leading-identifier behaviour
  leading   a leading parser of a category: its declaration, priority, first
  trailing  tokens (`ParserInfo.firstTokens`, null when the parser is not
            indexed by them) and, for a scoped one, its namespace; the
            built-in parsers of the Lean binary (their `_regBuiltin`
            registrations) and those the modules declare
  parser    every parser declaration reached from those: its combinator tree and,
            for a command that declares syntax (`declaring`), declares_syntax

A tree is a JSON array [KEY, ARG...]: KEY names one of LeanForth's parser
primitives (src/syntax/), ARGs are trees, strings, numbers, booleans or
arrays of strings; ["ref", NAME] is another parser record. Lean's built-in
parsers are combinator values too: their definitions are walked as
expressions (applications of primitives, definitions unfolded with their
arguments, nullary parser constants kept as references); `syntax`
declarations are ParserDescr values, walked through the parser aliases.
Antiquotation and pretty-printing wrappers are dropped (LeanForth
refuses `$` and `%$` where an antiquotation could start); Lean's parser
cache (withCache, withResetCache) is kept, since a cached parser sees a
stack of its own and its trees depend on that. A definition
whose value is no combinator tree becomes ["unsupported", NAME], which
LeanForth reports as a form it does not support when it is reached.
-/
import Lean
open Lean Meta Parser

namespace ExportSyntax

/-- Wrappers dropped: the argument kept. -/
def dropped : List (Name × Nat) := [
  (``withAntiquot, 1), (``withAntiquotAcceptLhs, 1), (``withoutInfo, 0),
  (``withAntiquotSuffixSplice, 1), (``withAntiquotSpliceAndSuffix, 1), (``tokenWithAntiquot, 0),
  (``recover, 0), (``recover', 0), (``withOpen, 0), (``withOpenDecl, 0),
  (``incQuotDepth, 0), (``decQuotDepth, 0), (``suppressInsideQuot, 0), (``withSetOption, 0),
  (``withSetOptionValue, 0), (``Lean.Doc.Parser.ifVerso, 1), (``Lean.Doc.Parser.ifVersoModuleDocs, 1),
  (``Lean.Doc.Parser.withoutVersoSyntax, 0)]

/-- LeanForth's primitives: their arguments are written in order (instances
and proofs left out), parsers as trees, everything else as a value. -/
def prims : List Name := [
  ``andthen, ``orelse, ``node, ``leadingNode, ``trailingNode, ``trailingNodeAux,
  ``checkPrec, ``checkLhsPrec, ``setLhsPrec,
  ``manyNoAntiquot, ``many1NoAntiquot, ``optionalNoAntiquot, ``many1Unbox,
  ``sepByNoAntiquot, ``sepBy1NoAntiquot,
  ``symbolNoAntiquot, ``nonReservedSymbolNoAntiquot, ``unicodeSymbolNoAntiquot,
  ``identNoAntiquot, ``rawIdentNoAntiquot, ``numLitNoAntiquot, ``scientificLitNoAntiquot,
  ``strLitNoAntiquot, ``charLitNoAntiquot, ``nameLitNoAntiquot, ``hexnumNoAntiquot, ``fieldIdx,
  ``hygieneInfoNoAntiquot, ``identEq,
  ``checkWsBefore, ``checkNoWsBefore, ``checkLinebreakBefore, ``checkColGe, ``checkColGt,
  ``checkColEq, ``checkLineEq, ``checkNoImmediateColon,
  ``withPosition, ``withPositionAfterLinebreak, ``withoutPosition, ``withForbidden,
  ``withForbiddens, ``withoutForbidden,
  ``atomic, ``lookahead, ``notFollowedBy, ``setExpected, ``errorAtSavedPos, ``error, ``skip,
  ``pushNone, ``eoi, ``checkStackTop, ``categoryParser, ``rawCh,
  ``Command.commentBody, ``interpolatedStr, ``parserOfStack, ``withCache, ``withResetCache]

def shortName (n : Name) : String :=
  let s := n.toString
  if s.startsWith "Lean.Parser." then (s.drop 12).toString else s

structure St where
  subst : Std.HashMap FVarId Json := {}
  queue : Array Name := #[]
  seen : NameSet := {}
  unsupported : NameSet := {}

abbrev M := StateRefT St MetaM

def isParserType (ty : Expr) : MetaM Bool := do
  let ty ← whnfR (← instantiateMVars ty).cleanupAnnotations
  return ty.isConstOf ``Parser || ty.isConstOf ``TrailingParser

def isDescrType (ty : Expr) : Bool :=
  ty.isConstOf ``ParserDescr || ty.isConstOf ``TrailingParserDescr

def ref (c : Name) : M Json := do
  unless (← get).seen.contains c do
    modify fun s => { s with seen := s.seen.insert c, queue := s.queue.push c }
  return Json.arr #["ref", c.toString]

def unsupported (c : Name) : M Json := do
  modify fun s => { s with unsupported := s.unsupported.insert c }
  return Json.arr #["unsupported", c.toString]

unsafe def evalTo (α) [Inhabited α] (ty : Name) (e : Expr) : MetaM α :=
  evalExpr α (mkConst ty) e

/-- A value argument as JSON (none for a proof or an instance). -/
unsafe def lit (e : Expr) : MetaM (Option Json) := do
  let ty ← whnfR (← instantiateMVars (← inferType e)).cleanupAnnotations
  if ← isProp ty then return none
  if ty.isConstOf ``Nat then return some (toJson (← evalTo Nat ``Nat e))
  if ty.isConstOf ``String then return some (toJson (← evalTo String ``String e))
  if ty.isConstOf ``Bool then return some (toJson (← evalTo Bool ``Bool e))
  if ty.isConstOf ``Name then return some (toJson (← evalTo Name ``Name e).toString)
  if ty.isConstOf ``Char then return some (toJson (toString (← evalTo Char ``Char e)))
  if ty.isAppOfArity ``List 1 then
    return some (toJson (← evalExpr (List String) (← inferType e) e))
  if ty.isAppOfArity ``Array 1 then
    return some (toJson (← evalExpr (Array String) (← inferType e) e))
  if ty.isForall then   -- a predicate on syntax (checkStackTop): its name
    return some (toJson (match e.getAppFn with | .const c _ => c.toString | _ => "?"))
  if (← isClass? ty).isSome then return none
  throwError "export_syntax: a value of type {ty}"

mutual
/-- The tree of a parser expression. -/
unsafe def walk (e : Expr) : M Json := do
  let e := e.headBeta.consumeMData
  match e with
  | .fvar id => return (← get).subst.getD id (Json.arr #["unsupported", "fvar"])
  | .letE _ _ v b _ => walk (b.instantiate1 v)
  | _ =>
  let args := e.getAppArgs
  let .const c _ := e.getAppFn | throwError "export_syntax: not a parser application: {e}"
  if c == ``HAndThen.hAndThen && args.size == 6 then
    return Json.arr #["andthen", ← walk args[4]!, ← walk (mkApp args[5]! (mkConst ``Unit.unit))]
  if c == ``HOrElse.hOrElse && args.size == 6 then
    return Json.arr #["orelse", ← walk args[4]!, ← walk (mkApp args[5]! (mkConst ``Unit.unit))]
  if c == ``ite && args.size == 5 then
    let b ← evalExpr Bool (mkConst ``Bool) (mkApp2 (mkConst ``Decidable.decide) args[1]! args[2]!)
    return ← walk (if b then args[3]! else args[4]!)
  if c == ``cond && args.size == 4 then
    let b ← evalTo Bool ``Bool args[1]!
    return ← walk (if b then args[2]! else args[3]!)
  if let some (_, i) := dropped.find? (·.1 == c) then
    if h : i < args.size then return ← walk args[i] else return ← unsupported c
  if prims.contains c then return ← prim c args
  let some ci := (← getEnv).find? c | unsupported c
  let some v := ci.value? (allowOpaque := false) | unsupported c
  if args.isEmpty then
    if ← isParserType ci.type then return ← ref c
  let body := (v.instantiateLevelParams ci.levelParams []).beta args
  if body.isLambda then return ← unsupported c
  if body.getAppFn.isConstOf ``Parser.mk then return ← unsupported c
  walk body

unsafe def prim (c : Name) (args : Array Expr) : M Json := do
  let mut out := #[toJson (shortName c)]
  for a in args do
    if ← isParserType (← inferType a) then out := out.push (← walk a)
    else if let some j ← lit a then out := out.push j
  return Json.arr out

/-- A parser alias applied to trees: its declaration on placeholders, the
parameters it gives defaults to (`optParam`) filled with them. -/
unsafe def alias (n : Name) (js : Array Json) : M Json := do
  -- registered as (notFollowedBy · "element") in Lean/Parser.lean
  if n == `notFollowedBy && js.size == 1 then return Json.arr #["notFollowedBy", js[0]!, "element"]
  let decl := (← getParserAliasInfo n).declName
  let some ci := (← getEnv).find? decl | unsupported n
  let rec go (ty : Expr) (i : Nat) (xs : Array Expr) : M Json := do
    match ty.consumeMData with
    | .forallE _ d b _ =>
      if h : i < js.size then
        withLocalDeclD `p d fun x => do
          modify fun s => { s with subst := s.subst.insert x.fvarId! js[i] }
          go (b.instantiate1 x) (i + 1) (xs.push x)
      else if d.isOptParam then go (b.instantiate1 d.appArg!) i (xs.push d.appArg!)
      else unsupported decl
    | _ => walk (mkAppN (mkConst decl) xs)
  go ci.type 0 #[]

unsafe def descr : ParserDescr → M Json
  | .const n => alias n #[]
  | .unary n p => do alias n #[← descr p]
  | .binary n p q => do alias n #[← descr p, ← descr q]
  | .node k prec p => do return Json.arr #["leadingNode", toJson k.toString, toJson prec, ← descr p]
  | .trailingNode k prec lhs p => do
    return Json.arr #["trailingNode", toJson k.toString, toJson prec, toJson lhs, ← descr p]
  | .nodeWithAntiquot _ k p => do
    return Json.arr #["withCache", toJson k.toString, Json.arr #["node", toJson k.toString, ← descr p]]
  | .sepBy p _ psep trail => do return Json.arr #["sepByNoAntiquot", ← descr p, ← descr psep, toJson trail]
  | .sepBy1 p _ psep trail => do return Json.arr #["sepBy1NoAntiquot", ← descr p, ← descr psep, toJson trail]
  | .symbol tk => return Json.arr #["symbolNoAntiquot", toJson tk]
  | .nonReservedSymbol tk incl => return Json.arr #["nonReservedSymbolNoAntiquot", toJson tk, toJson incl]
  | .unicodeSymbol tk a pres => return Json.arr #["unicodeSymbolNoAntiquot", toJson tk, toJson a, toJson pres]
  | .parser c => ref c
  | .cat c prec => return Json.arr #["categoryParser", toJson c.toString, toJson prec]
end

/-- One parser record: a ParserDescr constant evaluated, a Parser walked. -/
unsafe def record (c : Name) : M Json := do
  let some ci := (← getEnv).find? c | unsupported c
  if isDescrType ci.type then
    descr (← IO.ofExcept ((← getEnv).evalConst ParserDescr {} c))
  else if ← isParserType ci.type then
    match ci.value? (allowOpaque := false) with
    | some v => do
      let v := v.instantiateLevelParams ci.levelParams []
      if v.getAppFn.isConstOf ``Parser.mk then unsupported c else walk v
    | none => unsupported c
  else unsupported c

def firstJson : FirstTokens → Json
  | .tokens tks => toJson tks
  | .optTokens tks => toJson tks
  | _ => Json.null

def out (k : String) (fields : List (String × Json)) : IO Unit := do
  (← IO.getStdout).putStrLn (Json.mkObj [(k, Json.mkObj fields)]).compress

/-- A registered parser: leading or trailing, by its declaration's type. -/
def isTrailing (env : Environment) (c : Name) : Bool :=
  match env.find? c with
  | some ci => ci.type.isConstOf ``TrailingParserDescr || ci.type.isConstOf ``TrailingParser
  | none => false

unsafe def firstOf (envL envI : Environment) (cats : ParserCategories) (c : Name) : IO Json := do
  match envL.find? c with
  | some ci =>
    if isDescrType ci.type then
      let (_, p) ← (mkParserOfConstant cats c).run { env := envI, opts := {} }
      return firstJson p.info.firstTokens
    else
      let p ← IO.ofExcept (envL.evalConst Parser {} c)
      return firstJson p.info.firstTokens
  | none => throw (IO.userError s!"export_syntax: no declaration {c}")

/-- The built-in registrations (category, declaration, leading?, priority) in the order they run: modules in import
order, each module's declarations in order (Lean's tables list the parsers
of one token newest first, and a tie of the longest match keeps that order). -/
unsafe def builtins (envL : Environment) : MetaM (Array (Name × Name × Bool × Nat)) := do
  let mut acc := #[]
  for md in envL.header.moduleData do
    for c in md.constNames do
      let some ci := envL.find? c | continue
      let some v := ci.value? | continue
      let lead := v.getAppFn.isConstOf ``addBuiltinLeadingParser
      unless lead || v.getAppFn.isConstOf ``addBuiltinTrailingParser do continue
      let as := v.getAppArgs
      let .const p _ := as[2]!.getAppFn | continue
      acc := acc.push (← evalTo Name ``Name as[0]!, p, lead, ← evalTo Nat ``Nat as[3]!)
  return acc

/-- The commands whose elaboration declares syntax (new tokens, parsers or categories): a file
that runs one parses its later commands with a grammar the data does not hold, so LeanForth
stops there (`declares_syntax` on their parser records). -/
def declaring : List Name :=
  [`Lean.Parser.Command.mixfix, `Lean.Parser.Command.notation, `Lean.Parser.Command.syntax,
   `Lean.Parser.Command.syntaxAbbrev, `Lean.Parser.Command.syntaxCat, `Lean.Parser.Command.macro,
   `Lean.Parser.Command.elab, `Lean.Parser.Command.binderPredicate,
   `Lean.Parser.Command.registerSimpAttr, `Lean.Parser.Tactic.declareSimpLikeTactic]

def behaviorName : LeadingIdentBehavior → String
  | .default => "default" | .symbol => "symbol" | .both => "both"

unsafe def main (mods : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let envI ← importModules (mods.toArray.map fun m => { module := m.toName }) {} (loadExts := true)
  enableInitializersExecution   -- importModules clears it
  let envL ← importModules #[{ module := `Lean }] {} (loadExts := true)
  let st := parserExtension.getState envI
  let cats := st.categories
  -- tokens: the table, then the scoped ones with their namespace
  for tk in (getTokenTable envI).values.qsort (· < ·) do out "token" [("text", toJson tk)]
  let hdr := (Module.header.info.collectTokens []).filter ((getTokenTable envI).find? · |>.isNone)
  for tk in hdr.toArray.qsort (· < ·) do
    out "token" [("text", toJson tk), ("scope", toJson "Lean.Parser.Module.header")]
  let mut regs : Array (Name × Name × Bool × Nat × Option Name) := #[]
  for i in [0 : envI.header.moduleNames.size] do
    for e in parserExtension.ext.getModuleEntries envI i do
      match e with
      | .scoped ns (.token tk) => out "token" [("text", toJson tk), ("scope", toJson ns.toString)]
      | .global (.parser cat d prio) => regs := regs.push (cat, d, !isTrailing envL d, prio, none)
      | .scoped ns (.parser cat d prio) => regs := regs.push (cat, d, !isTrailing envL d, prio, some ns)
      | _ => pure ()
  for (n, cat) in cats.toList.toArray.qsort (fun a b => a.1.toString < b.1.toString) do
    out "category" [("name", toJson n.toString), ("behavior", toJson (behaviorName cat.behavior))]
  let ctx : Core.Context := { fileName := "<export_syntax>", fileMap := default }
  let (bs, _) ← (builtins envL).run'.toIO ctx { env := envL }
  let all := bs.map (fun (c, d, l, p) => (c, d, l, p, (none : Option Name))) ++ regs
  let mut st : St := {}
  for (cat, d, lead, prio, ns) in all do
    unless cats.contains cat do continue
    let first ← firstOf envL envI cats d
    out (if lead then "leading" else "trailing") <|
      [("category", toJson cat.toString), ("parser", toJson d.toString), ("prio", toJson prio),
       ("first", first)] ++ (match ns with | some n => [("scope", toJson n.toString)] | none => [])
    unless st.seen.contains d do st := { st with seen := st.seen.insert d, queue := st.queue.push d }
  -- the module header, which the parser reads before the first command
  unless st.seen.contains ``Lean.Parser.Module.header do
    st := { st with seen := st.seen.insert ``Lean.Parser.Module.header, queue := st.queue.push ``Lean.Parser.Module.header }
  let mut done := 0
  while done < st.queue.size do
    let c := st.queue[done]!
    done := done + 1
    let ((j, st'), _) ← ((record c).run st).run'.toIO ctx { env := envL }
    st := st'
    out "parser" <| [("name", toJson c.toString), ("tree", j)] ++
      (if declaring.contains c then [("declares_syntax", toJson true)] else [])
  for u in st.unsupported.toList do IO.eprintln s!"export_syntax: unsupported {u}"
  IO.eprintln s!"export_syntax: {all.size} registrations, {st.queue.size} parsers, {st.unsupported.size} unsupported"
  return 0

end ExportSyntax

unsafe def main (args : List String) : IO UInt32 := ExportSyntax.main args
