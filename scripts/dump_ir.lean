/-
dump_ir.lean: writes the IR that pinned Lean stores for a set of modules to LeanForth's seed
file (development only; docs/development/SEED.md is the manual, docs/design/TRANSLATION_ROUTE.md 2a
the reason). Untrusted: the seed is compiled code, never evidence for a proof.

  lean --run scripts/dump_ir.lean OUT ROOT...
  lean --run scripts/dump_ir.lean OUT --file FILE.lean

The first form imports the modules ROOT... (for example Init, or Std, or Lean) and writes, for every
imported module whose name has one of the ROOTs as a prefix, in import order, all its IR declarations.
The second elaborates FILE.lean (its own imports, Init by default) and writes the file's declarations
as module `Main`, after the declarations of the imported modules that they reach (calls, closures,
init functions), each in its own module record: a small self-contained seed for tests.
For each module it writes its IR declarations
(Lean.IR.Decl, the 26 forms of Lean/Compiler/IR/Basic.lean), its [init] and [builtin_init] facts,
its [export] names and its implemented_by facts. The form is one record per line, its fields
separated by one space (docs/development/SEED.md, "The seed file"); a summary goes to standard error.

Order. Lean keeps a module's IR sorted by name (sortDecls, IR/CompilerM.lean) and does not store the
order it compiled the declarations in (declOrderExt is not persistent, LCNF/PhaseExt.lean). The dump
rebuilds an order the loader can run initialisation in: a depth-first post-order over the module's
own references (a body after every same-module body it calls or reads, and a constant after its init
function, except around a cycle), the
roots taken by the source position of the nearest enclosing declaration that has one (declRangeExt),
then by name. In the file mode the file's own declarations keep the order Lean compiled them in.
Records `Q` name the declarations a body uses before the module defines them (a cycle), with their
parameter counts; records `Y` give the Lean signature of a declaration whose arguments and result
are all of the types `bin/leanforth run` reads and prints (docs/user/RUN.md).
-/
import Lean
open Lean IR

/-- A field: the bytes of `s`, with every byte at or below space, DEL and `%` as `%XX`; `%` alone is
the empty text. -/
def enc (s : String) : String := Id.run do
  if s.isEmpty then return "%"
  let hex := "0123456789ABCDEF".toList
  let mut out := ""
  for c in s.toList do
    let n := c.toNat
    if n ≤ 32 || n == 127 || c == '%' then
      out := out.push '%' |>.push (hex[n / 16]!) |>.push (hex[n % 16]!)
    else
      out := out.push c
  return out

def nm (n : Name) : String := enc (toString n)

partial def ty : IRType → String
  | .float => "float" | .uint8 => "u8" | .uint16 => "u16" | .uint32 => "u32" | .uint64 => "u64"
  | .usize => "usize" | .erased => "erased" | .object => "obj" | .tobject => "tobj"
  | .float32 => "float32" | .tagged => "tagged" | .void => "void"
  | .struct n ts => s!"struct {(n.map nm).getD "%"} {ts.size}" ++ String.join (ts.toList.map (" " ++ ty ·))
  | .union n ts => s!"union {nm n} {ts.size}" ++ String.join (ts.toList.map (" " ++ ty ·))

def arg : Arg → String
  | .var x => toString x.idx
  | .erased => "_"

def args (ys : Array Arg) : String := s!"{ys.size}" ++ String.join (ys.toList.map (" " ++ arg ·))

def ctorInfo (i : CtorInfo) : String := s!"{nm i.name} {i.cidx} {i.size} {i.usize} {i.ssize}"

def b01 (b : Bool) : String := if b then "1" else "0"

def expr : IR.Expr → String
  | .ctor i ys => s!"ctor {ctorInfo i} {args ys}"
  | .reset n x => s!"reset {n} {x.idx}"
  | .reuse x i u ys => s!"reuse {x.idx} {ctorInfo i} {b01 u} {args ys}"
  | .proj i x => s!"proj {i} {x.idx}"
  | .uproj i x => s!"uproj {i} {x.idx}"
  | .sproj n o x => s!"sproj {n} {o} {x.idx}"
  | .fap c ys => s!"fap {nm c} {args ys}"
  | .pap c ys => s!"pap {nm c} {args ys}"
  | .ap x ys => s!"ap {x.idx} {args ys}"
  | .box t x => s!"box {ty t} {x.idx}"
  | .unbox x => s!"unbox {x.idx}"
  | .lit (.num v) => s!"num {v}"
  | .lit (.str v) => s!"str {enc v}"
  | .isShared x => s!"isShared {x.idx}"

def params (xs : Array Param) : String :=
  s!"{xs.size}" ++ String.join (xs.toList.map fun p => s!" {p.x.idx} {b01 p.borrow} {ty p.ty}")

/-- The body in preorder, one statement a line: a statement's continuation follows it; `J` is
followed by the join point's body, then the continuation; `C` by each alternative's line and body. -/
partial def body (out : Array String) : FnBody → Array String
  | .vdecl x t e b => body (out.push s!"V {x.idx} {ty t} {expr e}") b
  | .jdecl j xs v b => body (body (out.push s!"J {j.idx} {params xs}") v) b
  | .set x i y b => body (out.push s!"S {x.idx} {i} {arg y}") b
  | .setTag x c b => body (out.push s!"T {x.idx} {c}") b
  | .uset x i y b => body (out.push s!"U {x.idx} {i} {y.idx}") b
  | .sset x i o y t b => body (out.push s!"W {x.idx} {i} {o} {y.idx} {ty t}") b
  | .inc x n c p b => body (out.push s!"I {x.idx} {n} {b01 c} {b01 p}") b
  | .dec x n c p b => body (out.push s!"D {x.idx} {n} {b01 c} {b01 p}") b
  | .del x b => body (out.push s!"X {x.idx}") b
  | .case tid x t cs =>
    cs.foldl (init := out.push s!"C {nm tid} {x.idx} {ty t} {cs.size}") fun o alt =>
      match alt with
      | .ctor i b => body (o.push s!"A {ctorInfo i}") b
      | .default b => body (o.push "O") b
  | .ret x => out.push s!"R {arg x}"
  | .jmp j ys => out.push s!"G {j.idx} {args ys}"
  | .unreachable => out.push "Z"

def entry : ExternEntry → String
  | .adhoc b => s!"adhoc {nm b}"
  | .inline b p => s!"inline {nm b} {enc p}"
  | .standard b f => s!"standard {nm b} {enc f}"
  | .opaque => "opaque"

partial def stmts : FnBody → Nat
  | .vdecl _ _ _ b | .set _ _ _ b | .setTag _ _ b | .uset _ _ _ b | .sset _ _ _ _ _ b
  | .inc _ _ _ _ b | .dec _ _ _ _ b | .del _ b => 1 + stmts b
  | .jdecl _ _ v b => 1 + stmts v + stmts b
  | .case _ _ _ cs => cs.foldl (fun n a => n + stmts a.body) 1
  | _ => 1

/-- The names a body calls or reads (fap, pap). -/
partial def refs (acc : Array Name) : FnBody → Array Name
  | .vdecl _ _ e b =>
    let acc := match e with | .fap c _ | .pap c _ => acc.push c | _ => acc
    refs acc b
  | .jdecl _ _ v b => refs (refs acc v) b
  | .set _ _ _ b | .setTag _ _ b | .uset _ _ _ b | .sset _ _ _ _ _ b
  | .inc _ _ _ _ b | .dec _ _ _ _ b | .del _ b => refs acc b
  | .case _ _ _ cs => cs.foldl (fun a alt => refs a alt.body) acc
  | _ => acc

def declName : Decl → Name
  | .fdecl f .. => f
  | .extern f .. => f

/-- The source line of `n` or of the nearest prefix of `n` with declaration ranges. -/
partial def srcLine (env : Environment) (n : Name) : Nat :=
  match declRangeExt.find? (level := .server) env n <|> declRangeExt.find? env n with
  | some r => r.range.pos.line
  | none => if n.isAnonymous then 1000000000 else srcLine env n.getPrefix

def initFn? (env : Environment) (n : Name) : Option Name :=
  getBuiltinInitFnNameFor? env n <|> getInitFnNameFor? env n

/-- The module's declarations in a runnable order (see the header). A constant with an init
function (`[init]`, `[builtin_init]`) comes after that function and what it uses: its own body is
`unreachable`, its value the function's, which Lean compiles before it. -/
def order (env : Environment) (ds : Array Decl) : Array Decl := Id.run do
  let mut byName : Std.HashMap Name Decl := {}
  for d in ds do byName := byName.insert (declName d) d
  let roots := ds.qsort fun a b =>
    let la := srcLine env (declName a); let lb := srcLine env (declName b)
    la < lb || (la == lb && Name.quickLt (declName a) (declName b))
  let mut seen : NameSet := {}
  let mut out : Array Decl := #[]
  -- iterative post-order: (name, children pushed?)
  for r in roots do
    let mut stack : Array (Name × Bool) := #[(declName r, false)]
    while !stack.isEmpty do
      let (n, done) := stack.back!
      stack := stack.pop
      if done then
        out := out.push byName[n]!
      else if !seen.contains n then
        seen := seen.insert n
        stack := stack.push (n, true)
        let cs := match byName[n]! with
          | .fdecl _ _ _ b _ => refs #[] b
          | .extern .. => #[]
        let cs := match initFn? env n with | some f => cs.push f | none => cs
        for c in cs.reverse do
          if byName.contains c && !seen.contains c then stack := stack.push (c, false)
  return out

/-- A printable type in prefix form (`List Nat`, `Prod Nat String`), or none. -/
partial def tyDesc (e : Lean.Expr) : Option String :=
  match e.getAppFn, e.getAppArgs with
  | .const n _, #[] =>
    if [``Nat, ``Int, ``Bool, ``String, ``Char, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize,
        ``Float, ``Unit].contains n then some (toString n) else none
  | .const n _, #[a] =>
    if [``List, ``Array, ``Option, ``IO].contains n then (tyDesc a).map (s!"{n} " ++ ·) else none
  | .const ``Prod _, #[a, b] => do some s!"Prod {← tyDesc a} {← tyDesc b}"
  | _, _ => none

/-- `Y` record: the IR parameters' Lean types (`type` for an erased type argument) and the result. -/
partial def sigDesc (np : Nat) (e : Lean.Expr) (acc : Array String) : Option String :=
  match e with
  | .forallE _ d b bi =>
    if bi.isInstImplicit then none
    else if d.isSort && !bi.isExplicit then sigDesc np b (acc.push "type")
    else if b.hasLooseBVars then none
    else do sigDesc np b (acc.push (← tyDesc d))
  | _ => if acc.size == np then do some s!"{np} {String.intercalate " " (acc.toList ++ [← tyDesc e])}" else none

def initRecords (env : Environment) (kind : String) (attr : ParametricAttribute Name) (i : Nat)
    (keep : Name → Bool) : Array String :=
  let es := attr.ext.getModuleEntries env i
  let es := es ++ (attr.ext.getModuleIREntries env i).filter (!es.contains ·)
  es.filter (keep ·.1) |>.map fun (d, f) => s!"N {kind} {nm d} {if f.isAnonymous then "%" else nm f}"

/-- The records of one module: header, forward uses, declarations with their facts, init facts. -/
def moduleRecords (env : Environment) (mn : Name) (imps : Array Name) (ds : Array Decl)
    (inits : Array String) (consts : Array Name) : Array String := Id.run do
  let mut recs : Array String := #[s!"M {nm mn} {imps.size}" ++ String.join (imps.toList.map (" " ++ nm ·))]
  let mut np : Std.HashMap Name Nat := {}
  for d in ds do
    np := np.insert (declName d) (match d with | .fdecl _ xs .. | .extern _ xs .. => xs.size)
  let mut defined : NameSet := {}
  let mut fwd : NameSet := {}
  for d in ds do
    defined := defined.insert (declName d)
    if let .fdecl _ _ _ b _ := d then
      for c in refs #[] b do
        if np.contains c && !defined.contains c && !fwd.contains c then
          fwd := fwd.insert c; recs := recs.push s!"Q {nm c} {np[c]!}"
  for d in ds do
    match d with
    | .fdecl f xs t b _ => recs := body (recs.push s!"F {nm f} {ty t} {params xs}") b
    | .extern f xs t e =>
      recs := recs.push (s!"E {nm f} {ty t} {params xs} {e.entries.length}" ++
        String.join (e.entries.map (" " ++ entry ·)))
    let n := declName d
    if let some x := getExportNameFor? env n then recs := recs.push s!"X {nm n} {nm x}"
    if let some ci := env.find? n then
      if let some y := sigDesc (np[n]!) ci.type #[] then recs := recs.push s!"Y {nm n} {y}"
  recs := recs ++ inits
  for c in consts do
    if let some impl := Compiler.getImplementedBy? env c then recs := recs.push s!"B {nm c} {nm impl}"
  return recs

structure Totals where
  mods := 0
  fdecls := 0
  externs := 0
  nstmts := 0
  lines := 1
  biggest := 0
  biggestName := Name.anonymous

def Totals.add (t : Totals) (ds : Array Decl) (lines : Nat) : Totals := Id.run do
  let mut t := { t with mods := t.mods + 1, lines := t.lines + lines }
  for d in ds do
    match d with
    | .fdecl f _ _ b _ =>
      let k := stmts b
      t := { t with fdecls := t.fdecls + 1, nstmts := t.nstmts + k }
      if k > t.biggest then t := { t with biggest := k, biggestName := f }
    | .extern .. => t := { t with externs := t.externs + 1 }
  return t

/-- The imported declarations `start` reaches, by module index. -/
def closure (env : Environment) (start : Array Name) : Std.HashMap Nat (Array Decl) := Id.run do
  let mut seen : NameSet := {}
  let mut todo := start
  let mut out : Std.HashMap Nat (Array Decl) := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some i := env.getModuleIdxFor? n then
      if let some d := findEnvDecl env n then
        out := out.insert i ((out.getD i #[]).push d)
        if let .fdecl _ _ _ b _ := d then todo := todo ++ refs #[] b
      if let some f := initFn? env n then todo := todo.push f
  return out

def header (h : IO.FS.Handle) (what : String) : IO Unit :=
  h.putStrLn s!"lfseed 1 {enc Lean.versionString} {enc Lean.githash} {enc what}"

def report (what : String) (t : Totals) (clashes : Nat) (t0 t1 t2 : Nat) : IO UInt32 := do
  IO.eprintln s!"dump_ir: {what}: modules {t.mods}, fdecl {t.fdecls}, extern {t.externs}, statements {t.nstmts}, lines {t.lines + 1}"
  IO.eprintln s!"dump_ir: largest body {t.biggest} statements ({t.biggestName}); name clashes {clashes}"
  IO.eprintln s!"dump_ir: import {t1 - t0} ms, dump {t2 - t1} ms"
  return if clashes == 0 then 0 else 1

/-- Distinct declarations whose names print the same (the seed's names must be unique). -/
def clashCount (dss : Array (Array Decl)) : Nat := Id.run do
  let mut names : Std.HashMap String Name := {}
  let mut clashes := 0
  for ds in dss do
    for d in ds do
      let s := toString (declName d)
      match names[s]? with
      | some other => if other != declName d then clashes := clashes + 1
      | none => names := names.insert s (declName d)
  return clashes

def dumpRoots (out : String) (roots : List String) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let rootNames := roots.map String.toName
  let env ← importModules (rootNames.toArray.map ({ module := · })) {}
  let t1 ← IO.monoMsNow
  let h ← IO.FS.Handle.mk out .write
  header h (String.intercalate "," roots)
  let mut t : Totals := {}
  let mut all : Array (Array Decl) := #[]
  for h' : i in [:env.header.moduleNames.size] do
    let mn := env.header.moduleNames[i]
    unless rootNames.any (·.isPrefixOf mn) do continue
    let ir := declMapExt.getModuleIREntries env i
    let ds := order env (if ir.isEmpty then declMapExt.getModuleEntries env i else ir)
    let inits := initRecords env "init" regularInitAttr i (fun _ => true) ++
      initRecords env "builtin" builtinInitAttr i (fun _ => true)
    let imps := env.header.moduleData[i]!.imports.map (·.module)
    let recs := moduleRecords env mn imps ds inits env.header.moduleData[i]!.constNames
    t := t.add ds recs.size
    all := all.push ds
    h.putStrLn (String.intercalate "\n" recs.toList)
  h.putStrLn s!"end {t.mods} {t.fdecls} {t.externs}"
  h.flush
  report (toString roots) t (clashCount all) t0 t1 (← IO.monoMsNow)

def dumpFile (out file : String) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let input ← IO.FS.readFile file
  let some env ← Elab.runFrontend input {} file `Main
    | IO.eprintln s!"dump_ir: {file} did not elaborate"; return 1
  let t1 ← IO.monoMsNow
  let own := (declMapExt.getEntries env).toArray.reverse
  let deps := closure env (own.foldl (fun acc d => match d with
    | .fdecl _ _ _ b _ => refs acc b | _ => acc) #[])
  let h ← IO.FS.Handle.mk out .write
  header h file
  let mut t : Totals := {}
  let mut all : Array (Array Decl) := #[]
  for h' : i in [:env.header.moduleNames.size] do
    let some ds := deps[i]? | continue
    let ds := order env ds
    let keep := fun n => ds.any (declName · == n)
    let inits := initRecords env "init" regularInitAttr i keep ++
      initRecords env "builtin" builtinInitAttr i keep
    let recs := moduleRecords env env.header.moduleNames[i] #[] ds inits #[]
    t := t.add ds recs.size
    all := all.push ds
    h.putStrLn (String.intercalate "\n" recs.toList)
  let inits := own.filterMap fun d => (initFn? env (declName d)).map fun f => s!"N init {nm (declName d)} {nm f}"
  let recs := moduleRecords env `Main #[] own inits #[]
  t := t.add own recs.size
  all := all.push own
  h.putStrLn (String.intercalate "\n" recs.toList)
  h.putStrLn s!"end {t.mods} {t.fdecls} {t.externs}"
  h.flush
  report file t (clashCount all) t0 t1 (← IO.monoMsNow)

unsafe def main (argv : List String) : IO UInt32 := do
  initSearchPath (← findSysroot (← IO.appPath).toString)
  match argv with
  | [out, "--file", file] => enableInitializersExecution; dumpFile out file
  | out :: roots@(_ :: _) => dumpRoots out roots
  | _ => IO.eprintln "usage: lean --run scripts/dump_ir.lean OUT ROOT... | OUT --file FILE.lean"; return 4
