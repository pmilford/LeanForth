import Lean
import LeanExport.Basic
/-! Lean's relaxed mode (ADR 0023): declarations given to pinned Lean's kernel
(`Kernel.Environment.addDecl`), each case a list of them from the same base, with the
kernel's verdict on each and the case as the export LeanForth reads: lean4export's lines,
written by the toolchain's own exporter, but for the case's own declarations, which carry
LeanForth's `group` mark (alone, more, last) as LeanForth's writers put it.
tests/core/relaxed.py runs this and compares it with the committed files.
Test-only. -/
open Lean

private def nm (s : String) : Name := s.toName
private def c (s : String) (us : List Level := []) : Expr := .const (nm s) us
private def N : Expr := c "Nat"
private def F : Expr := c "False"
private def T : Expr := c "True"
private def lit (n : Nat) : Expr := .lit (.natVal n)
private def pi (a b : Expr) : Expr := .forallE `x a b .default
private def lam (a b : Expr) : Expr := .lam `x a b .default
private def v (i : Nat) : Expr := .bvar i
private def ap (f : Expr) (as : List Expr) : Expr := as.foldl .app f

private abbrev S := DefinitionSafety
private def dv (s : String) (t e : Expr) (sf : S) (ps : List Name := []) : DefinitionVal :=
  { name := nm s, levelParams := ps, type := t, value := e, hints := .opaque, safety := sf,
    all := [nm s] }
private def U (s : String) (t e : Expr) (sf : S := .unsafe) (ps : List Name := []) : Declaration :=
  .defnDecl (dv s t e sf ps)
private def D (s : String) (t e : Expr) : Declaration := U s t e .safe
private def P (s : String) (t e : Expr) (ps : List Name := []) : DefinitionVal := dv s t e .partial ps
private def M (l : List DefinitionVal) : Declaration := .mutualDefnDecl l
private def thm (s : String) (t e : Expr) : Declaration :=
  .thmDecl { name := nm s, levelParams := [], type := t, value := e, all := [nm s] }
private def opq (s : String) (t e : Expr) (un : Bool) : Declaration :=
  .opaqueDecl { name := nm s, levelParams := [], type := t, value := e, isUnsafe := un, all := [nm s] }
private def ax (s : String) (t : Expr) (un : Bool) : Declaration :=
  .axiomDecl { name := nm s, levelParams := [], type := t, isUnsafe := un }
/-- `inductive K : Type | mk`, whose file leaves out the recursor Lean generates. -/
private def K : Declaration :=
  .inductDecl [] 0 [{ name := `K, type := .sort 1, ctors := [{ name := `K.mk, type := c "K" }] }] false

/-- A safe inductive type of one constructor `mk`, no parameters; its recursor left out of the file. -/
private def I1 (s : String) (t ct : Expr) : Declaration :=
  .inductDecl [] 0 [{ name := nm s, type := t, ctors := [{ name := nm s ++ `mk, type := ct }] }] false

/-- An unsafe block, no universe parameters (ADR 0023, Amendment 1): types with their constructors. -/
private def UB (np : Nat) (ts : List (String × Expr × List (String × Expr))) : Declaration :=
  .inductDecl [] np (ts.map fun (s, t, cs) => { name := nm s, type := t, ctors := cs.map fun (x, ct) =>
    { name := nm s ++ nm x, type := ct } }) true
/-- `unsafe inductive s : Type | mk : field → s`. -/
private def US (s : String) (field : Expr) : Declaration := UB 0 [(s, .sort 1, [("mk", pi field (c s))])]
/-- A type that whnf refuses to evaluate: a match on 1 ^ 4294967296, on 1 <<< 4294967296. -/
private def big (f : String) : Expr := ap (c "Nat.rec" [.succ (.succ .zero)])
  [lam N (.sort 1), N, lam N (lam (.sort 1) N), ap (c f) [lit 1, lit 4294967296]]
private def list (t : Expr) : Expr := .app (c "List" [.zero]) t

private def u1 : Level := .succ .zero
private def lu : Level := .param `u
private def pair : Expr := ap (c "Prod" [.zero, .zero]) [N, N]
private def eqs (t a b : Expr) : Expr := ap (c "Eq" [u1]) [t, a, b]
private def refl (t a : Expr) : Expr := ap (c "Eq.refl" [u1]) [t, a]
/-- `(fun _ : True => True.intro) e` with `e` of type False behind a binder reduction drops. -/
private def dropped (e : Expr) : Expr := .app (lam F (c "True.intro")) e

private def cases : List (String × List Declaration) := [
  ("unsafe-self", [U "u" F (c "u"), thm "t" F (c "u"), D "s" F (c "u"), opq "o" F (c "u") false]),
  ("unsafe-chain", [U "u" F (c "u"), U "v" F (c "u"), U "w" (pi N F) (lam N (c "v")),
    thm "t" F (.app (c "w") (lit 0)), thm "t2" F (c "v")]),
  ("unsafe-dropped", [U "u" F (c "u"), thm "t" T (dropped (c "u")),
    thm "l" T (.letE `x F (c "u") (c "True.intro") false),
    D "ty" (.app (lam F N) (c "u")) (lit 0), thm "ok" T (c "True.intro")]),
  ("unsafe-type", [U "A" (.sort 1) N, D "s" (c "A") (lit 0), thm "t" (eqs (c "A") (lit 0) (lit 0)) (refl N (lit 0)),
    ax "x" (c "A") false, ax "y" (c "A") true, U "b" (c "A") (lit 0), U "g" N (c "y"),
    D "h" N (c "y"), opq "o" (c "A") (lit 0) true]),
  ("unsafe-wrong", [U "w" F (lit 0), D "w" N (lit 1), U "x" (lit 0) (lit 0), U "y" N (.app (lit 0) (lit 0)),
    M [P "p" F (lit 0)], U "q" F (lit 0) .partial, opq "o" F (lit 0) true, ax "z" (lit 0) true]),
  ("partial-lone", [U "p" N (c "p") .partial, U "q" N (lit 0) .partial, D "s" N (c "q"),
    M [P "r" N (c "q")], U "z" N (c "r") .partial, U "k" N (c "r")]),
  ("partial-group", [M [P "p" F (c "p")], D "s" F (c "p"), thm "t" F (c "p"),
    thm "d" T (dropped (c "p")), ax "x" (eqs N (lit 0) (lit 0)) true, opq "o" F (c "p") true]),
  ("partial-two", [M [P "even" (pi N N) (lam N (.app (c "odd") (v 0))),
      P "odd" (pi N N) (lam N (.app (c "even") (v 0)))],
    M [P "third" N (.app (c "even") (lit 3))], D "s" N (.app (c "odd") (lit 3))]),
  ("partial-unsafe", [U "u" N (c "u"), M [P "p" N (c "u")], M [P "q" (.app (lam N N) (c "u")) (lit 0)],
    M [dv "a" N (c "b") .unsafe, dv "b" N (c "u") .unsafe], M [P "r" N (c "a")]]),
  ("opaque", [U "u" N (c "u"), opq "o" N (c "u") true, opq "k" N (lit 0) true, D "s" N (c "k"),
    U "v" N (c "k"), M [P "p" N (c "p")], opq "l" N (c "p") true, opq "m" N (c "m") true, M [P "q" N (c "k")]]),
  ("group-safe", [M [dv "a" N (lit 0) .safe], D "a" N (lit 0)]),
  ("group-mixed", [M [P "a" N (c "a"), dv "b" N (c "a") .unsafe], M [P "a" N (c "a"), dv "b" N (lit 0) .safe],
    M [dv "a" N (c "a") .unsafe, P "b" N (c "a")], D "b" N (lit 0)]),
  ("group-params", [M [P "a" N (c "a"), P "b" N (lit 0) [`u]], M [P "a" N (lit 0) [`u, `w], P "b" N (lit 0) [`w, `u]],
    M [P "a" N (lit 0) [`u, `u]], M [P "a" (.sort lu) (.const `b [lu]) [`u], P "b" (.sort lu) (.const `a [lu]) [`u]],
    M [P "d" (.sort (.succ (.succ lu))) (.sort (.succ lu)) [`u],
       P "e" (.sort (.succ (.succ lu))) (.app (lam (.const `d [lu]) (.sort (.succ lu))) (.sort lu)) [`u]]]),
  ("group-twice", [M [P "a" N (c "a"), P "a" F (c "a")], M [P "a" N (c "b"), P "b" N (c "a"), P "a" N (c "a")]]),
  ("group-header", [M [P "a" (.sort 1) N, P "b" (c "a") (lit 0)], M [P "a" (c "a") (lit 0)], U "e" (c "e") (lit 0)]),
  ("group-unfolds", [M [P "a" (.sort 1) N, P "b" N (.app (lam (c "a") (v 0)) (lit 0))],
    M [P "e" (.sort 1) N, P "f" N (.app (lam (c "e") (v 0)) (c "True.intro"))],
    U "g" (.sort 1) (.app (lam (.sort 1) N) (c "g"))]),
  ("group-levels", [M [P "a" (.sort (.succ lu)) (.const `a [lu]) [`u], P "b" (.sort u1) (.const `a [.zero, .zero]) [`u]],
    M [P "a" (.sort (.succ lu)) (.const `a [.param `w]) [`u]],
    M [P "a" (.sort (.succ lu)) (.const `a [lu]) [`u]], U "s" (.sort u1) (.const `a [.zero])]),
  -- A comparison inside a member that reaches structure eta and projections through another.
  ("group-eta", [M [P "Q" (.sort 1) pair,
      P "f" (pi pair N) (lam (c "Q") (.app
        (lam (eqs (c "Q") (v 0) (ap (c "Prod.mk" [.zero, .zero]) [N, N, .proj `Prod 0 (v 0), .proj `Prod 1 (v 0)])) (lit 0))
        (refl (c "Q") (v 0))))],
    M [P "Q2" (.sort 1) (pi N N),
      P "f2" (pi (pi N N) N) (lam (c "Q2") (.proj `Prod 0 (v 0)))]]),
  ("taken", [U "u" N (c "u"), D "u" N (lit 0), U "u" N (lit 0), M [P "a" N (c "u"), P "u" N (lit 0)],
    thm "a" T (c "True.intro"), M [P "b" N (lit 0), P "a" N (lit 0)], ax "u" N false, opq "u" N (lit 0) false]),
  ("refused-frees", [M [P "a" N (c "b"), P "b" F (lit 0)], D "a" N (lit 0), M [P "b" N (c "a")], D "k" N (c "b")]),
  ("taken-safe", [D "u" N (lit 0), U "u" N (c "u"), M [P "a" N (c "u"), P "b" N (c "a")], D "a" N (lit 0)]),
  ("generated-taken", [U "K.rec" N (lit 0), K, D "s" (.sort 1) (c "K")]),
  ("generated-free", [K, U "K.rec" N (lit 0), D "s" (.sort 1) (c "K")]),
  ("mode-back", [U "u" N (c "u"), M [P "p" N (c "p")], U "r" N (.app (lam N (c "p")) (c "u")), D "s" N (lit 0),
    thm "t" (eqs N (c "s") (lit 0)) (refl N (lit 0)), U "x" N (.app (lam (eqs N (c "s") (lit 0)) (c "u")) (c "t"))]),
  -- A safe inductive type that rests on a relaxed declaration: by its own type, an index's type
  -- and value, a field, a constructor's index; E is right.
  ("block-uses", [U "u" (.sort 2) (.sort 1), U "g" (.sort 1) N, U "i" N (lit 0), M [P "p" (.sort 1) (c "p")],
    M [P "pt" (.sort 2) (.sort 1)],
    I1 "A" (c "u") (c "A"), I1 "A2" (c "pt") (c "A2"), I1 "B" (pi (c "g") (.sort 1)) (.app (c "B") (lit 0)),
    I1 "C" (pi N (.sort 1)) (.app (c "C") (.app (lam (c "g") (v 0)) (lit 0))),
    I1 "C2" (pi N (.sort 1)) (.app (c "C2") (c "i")),
    I1 "D" (.sort 1) (pi (c "p") (c "D")), I1 "D2" (.sort 1) (pi (c "g") (c "D2")),
    I1 "E" (.sort 1) (pi N (c "E"))]),
  -- Unsafe inductive blocks, their recursors with them: no positivity, and every other rule. The
  -- safe declarations after each use its type, constructor, recursor and projection.
  ("ind-negative", [US "S" (pi (c "S") N), D "s1" (.sort 1) (c "S"), D "s2" (pi (pi (c "S") N) (c "S")) (c "S.mk"),
    thm "s3" T (.app (lam (pi (pi (c "S") N) (c "S")) (c "True.intro")) (c "S.mk")),
    D "s4" (.sort 1) (.app (lam (.sort 2) N) (.app (c "S.rec" [u1]) (lam (c "S") N))),
    ax "s5" (pi (c "S") (.sort .zero)) false, opq "s6" (.sort 1) (c "S") false,
    M [P "s7" (.sort 1) (c "S")], I1 "Q" (.sort 1) (pi (c "S") (c "Q")),
    I1 "Q2" (.sort 1) (pi (list (c "S")) (c "Q2")), US "R" (c "S"), U "x" (pi (c "S") (pi (c "S") N)) (lam (c "S") (.proj `S 0 (v 0))),
    U "y" (pi (pi (c "S") N) T) (lam (pi (c "S") N) (.app (lam (eqs (pi (c "S") N) (.proj `S 0 (.app (c "S.mk") (v 0))) (v 0)) (c "True.intro"))
      (refl (pi (c "S") N) (v 0)))),
    D "S" N (lit 0), D "S.mk" N (lit 0), D "S.rec" N (lit 0), D "ok" N (lit 0)]),
  ("ind-fields", [US "A" (pi (c "A") (c "A")), US "B" (pi (pi (c "B") (c "B")) (c "B")),
    UB 0 [("V", pi (.sort 1) (.sort 1), [("mk", pi (.app (c "V") (pi (.app (c "V") N) N)) (.app (c "V") N))])],
    UB 0 [("V1", pi (.sort 1) (.sort 1), [("mk", pi (.app (c "V1") N) (.app (c "V1") N))])],
    UB 1 [("H", pi (pi (.sort 1) (.sort 1)) (.sort 1), [("mk", pi (pi (.sort 1) (.sort 1))
      (pi (.app (v 0) (.app (c "H") (v 0))) (.app (c "H") (v 1))))])],
    UB 0 [("M1", .sort 1, [("mk", pi (pi (c "M2") (c "M1")) (c "M1"))]), ("M2", .sort 1, [("mk", pi (pi (c "M1") N) (c "M2"))])],
    UB 0 [("K", .sort .zero, [("mk", c "K")])], UB 0 [("E", .sort 1, [])]]),
  ("ind-nested", [US "S" (pi (list (c "S")) N), US "S1" (pi (pi (list (c "S1")) N) N), US "S2" (list (pi (list (c "S2")) N)),
    UB 1 [("J", pi (.sort 1) (.sort 1), [("mk", pi (.sort 1) (pi (pi (.app (c "J") (v 0)) (v 1)) (.app (c "J") (v 1))))])],
    US "K" (.app (c "J") (c "K")), I1 "Q" (.sort 1) (pi (.app (c "J") (c "Q")) (c "Q")),
    ax "S2.rec_1" N false, ax "S2.rec_2" N false, ax "S2.rec_3" N false,
    D "s" (.sort 1) (.app (lam (.sort 2) N) (.app (.app (c "S.rec_1" [u1]) (lam (c "S") N)) (lam (list (c "S")) N)))]),
  ("ind-refused", [UB 0 [("V", pi (.sort 1) (.sort 1), [("mk", .app (c "V") (.app (c "V") N))])],
    UB 0 [("B", .sort 1, [("mk", pi (.sort 1) (c "B"))])],
    UB 1 [("P", pi (.sort 1) (.sort 1), [("mk", pi (.sort 1) (pi (.app (c "P") N) (.app (c "P") (v 1))))])],
    UB 0 [("W", .sort 1, [("a", c "W"), ("a", c "W")])], UB 0 [("W", .sort 1, [("a", N)])],
    US "W" (.app N N), D "k" N (lit 0), US "k" N, D "V" N (lit 0), US "V" N]),
  -- Lean reduces every field's type to its end; what it refuses to evaluate refuses the block.
  ("ind-reduces", [US "D1" (big "Nat.pow"), US "D2" (big "Nat.shiftLeft"), US "D3" (pi N (big "Nat.pow")),
    US "D4" (pi N (pi N (big "Nat.shiftLeft"))), US "D5" (pi (big "Nat.pow") N),
    UB 0 [("D6", .sort 1, [("mk", pi (c "D6") (pi (big "Nat.pow") (c "D6")))])],
    U "T" (.sort 1) (big "Nat.pow"), US "D7" (c "T"), US "D8" N]),
  -- An empty environment whose Eq is unsafe: Lean's quotients need the inductive type.
  ("quot-eq", [U "Eq" (.sort 1) (.sort .zero), .quotDecl]),
  -- An empty environment: Nat is the case's own, unsafe; literals are of that name.
  ("builtin-name", [U "Nat" (.sort 1) (.sort .zero), D "x" N (lit 0), U "y" N (lit 0),
    U "Nat.add" (pi N (pi N N)) (lam N (lam N (v 0))), U "z" N (ap (c "Nat.add") [lit 1, lit 2]),
    D "s" (.sort 1) (.sort .zero)]),
  -- Not given to Lean: comparing p with 0 unfolds p := p for ever.
  ("endless", [M [P "p" N (c "p"), P "q" N (.app (lam (eqs N (c "p") (lit 0)) (lit 0)) (refl N (c "p")))],
    D "p" N (lit 0)])
]

private def emptyBase : List String := ["builtin-name", "quot-eq"]
private def unasked : List String := ["endless"]

private def one (msg : String) : String := ((msg.splitOn "\n").headD "")

/-- A name's index in the file, written first if new (`LeanExport.dumpName` is private). -/
private partial def nameIdx (n : Name) : LeanExport.M Nat := do
  if let some i := (← get).visitedNames[n]? then return i
  let (key, val, pre) := match n with
    | .str p s => ("str", Json.str s, p)
    | .num p i => ("i", toJson i, p)
    | .anonymous => ("", .null, .anonymous)
  let p ← nameIdx pre
  let i := (← get).visitedNames.size
  IO.println (Json.mkObj [("in", toJson i),
    (if key == "str" then "str" else "num", .mkObj [("pre", toJson p), (key, val)])]).compress
  modify fun st => { st with visitedNames := st.visitedNames.insert n i }
  return i
private def nameIdxs (ns : List Name) : LeanExport.M Json := return toJson (← ns.mapM nameIdx)

private unsafe def writeVal (key : String) (n : Name) (ps : List Name) (t : Expr) (rest : List (String × Json)) :
    LeanExport.M Unit := do
  let n' ← nameIdx n
  let ps' ← nameIdxs ps
  let t' ← LeanExport.dumpExpr t
  IO.println (Json.mkObj [(key, .mkObj ([("name", toJson n'), ("levelParams", ps'), ("type", toJson t')] ++ rest))]).compress

private unsafe def writeDefn (d : DefinitionVal) (group : Option String) : LeanExport.M Unit := do
  let e ← LeanExport.dumpExpr d.value
  let g := match group with | some g => [("group", Json.str g)] | none => []
  writeVal "def" d.name d.levelParams d.type ([("value", toJson e), ("hints", "opaque"),
    ("safety", match d.safety with | .safe => "safe" | .unsafe => "unsafe" | .partial => "partial"),
    ("all", ← nameIdxs [d.name])] ++ g)

/-- The recursors that Lean's kernel made of a block. -/
private def recs (e : Kernel.Environment) (ts : List InductiveType) : List RecursorVal :=
  let extra := (List.range 9).filterMap fun i => ts.head?.map fun t => Name.str t.name s!"rec_{i + 1}"
  ((ts.map fun t => Name.str t.name "rec") ++ extra).filterMap fun n => match e.find? n with
    | some (.recInfo r) => some r | _ => none

/-- An unsafe block as lean4export writes one, with the mark: the constants of the environment e
that has it, or, when Lean refused it, the declaration's own without recursors. -/
private unsafe def writeUnsafe (e : Kernel.Environment) (ok : Bool) (np : Nat) (ts : List InductiveType) :
    LeanExport.M Unit := do
  let all ← nameIdxs (ts.map (·.name))
  let mut types := #[]
  let mut ctors := #[]
  let mut rs := #[]
  for t in ts do
    let known := if ok then match e.find? t.name with | some (.inductInfo v) => some v | _ => none else none
    types := types.push <| Json.mkObj [("name", toJson (← nameIdx t.name)), ("levelParams", .arr #[]),
      ("type", toJson (← LeanExport.dumpExpr t.type)), ("numParams", toJson np),
      ("numIndices", toJson (t.type.getForallBinderNames.length - np)), ("all", all),
      ("ctors", ← nameIdxs (t.ctors.map (·.name))), ("numNested", toJson ((known.map (·.numNested)).getD 0)),
      ("isRec", .bool ((known.map (·.isRec)).getD false)), ("isUnsafe", true),
      ("isReflexive", .bool ((known.map (·.isReflexive)).getD false))]
    for (x, i) in t.ctors.zipIdx do
      ctors := ctors.push <| Json.mkObj [("name", toJson (← nameIdx x.name)), ("levelParams", .arr #[]),
        ("type", toJson (← LeanExport.dumpExpr x.type)), ("induct", toJson (← nameIdx t.name)), ("cidx", toJson i),
        ("numParams", toJson np), ("numFields", toJson (x.type.getForallBinderNames.length - np)), ("isUnsafe", true)]
  for r in if ok then recs e ts else [] do
    let mut rules := #[]
    for x in r.rules do
      rules := rules.push <| Json.mkObj [("ctor", toJson (← nameIdx x.ctor)), ("nfields", toJson x.nfields),
        ("rhs", toJson (← LeanExport.dumpExpr x.rhs))]
    rs := rs.push <| Json.mkObj [("name", toJson (← nameIdx r.name)), ("levelParams", ← nameIdxs r.levelParams),
      ("type", toJson (← LeanExport.dumpExpr r.type)), ("all", all), ("numParams", toJson r.numParams),
      ("numIndices", toJson r.numIndices), ("numMotives", toJson r.numMotives), ("numMinors", toJson r.numMinors),
      ("rules", .arr rules), ("k", .bool r.k), ("isUnsafe", .bool r.isUnsafe)]
  IO.println (Json.mkObj [("inductive", .mkObj [("types", .arr types), ("ctors", .arr ctors), ("recs", .arr rs),
    ("group", "alone")])]).compress

private def alone (un : Bool) : List (String × Json) := if un then [("group", "alone")] else []

private unsafe def write (full : Environment) (after : Kernel.Environment) (ok : Bool) : Declaration → LeanExport.M Unit
  | .defnDecl d => writeDefn d (if d.safety == .safe then none else some "alone")
  | .mutualDefnDecl l => do
    for (d, i) in l.zipIdx do writeDefn d (some (if i + 1 == l.length then "last" else "more"))
  | .thmDecl d => do
    let e ← LeanExport.dumpExpr d.value
    writeVal "thm" d.name d.levelParams d.type [("value", toJson e), ("all", ← nameIdxs [d.name])]
  | .opaqueDecl d => do
    let e ← LeanExport.dumpExpr d.value
    writeVal "opaque" d.name d.levelParams d.type ([("value", toJson e), ("isUnsafe", d.isUnsafe),
      ("all", ← nameIdxs [d.name])] ++ alone d.isUnsafe)
  | .axiomDecl d => writeVal "axiom" d.name d.levelParams d.type ([("isUnsafe", .bool d.isUnsafe)] ++ alone d.isUnsafe)
  | .inductDecl _ np ts true => writeUnsafe after ok np ts
  | .inductDecl _ _ [{ name, type, ctors := [ctor] }] _ => do
    let k ← nameIdx name
    let mk ← nameIdx ctor.name
    let s ← LeanExport.dumpExpr type
    let t ← LeanExport.dumpExpr ctor.type
    IO.println (Json.mkObj [("inductive", .mkObj [("types", .arr #[.mkObj [("name", toJson k), ("levelParams", .arr #[]),
      ("type", toJson s), ("numParams", 0), ("numIndices", toJson type.getForallBinderNames.length), ("all", toJson [k]),
      ("ctors", toJson [mk]), ("numNested", 0), ("isRec", false), ("isUnsafe", false), ("isReflexive", false)]]),
      ("ctors", .arr #[.mkObj [("name", toJson mk), ("levelParams", .arr #[]), ("type", toJson t),
        ("induct", toJson k), ("cidx", 0), ("numParams", 0),
        ("numFields", toJson ctor.type.getForallBinderNames.length), ("isUnsafe", false)]]),
      ("recs", .arr #[])])]).compress
  | .quotDecl => do
    for (n, kind) in [(`Quot, "type"), (`Quot.mk, "ctor"), (`Quot.lift, "lift"), (`Quot.ind, "ind")] do
      if let some q := full.find? n then
        writeVal "quot" n q.levelParams q.type [("kind", kind)]
  | _ => throw (IO.userError "no writer for this declaration")

private def exprs : Declaration → List Expr
  | .defnDecl d => [d.type, d.value]
  | .mutualDefnDecl l => l.flatMap fun d => [d.type, d.value]
  | .thmDecl d => [d.type, d.value]
  | .opaqueDecl d => [d.type, d.value]
  | .axiomDecl d => [d.type]
  | .inductDecl _ _ ts _ => ts.flatMap fun t => t.type :: t.ctors.map (·.type)
  | _ => []

private def names : Declaration → List Name
  | .mutualDefnDecl l => l.map (·.name)
  | .inductDecl _ _ ts _ => ts.map (·.name) ++ ts.flatMap (·.ctors.map (·.name))
  | d => d.getNames

/-- What Lean's kernel says of each declaration, the ones before it added: a refusal's text, and
the environment after it. -/
private def judged (env : Kernel.Environment) : List Declaration → MetaM (List (Option String × Kernel.Environment))
  | [] => return []
  | d :: ds => do
    let (said, env) ← match env.addDecl {} d with
      | .ok e => pure (none, e)
      | .error x => pure (some (one (← (x.toMessageData {}).toString)), env)
    return (said, env) :: (← judged env ds)

run_meta do
  let full ← getEnv
  for (id, ds) in cases do
    let base ← if emptyBase.contains id then mkEmptyEnvironment else getEnv
    IO.println s!"case\t{id}"
    let verdicts ← if unasked.contains id then pure (ds.map fun _ => (none, base.toKernelEnv)) else judged base.toKernelEnv ds
    let namesOf := fun (d : Declaration) (said : Option String) (e : Kernel.Environment) => names d ++ match d with
      | .inductDecl _ _ ts true => if said.isNone then (recs e ts).map (·.name) else []
      | _ => []
    let act : LeanExport.M Unit := do
      LeanExport.initState base
      LeanExport.dumpMetadata
      let own := (ds.zip verdicts).flatMap fun (d, said, e) => namesOf d said e
      for d in ds do
        for e in exprs d do
          for n in e.getUsedConstants do
            if !own.contains n then LeanExport.dumpConstant n
      if ds.any fun d => (exprs d).any fun e => (e.find? (·.isLit)).isSome then
        if !own.contains ``Nat then LeanExport.dumpConstant ``Nat
      for (d, said, e) in ds.zip verdicts do unsafe write full e said.isNone d
    LeanExport.M.run base act
    for (d, said, e) in ds.zip verdicts do
      let own := " ".intercalate ((namesOf d said e).map (·.toString false))
      if unasked.contains id then IO.println s!"lean\t{own}\tunasked\t"
      else match said with
      | none => IO.println s!"lean\t{own}\tok\t"
      | some x => IO.println s!"lean\t{own}\tno\t{x}"
