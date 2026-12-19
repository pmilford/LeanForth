/-
Lean's own pure functions run by bin/leanforth run on the seeds of Init, Std and Lean (part P3a
of the translation route): each group below is a list of labelled calls, and `GROUP k lo hi` gives
the results of calls lo .. hi-1 as one String, a line `LABEL: RESULT` each (a newline inside a
result written as ⏎). tests/il/lean-calls.py compares each line with pinned Lean's `#eval` of the
same call, made into tests/il/fixtures/lean-calls.expected with the program's own seed
(lean-calls.seed, `scripts/dump_ir.lean OUT --file tests/il/LeanCalls.lean --own`) by
scripts/il_fixtures.py. The argument k (0 in the runs) enters every call, so that no call is a
closed term, which Lean's compiler would extract and compute at its first use (lean_obj_once),
not in the call.
-/
import Lean
open Lean

/-- Calls lo .. hi-1 of a group, a line each. -/
def runCalls (es : List (String × (Nat → String))) (k lo hi : Nat) : String :=
  "\n".intercalate (((es.drop lo).take (hi - lo)).map fun (l, f) =>
    l ++ ": " ++ (f k).replace "\n" "⏎")

def nm (k : Nat) (s : String) : Name := s!"{s}{if k = 0 then "" else toString k}".toName

def nameCalls : List (String × (Nat → String)) := [
  ("toString", fun k => toString (nm k "Lean.Meta.whnf")),
  ("toString num", fun k => toString (Name.mkNum (nm k "x") (k + 3))),
  ("toString escaped", fun k => toString (Name.mkStr (nm k "a") "b c")),
  ("toString unescaped", fun k => (Name.mkStr (nm k "a") "b c").toString (escape := false)),
  ("toString anonymous", fun k => toString (Name.anonymous.appendIndexAfter k)),
  ("append", fun k => toString (nm k "a.b" ++ nm k "c.d")),
  ("append num", fun k => toString (Name.mkNum (nm k "a") 1 ++ nm k "c")),
  ("appendAfter", fun k => toString ((nm k "foo").appendAfter "_aux")),
  ("appendIndexAfter", fun k => toString ((nm k "foo").appendIndexAfter (k + 7))),
  ("appendBefore", fun k => toString ((nm k "A.foo").appendBefore "pre_")),
  ("components", fun k => toString (nm k "Lean.Elab.Term").components),
  ("componentsRev", fun k => toString (nm k "Lean.Elab.Term").componentsRev),
  ("getPrefix", fun k => toString (nm k "Lean.Elab.Term").getPrefix),
  ("getRoot", fun k => toString (nm k "Lean.Elab.Term").getRoot),
  ("getNumParts", fun k => toString (nm k "Lean.Elab.Term").getNumParts),
  ("isPrefixOf", fun k => toString ((nm k "Lean.Elab").isPrefixOf (nm k "Lean.Elab.Term"))),
  ("isPrefixOf no", fun k => toString ((nm k "Lean.Meta").isPrefixOf (nm k "Lean.Elab.Term"))),
  ("isSuffixOf", fun k => toString ((nm k "Elab.Term").isSuffixOf (nm k "Lean.Elab.Term"))),
  ("quickLt", fun k => toString (Name.quickLt (nm k "a.b") (nm k "a.c"))),
  ("quickLt rev", fun k => toString (Name.quickLt (nm k "a.c") (nm k "a.b"))),
  ("quickLt short", fun k => toString (Name.quickLt (nm k "z") (nm k "a.b"))),
  ("lt", fun k => toString (Name.lt (nm k "a.b") (nm k "a.c"))),
  ("cmp", fun k => toString (repr (Name.cmp (nm k "b") (nm k "a")))),
  ("quickCmp", fun k => toString (repr (Name.quickCmp (nm k "b") (nm k "a.b")))),
  ("beq", fun k => toString (nm k "a.b" == Name.mkStr (nm k "a") "b")),
  ("hash", fun k => toString (hash (nm k "Lean.Expr"))),
  ("hash num", fun k => toString (hash (Name.mkNum (nm k "x") 12))),
  ("isAnonymous", fun k => toString (nm k "").isAnonymous),
  ("isAtomic", fun k => toString (nm k "foo").isAtomic),
  ("isInternal", fun k => toString (nm k "foo._private").isInternal),
  ("hasMacroScopes", fun k => toString (nm k "foo").hasMacroScopes),
  ("eraseMacroScopes", fun k => toString (addMacroScope `Main (nm k "x") 5).eraseMacroScopes),
  ("addMacroScope", fun k => toString (addMacroScope `Main (nm k "x") (k + 5))),
  ("replacePrefix", fun k => toString ((nm k "A.B.c").replacePrefix (nm k "A.B") (nm k "X"))),
  ("updatePrefix", fun k => toString ((nm k "A.B.c").updatePrefix (nm k "Y"))),
  ("capitalize", fun k => toString (nm k "a.foo").capitalize),
  ("toName dotted", fun k => toString s!"Nat.add{k}.comm".toName),
  ("mkSimple", fun k => toString (Name.mkSimple s!"x{k}")),
  ("isNum", fun k => toString (Name.mkNum (nm k "x") 2).isNum),
  ("getString!", fun k => (nm k "a.bc").getString!),
  ("privateToUserName", fun k =>
    toString (privateToUserName (Name.mkNum (`_private ++ nm k "Main") 0 ++ nm k "foo")))]

def names (k lo hi : Nat) : String := runCalls nameCalls k lo hi

def u (k : Nat) : Level := .param (nm k "u")
def v (k : Nat) : Level := .param (nm k "v")

def levelCalls : List (String × (Nat → String)) := [
  ("ofNat", fun k => toString (Level.ofNat (k + 3))),
  ("succ", fun k => toString (Level.succ (u k))),
  ("max", fun k => toString (Level.max (u k) (Level.ofNat (k + 2)))),
  ("imax", fun k => toString (Level.imax (u k) (v k))),
  ("max succ", fun k => toString (Level.max (Level.succ (u k)) (Level.succ (Level.succ (v k))))),
  ("normalize", fun k => toString (Level.max (Level.succ (u k)) (u k)).normalize),
  ("normalize imax", fun k => toString (Level.imax (u k) (Level.ofNat (k + 1))).normalize),
  ("normalize max zero", fun k => toString (Level.max (Level.ofNat k) (v k)).normalize),
  ("isEquiv", fun k => toString (Level.isEquiv (Level.max (u k) (v k)) (Level.max (v k) (u k)))),
  ("isEquiv no", fun k => toString (Level.isEquiv (u k) (v k))),
  ("geq", fun k => toString (Level.geq (Level.succ (u k)) (u k))),
  ("geq no", fun k => toString (Level.geq (u k) (Level.succ (u k)))),
  ("dec", fun k => toString ((Level.succ (u k)).dec)),
  ("dec zero", fun k => toString ((Level.ofNat k).dec)),
  ("getOffset", fun k => toString (Level.succ (Level.succ (u k))).getOffset),
  ("getLevelOffset", fun k => toString (Level.succ (Level.succ (u k))).getLevelOffset),
  ("toNat", fun k => toString (Level.ofNat (k + 4)).toNat),
  ("toNat param", fun k => toString (u k).toNat),
  ("hasParam", fun k => toString (Level.max (u k) (Level.ofNat 1)).hasParam),
  ("hasMVar", fun k => toString (Level.max (u k) (Level.ofNat 1)).hasMVar),
  ("isNeverZero", fun k => toString (Level.succ (u k)).isNeverZero),
  ("isNeverZero imax", fun k => toString (Level.imax (Level.succ (u k)) (v k)).isNeverZero),
  ("instantiateParams", fun k => toString ((Level.max (u k) (v k)).instantiateParams
    [nm k "u"] [Level.ofNat (k + 2)])),
  ("depth", fun k => toString (Level.max (Level.succ (u k)) (v k)).depth),
  ("hash", fun k => toString (hash (Level.max (u k) (v k)))),
  ("beq", fun k => toString (Level.max (u k) (v k) == Level.max (u k) (v k))),
  ("format", fun k => toString (format (Level.imax (u k) (Level.succ (v k))))),
  ("collectParams", fun k => toString ((Level.max (u k) (Level.imax (v k) (u k))).collectMVars {} |>.toList.length)),
  ("occurs", fun k => toString ((u k).occurs (Level.max (u k) (v k)))),
  ("normLt", fun k => toString (Level.normLt (u k) (Level.succ (u k))))]

def levels (k lo hi : Nat) : String := runCalls levelCalls k lo hi

def c (k : Nat) (s : String) : Expr := .const (nm k s) []
def nat (k : Nat) : Expr := c k "Nat"
def lam (k : Nat) (b : Expr) : Expr := .lam (nm k "x") (nat k) b .default
def showE (e : Expr) : String := toString (repr e)

def exprCalls : List (String × (Nat → String)) := [
  ("mkApp", fun k => showE (mkApp (c k "f") (mkNatLit k))),
  ("mkAppN", fun k => showE (mkAppN (c k "f") #[mkNatLit k, c k "a"])),
  ("lam", fun k => showE (lam k (.bvar 0))),
  ("instantiate1", fun k => showE ((mkApp (c k "f") (.bvar 0)).instantiate1 (mkNatLit (k + 2)))),
  ("instantiate", fun k => showE ((mkApp2 (c k "f") (.bvar 0) (.bvar 1)).instantiate
    #[c k "a", c k "b"])),
  ("instantiateRev", fun k => showE ((mkApp2 (c k "f") (.bvar 0) (.bvar 1)).instantiateRev
    #[c k "a", c k "b"])),
  ("abstract", fun k => showE ((mkApp2 (c k "f") (.fvar ⟨nm k "h"⟩) (c k "a")).abstract
    #[.fvar ⟨nm k "h"⟩])),
  ("liftLooseBVars", fun k => showE ((mkApp (c k "f") (.bvar 0)).liftLooseBVars 0 (k + 2))),
  ("lowerLooseBVars", fun k => showE ((mkApp (c k "f") (.bvar 3)).lowerLooseBVars 1 (k + 1))),
  ("hasLooseBVar", fun k => toString ((mkApp (c k "f") (.bvar 2)).hasLooseBVar 2)),
  ("hasLooseBVars", fun k => toString (lam k (.bvar 1)).hasLooseBVars),
  ("looseBVarRange", fun k => toString (mkApp (c k "f") (.bvar (k + 4))).looseBVarRange),
  ("getAppFn", fun k => showE (mkAppN (c k "f") #[c k "a", c k "b"]).getAppFn),
  ("getAppNumArgs", fun k => toString (mkAppN (c k "f") #[c k "a", c k "b"]).getAppNumArgs),
  ("getAppArgs", fun k => toString ((mkAppN (c k "f") #[c k "a", c k "b"]).getAppArgs.map showE)),
  ("headBeta", fun k => showE (mkApp (lam k (mkApp (c k "g") (.bvar 0))) (c k "a")).headBeta),
  ("beta", fun k => showE ((lam k (lam k (mkApp2 (c k "g") (.bvar 0) (.bvar 1)))).beta
    #[c k "a", c k "b"])),
  ("eta", fun k => showE (lam k (mkApp (c k "g") (.bvar 0))).eta),
  ("hash", fun k => toString (hash (mkApp (c k "f") (c k "a")))),
  ("beq", fun k => toString (mkApp (c k "f") (c k "a") == mkApp (c k "f") (c k "a"))),
  ("equal", fun k => toString (Expr.equal (lam k (.bvar 0)) (lam k (.bvar 0)))),
  ("eqv binder", fun k => toString (Expr.eqv (lam k (.bvar 0))
    (.lam (nm k "y") (nat k) (.bvar 0) .default))),
  ("lt", fun k => toString (Expr.lt (c k "a") (c k "b"))),
  ("quickLt", fun k => toString (Expr.quickLt (mkApp (c k "f") (c k "a")) (c k "b"))),
  ("approxDepth", fun k => toString (mkApp (c k "f") (mkApp (c k "g") (c k "a"))).approxDepth),
  ("hasFVar", fun k => toString (mkApp (c k "f") (.fvar ⟨nm k "h"⟩)).hasFVar),
  ("hasMVar", fun k => toString (mkApp (c k "f") (.mvar ⟨nm k "m"⟩)).hasMVar),
  ("isArrow", fun k => toString (Expr.forallE (nm k "x") (nat k) (nat k) .default).isArrow),
  ("bindingBody!", fun k => showE (lam k (mkApp (c k "g") (.bvar 0))).bindingBody!),
  ("replace", fun k => showE ((mkApp2 (c k "f") (c k "a") (c k "a")).replace fun e =>
    if e == c k "a" then some (c k "b") else none)),
  ("find?", fun k => toString (((mkApp2 (c k "f") (c k "a") (mkNatLit 3)).find? (·.isLit)).map showE)),
  ("instantiateLevelParams", fun k => showE ((Expr.const (nm k "C") [u k]).instantiateLevelParams
    [nm k "u"] [Level.ofNat 1])),
  ("mkNatLit", fun k => showE (mkNatLit (k + 10))),
  ("mkStrLit", fun k => showE (mkStrLit s!"s{k}")),
  ("constName", fun k => toString (c k "Nat.succ").constName),
  ("isAppOfArity", fun k => toString ((mkAppN (c k "f") #[c k "a", c k "b"]).isAppOfArity (nm k "f") 2)),
  ("getForallBody", fun k => showE (Expr.forallE (nm k "x") (nat k) (.bvar 0) .default).getForallBody),
  ("size proj", fun k => showE (.proj (nm k "Prod") (k + 1) (c k "p"))),
  ("mdata", fun k => showE (.mdata {} (c k "a"))),
  ("letE", fun k => showE (.letE (nm k "x") (nat k) (mkNatLit k) (.bvar 0) false))]

def exprs (k lo hi : Nat) : String := runCalls exprCalls k lo hi

def js (k : Nat) (s : String) : String :=
  match Json.parse (s.replace "K" (toString k)) with
  | .ok j => j.compress
  | .error e => "error: " ++ e

def jsPretty (k : Nat) (s : String) : String :=
  match Json.parse (s.replace "K" (toString k)) with
  | .ok j => j.pretty
  | .error e => "error: " ++ e

def jsonCalls : List (String × (Nat → String)) := [
  ("null", fun k => js k "null"),
  ("true", fun k => js k " true "),
  ("number", fun k => js k "K"),
  ("negative", fun k => js k "-12K"),
  ("decimal", fun k => js k "3.25K"),
  ("exponent", fun k => js k "1.5e3K"),
  ("small exponent", fun k => js k "2E-2K"),
  ("string", fun k => js k "\"abK\""),
  ("escapes", fun k => js k "\"a\\nb\\t\\\"K\\\\\""),
  ("unicode", fun k => js k "\"\\u00e9K\\u263A\""),
  ("array", fun k => js k "[1, 2, [3, K], []]"),
  ("object", fun k => js k "{\"b\": 1, \"a\": [K, null]}"),
  ("nested", fun k => js k "{\"x\": {\"y\": {\"z\": K}}}"),
  ("pretty", fun k => jsPretty k "{\"b\": 1, \"a\": [K, null], \"c\": {\"d\": \"e\"}}"),
  ("pretty array", fun k => jsPretty k "[1, [2, [3, [K]]]]"),
  ("error eof", fun k => js k "[1, K"),
  ("error token", fun k => js k "{K}"),
  ("error trailing", fun k => js k "K x"),
  ("toJson Nat", fun k => (toJson (k + 42)).compress),
  ("toJson List", fun k => (toJson [k, k + 1, k + 2]).compress),
  ("toJson Option", fun k => (toJson (some k, (none : Option Nat))).compress),
  ("toJson String", fun k => (toJson s!"q\"{k}").compress),
  ("toJson Float", fun k => (toJson (Float.ofNat k + 0.5)).compress),
  ("toJson Int", fun k => (toJson (-(k : Int) - 3)).compress),
  ("fromJson Nat", fun k => toString ((fromJson? (toJson (k + 5)) : Except String Nat))),
  ("fromJson wrong", fun k => toString ((fromJson? (toJson s!"x{k}") : Except String Nat))),
  ("getObjVal?", fun k => match Json.parse s!"\{\"a\": {k}}" with
    | .ok j => toString ((j.getObjVal? "a").map Json.compress) | .error e => e),
  ("getObjValD missing", fun k => match Json.parse s!"\{\"a\": {k}}" with
    | .ok j => (j.getObjValD "b").compress | .error e => e),
  ("mkObj", fun k => (Json.mkObj [("z", toJson k), ("a", Json.null)]).compress),
  ("mergeObj", fun k => (Json.mergeObj (Json.mkObj [("a", toJson k)])
    (Json.mkObj [("b", toJson (k + 1))])).compress),
  ("setObjVal!", fun k => ((Json.mkObj [("a", toJson k)]).setObjVal! "a" (toJson "v")).compress),
  ("getArrVal?", fun k => match Json.parse s!"[{k}, 7]" with
    | .ok j => toString ((j.getArrVal? 1).map Json.compress) | .error e => e),
  ("JsonNumber", fun k => toString (JsonNumber.fromNat (k + 9) |>.shiftl 2)),
  ("JsonNumber toString", fun k => toString (({ mantissa := -(k : Int) - 15, exponent := 1 } : JsonNumber))),
  ("compress big", fun k => (toJson (List.range (k + 12))).compress),
  ("render", fun k => (toJson [("a", k)]).render.pretty 20)]

def json (k lo hi : Nat) : String := runCalls jsonCalls k lo hi

def doc (k : Nat) : Format :=
  .group (.nest 2 ("def" ++ .line ++ s!"f{k}" ++ .line ++ ":=" ++ .line ++
    .paren (Format.joinSep ((List.range 6).map fun i => format (i + k)) ("," ++ .line))))

def fmtAt (w : Nat) (f : Format) : String := f.pretty w

def formatCalls : List (String × (Nat → String)) := [
  ("width 10", fun k => fmtAt 10 (doc k)),
  ("width 20", fun k => fmtAt 20 (doc k)),
  ("width 40", fun k => fmtAt 40 (doc k)),
  ("width 80", fun k => fmtAt 80 (doc k)),
  ("width 120", fun k => fmtAt 120 (doc k)),
  ("sbracket 8", fun k => fmtAt 8 (.sbracket (Format.joinSep [format k, "b", "c"] ("," ++ .line)))),
  ("bracket", fun k => fmtAt 6 (Format.bracket "⟨" (Format.joinSep [format k, "yy", "zz"] ("," ++ .line)) "⟩")),
  ("nest", fun k => fmtAt 5 (.nest 4 ("a" ++ .line ++ format k ++ .line ++ "c"))),
  ("no group", fun k => fmtAt 100 ("a" ++ .line ++ format k)),
  ("align", fun k => fmtAt 80 ("ab" ++ .align true ++ format k)),
  ("paren", fun k => fmtAt 6 (Format.paren ("x" ++ .line ++ format k ++ .line ++ "y"))),
  ("fill", fun k => fmtAt 12 (.fill (Format.joinSep ((List.range 8).map (format <| · + k)) .line))),
  ("ofList", fun k => fmtAt 10 (format [k, 10, 20, 30, 40])),
  ("array", fun k => fmtAt 80 (format #[k, 1, 2])),
  ("pair", fun k => fmtAt 80 (format (k, "s", 'c'))),
  ("option", fun k => fmtAt 80 (format (some (k + 1)))),
  ("repr string", fun k => fmtAt 80 (repr s!"a\"{k}")),
  ("repr list narrow", fun k => fmtAt 8 (repr [k, 11111, 22222, 33333])),
  ("repr nested", fun k => fmtAt 20 (repr [[k, 1], [2, 3], [4, 5, 6, 7, 8, 9]])),
  ("pretty indent", fun k => (doc k).pretty 30 (indent := 4)),
  ("joinSep empty", fun k => fmtAt 80 (Format.joinSep ([] : List Nat) ("," ++ format k))),
  ("join", fun k => fmtAt 80 (Format.join [format k, "b", .line, "c"])),
  ("defWidth", fun k => toString (Std.Format.defWidth + k)),
  ("text newline", fun k => fmtAt 80 (.nest 2 (.text s!"a\nb{k}"))),
  ("group flatten", fun k => fmtAt 3 (.group ("ab" ++ .line ++ format k) (behavior := .fill))),
  ("tag", fun k => fmtAt 80 (.tag k "tagged"))]

def formats (k lo hi : Nat) : String := runCalls formatCalls k lo hi

def rb (k n : Nat) : RBMap Nat String compare :=
  (List.range n).foldl (fun m i => m.insert ((i * 7 + k) % (n + 3)) s!"v{i}") {}

def rbCalls : List (String × (Nat → String)) := [
  ("toList", fun k => toString (rb k 10).toList),
  ("size", fun k => toString (rb k 100).size),
  ("find?", fun k => toString ((rb k 10).find? (k + 7))),
  ("find? missing", fun k => toString ((rb k 10).find? (k + 100))),
  ("contains", fun k => toString ((rb k 10).contains (k + 4))),
  ("erase", fun k => toString ((rb k 10).erase (k + 7)).toList),
  ("erase all", fun k => toString ((List.range 13).foldl (fun m i => m.erase i) (rb k 10)).toList),
  ("min", fun k => toString (rb k 50).min),
  ("max", fun k => toString (rb k 50).max),
  ("fold", fun k => toString ((rb k 200).fold (fun a key _ => a + key) 0)),
  ("revFold", fun k => toString ((rb k 6).revFold (fun a key _ => key :: a) [])),
  ("lowerBound", fun k => toString ((rb k 10).lowerBound (k + 6))),
  ("any", fun k => toString ((rb k 10).any fun key _ => key > k + 11)),
  ("all", fun k => toString ((rb k 10).all fun key _ => key < k + 13)),
  ("isEmpty", fun k => toString (rb k 0).isEmpty),
  ("insert replaces", fun k => toString (((rb k 3).insert 0 "new").find? 0)),
  ("ofList", fun k => toString (RBMap.ofList [(k + 3, "c"), (k + 1, "a"), (k + 2, "b")] (cmp := compare)).toList),
  ("filter", fun k => toString ((rb k 10).filter fun key _ => key % 2 == 0).toList),
  ("big size", fun k => toString (rb k 5000).size),
  ("big depth sum", fun k => toString ((rb k 5000).fold (fun a key _ => a + key) 0))]

def rbs (k lo hi : Nat) : String := runCalls rbCalls k lo hi

def phm (k n : Nat) : PersistentHashMap Nat Nat :=
  (List.range n).foldl (fun m i => m.insert (i * 31 + k) (i * i)) {}

def count [BEq α] [Hashable α] (m : PersistentHashMap α β) : Nat := m.foldl (fun n _ _ => n + 1) 0

def phmCalls : List (String × (Nat → String)) := [
  ("size", fun k => toString (count (phm k 100))),
  ("find?", fun k => toString ((phm k 100).find? (31 * 9 + k))),
  ("find? missing", fun k => toString ((phm k 100).find? (k + 1))),
  ("contains", fun k => toString ((phm k 100).contains (31 * 50 + k))),
  ("erase", fun k => toString (count ((phm k 100).erase (31 * 9 + k)))),
  ("erase find?", fun k => toString (((phm k 100).erase (31 * 9 + k)).find? (31 * 9 + k))),
  ("toList sorted", fun k => toString (((phm k 8).toList.map (·.1)).toArray.qsort (· < ·))),
  ("foldl", fun k => toString ((phm k 1000).foldl (fun a _ v => a + v) 0)),
  ("big size", fun k => toString (count (phm k 10000))),
  ("big find", fun k => toString ((phm k 10000).find? (31 * 9999 + k))),
  ("big erase half", fun k => toString (count ((List.range 5000).foldl (fun m i => m.erase (i * 31 + k)) (phm k 10000)))),
  ("isEmpty", fun k => toString (phm k 0).isEmpty),
  ("insert replaces", fun k => toString (((phm k 10).insert k 99).find? k)),
  ("findD", fun k => toString ((phm k 10).findD (k + 2) 7)),
  ("collisions", fun k => toString ((List.range 64).foldl (fun (m : PersistentHashMap String Nat) i =>
    m.insert s!"key{i + k}" i) {} |> count))]

def phms (k lo hi : Nat) : String := runCalls phmCalls k lo hi

def pa (k n : Nat) : PersistentArray Nat := (List.range n).foldl (fun a i => a.push (i + k)) {}

def paCalls : List (String × (Nat → String)) := [
  ("size", fun k => toString (pa k 100).size),
  ("get!", fun k => toString ((pa k 100).get! 57)),
  ("get! big", fun k => toString ((pa k 5000).get! 4321)),
  ("set", fun k => toString (((pa k 100).set 57 (k + 1000)).get! 57)),
  ("set big", fun k => toString (((pa k 5000).set 4000 k).get! 4000)),
  ("pop", fun k => toString ((pa k 33).pop).size),
  ("pop many", fun k => toString ((List.range 1000).foldl (fun a _ => a.pop) (pa k 1500)).size),
  ("toList", fun k => toString (pa k 12).toList),
  ("foldl", fun k => toString ((pa k 3000).foldl (· + ·) 0)),
  ("toArray", fun k => toString ((pa k 40).toArray.toList.drop 30)),
  ("any", fun k => toString ((pa k 100).any (· == k + 77))),
  ("all", fun k => toString ((pa k 100).all (· < k + 100))),
  ("get! first", fun k => toString ((pa k 10).get! 0)),
  ("modify", fun k => toString (((pa k 50).modify 49 (· * 2)).get! 49)),
  ("isEmpty", fun k => toString (pa k 0).isEmpty),
  ("mapM id", fun k => toString ((Id.run ((pa k 6).mapM fun x => pure (x + 1))).toList)),
  ("append", fun k => toString ((pa k 3) ++ (pa (k + 10) 2)).toList),
  ("size 33", fun k => toString (pa k 33).size)]

def pas (k lo hi : Nat) : String := runCalls paCalls k lo hi

def hm (k n : Nat) : Std.HashMap Nat Nat :=
  (List.range n).foldl (fun m i => m.insert (i * 13 + k) i) {}

def hmCalls : List (String × (Nat → String)) := [
  ("size", fun k => toString (hm k 100).size),
  ("get?", fun k => toString ((hm k 100).get? (13 * 21 + k))),
  ("get? missing", fun k => toString ((hm k 100).get? (k + 1))),
  ("contains", fun k => toString ((hm k 100).contains (13 * 99 + k))),
  ("erase", fun k => toString ((hm k 100).erase (13 * 21 + k)).size),
  ("getD", fun k => toString ((hm k 10).getD (k + 5) 42)),
  ("fold", fun k => toString ((hm k 1000).fold (fun a _ v => a + v) 0)),
  ("keys sorted", fun k => toString ((hm k 8).keys.toArray.qsort (· < ·))),
  ("toList sorted", fun k => toString (((hm k 5).toList).toArray.qsort (fun a b => a.1 < b.1))),
  ("insertIfNew", fun k => toString (((hm k 10).insertIfNew k 77).get? k)),
  ("alter", fun k => toString (((hm k 10).alter (13 + k) (·.map (· + 100))).get? (13 + k))),
  ("modify", fun k => toString (((hm k 10).modify (26 + k) (· * 5)).get? (26 + k))),
  ("filter", fun k => toString ((hm k 100).filter fun _ v => v % 3 == 0).size),
  ("big", fun k => toString (hm k 20000).size),
  ("big erase", fun k => toString ((List.range 10000).foldl (fun m i => m.erase (i * 13 + k)) (hm k 20000)).size),
  ("isEmpty", fun k => toString (hm k 0).isEmpty),
  ("HashSet", fun k => toString ((List.range 50).foldl (fun (s : Std.HashSet Nat) i => s.insert ((i + k) % 7)) {}).size),
  ("HashSet contains", fun k => toString (((List.range 5).foldl (fun (s : Std.HashSet String) i =>
    s.insert s!"a{i + k}") {}).contains "a3")),
  ("String keys", fun k => toString (((List.range 30).foldl (fun (m : Std.HashMap String Nat) i =>
    m.insert s!"k{i}" (i + k)) {}).get? "k17")),
  ("ofList", fun k => toString ((Std.HashMap.ofList [(k, 1), (k + 1, 2), (k, 3)]).get? k))]

def hms (k lo hi : Nat) : String := runCalls hmCalls k lo hi

def id' (k : Nat) (s : String) : Syntax := mkIdent (nm k s)
def app (k : Nat) : Syntax :=
  Syntax.node .none `Lean.Parser.Term.app #[id' k "f", .node .none nullKind #[id' k "x", Syntax.mkNumLit (toString (k + 2))]]

def syntaxCalls : List (String × (Nat → String)) := [
  ("mkIdent", fun k => toString (id' k "Nat.succ")),
  ("mkAtom", fun k => toString (mkAtom s!"+{k}")),
  ("mkNumLit", fun k => toString (Syntax.mkNumLit (toString (k + 42)))),
  ("mkStrLit", fun k => toString (Syntax.mkStrLit s!"s\"{k}")),
  ("node", fun k => toString (app k)),
  ("getKind", fun k => toString (app k).getKind),
  ("getNumArgs", fun k => toString (app k).getNumArgs),
  ("getArg", fun k => toString ((app k).getArg 0)),
  ("isIdent", fun k => toString (id' k "x").isIdent),
  ("isIdent no", fun k => toString (app k).isIdent),
  ("getId", fun k => toString (id' k "a.b").getId),
  ("isNatLit?", fun k => toString (Syntax.mkNumLit (toString (k + 7))).raw.isNatLit?),
  ("isStrLit?", fun k => toString (Syntax.mkStrLit s!"q{k}").raw.isStrLit?),
  ("isNatLit? hex", fun k => toString (Syntax.mkNumLit s!"0x1{k}F").raw.isNatLit?),
  ("isNatLit? binary", fun k => toString (Syntax.mkNumLit s!"0b10{k}1").raw.isNatLit?),
  ("reprint", fun k => toString ((app k).reprint)),
  ("reprint atom", fun k => toString ((mkAtom s!"fun{k}").reprint)),
  ("prettyPrint", fun k => toString (app k).prettyPrint),
  ("formatStx", fun k => toString ((app k).formatStx (some 2))),
  ("getHeadInfo", fun k => toString (repr ((id' k "x").getHeadInfo.getPos?))),
  ("mkApp", fun k => toString (Syntax.mkApp ⟨id' k "g"⟩ #[⟨id' k "a"⟩, ⟨id' k "b"⟩])),
  ("mkCApp", fun k => toString (Syntax.mkCApp `Nat.add #[Syntax.mkNumLit (toString k)])),
  ("decodeStrLit", fun k => toString (Syntax.decodeStrLit s!"\"a\\nb{k}\"")),
  ("decodeNatLitVal?", fun k => toString (Syntax.decodeNatLitVal? s!"1_000_{k}00")),
  ("decodeScientificLitVal?", fun k => toString (Syntax.decodeScientificLitVal? s!"1.2{k}e3")),
  ("decodeCharLit", fun k => toString (Syntax.decodeCharLit s!"'\\x4{k}'")),
  ("isMissing", fun k => toString (if k = 0 then Syntax.missing else app k).isMissing),
  ("getTailPos?", fun k => toString ((app k).getTailPos?.map (·.byteIdx))),
  ("identComponents", fun k => toString ((id' k "a.b.c").identComponents.map (·.getId))),
  ("SourceInfo", fun k => toString (repr (SourceInfo.fromRef (id' k "x")).getPos?))]

def syntaxes (k lo hi : Nat) : String := runCalls syntaxCalls k lo hi

def str (k : Nat) (s : String) : String := s.replace "K" (toString k)

def stringCalls : List (String × (Nat → String)) := [
  ("splitOn", fun k => toString ((str k "a,b,,cK").splitOn ",")),
  ("splitOn word", fun k => toString ((str k "oneKandKtwo").splitOn "K")),
  ("split", fun k => toString ((str k "a b\tcK").split Char.isWhitespace |>.toList.map toString)),
  ("trim", fun k => (str k "  xK  ").trimAscii.toString),
  ("toUpper", fun k => (str k "abcKé").toUpper),
  ("toLower", fun k => (str k "ABCK").toLower),
  ("capitalize", fun k => (str k "wordK").capitalize),
  ("isPrefixOf", fun k => toString ("ab".isPrefixOf (str k "abK"))),
  ("startsWith", fun k => toString ((str k "Kab").startsWith (toString k))),
  ("endsWith", fun k => toString ((str k "abK").endsWith "b")),
  ("replace", fun k => (str k "aXbXcK").replace "X" "--"),
  ("drop", fun k => ((str k "abcdefK").drop 2).toString),
  ("take", fun k => ((str k "abcdefK").take 3).toString),
  ("dropRight", fun k => ((str k "abcdefK").dropEnd 2).toString),
  ("length", fun k => toString (str k "aéb☺K").length),
  ("utf8ByteSize", fun k => toString (str k "aéb☺K").utf8ByteSize),
  ("intercalate", fun k => ", ".intercalate [str k "a", "bK", "c"]),
  ("join", fun k => String.join [str k "x", "K", "y"]),
  ("toNat?", fun k => toString (str k "12K").toNat?),
  ("toNat? no", fun k => toString (str k "1aK").toNat?),
  ("toInt?", fun k => toString (str k "-34K").toInt?),
  ("isNat", fun k => toString (str k "77K").isNat),
  ("front", fun k => toString (str k "xyzK").front),
  ("back", fun k => toString (str k "xyzK").back),
  ("contains", fun k => toString ((str k "abcK").contains 'c')),
  ("any", fun k => toString ((str k "abcK").any Char.isDigit)),
  ("all", fun k => toString ((str k "abcK").all Char.isAlpha)),
  ("map", fun k => (str k "abcK").map fun ch => if ch == 'b' then 'B' else ch),
  ("revFind", fun k => toString (((str k "a/b/cK").revFind? '/').map (·.offset.byteIdx))),
  ("find", fun k => toString ((str k "a/b/cK").find '/').offset.byteIdx),
  ("extract", fun k => let s := str k "hello worldK"; (String.Pos.Raw.extract s ⟨2⟩ ⟨7⟩)),
  ("pushn", fun k => (str k "aK").pushn '-' 3),
  ("singleton", fun k => String.singleton (Char.ofNat (65 + k))),
  ("quote", fun k => (str k "a\"b\\K\n").quote),
  ("toList", fun k => toString (str k "abK").toList),
  ("Substring takeWhile", fun k => ((str k "abc123K").toRawSubstring.takeWhile Char.isAlpha).toString),
  ("Substring dropWhile", fun k => ((str k "abc123K").toRawSubstring.dropWhile Char.isAlpha).toString),
  ("Substring trim", fun k => ((str k "  sK ").toRawSubstring.trim).toString),
  ("Substring splitOn", fun k => toString (((str k "a-b-K").toRawSubstring.splitOn "-").map toString)),
  ("Substring beq", fun k => toString ((str k "xabK").toRawSubstring.drop 1 == (str k "abK").toRawSubstring)),
  ("Char isAlpha", fun k => toString (Char.ofNat (97 + k)).isAlpha),
  ("Char isDigit", fun k => toString (Char.ofNat (48 + k)).isDigit),
  ("Char toNat", fun k => toString (Char.ofNat (0x263A + k)).toNat),
  ("Char toUpper", fun k => toString (Char.ofNat (122 - k)).toUpper),
  ("Char isWhitespace", fun k => toString (Char.ofNat (9 + k)).isWhitespace),
  ("Nat.toDigits", fun k => toString (Nat.toDigits 16 (255 + k))),
  ("Nat.repr", fun k => (12345678901234567890 + k).repr),
  ("hash", fun k => toString (hash (str k "hashK"))),
  ("decEq", fun k => toString (decide (str k "aK" = s!"a{k}"))),
  ("lt", fun k => toString (decide (str k "abK" < str k "acK")))]

def strings (k lo hi : Nat) : String := runCalls stringCalls k lo hi

def trie (k : Nat) : Lean.Data.Trie Nat :=
  ["fun", "for", "f", "from", s!"x{k}", ":=", "::", ":"].foldl (fun (t, i) w => (t.insert w i, i + 1)) ({}, 0) |>.1

def tokenCalls : List (String × (Nat → String)) := [
  ("find?", fun k => toString ((trie k).find? "for")),
  ("find? prefix only", fun k => toString ((trie k).find? "fo")),
  ("find? missing", fun k => toString ((trie k).find? s!"y{k}")),
  ("matchPrefix", fun k => toString ((trie k).matchPrefix s!"fromage{k}" 0)),
  ("matchPrefix colon", fun k => toString ((trie k).matchPrefix s!"::= {k}" 0)),
  ("matchPrefix offset", fun k => toString ((trie k).matchPrefix s!"a := {k}" ⟨2⟩)),
  ("findPrefix", fun k => toString (((trie k).findPrefix "f").qsort (· < ·))),
  ("upsert", fun k => toString (((trie k).upsert "for" fun v => (v.getD 0) + 100 + k).find? "for")),
  ("isIdFirst", fun k => toString (isIdFirst (Char.ofNat (97 + k)))),
  ("isIdFirst digit", fun k => toString (isIdFirst (Char.ofNat (48 + k)))),
  ("isIdRest", fun k => toString (isIdRest (Char.ofNat (39 + k)))),
  ("isIdRest bang", fun k => toString (isIdRest (Char.ofNat (33 + k)))),
  ("isLetterLike", fun k => toString (isLetterLike (Char.ofNat (0x3B1 + k)))),
  ("isSubScriptAlnum", fun k => toString (isSubScriptAlnum (Char.ofNat (0x2080 + k)))),
  ("isIdBeginEscape", fun k => toString (isIdBeginEscape (Char.ofNat (0xAB + k)))),
  ("isIdEndEscape", fun k => toString (isIdEndEscape (Char.ofNat (0xBB + k)))),
  ("isGreek", fun k => toString (isGreek (Char.ofNat (0x3BB + k)))),
  ("isNumericSubscript", fun k => toString (isNumericSubscript (Char.ofNat (0x2081 + k)))),
  ("Name.escapePart", fun k => toString (Name.escapePart s!"a b{k}")),
  ("Name.escapePart plain", fun k => toString (Name.escapePart s!"ab{k}"))]

def tokens (k lo hi : Nat) : String := runCalls tokenCalls k lo hi

def text (k : Nat) : String := s!"def f :=\n  {k} +\n  ☺é\n\nend"
def fm (k : Nat) : FileMap := FileMap.ofString (text k)

def positionCalls : List (String × (Nat → String)) := [
  ("toPosition start", fun k => toString ((fm k).toPosition ⟨0⟩)),
  ("toPosition line 2", fun k => toString ((fm k).toPosition ⟨11 + k⟩)),
  ("toPosition unicode", fun k => toString ((fm k).toPosition ⟨17 + k⟩)),
  ("toPosition end", fun k => toString ((fm k).toPosition (text k).rawEndPos)),
  ("ofPosition", fun k => toString ((fm k).ofPosition ⟨2, 2 + k⟩).byteIdx),
  ("ofPosition line 3", fun k => toString ((fm k).ofPosition ⟨3, 1 + k⟩).byteIdx),
  ("positions", fun k => toString ((fm k).positions.toList.map (·.byteIdx))),
  ("getLastLine", fun k => toString ((fm k).getLastLine + k)),
  ("lineStart", fun k => toString ((fm k).lineStart (2 + k)).byteIdx),
  ("Position toString", fun k => toString ({ line := 3 + k, column := 14 } : Position)),
  ("Position lt", fun k => toString (Position.lt ⟨3, 1 + k⟩ ⟨3, 2 + k⟩)),
  ("Position beq", fun k => toString (({ line := 1 + k, column := 1 } : Position) == { line := 1 + k, column := 1 })),
  ("Pos increaseBy", fun k => toString (({ byteIdx := 3 + k } : String.Pos.Raw).increaseBy 4).byteIdx),
  ("Pos next", fun k => toString (String.Pos.Raw.next (text k) ⟨17 + k⟩).byteIdx),
  ("Pos get", fun k => toString (String.Pos.Raw.get (text k) ⟨17 + k⟩)),
  ("Pos prev", fun k => toString (String.Pos.Raw.prev (text k) ⟨20 + k⟩).byteIdx),
  ("utf8PosToLspPos", fun k => toString (repr ((fm k).utf8PosToLspPos ⟨19 + k⟩))),
  ("lspPosToUtf8Pos", fun k => toString ((fm k).lspPosToUtf8Pos ⟨2, 1 + k⟩).byteIdx)]

def positions (k lo hi : Nat) : String := runCalls positionCalls k lo hi

/-- For timing (docs/user/RUN.md, "Sizes and speed"): group g's calls run `times` times on k = 0
(written i / times, so that the compiler computes it at each pass), the total length of their
results. -/
def groupList : List (Nat → Nat → Nat → String) :=
  [names, levels, exprs, json, formats, rbs, phms, pas, hms, syntaxes, strings, tokens, positions]

def bench (g times : Nat) : Nat :=
  (List.range times).foldl (fun a i => a + ((groupList.getD g names) (i / times) 0 1000).length) 0
