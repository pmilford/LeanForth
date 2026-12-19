/-
The bridge's differential test (tests/bridge/, docs/development/BRIDGE.md): Lean code that
decodes expressions from text with Lean's own constructors, runs on each the functions Lean
4.35.0 implements in C++ (kernel/instantiate.cpp, abstract.cpp, expr.cpp, replace_fn.cpp,
for_each_fn.cpp, expr_eq_fn.cpp, library/expr_lt.cpp, instantiate_mvars.cpp, scope_cache.h, level.cpp) and
prints what each gives. `report ()` is run twice: by pinned Lean (`#eval`, its C++) and by
`bin/leanforth run` on the seed of this file (the bridge's Forth); the lines must agree.
scripts/bridge_fixtures.py writes tests/bridge/fixtures/BridgeTest.lean from this template, its
cases (tests/bridge/make_cases.lean) in place of the line CASES below.

Encoding, tokens one space apart, prefix: a name `N k p1 .. pk` (parts `sTEXT`, `nNUM`); a level
`0`, `+ L`, `M L L`, `I L L`, `u NAME`, `v NAME`; an expression `b N`, `f NAME`, `m NAME`, `s L`,
`c NAME k L1 .. Lk`, `a F A`, `l NAME BI T B`, `p NAME BI T B`, `t NAME T V B ND`, `n N`, `S TEXT`,
`d k (NAME VALUE)* E` (values `vs TEXT`, `vb B`, `vn N`, `vN NAME`), `j NAME N E`. TEXT has each
byte at or below space, `%`, `"`, `\` and DEL as `%XX`; `%` alone is the empty text.
-/
import Lean
open Lean

namespace BridgeTest

/-! The Lean functions exported under C names that the C++ under test calls back (and the one
String.contains is implemented by), each named once here: the file's seed (dump_ir.lean --file)
holds what the file reaches, and the bridge's imports find them by their C names. -/
section keep
/-- Its argument, never inlined, so that a function given to it stays a reference in the IR. -/
@[noinline] def hold (x : α) : α := x
def keepBVar : Nat → Expr := hold Lean.mkBVarEx
def keepSort : Level → Expr := hold Lean.mkSortEx
def keepConst : Name → List Level → Expr := hold Lean.mkConstEx
def keepApp : Expr → Expr → Expr := hold Lean.mkAppEx
def keepLambda : Name → Expr → Expr → BinderInfo → Expr := hold Lean.mkLambdaEx
def keepForall : Name → Expr → Expr → BinderInfo → Expr := hold Lean.mkForallEx
def keepLet : Name → Expr → Expr → Expr → Bool → Expr := hold Lean.mkLetEx
def keepMData : MData → Expr → Expr := hold Lean.mkMDataEx
def keepProj : Name → Nat → Expr → Expr := hold Lean.mkProjEx
def keepSucc : Level → Level := hold Lean.mkLevelSuccEx
def keepMax : Level → Level → Level := hold Lean.mkLevelMaxEx
def keepIMax : Level → Level → Level := hold Lean.mkLevelIMaxEx
def keepBeq : DataValue → DataValue → Bool := hold Lean.DataValue.beqExp
def keepGetL : MetavarContext → LMVarId → Option Level := hold Lean.getLevelMVarAssignmentExp
def keepAssignL : MetavarContext → LMVarId → Level → MetavarContext := hold Lean.assignLevelMVarExp
def keepGetE : MetavarContext → MVarId → Option Expr := hold Lean.MetavarContext.getExprAssignmentExp
def keepGetD : MetavarContext → MVarId → Option DelayedMetavarAssignment := hold Lean.MetavarContext.getDelayedMVarAssignmentExp
def keepFVars : DelayedMetavarAssignment → Array Expr := hold Lean.DelayedMetavarAssignment.fvarsExp
def keepPending : DelayedMetavarAssignment → MVarId := hold Lean.DelayedMetavarAssignment.mvarIdPendingExp
def keepAssignE : MetavarContext → MVarId → Expr → MetavarContext := hold Lean.assignExp
def keepContains : String → Char → Bool := hold String.Internal.containsImpl
def keepFoldl := hold @String.Internal.foldlImpl
def keepIsEmpty := hold @String.Internal.isEmptyImpl
def keepOffset := hold @String.Internal.offsetOfPosImpl
def keepPosOf := hold @String.Internal.posOfImpl
def keepPushn := hold @String.Internal.pushnImpl
def keepSubBeq := hold @Substring.Raw.Internal.beqImpl
end keep

def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'A'.toNat + 10

partial def unescList : List Char → List Char
  | '%' :: a :: b :: rest => Char.ofNat (hexVal a * 16 + hexVal b) :: unescList rest
  | c :: rest => c :: unescList rest
  | [] => []

def unesc (s : String) : String :=
  if s == "%" then "" else String.ofList (unescList s.toList)

def tail (s : String) : String := String.ofList (s.toList.drop 1)

abbrev Toks := Array String

def tok (ts : Toks) (i : Nat) : String := ts[i]?.getD "?"

partial def nameParts (ts : Toks) (n : Name) (j : Nat) : Nat → Name × Nat
  | 0 => (n, j)
  | k + 1 =>
    let t := tok ts j
    let n' := if t.toList.head? == some 'n' then Name.mkNum n (tail t).toNat! else Name.mkStr n (unesc (tail t))
    nameParts ts n' (j + 1) k

def name (ts : Toks) (i : Nat) : Name × Nat :=
  nameParts ts .anonymous (i + 2) (tok ts (i + 1)).toNat!

partial def level (ts : Toks) (i : Nat) : Level × Nat :=
  match tok ts i with
  | "0" => (.zero, i + 1)
  | "+" => let (l, j) := level ts (i + 1); (.succ l, j)
  | "M" => let (a, j) := level ts (i + 1); let (b, k) := level ts j; (.max a b, k)
  | "I" => let (a, j) := level ts (i + 1); let (b, k) := level ts j; (.imax a b, k)
  | "u" => let (n, j) := name ts (i + 1); (.param n, j)
  | _ => let (n, j) := name ts (i + 1); (.mvar ⟨n⟩, j)

partial def levels (ts : Toks) (acc : List Level) (i : Nat) : Nat → List Level × Nat
  | 0 => (acc.reverse, i)
  | k + 1 => let (l, j) := level ts i; levels ts (l :: acc) j k

def binfo : String → BinderInfo
  | "1" => .implicit | "2" => .strictImplicit | "3" => .instImplicit | _ => .default

def value (ts : Toks) (i : Nat) : DataValue × Nat :=
  match tok ts i with
  | "vs" => (.ofString (unesc (tok ts (i + 1))), i + 2)
  | "vb" => (.ofBool (tok ts (i + 1) == "1"), i + 2)
  | "vn" => (.ofNat (tok ts (i + 1)).toNat!, i + 2)
  | _ => let (n, j) := name ts (i + 1); (.ofName n, j)

mutual
partial def expr (ts : Toks) (i : Nat) : Expr × Nat :=
  match tok ts i with
  | "b" => (.bvar (tok ts (i + 1)).toNat!, i + 2)
  | "f" => let (n, j) := name ts (i + 1); (.fvar ⟨n⟩, j)
  | "m" => let (n, j) := name ts (i + 1); (.mvar ⟨n⟩, j)
  | "s" => let (l, j) := level ts (i + 1); (.sort l, j)
  | "c" => let (n, j) := name ts (i + 1); let (ls, k) := levels ts [] (j + 1) (tok ts j).toNat!; (.const n ls, k)
  | "a" => let (f, j) := expr ts (i + 1); let (a, k) := expr ts j; (.app f a, k)
  | "l" => binder ts i true
  | "p" => binder ts i false
  | "t" =>
    let (n, j) := name ts (i + 1); let (t, k) := expr ts j; let (v, l) := expr ts k
    let (b, m) := expr ts l; (.letE n t v b (tok ts m == "1"), m + 1)
  | "n" => (.lit (.natVal (tok ts (i + 1)).toNat!), i + 2)
  | "S" => (.lit (.strVal (unesc (tok ts (i + 1)))), i + 2)
  | "d" => mdata ts [] (i + 2) (tok ts (i + 1)).toNat!
  | _ => let (n, j) := name ts (i + 1); let (e, k) := expr ts (j + 1); (.proj n (tok ts j).toNat! e, k)
partial def binder (ts : Toks) (i : Nat) (lam : Bool) : Expr × Nat :=
  let (n, j) := name ts (i + 1); let bi := binfo (tok ts j)
  let (t, k) := expr ts (j + 1); let (b, l) := expr ts k
  (if lam then .lam n t b bi else .forallE n t b bi, l)
partial def mdata (ts : Toks) (acc : List (Name × DataValue)) (i : Nat) : Nat → Expr × Nat
  | 0 => let (e, j) := expr ts i; (.mdata ⟨acc.reverse⟩ e, j)
  | k + 1 => let (n, j) := name ts i; let (v, l) := value ts j; mdata ts ((n, v) :: acc) l k
end

/-! Printing: a structural dump (short results in full, long ones by size and hash). -/

def nm (n : Name) : String := toString n

partial def lvl : Level → String
  | .zero => "0" | .succ l => s!"(+ {lvl l})" | .max a b => s!"(max {lvl a} {lvl b})"
  | .imax a b => s!"(imax {lvl a} {lvl b})" | .param n => nm n | .mvar m => s!"?{nm m.name}"

partial def dump : Expr → String
  | .bvar i => s!"#{i}" | .fvar f => s!"!{nm f.name}" | .mvar m => s!"?{nm m.name}"
  | .sort l => s!"(S {lvl l})" | .const n ls => s!"{nm n}.\{{",".intercalate (ls.map lvl)}}"
  | .app f a => s!"({dump f} {dump a})"
  | .lam n t b bi => s!"(fun {nm n}:{repr bi} {dump t} {dump b})"
  | .forallE n t b bi => s!"(pi {nm n}:{repr bi} {dump t} {dump b})"
  | .letE n t v b nd => s!"(let {nm n} {nd} {dump t} {dump v} {dump b})"
  | .lit (.natVal v) => toString v | .lit (.strVal s) => s.quote
  | .mdata m e => s!"(md {m.entries.length} {dump e})" | .proj s i e => s!"({dump e}.{nm s}.{i})"

def sig (e : Expr) : String :=
  let d := dump e
  let body := if d.length ≤ 160 then d else s!"<{d.length} chars>"
  s!"{e.data.toNat} {body}"

unsafe def same (a b : Expr) : String := if ptrEq a b then "=" else "~"

/-! The functions under test on one case. -/

def fvars (k : Nat) : Array Expr := (Array.range k).map fun i => .fvar ⟨.mkNum `x i⟩

/-- A case's leading binders (at most four) taken off, their count and the body. -/
partial def strip : Expr → Nat → Nat × Expr
  | .lam _ _ b _, k + 1 => let (n, e) := strip b k; (n + 1, e)
  | .forallE _ _ b _, k + 1 => let (n, e) := strip b k; (n + 1, e)
  | e, _ => (0, e)

def isConstApp (e : Expr) : Bool := e.isApp && e.getAppFn.isConst

def step (e : Expr) : Expr.FindStep :=
  if e.isConst then .found else if e.isLambda then .done else .visit

def swapNat (e : Expr) : Option Expr :=
  match e with
  | .const `Nat [] => some (.const `Int [])
  | .bvar 0 => some (.fvar ⟨`y⟩)
  | _ => none

def opt : Option Expr → String
  | none => "none" | some e => sig e

/-! instantiateMVars (library/instantiate_mvars.cpp): metavariable contexts made here (`ctx k`, its
bits choosing assignments), expressions and levels instantiated in each; printed: the result,
whether it is the input itself, and each assignment the call wrote back. -/

def mi (s : String) : MVarId := ⟨.mkSimple s⟩
def li (s : String) : LMVarId := ⟨.mkSimple s⟩
def mv (s : String) : Expr := .mvar (mi s)
def fv (s : String) : Expr := .fvar ⟨.mkSimple s⟩
def cn (s : String) : Expr := .const (.mkSimple s) []
def lm (s : String) : Level := .mvar (li s)
def lam1 (n : String) (b : Expr) : Expr := .lam (.mkSimple n) (cn "T") b .default
def ap (f : Expr) (xs : List Expr) : Expr := xs.foldl .app f

def setE (m : MetavarContext) (s : String) (e : Expr) : MetavarContext :=
  { m with eAssignment := m.eAssignment.insert (mi s) e }
def setL (m : MetavarContext) (s : String) (l : Level) : MetavarContext :=
  { m with lAssignment := m.lAssignment.insert (li s) l }
def delay (m : MetavarContext) (d : String) (xs : List String) (p : String) : MetavarContext :=
  { m with dAssignment := m.dAssignment.insert (mi d) { fvars := (xs.map fv).toArray, mvarIdPending := mi p } }

/-- Context k: bit 0 assigns ?c, bit 1 ?r, bit 2 the level ?w and ?q. -/
def ctx (k : Nat) : MetavarContext := Id.run do
  let sx := ap (cn "S") [fv "x"]
  let mut m : MetavarContext := {}
  m := setE m "a" (ap (cn "f") [mv "b", mv "b"])
  m := setE m "b" (ap (cn "g") [mv "c"])
  m := setE m "h" (lam1 "x" (lam1 "y" (ap (cn "h") [.bvar 1, .bvar 0])))
  m := setE m "k" (lam1 "x" (.letE `y (cn "T") (.bvar 0) (ap (.bvar 0) [.bvar 1]) false))
  m := setE m "md" (.mdata KVMap.empty (lam1 "x" (ap (cn "m") [.bvar 0])))
  m := setE m "s" (.sort (lm "u"))
  m := setE m "f" (lam1 "a" (lam1 "b" (lam1 "c" (ap (.bvar 2) [.bvar 0, mv "a"]))))
  m := setE m "p1" (ap (cn "P") [sx, fv "y", sx, mv "b"])
  m := setE m "p2" (lam1 "w" (ap (fv "x") [.bvar 0]))
  m := setE m "p3" (lam1 "v" (ap (mv "d1") [fv "x", ap (fv "x") [.bvar 0]]))
  m := setE m "p5" (ap (cn "Q") [fv "x", mv "r"])
  m := setE m "p6" (lam1 "z" (ap (fv "y") [fv "x", .bvar 0]))
  m := setE m "p7" (ap (mv "d5") [fv "x"])
  m := setE m "p8" (mv "a")
  m := setL m "u" (.succ (lm "v"))
  m := setL m "v" (.max (lm "w") (.succ .zero))
  m := setL m "m" (lm "u")
  m := delay m "d1" ["x", "y"] "p1"
  m := delay m "d2" ["x"] "p2"
  m := delay m "d3" ["x"] "p3"
  m := delay m "d4" ["x"] "p4"
  m := delay m "d5" ["x"] "p5"
  m := delay m "d6" ["x", "y"] "p6"
  m := delay m "d7" ["x"] "p7"
  m := delay m "d8" ["x"] "p8"
  if k % 2 == 1 then m := setE m "c" (cn "c0")
  if k / 2 % 2 == 1 then m := setE m "r" (ap (cn "R") [mv "a"])
  if k / 4 % 2 == 1 then
    m := setL m "w" .zero
    m := setE m "q" (ap (mv "h") [cn "q0"])
  return m

def mvarExprs : List Expr :=
  let sb := ap (cn "G") [mv "b"]
  let sd := ap (mv "d1") [cn "A", .bvar 0]
  let s2 := ap (mv "d2") [fv "y"]
  [ mv "a", mv "b", mv "z", ap (cn "F") [sb, sb, sb],
    ap (mv "h") [cn "x1", cn "x2"], ap (mv "h") [cn "x1"], ap (mv "h") [cn "x1", cn "x2", cn "x3"],
    ap (mv "k") [cn "x1", cn "x2"], ap (mv "md") [cn "x1", cn "x2"],
    .sort (lm "u"), .const `C [lm "u", lm "w", .max (lm "v") (lm "u"), .imax (lm "w") (lm "v")],
    ap (mv "s") [mv "a"], ap (mv "q") [mv "q"],
    ap (mv "d1") [cn "A", cn "B"], ap (mv "d1") [cn "A"], ap (mv "d1") [cn "A", cn "B", cn "C"],
    mv "d1", lam1 "z" (ap (mv "d2") [.bvar 0]),
    lam1 "z" (lam1 "z2" (ap (mv "d3") [ap (.bvar 1) [.bvar 0]])),
    lam1 "z" (ap (mv "d3") [lam1 "q" (ap (.bvar 1) [.bvar 0])]),
    ap (mv "d4") [cn "A"], ap (mv "d5") [cn "A"], ap (mv "d7") [cn "A"], ap (mv "d8") [cn "A"],
    ap (mv "d6") [cn "A", cn "B", cn "C"],
    .letE `l (cn "T") (ap (mv "d1") [fv "x", fv "y"]) (ap (mv "d2") [.bvar 0]) false,
    .mdata (KVMap.empty.insert `k (.ofNat 1)) (ap (mv "d1") [mv "a", fv "x"]),
    .proj `P 0 (ap (mv "d6") [mv "b", fv "y", cn "C"]),
    .forallE `a (mv "s") (ap (mv "d2") [.bvar 0]) .implicit,
    lam1 "z" (ap (cn "F") [sd, sd]), ap (fv "x") [mv "a", fv "y"], ap (mv "d1") [s2, s2],
    lam1 "z" (ap (mv "d1") [ap (mv "d2") [.bvar 0], ap (mv "d7") [.bvar 0]]) ]

def mvarLevels : List Level :=
  [ lm "u", .succ (lm "v"), .max (lm "u") (lm "u"), .imax (lm "w") (lm "u"), lm "w", lm "m",
    .param `p, .max (.param `p) (lm "v"), .imax (lm "v") (.succ (lm "m")) ]

def enames : List String := ["a", "b", "c", "h", "k", "md", "s", "f", "q", "r", "p1", "p2", "p3", "p5", "p6", "p7", "p8"]
def lnames : List String := ["u", "v", "w", "m"]

unsafe def changed (a b : Option α) : Bool :=
  match a, b with
  | some x, some y => !ptrEq x y
  | none, none => false
  | _, _ => true

unsafe def wrote (m0 m1 : MetavarContext) : String :=
  let es := enames.filterMap fun s =>
    let b := m1.eAssignment.find? (mi s)
    if changed (m0.eAssignment.find? (mi s)) b then some s!"{s}={opt b}" else none
  let ls := lnames.filterMap fun s =>
    let b := m1.lAssignment.find? (li s)
    if changed (m0.lAssignment.find? (li s)) b then some s!"{s}={(b.map lvl).getD "none"}" else none
  " ".intercalate (es ++ ls)

/-- Every pair of the expressions above (and of their instantiations in context 1) compared:
for each, its row of `eqv equal lt quickLt` against each, as bits. -/
def pairLines (first : Nat) : Array String := Id.run do
  let es := mvarExprs ++ mvarExprs.map fun e => (instantiateExprMVarsImp (ctx 1) e).2
  let bit (b : Bool) : String := if b then "1" else "0"
  let mut out : Array String := #[]
  for a in es.drop first, i in [first:es.length] do
    let row := es.map fun b => bit (a.eqv b) ++ bit (a.equal b) ++ bit (a.lt b) ++ bit (a.quickLt b)
    out := out.push s!"pairs {i} {String.join row}"
  return out

/-- Each expression and level of the lists instantiated in each of the eight contexts. -/
unsafe def mvarLines (first : Nat) : Array String := Id.run do
  let mut out : Array String := #[]
  for k in [first:8] do
    let m := ctx k
    for e in mvarExprs, i in [0:mvarExprs.length] do
      let (m', r) := instantiateExprMVarsImp m e
      out := out.push s!"mvars {k} {i} {sig r} {same r e}"
      out := out.push s!"wrote {wrote m m'}"
    for l in mvarLevels, i in [0:mvarLevels.length] do
      let (m', r) := instantiateLevelMVarsImp m l
      out := out.push s!"lmvars {k} {i} {lvl r} {ptrEq r l} {wrote m m'}"
  return out

unsafe def caseLines (e next : Expr) : List String :=
  let (k, b) := strip e 4
  let xs := fvars k
  let x0 := Expr.fvar ⟨`z⟩
  let i1 := b.instantiate xs
  let lifted := b.liftLooseBVars 0 2
  let lowered := lifted.lowerLooseBVars 2 2
  let rn := e.replace swapNat
  let im := (instantiateExprMVarsImp (ctx 7) e).2
  [ s!"data {sig e}",
    s!"body {k} {sig b} range {b.looseBVarRange}",
    s!"inst {sig i1} {same i1 b}",
    s!"inst1 {sig (b.instantiate1 x0)}",
    s!"instRev {sig (b.instantiateRev xs)}",
    s!"instRange {sig (b.instantiateRange (min 1 k) k (xs.push x0))}",
    s!"instRevRange {sig (b.instantiateRevRange 0 k (xs.push x0))}",
    s!"abs {sig (i1.abstract xs)} {(i1.abstract xs) == b}",
    s!"absRange {sig (i1.abstractRange (k / 2) xs)}",
    s!"lift {sig lifted} {same lifted b}",
    s!"lift13 {sig (b.liftLooseBVars 1 3)}",
    s!"lower {sig lowered} {same lowered b} {lowered.eqv b} {lowered.equal b}",
    s!"lower10 {sig (b.lowerLooseBVars 1 0)}",
    s!"loose {(List.range (k + 2)).map b.hasLooseBVar}",
    s!"eqv {e.eqv next} {e.equal next} {e.eqv e} {b.eqv lowered}",
    s!"replace {sig rn} {same rn e}",
    s!"find {opt (e.find? isConstApp)} {opt (e.find? Expr.isMVar)}",
    s!"findExt {opt (e.findExt? step)}",
    s!"lt {e.lt next} {next.lt e} {e.quickLt next} {next.quickLt e} {e.lt e} {b.lt e}",
    s!"mvars {sig im} {same im e}" ]

def casesText : String :=
CASES

def cases : Array Expr := Id.run do
  let mut out := #[]
  for line in casesText.splitOn "\n" do
    if line.isEmpty then continue
    out := out.push (expr (line.splitOn " ").toArray 0).1
  return out

/-- The report of the cases from `first` on (an argument, so that Lean's compiler does not make
the report a constant computed when the module is initialised). -/
unsafe def report (first : Nat) : String := Id.run do
  let cs := cases
  let mut out : Array String := #[]
  for h : i in [first:cs.size] do
    let next := cs[(i + 1) % cs.size]!
    out := out.push s!"case {i}"
    out := out ++ (caseLines cs[i] next).toArray
  out := out ++ mvarLines first ++ pairLines first
  return "\n".intercalate out.toList

/-- The data lines alone (expr-mk-data and expr-mk-app-data, before the other functions exist). -/
def dataReport (first : Nat) : String := Id.run do
  let cs := cases
  let mut out : Array String := #[]
  for h : i in [first:cs.size] do
    out := out.push s!"case {i}"
    out := out.push s!"data {sig cs[i]}"
  return "\n".intercalate out.toList

end BridgeTest
