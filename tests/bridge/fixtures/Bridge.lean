/-
The bridge's differential test (tests/bridge/, docs/development/BRIDGE.md): Lean code that
decodes expressions from text with Lean's own constructors, runs on each the functions Lean
4.35.0 implements in C++ (kernel/instantiate.cpp, abstract.cpp, expr.cpp, replace_fn.cpp,
for_each_fn.cpp, expr_eq_fn.cpp, library/expr_lt.cpp, instantiate_mvars.cpp, scope_cache.h, level.cpp) and
prints what each gives. `report ()` is run twice: by pinned Lean (`#eval`, its C++) and by
`bin/leanforth run` on the seed of this file (the bridge's Forth); the lines must agree.
scripts/bridge_fixtures.py writes tests/bridge/fixtures/BridgeTest.lean from this template, its
cases (tests/bridge/make_cases.lean's, then the review's probe cases) in place of the line CASES
below.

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
/-! What bridge/lctx.fs and bridge/inductive.fs call to build recursors. -/
def keepConsume := hold Lean.Expr.consumeTypeAnnotations
def keepInfer := hold Lean.Expr.inferImplicit
def keepHeadBeta := hold Lean.Expr.headBeta
def keepLevelParams := hold Lean.Expr.instantiateLevelParams
def keepNeverZero := hold Lean.Level.isNeverZero
def keepAfter := hold Lean.Name.appendAfter
def keepPrefix := hold Lean.Name.replacePrefix
def keepIndexAfter := hold Lean.Name.appendIndexAfter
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

/-! The review's probes (docs/development/forth-reviews/2026-12-19-translation-bridge.md, finding
M1), each built from `n` (0 at run time) so that no node is a closed term the compiler shares:
instantiateMVars in `ctxP` (delayed mvars whose values are lifted again: lift_fn's cache, its
redirect and its origins), levels that reach each branch of mk_max and mk_imax, the input itself
or a copy, the C++'s 32-bit cuts, and every pair of two separately built lists of terms (`pp`,
eqv, equal, lt and quickLt of row i against column j). `shareSig` prints which nodes of a
result are one object. -/

/-- A node's children, in the order `shareSig` visits them. -/
def children : Expr → List Expr
  | .app f a => [f, a] | .lam _ t b _ => [t, b] | .forallE _ t b _ => [t, b]
  | .letE _ t v b _ => [t, v, b] | .mdata _ e => [e] | .proj _ _ e => [e] | _ => []

/-- The sharing in e: `k=j` for each node k (in preorder; the children of a node met before not
visited again) that is the object node j is; `-` for none, `+` at the end past 400 nodes. -/
unsafe def shareSig (e : Expr) : String := Id.run do
  let mut seen : Array Expr := #[]
  let mut out : Array String := #[]
  let mut todo : List Expr := [e]
  for _ in [0:400] do
    match todo with
    | [] => break
    | x :: rest =>
      todo := rest
      match seen.findIdx? (ptrEq · x) with
      | some j => out := out.push s!"{seen.size}={j}"
      | none => todo := children x ++ todo
      seen := seen.push x
  if !todo.isEmpty then out := out.push "+"
  return if out.isEmpty then "-" else ",".intercalate out.toList

def ctxP : MetavarContext := Id.run do
  let mut m : MetavarContext := {}
  m := delay m "dA" ["x"] "pA"
  m := setE m "pA" (lam1 "w" (ap (mv "dB") [ap (cn "G") [fv "x"]]))
  m := delay m "dB" ["y"] "pB"
  m := setE m "pB" (lam1 "v" (fv "y"))
  m := delay m "dC" ["x"] "pC"
  m := setE m "pC" (lam1 "w" (ap (mv "dD") [ap (cn "G") [fv "x"], ap (cn "H") [fv "x"]]))
  m := delay m "dD" ["y", "u"] "pD"
  m := setE m "pD" (lam1 "v" (lam1 "t" (ap (mv "dE") [ap (cn "K") [fv "y", fv "u"]])))
  m := delay m "dE" ["q"] "pE"
  m := setE m "pE" (lam1 "s" (ap (fv "q") [fv "q"]))
  m := delay m "d0" [] "p0"
  m := setE m "p0" (lam1 "q" (ap (cn "Z") [.bvar 0, mv "e1"]))
  m := setE m "e1" (cn "E1")
  m := delay m "dd" ["x", "x"] "pd"
  m := setE m "pd" (ap (cn "D") [fv "x"])
  m := delay m "dX" ["x"] "pX"
  m := setE m "pX" (ap (cn "X") [ap (mv "dd") [cn "a1", cn "a2"], fv "x"])
  m := setE m "c1" (mv "c2")
  m := setE m "c2" (ap (cn "C2") [mv "c3", mv "c3"])
  m := setE m "c3" (lam1 "x" (ap (cn "C3") [.bvar 0]))
  m := setL m "l1" (.max (lm "l2") (lm "l2"))
  m := setL m "l2" (.succ (lm "l3"))
  m := setL m "l3" (.imax (lm "l4") .zero)
  m := delay m "dL" ["x"] "pL"
  m := setE m "pL" (lam1 "a" (lam1 "b" (ap (fv "x") [.bvar 1, .bvar 0])))
  m := delay m "dU" ["x"] "pU"
  m := delay m "dN" ["x"] "pN"
  m := setE m "pN" (ap (cn "N") [mv "free", ap (mv "dA") [fv "x"]])
  m := delay m "dY" ["x"] "pY"
  m := setE m "pY" (ap (mv "dY") [fv "x"])
  -- a lift at cutoff 1 of a result lifted by 3 (the redirect to its origin, by 4, a cache hit)
  m := delay m "dF" ["x"] "pF"
  m := setE m "pF" (lam1 "w1" (lam1 "w2" (ap (mv "dG") [lam1 "q" (ap (cn "G") [fv "x"])])))
  m := delay m "dG" ["y"] "pG"
  m := setE m "pG" (lam1 "v" (ap (cn "P") [fv "y", lam1 "t" (fv "x")]))
  -- one value lifted twice by one amount (a cache hit), and by two amounts
  m := delay m "dH" ["x"] "pH"
  m := setE m "pH" (lam1 "w" (ap (cn "P") [fv "x", fv "x", lam1 "t" (fv "x")]))
  -- pending values with a let, an mdata and a projection (lifted, resolvable or not)
  let kvm := KVMap.empty.insert `k (.ofNat 1)
  m := delay m "dM" ["x"] "pM"
  m := setE m "pM" (lam1 "w" (.letE `l (ap (cn "G") [fv "x"]) (ap (mv "dB") [ap (cn "F") [fv "x", .bvar 0]])
    (.mdata kvm (.proj `P 0 (ap (mv "dB") [fv "x"]))) false))
  m := delay m "dM2" ["x"] "pM2"
  m := setE m "pM2" (lam1 "w" (.letE `l (cn "T") (mv "free") (fv "x") false))
  m := delay m "dM3" ["x"] "pM3"
  m := setE m "pM3" (lam1 "w" (.mdata kvm (ap (cn "F") [fv "x", mv "free"])))
  m := delay m "dM4" ["x"] "pM4"
  m := setE m "pM4" (lam1 "w" (.proj `P 0 (ap (mv "free") [fv "x"])))
  m := delay m "dM5" ["x"] "pM5"
  m := setE m "pM5" (lam1 "w" (ap (mv "dB") [mv "free"]))
  m := delay m "dM6" ["x"] "pM6"
  m := setE m "pM6" (lam1 "w" (ap (fv "x") [lam1 "t" (ap (cn "F") [fv "x", .bvar 0, ap (cn "G") [fv "x"]])]))
  -- levels for mk_max's and mk_imax's branches
  m := setL m "l5" (.max (.param `u) (.param `v))
  m := setL m "l6" .zero
  m := setL m "l7" (.succ .zero)
  m := setL m "l8" (.succ (.succ .zero))
  m := setL m "l9" (.param `u)
  -- the re-check's probe (docs/development/forth-reviews/2026-12-19-translation-bridge-recheck.md,
  -- finding M1; names q...): three deep, qA -> qB -> qC, each lifting an argument with a loose
  -- bvar under a binder; a delayed mvar applied to an argument that holds itself is the case
  -- whose inner scope's results hold only in that scope (scope_cache's merge of result scopes)
  m := delay m "qA" ["x"] "qa"
  m := setE m "qa" (lam1 "w" (ap (mv "qB") [ap (cn "F") [fv "x", .bvar 0]]))
  m := delay m "qB" ["y"] "qb"
  m := setE m "qb" (lam1 "v" (ap (mv "qC") [ap (cn "G") [fv "y", .bvar 0]]))
  m := delay m "qC" ["z"] "qc"
  m := setE m "qc" (lam1 "u" (ap (cn "K") [fv "z", .bvar 0]))
  m := delay m "qD" ["x", "y", "z"] "qd"
  m := setE m "qd" (lam1 "w" (ap (cn "D") [fv "x", fv "y", fv "z", .bvar 0]))
  -- let, mdata and proj inside the pending value (both nondep values)
  m := delay m "qE" ["x"] "qe"
  m := setE m "qe" (lam1 "w" (.letE `l (fv "x") (ap (cn "G") [fv "x", .bvar 0])
    (.mdata kvm (.proj `P 1 (ap (.bvar 0) [fv "x", .bvar 1]))) false))
  m := delay m "qE1" ["x"] "qe1"
  m := setE m "qe1" (lam1 "w" (.letE `l (fv "x") (ap (cn "G") [fv "x", .bvar 0])
    (.mdata kvm (.proj `P 1 (ap (.bvar 0) [fv "x", .bvar 1]))) true))
  -- a pending value with an assigned mvar applied (beta) and an assigned leaf
  m := delay m "qF" ["x"] "qf"
  m := setE m "qf" (lam1 "w" (ap (mv "qg") [fv "x"]))
  m := setE m "qg" (lam1 "t" (ap (cn "T2") [.bvar 0, mv "qh"]))
  m := setE m "qh" (cn "H0")
  -- unresolvable: pending unassigned, or its value holds an unassigned mvar
  m := delay m "qU" ["x"] "qnone"
  m := delay m "qV" ["x"] "qv"
  m := setE m "qv" (lam1 "w" (ap (mv "qfree") [fv "x"]))
  -- sorts with level mvars inside a pending value
  m := delay m "qS" ["x"] "qs"
  m := setE m "qs" (lam1 "w" (.forallE `t (.sort (lm "qu")) (ap (fv "x") [.bvar 0, .bvar 1]) .default))
  m := setE m "qlam" (lam1 "t" (ap (cn "L") [.bvar 0]))
  m := setE m "qk" (ap (.const `C [lm "qv"]) [cn "A"])
  -- the pending value is not a lambda (extra arguments by mk_rev_app); no fvars
  m := delay m "qN" ["x"] "qn"
  m := setE m "qn" (ap (cn "N") [fv "x"])
  m := delay m "qZ" [] "qz0"
  m := setE m "qz0" (lam1 "t" (ap (cn "Z") [.bvar 0]))
  -- a regular mvar assigned to a delayed one
  m := setE m "qm" (mv "qA")
  -- the inner pending value uses the outer fvar; and an inner fvar of the outer's name
  m := delay m "qA2" ["x"] "qa2"
  m := setE m "qa2" (lam1 "w" (ap (mv "qB2") [.bvar 0]))
  m := delay m "qB2" ["y"] "qb2"
  m := setE m "qb2" (lam1 "v" (ap (fv "x") [fv "y", .bvar 0]))
  m := delay m "qA3" ["x"] "qa3"
  m := setE m "qa3" (lam1 "w" (ap (mv "qB3") [ap (fv "x") [.bvar 0]]))
  m := delay m "qB3" ["x"] "qb3"
  m := setE m "qb3" (lam1 "v" (ap (fv "x") [.bvar 0, .bvar 1]))
  m := setL m "qu" (.max (lm "qv") (.param `p))
  m := setL m "qv" (.succ (lm "qw"))
  m := setL m "qz" .zero
  m := setL m "qy" (.imax (lm "qw") (lm "qz"))
  return m

def pnames : List String :=
  ["pA", "pB", "pC", "pD", "pE", "p0", "pd", "pX", "c1", "c2", "c3", "pL", "pN", "pY", "e1", "pF",
   "pG", "pH", "pM", "pM2", "pM3", "pM4", "pM5", "pM6",
   "qa", "qb", "qc", "qd", "qe", "qe1", "qf", "qg", "qh", "qv", "qs", "qlam", "qk", "qn", "qz0",
   "qm", "qa2", "qb2", "qa3", "qb3"]

unsafe def wroteP (m0 m1 : MetavarContext) : String :=
  let es := pnames.filterMap fun s =>
    let b := m1.eAssignment.find? (mi s)
    if changed (m0.eAssignment.find? (mi s)) b then some s!"{s}={opt b}" else none
  let ls := ["l1", "l2", "l3", "l4", "qu", "qv", "qw", "qz", "qy"].filterMap fun s =>
    let b := m1.lAssignment.find? (li s)
    if changed (m0.lAssignment.find? (li s)) b then some s!"{s}={(b.map lvl).getD "none"}" else none
  " ".intercalate (es ++ ls)

def probeExprs (n : Nat) : List Expr :=
  let z := Expr.bvar n
  let fz := ap (cn "F") [z]
  let s := ap (mv "c1") [z]
  [ lam1 "z" (ap (mv "dA") [fz]),
    lam1 "z" (lam1 "z2" (ap (mv "dC") [ap (cn "F") [.bvar (n+1), z]])),
    ap (mv "dA") [cn "A"], lam1 "z" (ap (mv "dA") [z]),
    lam1 "z" (lam1 "y" (ap (mv "dA") [ap (cn "F") [.bvar (n+1)]])),
    mv "d0", ap (mv "d0") [cn "A"], ap (mv "d0") [cn "A", cn "B"],
    ap (mv "dX") [cn "B"], lam1 "z" (ap (mv "dX") [z]), ap (mv "dd") [cn "a", cn "b"],
    mv "c1", ap (mv "c1") [cn "A"], ap (cn "F") [mv "c1", mv "c2"],
    .sort (lm "l1"), .const `K [lm "l1", lm "l3", .max (lm "l1") (lm "l2")],
    ap (mv "dL") [cn "A", cn "B", cn "C"], ap (mv "dL") [cn "A", cn "B"],
    lam1 "z" (ap (mv "dL") [z, z, z]), ap (mv "dU") [cn "A"],
    ap (mv "dN") [cn "A"], lam1 "z" (ap (mv "dN") [z]), ap (mv "dY") [cn "A"],
    lam1 "z" (ap (cn "P") [s, s]),
    .letE `l (cn "T") (ap (mv "dA") [cn "A"]) (ap (mv "dA") [z]) true,
    .mdata (KVMap.empty.insert `k (.ofNat 1)) (lam1 "z" (ap (mv "dA") [fz])),
    .proj `P 1 (lam1 "z" (ap (mv "dC") [fz])),
    lam1 "z" (ap (cn "P") [ap (mv "dA") [fz], ap (mv "dA") [fz]]),
    lam1 "z" (let t := ap (mv "dA") [fz]; ap (cn "P") [t, t]),
    lam1 "z" (ap (mv "dF") [fz]), lam1 "z" (ap (mv "dH") [fz]),
    lam1 "z" (lam1 "z2" (ap (mv "dH") [ap (cn "F") [.bvar (n+1), z]])) ]

/-- An argument with a metadata node, a projection and a let that have loose bound variables
(lifted when substituted under a binder). -/
def liftArg (n : Nat) : Expr :=
  let z := Expr.bvar n
  .mdata (KVMap.empty.insert `k (.ofNat 1))
    (.proj `P 0 (.letE `l (cn "T") (ap (cn "F") [z]) (ap (cn "H") [.bvar 0, z]) false))

def liftExprs (n : Nat) : List Expr :=
  let z := Expr.bvar n
  let a := liftArg n
  [ lam1 "z" (ap (mv "dA") [a]), lam1 "z" (ap (mv "dM") [a]), lam1 "z" (ap (mv "dH") [a]),
    lam1 "z" (lam1 "y" (ap (mv "dH") [ap (cn "F") [.bvar (n + 1), a]])),
    lam1 "z" (ap (mv "dM") [cn "A"]), ap (mv "dM") [cn "A"], ap (mv "dM2") [cn "A"],
    ap (mv "dM3") [cn "A"], ap (mv "dM4") [cn "A"], lam1 "z" (ap (mv "dM2") [z]),
    lam1 "z" (ap (cn "F") [ap (mv "dA") [ap (cn "F") [z]], fv "free"]),
    lam1 "z" (ap (cn "F") [ap (mv "dM") [a], ap (mv "dM") [a]]),
    lam1 "z" (ap (mv "dF") [a]), lam1 "z" (ap (mv "dG") [a]), ap (mv "dM5") [cn "A"],
    lam1 "z" (ap (mv "dM6") [lam1 "q" (ap (cn "F") [.bvar (n + 1), ap (cn "G") [.bvar (n + 1), .bvar 0]])]),
    lam1 "z" (ap (mv "dM6") [lam1 "q" (ap (cn "F") [.bvar (n + 1), ap (cn "G") [.bvar (n + 1), .bvar 0]]), z]) ]

/-- The re-check's probe in ctxP's q... mvars (finding M1): delayed chains three deep with
lifted arguments under one to three binders, extra arguments and none, pending values with a
let, mdata and a projection, delayed applications in a let, mdata and a projection, a beta
inside a pending value, unresolvable ones, the same argument twice, and a delayed mvar nested
in its own argument (lines 22 and 40). -/
def nestExprs (n : Nat) : List Expr :=
  let z := Expr.bvar n
  let z1 := Expr.bvar (n + 1)
  let z2 := Expr.bvar (n + 2)
  let fz := ap (cn "F") [z]
  let kv := KVMap.empty.insert `k (.ofNat 1)
  let sa := ap (mv "qA") [ap (cn "F") [z]]
  [ lam1 "a" (ap (mv "qA") [fz]), lam1 "a" (lam1 "b" (ap (mv "qA") [ap (cn "P") [z1, z]])),
    ap (mv "qA") [cn "C"], lam1 "a" (ap (mv "qA") [z, cn "X"]), lam1 "a" (mv "qA"),
    lam1 "a" (.letE `l (cn "T") (ap (mv "qA") [z]) (ap (mv "qA") [z]) false),
    lam1 "a" (.mdata kv (ap (mv "qA") [z])), lam1 "a" (.proj `P 0 (ap (mv "qA") [z])),
    lam1 "a" (lam1 "b" (lam1 "c" (ap (mv "qD") [z2, z1, z]))), lam1 "a" (ap (mv "qD") [z, z, z, z]),
    lam1 "a" (lam1 "b" (ap (mv "qE") [ap (cn "F") [z1, z]])),
    lam1 "a" (lam1 "b" (ap (mv "qE1") [ap (cn "F") [z1, z]])),
    lam1 "a" (ap (mv "qF") [fz]), lam1 "a" (ap (mv "qU") [z]), lam1 "a" (ap (mv "qV") [fz]),
    lam1 "a" (ap (cn "P") [sa, sa]), .sort (lm "qu"), .sort (.imax (lm "qv") (lm "qz")),
    .const `K [lm "qu", .succ (lm "qw"), .max (lm "qz") (lm "qv")], lam1 "a" (ap (mv "qS") [z]),
    mv "qk", lam1 "a" (lam1 "b" (lam1 "c" (ap (mv "qA") [ap (cn "F") [z2, z]]))),
    lam1 "a" (ap (mv "qA") [ap (mv "qA") [z]]), lam1 "a" (ap (mv "qA") [ap (mv "qlam") [z]]),
    lam1 "a" (.letE `l (cn "T") (ap (cn "F") [z]) (ap (mv "qA") [z]) false),
    lam1 "a" (.letE `l (ap (mv "qA") [z]) (cn "C") z true), ap (.mdata kv (mv "qA")) [cn "X"],
    lam1 "a" (ap (.proj `P 0 (ap (mv "qA") [z])) [z]), ap (mv "qA") [.bvar 70000],
    lam1 "a" (ap (mv "qA") [.bvar 1048571]), lam1 "a" (ap (mv "qA") [.bvar 1048570]),
    lam1 "a" (ap (mv "qN") [z, cn "B"]), lam1 "a" (ap (mv "qZ") [z]), lam1 "a" (ap (mv "qm") [fz]),
    lam1 "a" (ap (mv "qA2") [fz]), lam1 "a" (ap (mv "qA3") [fz]), .sort (.max (lm "qw") (lm "qw")),
    .sort (.succ (.max (lm "qz") (lm "qv"))), .const `C [.imax (lm "qu") (.succ (lm "qz"))],
    .forallE `a (.sort (lm "qu")) (ap (mv "qS") [z]) .implicit,
    lam1 "a" (lam1 "b" (ap (mv "qA") [ap (mv "qA") [ap (cn "F") [z1, z]]])), .sort (lm "qy") ]

/-- The re-check's levels in ctxP's q... level mvars. -/
def nestLevels (n : Nat) : List Level :=
  let p := Level.param (if n == 0 then `p else `p2)
  [ .max (lm "qz") (lm "qz"), .imax (lm "qz") (lm "qv"), .imax p (lm "qz"),
    .max (.succ (lm "qz")) (.succ (.succ .zero)), .max p (.max p (lm "qw")), lm "qy" ]

def probeLevels : List Level :=
  let u : Level := .param `u
  let v : Level := .param `v
  let w : Level := .param `w
  [ lm "l1", .max (lm "l1") (lm "l3"), .imax (lm "l2") (lm "l3"), .succ (lm "l1"),
    .max (lm "l3") (lm "l2"), .imax (lm "l4") (lm "l1"), .max u (lm "l3"),
    .max (lm "l5") u, .max v (lm "l5"), .max (lm "l6") u, .max u (lm "l6"),
    .max (lm "l7") (lm "l8"), .max (lm "l8") (lm "l7"), .max (.succ (lm "l9")) (lm "l9"),
    .max (lm "l9") (.succ (.succ (lm "l9"))), .max (lm "l9") u, .max (lm "l9") v,
    .imax u (lm "l7"), .imax u (lm "l6"), .imax (lm "l6") v, .imax (lm "l7") v,
    .imax (lm "l9") u, .imax (lm "l9") v, .imax w (.max (lm "l7") u),
    .imax w (.imax u (lm "l7")), .imax w (.imax (lm "l9") v),
    .imax (lm "l9") (.imax u (.succ v)), .imax (lm "l9") (.max (lm "l6") (lm "l9")),
    .imax (lm "l9") (.imax v (.max (lm "l6") (lm "l9"))) ]

/-- Names that the probe's terms depend on `n` for: the name s, or another when n is 1000000. -/
def rn (n : Nat) (s : String) : Name := if n == 1000000 then `other else .mkSimple s
def rnum (n : Nat) (s : String) (k : Nat) : Name := .mkNum (rn n s) (k + n)

def dvs (n : Nat) : List DataValue :=
  [.ofNat (1 + n), .ofNat (2 + n), .ofInt (-3 - n), .ofInt (5 + n), .ofSyntax Syntax.missing,
   .ofString (if n == 1000000 then "q" else "a"), .ofBool (n == 0), .ofBool (n != 0),
   .ofName (rn n "a")]

/-- Names of one hash that differ (a number of 2^64 or more hashes as 17): `k` picks the number. -/
def bigName (n k : Nat) : Name := .mkNum (rn n "B") (2 ^ (64 + k) + n)

/-- Terms that differ at one place and have the hash of a twin, so that the comparison goes
past the hash test and into the child that differs (the two natural numbers 5 and 2^64 + 5 hash
alike, as do names with numbers of 2^64 and more): in each compound's every position, in a
level's and a name's, and in an application's spine. -/
def collidingTerms (n : Nat) : List Expr :=
  let z := Expr.bvar n
  let t := Expr.const (rn n "T") []
  let c := Expr.const (rn n "c") []
  let la := Expr.lit (.natVal (5 + n))
  let lb := Expr.lit (.natVal (2 ^ 64 + 5 + n))
  let b1 := bigName n 0
  let b2 := bigName n 1
  let u : Level := .param (rn n "u")
  let kv (e : Expr) (d : DataValue) : Expr := .mdata (KVMap.empty.insert (rn n "k") d) e
  [ .lam (rn n "x") la z .default, .lam (rn n "x") lb z .default,
    .lam (rn n "x") t la .default, .lam (rn n "x") t lb .default,
    .forallE (rn n "x") la z .default, .forallE (rn n "x") lb z .default,
    .forallE (rn n "x") t la .default, .forallE (rn n "x") t lb .default,
    .letE (rn n "y") la c z false, .letE (rn n "y") lb c z false,
    .letE (rn n "y") t la z false, .letE (rn n "y") t lb z false,
    .letE (rn n "y") t c la false, .letE (rn n "y") t c lb false,
    kv la (.ofNat 1), kv lb (.ofNat 1), kv la (.ofNat 2),
    .proj (rn n "P") n la, .proj (rn n "P") n lb, .proj b1 n z, .proj b2 n z,
    .const b1 [], .const b2 [], .const (rn n "C") [.param b1], .const (rn n "C") [.param b2],
    .const (rn n "C") [u, .param b1], .const (rn n "C") [u, .param b2],
    .fvar ⟨b1⟩, .fvar ⟨b2⟩, .mvar ⟨b1⟩, .mvar ⟨b2⟩,
    .sort (.param b1), .sort (.param b2), .sort (.mvar ⟨b1⟩), .sort (.mvar ⟨b2⟩),
    .sort (.succ (.param b1)), .sort (.succ (.param b2)),
    .sort (.max (.param b1) u), .sort (.max (.param b2) u),
    .sort (.max u (.param b1)), .sort (.max u (.param b2)),
    .sort (.imax (.param b1) u), .sort (.imax (.param b2) u),
    .app c la, .app c lb, .app la c, .app lb c,
    .app (.app c la) z, .app (.app c lb) z, .app (.app c z) la, .app (.app c z) lb,
    .app (.app la c) z, .app (.app lb c) z ]

/-- The terms compared pair by pair, all made at run time from n. -/
def pairTerms (n : Nat) : List Expr :=
  let z := Expr.bvar n
  let t := Expr.const (rn n "T") []
  let c := Expr.const (rn n "c") []
  let u : Level := .param (rn n "u")
  let v : Level := .param (rn n "v")
  let kv (k : String) (d : DataValue) : KVMap := KVMap.empty.insert (rn n k) d
  [ .lam (rn n "x") t z .default, .lam (rn n "y") t z .default, .lam (rn n "x") t z .implicit,
    .forallE (rn n "x") t z .default, .letE (rn n "y") t c z false, .letE (rn n "z") t c z false,
    .letE (rn n "y") t c z true ] ++
  (dvs n).map (fun d => .mdata (kv "k" d) z) ++
  [ .mdata (kv "j" (.ofNat (1 + n))) z, .mdata KVMap.empty z,
    .mdata ((kv "k" (.ofNat (1 + n))).insert (rn n "j") (.ofNat (2 + n))) z,
    .proj (rn n "P") n z, .proj (rn n "P") (1 + n) z, .proj (rn n "Q") n z,
    .lit (.natVal (5 + n)), .lit (.strVal (if n == 1000000 then "q" else "5")),
    .lit (.natVal (2^64 + n)), .sort (.max u v), .sort (.max v u), .sort (.imax u v),
    .sort (.succ u), .sort (.succ v), .sort (.max u (.succ v)), .sort (.succ (.max u v)),
    .sort (.max (.succ u) v), .sort (.mvar ⟨rn n "w"⟩), .sort (.mvar ⟨rnum n "w" 1⟩),
    .const (rn n "C") [u], .const (rn n "C") [u, v], .const (rn n "C") [], .const (rn n "C") [v],
    .const (rn n "C") [u, u], .const (rnum n "C" 1) [], .const (rnum n "Nat" 1) [],
    .const (.mkStr (rn n "Nat") "add") [], .const (.mkNum (.mkStr (rn n "Nat") "add") n) [],
    .const (.mkStr (.mkNum .anonymous (3 + n)) "x") [], .const (.mkNum (.mkNum .anonymous (3 + n)) 4) [],
    .fvar ⟨rn n "x"⟩, .mvar ⟨rn n "x"⟩, .fvar ⟨rnum n "x" 2⟩, .bvar (n + 1),
    .app (.app c z) z, .app (.app c z) c, .app z (.app c z) ] ++ collidingTerms n

/-- `pairTerms` again, as a list of other objects. -/
@[noinline] def pairTermsB (n : Nat) : List Expr := pairTerms n

/-- The probe's lines: `pm`/`pw` (instantiateMVars in ctxP: result, the input itself, its
sharing; the assignments written back), `pl` (levels), `pr`/`pv` (the re-check's
expressions and levels, as `pm`/`pl`), `ps` (sharing after the other
functions), `pc` (the input itself or a copy, the 32-bit cuts), `ph` (hasLooseBVar) and `pp`. -/
unsafe def probeLines (n : Nat) : Array String := Id.run do
  let mut out : Array String := #[]
  let m := ctxP
  for e in probeExprs n, i in [0:100] do
    let (m', r) := instantiateExprMVarsImp m e
    out := out.push s!"pm {i} {sig r} {same r e} {shareSig r}"
    out := out.push s!"pw {i} {wroteP m m'}"
  for e in liftExprs n, i in [0:100] do
    let (m', r) := instantiateExprMVarsImp m e
    out := out.push s!"pq {i} {sig r} {same r e} {shareSig r}"
    out := out.push s!"pw {i} {wroteP m m'}"
  for l in probeLevels, i in [0:100] do
    let (m', r) := instantiateLevelMVarsImp m l
    out := out.push s!"pl {i} {lvl r} {ptrEq r l} {wroteP m m'}"
  for e in nestExprs n, i in [0:100] do
    let (m', r) := instantiateExprMVarsImp m e
    out := out.push s!"pr {i} {sig r} {same r e} {shareSig r}"
    out := out.push s!"pw {i} {wroteP m m'}"
  for l in nestLevels n, i in [0:100] do
    let (m', r) := instantiateLevelMVarsImp m l
    out := out.push s!"pv {i} {lvl r} {ptrEq r l} {wroteP m m'}"
  let z := Expr.bvar n
  let sx := ap (cn "F") [z, cn "Nat"]
  let pe := ap (cn "P") [sx, sx]
  let x0 := Expr.fvar ⟨`w⟩
  let fx := ap (cn "F") [x0]
  let pf := ap (cn "P") [fx, fx]
  let rs := [pe.instantiate1 x0, pe.liftLooseBVars 0 1, pe.replace swapNat, pf.abstract #[x0],
             pe.instantiate #[x0], pe.instantiateRev #[x0], (lam1 "q" pe).instantiate1 x0,
             pf.abstractRange 5 #[x0], pe.lowerLooseBVars 0 0, (pe.liftLooseBVars 0 3).lowerLooseBVars 3 3]
  for r in rs, i in [0:100] do
    out := out.push s!"ps {i} {sig r} {shareSig r}"
  let b1 := ap (cn "F") [.bvar (n + 1), z]
  let hi := Expr.bvar (n + 1048570)
  let checks : List (String × Expr) :=
    [("instRev0", b1.instantiateRev #[]), ("inst0", b1.instantiate #[]),
     ("instRevRange11", b1.instantiateRevRange 1 1 #[x0, x0]),
     ("instRange11", b1.instantiateRange 1 1 #[x0, x0]), ("abs0", pf.abstract #[]),
     ("absR0", pf.abstractRange 0 #[x0]), ("lift0", b1.liftLooseBVars 0 0),
     ("liftBig", b1.liftLooseBVars (2^32) 1), ("liftBigD", b1.liftLooseBVars 0 (2^32 + 1)),
     ("liftNonScalar", b1.liftLooseBVars (2^63) 1), ("liftMax", b1.liftLooseBVars (2^63 - 1) 1),
     ("lowerBig", b1.lowerLooseBVars (2^32 + 1) 1), ("lowerLt", b1.lowerLooseBVars 0 1),
     ("lowerD0", b1.lowerLooseBVars (2^32) (2^32)),
     ("liftHuge", (Expr.bvar (n + 65536)).liftLooseBVars 0 983000),
     ("instHigh", hi.instantiate1 x0), ("instRevHigh", hi.instantiateRev #[x0, x0, x0])]
  for (name, r) in checks do
    out := out.push s!"pc {name} {sig r} {same r b1}"
  let hb := [b1.hasLooseBVar (2^32 + 1), b1.hasLooseBVar (2^32), b1.hasLooseBVar (2^63),
             b1.hasLooseBVar 1, b1.hasLooseBVar 2, hi.hasLooseBVar 1048570,
             (lam1 "q" (Expr.bvar (n + 65536))).hasLooseBVar 65535]
  out := out.push s!"ph {hb}"
  let bs := pairTermsB n
  let bit (b : Bool) : String := if b then "1" else "0"
  for a in pairTerms n, i in [0:200] do
    let row := bs.map fun b => bit (a.eqv b) ++ bit (a.equal b) ++ bit (a.lt b) ++ bit (a.quickLt b)
    out := out.push s!"pp {i} {String.join row}"
  return out

/-- `Expr.dbgToString`'s text (library/print.cpp), on one line; a long one by its size and hash. -/
def dbg (e : Expr) : String :=
  let t := e.dbgToString
  if t.length ≤ 400 then t.quote else s!"<{t.length} chars, hash {hash t}>"

/-- Terms for each branch of print.cpp that the cases above miss: binders whose names clash
with a constant's root, a free variable or each other, numbered and anonymous names, each binder
info, arrows and what stands on their sides, `have`, universe levels, literals and mdata. -/
def dbgExprs (n : Nat) : List Expr :=
  let x := rn n "x"; let nx := .mkNum .anonymous (n + 7); let t := cn "T"
  let b := Expr.bvar n; let u := Level.param `u; let v := Level.param `v
  let fvN (m : Name) := Expr.fvar ⟨m⟩
  let lam (m : Name) (e : Expr) (bi := BinderInfo.default) := Expr.lam m t e bi
  let pi (m : Name) (e : Expr) (bi := BinderInfo.default) := Expr.forallE m t e bi
  let c1 (m : Name) := Expr.const m []
  let infos := [BinderInfo.default, .implicit, .strictImplicit, .instImplicit]
  let levels := [.zero, .succ .zero, .succ (.succ .zero), .succ u, .succ (.succ u), u, .mvar (li "m"),
    .max u v, .imax u v, .max u (.max v (.succ u)), .max (.max u v) u, .imax u (.imax v u),
    .imax u (.max v u), .max u (.imax v u), .succ (.max u v), .max (.succ .zero) (.succ (.succ u)),
    .max (.succ (.succ .zero)) (.imax .zero u), .mvar ⟨.mkNum `_uniq 3⟩]
  let datas := [DataValue.ofString "a\"b\nc", .ofString "", .ofBool true, .ofBool false, .ofName `a.b,
    .ofName .anonymous, .ofNat (n + 5), .ofNat (2 ^ 70), .ofInt (-3), .ofSyntax .missing]
  let ab := Expr.app (cn "f") b
  [ -- names of binders
    lam x (.app (c1 x) b), lam x (.app (c1 (.str x "y")) b), lam x (.app (c1 (.str `y "x")) b),
    lam x (.app (fvN x) b), lam x (.app (fvN (.str x "y")) b), lam x (.app (.app (fvN x) (fvN `x_1)) b),
    lam x (.app (.app (c1 `x) (c1 `x_2)) (.app (fvN `x_1) b)), lam x (lam x (.app (.bvar 1) b)),
    lam x (lam x (lam x (.app (.bvar 2) (.app (.bvar 1) b)))), lam x (lam x b), lam x (.mvar ⟨x⟩),
    lam x (.proj x 0 b), lam x (.mdata ⟨[(x, .ofName x)]⟩ b), lam x (.lam `y (c1 x) b .default),
    lam nx b, lam nx (.app (c1 `x) b), lam (.str nx "a") b, lam (.num x 3) b, lam .anonymous b,
    lam (.str `a "b") (.app (c1 `a.b) b), lam (.num `a 1) (.app (fvN (.num `a 1)) b),
    lam (.num `a 1) (.app (fvN (.num `a 1)) (.app (fvN (.str (.num `a 1) "_1")) b)),
    lam .anonymous (.app (c1 .anonymous) b), lam (.str .anonymous "") b, lam x (.app (c1 .anonymous) b),
    lam (.num (.str (.str x "_@") "_hyg") 4) b, .letE x t (c1 x) (.app (c1 x) b) false, .letE nx t t b true,
    -- arrows
    pi x t, pi x (pi x t), .forallE x (pi x t) t .default, .forallE x (pi x b) (pi x t) .default,
    pi x (pi x b), pi x (pi x (.bvar 1)), pi x (.bvar 1), pi x (.bvar 3), pi x (.app t (.bvar 1)), pi x (lam x b),
    pi x (.app t t), pi x (.proj `P 0 t), pi x (.sort u), .forallE x (.app t t) (.app t t) .default,
    pi x (pi x (.bvar 1)) .implicit, pi x (pi x t) .implicit, pi x (pi x (pi x (.bvar 1))),
    lam x (pi x t), lam x (pi x (.bvar 1)), pi x (lam x (pi x b)), pi x (.mdata {} t),
    -- lets, and what stands beside an application or a projection
    .letE x t t b false, .letE x t t (.letE x t b (.app b (.bvar 1)) true) true, .letE x (lam x b) (pi x b) t false,
    .app (lam x b) (lam x b), .app (.letE x t t b false) (.app t t), .app (.app t (.app t t)) (.proj `P 0 t),
    .proj `P 1 (.proj `P 2 b), .proj `P 0 ab, .app t (.proj `P 0 ab), .app t (.proj `P 3 (.proj `P 0 b)),
    .proj `P (2 ^ 64 + n) t, .app t (.mdata {} t), .mdata {} (.mdata {} ab), .proj `P 0 (.mdata {} t),
    .app (.sort u) (.lit (.natVal n)), .app (.mvar ⟨x⟩) (fvN x), .bvar (100000 + n),
    -- metavariables, names, literals
    .mvar ⟨nx⟩, .mvar ⟨.str (.str nx "a") "b"⟩, .mvar ⟨.num nx 2⟩, .mvar ⟨.num `_uniq 12⟩, .mvar ⟨.anonymous⟩,
    c1 (.str (.str .anonymous "") "a"), c1 (.str `a ""), c1 `«a b».«c.d», c1 (.num .anonymous (2 ^ 64)), c1 .anonymous,
    .lit (.natVal (2 ^ 80 + n)), .lit (.strVal ""), .lit (.strVal "a\"b\\c\n\td αβ"), .lit (.strVal "\"\""),
    .lit (.strVal "a\x00b\"c"), .const `c [u], .const `c [u, .succ v, .max u v, .zero] ]
  ++ infos.map (fun i => lam x b i) ++ infos.map (fun i => pi x b i) ++ infos.map (fun i => pi x t i)
  ++ infos.map (fun i => lam x (.lam `y b (.app b (.bvar 1)) .implicit) i)
  ++ levels.map .sort ++ levels.map (fun l => .const `c [l, l])
  ++ datas.map (fun d => .mdata ⟨[(`k, d)]⟩ b)
  ++ [.mdata ⟨datas.map fun d => (x, d)⟩ ab]

def dbgLines (n : Nat) : Array String := Id.run do
  let mut out : Array String := #[]
  for e in dbgExprs n, i in [0:1000] do
    out := out.push s!"pd {i} {dbg e}"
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
    s!"mvars {sig im} {same im e}",
    s!"dbg {dbg e}" ]

def casesText : String :=
CASES

/-- The cases' lines, split once and not parsed, and the report lines of case `i` alone, as
`report` prints them: tests/bridge/report.fs replays them one case at a time, so that a unit test
(whose stacks are smaller than `run`'s) parses one term, not all of them at once. -/
def caseTexts : Array String := ((casesText.splitOn "\n").filter (!·.isEmpty)).toArray

def parseCase (s : String) : Expr := (expr (s.splitOn " ").toArray 0).1

set_option compiler.extract_closed false in
/-- The cases parsed when called, never as a constant of the module's initialisation (closed
terms not extracted): a deep term needs larger stacks than a unit test's, and the first
initialiser that fails ends the initialisation, as in Lean's own emitted code. -/
@[noinline] def cases (_ : Unit) : Array Expr := caseTexts.map parseCase

unsafe def caseReport (i : Nat) : Array String :=
  let cs := caseTexts
  #[s!"case {i}"] ++ (caseLines (parseCase cs[i]!) (parseCase cs[(i + 1) % cs.size]!)).toArray

set_option compiler.extract_closed false in
/-- The report of the cases from `first` on (an argument, so that Lean's compiler does not make
the report a constant computed when the module is initialised). -/
unsafe def report (first : Nat) : String := Id.run do
  let cs := cases ()
  let mut out : Array String := #[]
  for h : i in [first:cs.size] do
    let next := cs[(i + 1) % cs.size]!
    out := out.push s!"case {i}"
    out := out ++ (caseLines cs[i] next).toArray
  out := out ++ mvarLines first ++ pairLines first ++ probeLines first
    ++ dbgLines first
  return "\n".intercalate out.toList

/-! The run's stacks (the re-check's L1, docs/development/BRIDGE.md "Recursion"): a term `n`
deep, `F (F (... #0))`, built at run time by a loop, through instantiate1 (the replace walk's
native recursion) and eqv against a second build (the comparison's); only the stacks of
`bin/leanforth run` hold a million levels. Its depth is counted by a loop. -/

/-- `F` applied k times to e, by a self tail call (a loop in Lean's IR and in the IL). -/
def deepBuild : Nat → Expr → Expr
  | 0, e => e
  | k + 1, e => deepBuild k (.app (cn "F") e)

/-- The number of applications down e's argument spine, by a self tail call. -/
def spineDepth : Expr → Nat → Nat
  | .app _ a, k => spineDepth a (k + 1)
  | _, k => k

/-- `deepBuild` again, as another object (a call the compiler does not share with the first). -/
@[noinline] def deepBuildB (k : Nat) (e : Expr) : Expr := deepBuild k e

set_option compiler.extract_closed false in
/-- One line: n, the depth of instantiate1's result, its hash (which its leaf, the fvar,
decides) and whether it has loose bvars, and eqv of two builds. -/
def deepCheck (n : Nat) : String :=
  let a := deepBuild n (.bvar 0)
  let r := a.instantiate1 (.fvar ⟨`x⟩)
  s!"deep {n} {spineDepth r 0} {r.hash} {r.hasLooseBVars} {a.eqv (deepBuildB n (.bvar 0))}"

set_option compiler.extract_closed false in
/-- The data lines alone (expr-mk-data and expr-mk-app-data, before the other functions exist). -/
def dataReport (first : Nat) : String := Id.run do
  let cs := cases ()
  let mut out : Array String := #[]
  for h : i in [first:cs.size] do
    out := out.push s!"case {i}"
    out := out.push s!"data {sig cs[i]}"
  return "\n".intercalate out.toList

end BridgeTest
