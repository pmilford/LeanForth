/-
make_cases.lean: the expressions of the bridge's differential test (tests/bridge/fixtures/Bridge.lean,
docs/development/BRIDGE.md), one a line in Bridge.lean's encoding, written to OUT. Development only,
run by scripts/bridge_fixtures.py:
  lean --run tests/bridge/make_cases.lean OUT [COUNT]
The types and values of COUNT (default 200) constants of Init, taken evenly from the constants sorted by
name among those whose type and value encode in at most 1,500 bytes each (theorems, definitions and
the rest alike), then crafted edge cases: deep binders, loose bound variables at the edges of
instantiate's ranges, level parameters and metavariables, large literals, metadata.
-/
import Lean
open Lean

def escByte (c : Char) : Bool := c.toNat ≤ 32 || c == '%' || c == '"' || c == '\\' || c.toNat == 127

def hex (n : Nat) : String :=
  let d := "0123456789ABCDEF".toList
  String.ofList [d[n / 16]!, d[n % 16]!]

def esc (s : String) : String :=
  if s.isEmpty then "%" else
  s.foldl (fun acc c => if escByte c then acc ++ "%" ++ hex c.toNat else acc.push c) ""

def encName (n : Name) : String :=
  let parts := n.components.map fun
    | .str _ s => "s" ++ esc s
    | .num _ i => s!"n{i}"
    | .anonymous => "s"
  s!"N {parts.length}" ++ String.join (parts.map (" " ++ ·))

partial def encLevel : Level → String
  | .zero => "0" | .succ l => "+ " ++ encLevel l
  | .max a b => s!"M {encLevel a} {encLevel b}" | .imax a b => s!"I {encLevel a} {encLevel b}"
  | .param n => "u " ++ encName n | .mvar m => "v " ++ encName m.name

def encBi : BinderInfo → String
  | .default => "0" | .implicit => "1" | .strictImplicit => "2" | .instImplicit => "3"

def encValue : DataValue → String
  | .ofString s => "vs " ++ esc s | .ofBool b => if b then "vb 1" else "vb 0"
  | .ofNat n => s!"vn {n}" | .ofName n => "vN " ++ encName n
  | _ => "vs %"

partial def enc : Expr → String
  | .bvar i => s!"b {i}" | .fvar f => "f " ++ encName f.name | .mvar m => "m " ++ encName m.name
  | .sort l => "s " ++ encLevel l
  | .const n ls => s!"c {encName n} {ls.length}" ++ String.join (ls.map (" " ++ encLevel ·))
  | .app f a => s!"a {enc f} {enc a}"
  | .lam n t b bi => s!"l {encName n} {encBi bi} {enc t} {enc b}"
  | .forallE n t b bi => s!"p {encName n} {encBi bi} {enc t} {enc b}"
  | .letE n t v b nd => s!"t {encName n} {enc t} {enc v} {enc b} {if nd then 1 else 0}"
  | .lit (.natVal v) => s!"n {v}" | .lit (.strVal s) => "S " ++ esc s
  | .mdata m e => s!"d {m.entries.length}" ++ String.join (m.entries.map fun (k, v) => s!" {encName k} {encValue v}") ++ " " ++ enc e
  | .proj s i e => s!"j {encName s} {i} {enc e}"

def lams : Nat → Expr → Expr
  | 0, b => b
  | k + 1, b => .lam (.mkNum `w k) (.sort .zero) (lams k b) .default

def apps (f : Expr) (args : List Expr) : Expr := args.foldl .app f

/-- Hand-made cases for the edges the constants of Init do not reach. -/
def crafted : List Expr :=
  let u := Level.param `u; let v := Level.param `v; let m := Level.mvar ⟨`m⟩
  let c := Expr.const `C [u, .succ v, .max u m, .imax (.succ .zero) v]
  [ lams 300 (apps (.bvar 299) [.bvar 0, .bvar 150, .bvar 298]),
    apps (.bvar 1048570) [.bvar 3],
    apps (.bvar 3) [.bvar 0, .bvar 1, .bvar 2, .bvar 4, .bvar 5],
    .lam `x (.bvar 7) (apps (.bvar 1) [.bvar 0, .bvar 8, .bvar 9]) .implicit,
    .forallE `y (.sort (.succ u)) (.forallE `z (.bvar 0) (.bvar 2) .instImplicit) .strictImplicit,
    apps c [.lit (.natVal (2 ^ 100)), .lit (.natVal (2 ^ 63)), .lit (.strVal "a \"big\"\n∀ text")],
    .letE `h (.const `Nat []) (.lit (.natVal 3)) (apps (.bvar 0) [.bvar 1]) true,
    .letE `h (.const `Nat []) (.lit (.natVal 3)) (apps (.bvar 0) [.bvar 1]) false,
    .mdata (KVMap.empty.insert `k (.ofNat 5) |>.insert `s (.ofString "x")) (.app (.bvar 0) (.mvar ⟨`q⟩)),
    .proj `Prod 1 (apps (.fvar ⟨`p⟩) [.bvar 0, .sort m]),
    apps (.mvar ⟨`f⟩) [.bvar 0, .const `Nat.zero [], .fvar ⟨.mkNum `x 0⟩],
    .sort (.max (.imax u (.succ (.succ .zero))) (.max m (.param `w))) ]

def size (e : Expr) : Nat := (enc e).length

unsafe def main (argv : List String) : IO UInt32 := do
  let out := argv.head!
  let count := (argv.drop 1).head?.map String.toNat! |>.getD 200
  let env ← importModules #[{ module := `Init }] {}
  let mut cs : Array (Name × ConstantInfo) := #[]
  for (n, ci) in env.constants.map₁.toList do
    if size ci.type ≤ 1500 && (ci.value?.map size |>.getD 0) ≤ 1500 then cs := cs.push (n, ci)
  cs := cs.qsort (fun a b => Name.quickLt a.1 b.1)
  let stride := max 1 (cs.size / count)
  let mut lines : Array String := #[]
  for i in [:count] do
    if let some (_, ci) := cs[i * stride]? then
      lines := lines.push (enc ci.type)
      if let some v := ci.value? then lines := lines.push (enc v)
  lines := lines ++ (crafted.map enc).toArray
  IO.FS.writeFile out ("\n".intercalate lines.toList ++ "\n")
  IO.eprintln s!"make_cases: {lines.size} expressions of {cs.size} small constants, stride {stride}"
  return 0
