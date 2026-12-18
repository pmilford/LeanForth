-- Pinned Lean's printer of a theorem's type and value, node for node as tests/front/elab-dump.fs
-- prints LeanForth's (batch 10, item 5: one copy, which the Lean files that use it follow):
-- tests/front/simp-init-cases/twins.lean (lean-terms.txt) and tests/front/hand-terms.lean
-- (tests/front/check_hand_init.py). Lean has no include without lake, so a run concatenates
-- this file and the other, this one first:
--   cat tests/front/sx-print.lean tests/front/simp-init-cases/twins.lean > WORK/twins.lean
-- (tests/front/simp-init.lean keeps its own pure printer, which writes every letE as (let ...):
-- its harness's terms, from Lean's simp, hold no have.)
import Lean
open Lean Meta

def pl (l : Level) : String := match l.toNat with
  | some n => toString n
  | none => match l with
    | .param n => n.toString
    | .succ x => s!"(succ {pl x})"
    | .max a b => s!"(max {pl a} {pl b})"
    | .imax a b => s!"(imax {pl a} {pl b})"
    | _ => "?l"
def univs (ls : List Name) : String :=
  if ls.isEmpty then "" else ".{" ++ ",".intercalate (ls.map toString) ++ "} "
-- A type's binders with their kinds after the tag, (pi K T B), as simp-init.lean's sxk and
-- elab-dump.fs's cli-dump-kinds print a statement; a value's without. A have is (let-nd T V B).
def bk : BinderInfo → String
  | .default => "d" | .implicit => "i" | .strictImplicit => "s" | .instImplicit => "c"
partial def sx (kinds : Bool := false) : Expr → MetaM String
  | .bvar i => return s!"#{i}"
  | .const n us => return n.toString ++ ".{" ++ String.intercalate "," (us.map pl) ++ "}"
  | .app f a => return s!"(app {← sx kinds f} {← sx kinds a})"
  | .lam _ t b bi => return s!"(lam {kd bi}{← sx kinds t} {← sx kinds b})"
  | .forallE _ t b bi => return s!"(pi {kd bi}{← sx kinds t} {← sx kinds b})"
  | .letE _ t v b nd =>
    return s!"({if nd then "let-nd" else "let"} {← sx kinds t} {← sx kinds v} {← sx kinds b})"
  | .sort l => return "Sort " ++ pl l
  | .lit (.natVal n) => return toString n
  | .lit (.strVal s) => return (toJson s).compress
  | .proj s i b => return s!"(proj {s} {i} {← sx kinds b})"
  | .mdata _ e => sx kinds e
  | e => return s!"?? {e}"
where kd (bi : BinderInfo) : String := if kinds then bk bi ++ " " else ""
def dump (n : Name) : MetaM Unit := do
  let some (.thmInfo i) := (← getEnv).find? n | IO.println s!"{n} ??"
  IO.println s!"{n} type {univs i.levelParams}{← sx true i.type}"
  IO.println s!"{n} value {← sx false i.value}"
-- A theorem's helper theorems too, N._simp_1_k (k = 1, 2, ...), as simp-init.lean's
-- helperDecls prints them: the harness compares the ones a text hands to the kernel; and
-- N._proof_i_j, where omega's proof is (converter batch 1h).
def dumpHelpers (n : Name) : MetaM Unit := do
  for k in List.range 64 do
    let h := n ++ Name.mkSimple s!"_simp_1_{k + 1}"
    if (← getEnv).contains h then dump h
  for i in List.range 8 do
    for j in List.range 8 do
      let h := n ++ Name.mkSimple s!"_proof_{i + 1}_{j + 1}"
      if (← getEnv).contains h then dump h
