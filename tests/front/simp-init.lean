-- Init's one-line simp proofs re-run by pinned Lean 4.35.0: the Lean side of
-- the simp group 4 harness (.claude/work/briefs/simp-group-4-architect.md,
-- section 1 "Measurement"; result and method in
-- docs/development/measurements/simp-init-2026-11-26/README.md).
--
-- It imports Init alone (no Lean, no Std: the default simp set is Init's) and
-- lists every theorem of an Init module whose source text, found through
-- findDeclarationRanges?, ends in `:= by simp`, `:= by simp [..]` or
-- `:= by simp only [..]` on one line, after the first `:=` outside brackets
-- (the shapes docs/design/TACTIC_SIMP.md counted with grep; `[..]` holds no
-- `]`), and (simp family slice 3c) `:= by simpa`, `simpa [..]` or `simpa
-- only [..]`, each with or without `using e`, which it re-runs as the
-- tactic itself (evalTactic: Lean's evalSimpa) and writes as LeanForth
-- text with e elaborated and printed as a term (simp batch 2, task C:
-- lfTermText; before it, only when e was a name), and (simp family slice 4b) `:= by simp_all`,
-- `simp_all [..]`, `simp_all only` or `simp_all only [..]`, re-run as the
-- tactic itself too (evalSimpAll). For each simp one it introduces as many binders as the stored value has
-- leading lambdas, elaborates the tactic text with Lean's own mkSimpContext
-- in the theorem's namespace (plus the module's top-level `open`s), and runs
-- Simp.main on the target with the default methods, the discharger wrapped
-- by a counter (wellBehavedDischarge stays true, so the cache acts as in the
-- tactic). It then runs the same tactic again with `-iota -proj -zeta`: a
-- different result means reduceStep's projection, matcher/iota or let steps
-- were used. One NDJSON line per theorem goes to stdout.
--
-- Run by make reference-simp-init (tests/front/simp-init.sh), or by hand:
--   ulimit -u 500
--   $TOOLCHAIN/bin/lean --run tests/front/simp-init.lean > OUT.ndjson
--   python3 tests/front/simp_init_summary.py OUT.ndjson --export INIT.ndjson
-- where TOOLCHAIN is the pinned leanprover--lean4---v4.35.0 toolchain.
import Lean
open Lean Meta Elab Tactic

-- String helpers on character lists (4.35's String.drop returns a slice).
def sdrop (s : String) (n : Nat) : String := String.ofList (s.toList.drop n)
def stake (s : String) (n : Nat) : String := String.ofList (s.toList.take n)
def sdropRight (s : String) (n : Nat) : String := String.ofList (s.toList.take (s.length - n))
def strim (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse
def has (m p : String) : Bool := (m.splitOn p).length > 1

def maxSx : Nat := 20000

partial def tsize (e : Expr) (cap : Nat) : StateM Nat Unit := do
  if (← get) ≥ cap then return
  modify (· + 1)
  match e with
  | .app f a => tsize f cap; tsize a cap
  | .lam _ t b _ | .forallE _ t b _ => tsize t cap; tsize b cap
  | .letE _ t v b _ => tsize t cap; tsize v cap; tsize b cap
  | .mdata _ b | .proj _ _ b => tsize b cap
  | _ => pure ()

def treeSize (e : Expr) (cap : Nat := 10000000) : Nat := ((tsize e cap).run 0).2

-- A level as tests/front/elab-dump.fs prints it: a number, or its shape.
def pl (l : Level) : String := match l.toNat with
  | some n => toString n
  | none => match l with
    | .param n => n.toString
    | .succ x => s!"(succ {pl x})"
    | .max a b => s!"(max {pl a} {pl b})"
    | .imax a b => s!"(imax {pl a} {pl b})"
    | _ => "?l"

-- A declaration's universe parameters before its type, as elab-dump.fs prints them.
def univs (ls : List Name) : String :=
  if ls.isEmpty then "" else ".{" ++ ",".intercalate (ls.map toString) ++ "} "

-- A binder's kind as elab-dump.fs's .kind prints it: d, i, s or c.
def bk : BinderInfo → String
  | .default => "d" | .implicit => "i" | .strictImplicit => "s" | .instImplicit => "c"

-- tests/front/s2-proofs.lean's printer, with proj, let, mdata, string
-- literals and free variables added; with kinds, each pi's and lambda's
-- binder kind after its tag, (pi K T B), as elab-dump.fs's cli-dump-kinds
-- prints a statement (Expr's == ignores binder kinds; statement review
-- B, M2, 2026-12-02).
partial def sxb (kinds : Bool) : Expr → String
  | .bvar i => s!"#{i}"
  | .const n us => n.toString ++ ".{" ++ String.intercalate "," (us.map pl) ++ "}"
  | .app f a => s!"(app {sxb kinds f} {sxb kinds a})"
  | .lam _ t b bi => s!"(lam {kd kinds bi}{sxb kinds t} {sxb kinds b})"
  | .forallE _ t b bi => s!"(pi {kd kinds bi}{sxb kinds t} {sxb kinds b})"
  | .letE _ t v b _ => s!"(let {sxb kinds t} {sxb kinds v} {sxb kinds b})"
  | .sort l => "Sort " ++ pl l
  | .lit (.natVal n) => toString n
  | .lit (.strVal s) => (toJson s).compress
  | .proj s i b => s!"(proj {s} {i} {sxb kinds b})"
  | .mdata _ b => sxb kinds b
  | e => s!"?? {e}"
where kd (kinds : Bool) (bi : BinderInfo) : String := if kinds then bk bi ++ " " else ""
def sx : Expr → String := sxb false
def sxk : Expr → String := sxb true

-- Every binder's kind, in the order sxb meets them.
partial def kindsOf : Expr → List BinderInfo
  | .forallE _ t b bi | .lam _ t b bi => bi :: (kindsOf t ++ kindsOf b)
  | .app f a => kindsOf f ++ kindsOf a
  | .letE _ t v b _ => kindsOf t ++ kindsOf v ++ kindsOf b
  | .proj _ _ b | .mdata _ b => kindsOf b
  | _ => []

def family (n : Name) : String :=
  let s := n.toString (escape := false)
  let last := match n with | .str _ l => l | _ => s
  if [`reduceIte, `reduceDIte, `dreduceIte, `dreduceDIte].contains n then "core-ite"
  else if n == `reduceCtorEq then "ctor-eq"
  else match n.getRoot.toString (escape := false) with
  | "Nat" =>
    if (last.splitOn "Diff").length > 1 then "nat-diff"
    else if last == "reducePow" || last == "reduceDvd" then "nat-pow-dvd" else "nat-lit"
  | "Int" => "int" | "Fin" => "fin" | "Char" => "char" | "String" => "string"
  | "BitVec" => "bitvec" | "List" => "list" | "Array" => "array"
  | r => if ["UInt8", "UInt16", "UInt32", "UInt64", "USize", "Int8", "Int16", "Int32",
      "Int64", "ISize"].contains r then "uint-sint" else if s.startsWith "_private" then "private" else "other"

def binderConsts : List Name :=
  [``forall_congr, ``implies_congr, ``funext, ``forall_prop_domain_congr,
   ``implies_dep_congr_ctx, ``implies_congr_ctx, ``pi_congr, ``let_congr,
   ``let_val_congr, ``let_body_congr]
def castConsts : List Name :=
  [``cast, ``Eq.mpr, ``Eq.mp, ``Eq.rec, ``Eq.ndrec, ``HEq, ``Eq.recOn, ``Eq.casesOn]

def isEqLike (t : Expr) : MetaM Bool :=
  forallTelescopeReducing t fun _ b => do
    let b ← instantiateMVars b
    return b.isAppOfArity ``Eq 3 || b.isAppOfArity ``Iff 2 || b.isAppOfArity ``HEq 4

-- The bracket items of `simp [..]`, split at top-level commas, classified.
def splitItems (s : String) : List String := Id.run do
  let mut out := #[]; let mut cur := ""; let mut d : Int := 0
  for c in s.toList do
    if c == '(' || c == '[' || c == '{' || c == '⟨' then d := d + 1
    if c == ')' || c == ']' || c == '}' || c == '⟩' then d := d - 1
    if c == ',' && d == 0 then out := out.push (strim cur); cur := "" else cur := cur.push c
  if strim cur != "" then out := out.push (strim cur)
  return out.toList

-- `simpa`, `simpa [..]` and `simpa only [..]`, each with or without
-- `using e` on the rest of the line (simp family slice 3c): whether only,
-- the bracket's text and the term, or none for any other text (simpa?,
-- simpa!, a configuration, a bracket holding `]`).
def simpaParts (tac : String) : Option (Bool × Option String × Option String) := Id.run do
  if !(tac == "simpa" || tac.startsWith "simpa ") then return none
  let mut r := strim (sdrop tac 5)
  let only := r.startsWith "only "
  if only then r := strim (sdrop r 5)
  let mut items := none
  if r.startsWith "[" then
    let inner := (r.splitOn "]").head!
    items := some (sdrop inner 1)
    r := strim (sdrop r (inner.length + 1))
  else if only then return none
  if r == "" then return some (only, items, none)
  if !(r.startsWith "using ") then return none
  return some (only, items, some (strim (sdrop r 6)))

-- `simp_all`, `simp_all [..]`, `simp_all only` and `simp_all only [..]`
-- (simp family slice 4b): whether only and the bracket's text, or none for
-- any other text (simp_all?, simp_all!, a configuration, a bracket holding
-- `]`, text after the bracket).
def simpAllParts (tac : String) : Option (Bool × Option String) := Id.run do
  if !(tac == "simp_all" || tac.startsWith "simp_all ") then return none
  let mut r := strim (sdrop tac 8)
  let only := r == "only" || r.startsWith "only "
  if only then r := strim (sdrop r 4)
  if r == "" then return some (only, none)
  if !(r.startsWith "[" && r.endsWith "]") then return none
  let inner := sdropRight (sdrop r 1) 1
  if inner.any (· == ']') then return none
  return some (only, some inner)

-- A shape's bracket items, split.
def itemsOf (tac : String) : List String :=
  match simpaParts tac, simpAllParts tac with
  | some (_, some s, _), _ => splitItems s
  | some _, _ => []
  | none, some (_, some s) => splitItems s
  | none, some _ => []
  | none, none => match tac.splitOn "[" with
    | [_, rest] => splitItems (sdropRight rest 1)
    | _ => []

-- Each bracket item with whether an erased name there may be a local's
-- (review of simp batch 7, L1): Lean's elabSimpArgs (Elab/Tactic/Simp.lean:
-- 426-430, elabSimpArg :333) passes `eraseLocal || starArg`, eraseLocal true
-- for simp_all only and starArg true once a `*` came before the item.
def itemsLocal (tac : String) : List (String × Bool) := Id.run do
  let mut star := (simpAllParts tac).isSome
  let mut out := #[]
  for item in itemsOf tac do
    out := out.push (item, star)
    if item == "*" then star := true
  return out.toList

def classifyItem (item : String) : TacticM Json := do
  let mut t := item; let mut arrow := false; let mut erase := false
  if t.startsWith "←" then arrow := true; t := strim (sdrop t 1)
  else if t.startsWith "<-" then arrow := true; t := strim (sdrop t 2)
  if t.startsWith "-" then erase := true; t := strim (sdrop t 1)
  if t.startsWith "↓" || t.startsWith "↑" then t := strim (sdrop t 1)
  let mk (k : String) := Json.mkObj [("text", toJson (item)), ("kind", toJson (k)), ("arrow", toJson (arrow)), ("erase", toJson (erase))]
  if t == "*" then return mk "star"
  if t.any (fun c => c == ' ' || c == '(') then return mk "term"
  let id := t.toName
  if let some d := (← getLCtx).findFromUserName? id then
    return mk (if ← isEqLike d.type then "hyp-eq" else "hyp-other")
  match ← resolveGlobalName id with
  | (n, []) :: _ =>
    if ← Simp.isSimproc n then return mk "simproc"
    match (← getEnv).find? n with
    | some (.thmInfo i) => return mk (if ← isEqLike i.type then "thm-eq" else "thm-other")
    | some (.defnInfo _) => return mk "def"
    | some _ => return mk "other-const"
    | none => return mk "unresolved"
  | _ => return mk "unresolved"

def Lean.Expr.lambdaCount : Expr → Nat
  | .lam _ _ b _ => 1 + b.lambdaCount
  | .mdata _ b => b.lambdaCount
  | _ => 0

-- ---- The theorem as LeanForth natural-form text (simp group 4, pass 3: the
-- harness make reference-simp-init, tests/front/check_simp_init.py). The
-- introduced binders are v1 .. vk, the statement the goal's target in
-- postfix: Lean's notations as LeanForth's words (binop%, binrel% and the
-- logical connectives), a numeral as itself, any other constant applied to
-- its explicit arguments (`a1 .. an C`, or `' C a1 $ .. an $` when the
-- count is not its type's), the bracket items as `' NAME` (`<-` after a
-- reversed one), one in field notation and simpa's `using e` as the term
-- (lfTermText). Universe parameters are declared with `universe NAME`, in
-- the theorem's order, and a sort is written as statement slice A reads it
-- (Prop; Type; `L Type`; `L Sort`, the level L by position: a name,
-- `L n +`, `L M max`, `L M imax`). A binder inside the statement is
-- written as statement slice B reads it: `T KIND: bK  B  ∀`, `T KIND: bK
-- B  fun`, `T explicit: bK  P  ∃` for Exists over a fun, `A B →` for a pi
-- of a default binder its body does not use; bK is named by the local
-- context's size, so that names along a path never repeat. As statement
-- slice C reads them: a string literal `s" text"`, and numerals alone at a
-- type other than Nat with the left one ascribed it (`a T :  b +`).
-- Anything else
-- (a let or projection in the statement, `Type n` or `Sort n` of a numeral
-- n alone (owner, 2026-12-02), a raw literal, a string with a quote,
-- backslash or control character, a private or
-- escaped name, a `*`, erased or ↓/↑ item, a term item other than a name
-- in field notation, a term Lean reads back otherwise) cannot be written:
-- lf_why names it. The statement is printed a second time in Lean's
-- syntax, with the same arguments (lnTerm), and Lean elaborates it: a
-- statement Lean reads otherwise than its own is a printing loss (an
-- implicit argument only the dropped text fixed) and is not written
-- (review of simp group 4, M2). The statement LeanForth elaborates is then
-- compared with Lean's (the dumped types): a difference is LeanForth's.
abbrev LfM := ExceptT String MetaM

def lfOps : List (Name × Nat × String) :=
  [(``HAdd.hAdd, 6, "+"), (``HMul.hMul, 6, "*"), (``HSub.hSub, 6, "-"), (``HDiv.hDiv, 6, "/"),
   (``HMod.hMod, 6, "%"), (``HPow.hPow, 6, "^"), (``Eq, 3, "="), (``LE.le, 4, "≤"),
   (``LT.lt, 4, "<"), (``GE.ge, 4, "≥"), (``GT.gt, 4, ">"), (``Ne, 3, "≠"), (``And, 2, "∧"),
   (``Or, 2, "∨"), (``Iff, 2, "↔"), (``Dvd.dvd, 4, "∣")]

def lfName (n : Name) : LfM String := do
  if isPrivateName n then throwThe String "a private constant"
  if n.hasNum then throwThe String "a name with a numeric part"
  let s := n.toString (escape := true)
  if s.any (fun c => c == '«' || c == ' ' || c == '»') then throwThe String "a name that needs escaping"
  return s

-- The binder kinds of a type's syntactic telescope, and whether its body's
-- head may unfold to more binders (LeanForth then counts no arity).
partial def lfTele (env : Environment) : Expr → Array BinderInfo → Array BinderInfo × Bool
  | .forallE _ _ b bi, acc => lfTele env b (acc.push bi)
  | .mdata _ b, acc => lfTele env b acc
  | e, acc => (acc, match e.getAppFn with
      | .const c _ => match env.find? c with | some (.defnInfo _) => true | _ => false
      | .lam .. | .letE .. | .proj .. | .mdata .. => true
      | _ => false)

-- Numerals and arithmetic of numerals alone: nothing in it fixes a numeral's type.
partial def lfNumOnly (e : Expr) : Bool :=
  if e.isAppOfArity ``OfNat.ofNat 3 then true
  else if e.isAppOfArity ``Neg.neg 3 then lfNumOnly e.appArg!
  else if [``HAdd.hAdd, ``HMul.hMul, ``HSub.hSub, ``HDiv.hDiv, ``HMod.hMod, ``HPow.hPow].any
      (e.isAppOfArity · 6) then lfNumOnly e.appFn!.appArg! && lfNumOnly e.appArg!
  else false

def lfJoin (xs : List String) : String := " ".intercalate (xs.filter (· != ""))

-- A string statement slice C writes as `s" text"`: no quote, no backslash
-- (an escape, 526), no control character, not starting with a space.
def lfPlainString (s : String) : Bool :=
  !s.any (fun c => c == '"' || c == '\\' || c.toNat < 32 || c.toNat == 127) && !s.startsWith " "

-- Numerals alone at a type other than Nat: the left one is ascribed that
-- type (statement slice C, `a T :`), else the default instance makes them Nat.
def lfAscribed? (args : Array Expr) (ar : Nat) : Bool :=
  ar > 2 && !args[0]!.isConstOf ``Nat && lfNumOnly args[ar-2]! && lfNumOnly args[ar-1]!

def lfBinderWord : BinderInfo → String
  | .default => "explicit:" | .implicit => "implicit:"
  | .strictImplicit => "strict-implicit:" | .instImplicit => "instance:"

def lnBinder (bi : BinderInfo) (v t : String) : String := match bi with
  | .implicit => "{" ++ v ++ " : " ++ t ++ "}" | .strictImplicit => s!"⦃{v} : {t}⦄"
  | .instImplicit => s!"[{v} : {t}]" | .default => s!"({v} : {t})"

-- A bound variable's name: b and the local context's size.
def lfBound : MetaM String := return s!"b{(← getLCtx).numIndices}"

-- Whether a pi is written as an arrow: a default binder its body does not use.
def lfArrow? (b : Expr) (bi : BinderInfo) : Bool := !b.hasLooseBVars && bi == .default

-- A level as Sort and Type read it (statement slice A): a name, `B n +`
-- (addOffset), `A B max`, `A B imax`; a numeral only as max's or imax's operand.
partial def lfLevel (l : Level) : LfM String := do
  let (b, n) := (l.getLevelOffset, l.getOffset)
  if n > 0 then
    if b.isZero then return toString n
    return s!"{← lfLevel b} {n} +"
  match l with
  | .param p => return p.toString
  | .max a c => return s!"{← lfLevel a} {← lfLevel c} max"
  | .imax a c => return s!"{← lfLevel a} {← lfLevel c} imax"
  | .zero => return "0"
  | _ => throwThe String "a level metavariable"

-- Sort 0 Prop, Sort 1 Type, Sort (L + 1) `L Type`, else `L Sort`.
def lfSort (l : Level) : LfM String := do
  if l.isZero then return "Prop"
  match l.toNat with
  | some 1 => return "Type"
  | some _ => throwThe String "a Type n or Sort n of a numeral n alone (owner, 2026-12-02)"
  | none => match l with
    | .succ b => return s!"{← lfLevel b} Type"
    | _ => return s!"{← lfLevel l} Sort"

-- The same in Lean's syntax.
partial def lnLevel (l : Level) : String := match l.toNat with
  | some n => toString n
  | none =>
    let (b, n) := (l.getLevelOffset, l.getOffset)
    if n > 0 then s!"({lnLevel b} + {n})" else match l with
    | .param p => p.toString
    | .max a c => s!"(max {lnLevel a} {lnLevel c})"
    | .imax a c => s!"(imax {lnLevel a} {lnLevel c})"
    | _ => "?"

-- Whether an application of k arguments to a telescope of kinds bis has a
-- non-default binder among them: with ex (the `@` printing, simp batch 8),
-- it is written `a1 .. an @ C`, Lean's `(@C a1 .. an)`.
def lfAt? (ex : Bool) (bis : Array BinderInfo) (k : Nat) : Bool :=
  ex && (bis.extract 0 k).any (· != .default)

-- An argument `@` writes as `_`: at an instance binder, or a metavariable.
def lfHole? (bis : Array BinderInfo) (j : Nat) (a : Expr) : Bool :=
  bis.getD j .default == .instImplicit || a.consumeMData.isMVar

mutual
-- ex: the `@` printing (simp batch 8, architect section 0): every
-- application of a constant with a non-default binder among its arguments
-- takes them all, an instance argument or a metavariable as `_`.
partial def lfTerm (names : FVarId → Option String) (e : Expr) (ex : Bool := false) : LfM String := do
  match e with
  | .fvar id => lfLocal names id #[] ex
  | .mdata _ b => lfTerm names b ex
  | .lit (.natVal _) => throwThe String "a raw natural literal"
  | .lit (.strVal s) => if lfPlainString s then return s!"s\" {s}\""
                        else throwThe String "a string literal with a quote, backslash or control character"
  | .sort l => lfSort l
  | .forallE n t b bi =>
    if lfArrow? b bi then return s!"{← lfTerm names t ex} {← lfTerm names b ex} →"
    lfBinder names n t b bi "∀" ex
  | .lam n t b bi => lfBinder names n t b bi "fun" ex
  | .letE .. => throwThe String "a let in the statement"
  | .proj .. => throwThe String "a projection in the statement"
  | .const n _ => lfApp names n #[] ex
  | .app .. => match e.getAppFn with
    | .const n _ => lfApp names n e.getAppArgs ex
    | .fvar id => lfLocal names id e.getAppArgs ex
    | _ => throwThe String "an application of no constant or variable"
  | _ => throwThe String "a metavariable or loose variable"

partial def lfArgs (names : FVarId → Option String) (bis : Array BinderInfo) (args : Array Expr)
    (ex : Bool := false) : LfM (List String) := do
  let mut out := #[]
  for h : j in [0 : args.size] do
    if bis.getD j .default == .default then out := out.push (← lfTerm names args[j] ex)
  return out.toList

-- Every argument, as `@` takes them: an instance one or a metavariable as `_`
-- (Lean's `@f _` synthesizes the one, makes a new natural metavariable for the other).
partial def lfAtArgs (names : FVarId → Option String) (bis : Array BinderInfo) (args : Array Expr) :
    LfM (List String) := do
  let mut out := #[]
  for h : j in [0 : args.size] do
    out := out.push (← if lfHole? bis j args[j] then pure "_" else lfTerm names args[j] true)
  return out.toList

-- A binder closed by closer: its type, its word and name, its body.
partial def lfBinder (names : FVarId → Option String) (n : Name) (t b : Expr) (bi : BinderInfo)
    (closer : String) (ex : Bool := false) : LfM String := do
  let v ← lfBound
  let ty ← lfTerm names t ex
  let s ← ExceptT.mk (withLocalDecl n bi t fun x =>
    (lfTerm (fun id => if id == x.fvarId! then some v else names id) (b.instantiate1 x) ex).run)
  return s!"{ty} {lfBinderWord bi} {v}  {s}  {closer}"

-- A constant applied: a numeral, a notation, ∃, or its explicit arguments
-- (with ex, all of them after `@` when one is not explicit).
partial def lfApp (names : FVarId → Option String) (n : Name) (args : Array Expr) (ex : Bool := false) :
    LfM String := do
  if n == ``Exists && args.size == 2 then
    if let .lam bn t b .default := args[1]! then return ← lfBinder names bn t b .default "∃" ex
  if n == ``OfNat.ofNat && args.size == 3 then
    match args[1]! with
    | .lit (.natVal k) => if k < 1000000000 then return toString k
                          else throwThe String "a numeral of ten digits or more"
    | _ => throwThe String "OfNat.ofNat of no literal"
  if n == ``Not && args.size == 1 then return s!"{← lfTerm names args[0]! ex} ¬"
  for (op, ar, w) in lfOps do
    if n == op && args.size == ar then
      let (a, b) := (args[ar-2]!, args[ar-1]!)
      if lfAscribed? args ar then
        return s!"{← lfTerm names a ex} {← lfTerm names args[0]! ex} :  {← lfTerm names b ex} {w}"
      return s!"{← lfTerm names a ex} {← lfTerm names b ex} {w}"
  let some ci := (← getEnv).find? n | throwThe String "an unknown constant"
  let (bis, unf) := lfTele (← getEnv) ci.type #[]
  let name ← lfName n
  if lfAt? ex bis args.size then
    if unf || args.size != bis.size then throwThe String "an @ application of another count"
    return lfJoin ((← lfAtArgs names bis args) ++ [s!"@ {name}"])
  let exps ← lfArgs names bis args ex
  let nexp := (bis.filter (· == .default)).size
  if !unf && args.size ≤ bis.size && exps.length == nexp then return lfJoin (exps ++ [name])
  return lfJoin ([s!"' {name}"] ++ exps.map (· ++ " $"))

-- A variable applied to its explicit arguments, as its type counts them.
partial def lfLocal (names : FVarId → Option String) (id : FVarId) (args : Array Expr)
    (ex : Bool := false) : LfM String := do
  let some s := names id | throwThe String "a free variable of no binder"
  let (bis, unf) := lfTele (← getEnv) (← instantiateMVars (← id.getType)) #[]
  let exps ← lfArgs names bis args ex
  if !unf && args.size == bis.size && exps.length == (bis.filter (· == .default)).size then
    return lfJoin (exps ++ [s])
  return lfJoin ([s!"' {s}"] ++ exps.map (· ++ " $"))
end

-- The same statement in Lean's syntax: every application in brackets, its
-- explicit arguments only, as lfTerm prints them (with ex, `(@C a1 .. an)`
-- where lfTerm writes `@`).
mutual
partial def lnTerm (names : FVarId → Option String) (e : Expr) (ex : Bool := false) : LfM String := do
  match e with
  | .fvar id => lnLocal names id #[] ex
  | .mdata _ b => lnTerm names b ex
  | .lit (.strVal s) => return s!"\"{s}\""
  | .sort l => return if l.isZero then "Prop" else s!"(Sort {lnLevel l})"
  | .forallE n t b bi =>
    if lfArrow? b bi then return s!"({← lnTerm names t ex} → {← lnTerm names b ex})"
    lnBound names n t b bi "∀" "," ex
  | .lam n t b bi => lnBound names n t b bi "fun" " =>" ex
  | .const n _ => lnApp names n #[] ex
  | .app .. => match e.getAppFn with
    | .const n _ => lnApp names n e.getAppArgs ex
    | .fvar id => lnLocal names id e.getAppArgs ex
    | _ => throwThe String "an application of no constant or variable"
  | _ => throwThe String "a node lfTerm refuses"

partial def lnArgs (names : FVarId → Option String) (bis : Array BinderInfo) (args : Array Expr)
    (ex : Bool := false) : LfM (List String) := do
  let mut out := #[]
  for h : j in [0 : args.size] do
    if bis.getD j .default == .default then out := out.push (← lnTerm names args[j] ex)
  return out.toList

partial def lnAtArgs (names : FVarId → Option String) (bis : Array BinderInfo) (args : Array Expr) :
    LfM (List String) := do
  let mut out := #[]
  for h : j in [0 : args.size] do
    out := out.push (← if lfHole? bis j args[j] then pure "_" else lnTerm names args[j] true)
  return out.toList

partial def lnBound (names : FVarId → Option String) (n : Name) (t b : Expr) (bi : BinderInfo)
    (head sep : String) (ex : Bool := false) : LfM String := do
  let v ← lfBound
  let ty ← lnTerm names t ex
  let s ← ExceptT.mk (withLocalDecl n bi t fun x =>
    (lnTerm (fun id => if id == x.fvarId! then some v else names id) (b.instantiate1 x) ex).run)
  return s!"({head} {lnBinder bi v ty}{sep} {s})"

partial def lnApp (names : FVarId → Option String) (n : Name) (args : Array Expr) (ex : Bool := false) :
    LfM String := do
  if n == ``Exists && args.size == 2 then
    if let .lam bn t b .default := args[1]! then return ← lnBound names bn t b .default "∃" "," ex
  if n == ``OfNat.ofNat && args.size == 3 then
    match args[1]! with
    | .lit (.natVal k) => return toString k
    | _ => throwThe String "OfNat.ofNat of no literal"
  if n == ``Not && args.size == 1 then return s!"(¬ {← lnTerm names args[0]! ex})"
  for (op, ar, w) in lfOps do
    if n == op && args.size == ar then
      if lfAscribed? args ar then
        return s!"(({← lnTerm names args[ar-2]! ex} : {← lnTerm names args[0]! ex}) {w} {← lnTerm names args[ar-1]! ex})"
      return s!"({← lnTerm names args[ar-2]! ex} {w} {← lnTerm names args[ar-1]! ex})"
  let some ci := (← getEnv).find? n | throwThe String "an unknown constant"
  let (bis, unf) := lfTele (← getEnv) ci.type #[]
  if lfAt? ex bis args.size then
    if unf || args.size != bis.size then throwThe String "an @ application of another count"
    return "(@" ++ " ".intercalate ((← lfName n) :: (← lnAtArgs names bis args)) ++ ")"
  return "(" ++ " ".intercalate ((← lfName n) :: (← lnArgs names bis args ex)) ++ ")"

partial def lnLocal (names : FVarId → Option String) (id : FVarId) (args : Array Expr)
    (ex : Bool := false) : LfM String := do
  let some s := names id | throwThe String "a free variable of no binder"
  let (bis, _) := lfTele (← getEnv) (← instantiateMVars (← id.getType)) #[]
  return "(" ++ " ".intercalate (s :: (← lnArgs names bis args ex)) ++ ")"
end

-- The whole state, put back after x (simp batch 2, task C): the
-- metavariables, names, messages and helper-theorem counter (auxDeclNGen,
-- which Core's own SavedState.restore keeps, CoreM.lean:421-424) that the
-- writer's elaborations make, so that the tactic's run after them starts
-- from the state it had.
def lfIsolated (x : TacticM α) : TacticM α := do
  let (c, m, t, s) := (← getThe Core.State, ← getThe Meta.State, ← getThe Term.State, ← getThe Tactic.State)
  try x finally
    modifyThe Core.State (fun _ => c); modifyThe Meta.State (fun _ => m)
    modifyThe Term.State (fun _ => t); modifyThe Tactic.State (fun _ => s)

-- A term elaborated as Lean's simpa elaborates its `using e`
-- (Elab/Tactic/Simpa.lean:96, evalSimpaCore: Tactic.elabTerm with no
-- expected type, postponing allowed), an error thrown rather than made
-- sorry (withoutRecover), and its metavariables abstracted
-- (AbstractMVars.lean:138, abstractMVars: each one a bound variable in the
-- order met), so that two elaborations compare.
def lfElab (stx : Syntax) : TacticM (Expr × AbstractMVarsResult) := do
  let e ← Tactic.withoutRecover (Tactic.elabTerm stx none (mayPostpone := true))
  return (e, ← abstractMVars e)

-- Whether two elaborations are the same term: their metavariables in the
-- same places, and the same binder kinds (Expr's == ignores them).
def lfSameElab (a b : Expr × AbstractMVarsResult) : Bool :=
  a.2.expr == b.2.expr && a.2.paramNames == b.2.paramNames && a.2.numMVars == b.2.numMVars &&
    kindsOf a.1 == kindsOf b.1

-- The goal's local context with fvars[j] named v(j+1), as the texts name them.
def lfNamedCtx (fvars : Array FVarId) : MetaM LocalContext := do
  let mut lctx ← getLCtx
  for h : j in [0 : fvars.size] do lctx := lctx.setUserName fvars[j] (Name.mkSimple s!"v{j + 1}")
  return lctx

-- Lean text elaborated as simpa does (lfElab) with the binders named v1 ..
-- vk; none when Lean does not parse or elaborate it.
def lfReadBack (fvars : Array FVarId) (text : String) :
    TacticM (Option (Expr × AbstractMVarsResult)) := do
  withLCtx (← lfNamedCtx fvars) (← getLocalInstances) do
    match Parser.runParserCategory (← getEnv) `term text with
    | .ok stx => try some <$> lfElab stx catch _ => pure none
    | .error _ => pure none

-- The ascribed form of an elaborated term a printed lf (LeanForth) and ln
-- (Lean): `lf T :`, Lean's `(e : T)`, T a's type instantiated, when Lean
-- reads `(ln : T)` back to a itself (a named argument, `(c := 1)`, that
-- the type fixes); none when it does not, or T holds a metavariable or
-- cannot be printed.
def lfAscribed (names : FVarId → Option String) (fvars : Array FVarId)
    (a : Expr × AbstractMVarsResult) (lf ln : String) : TacticM (Option String) := do
  let ty ← instantiateMVars (← inferType a.1)
  if ty.hasMVar then return none
  let .ok lfT ← (lfTerm names ty).run | return none
  let .ok lnT ← (lnTerm names ty).run | return none
  let again ← lfReadBack fvars s!"({ln} : {lnT})"
  return if again.any (lfSameElab a) then some s!"{lf} {lfT} :" else none

-- The text of a term written in Lean (simpa's `using e`, a bracket item in
-- field notation, `h.symm`, `h.1`), or why it cannot be written, in the
-- goal's context (simp batch 2, task C): elaborated as simpa does (lfElab),
-- printed by lfTerm (explicit arguments only: a metavariable left in an
-- implicit one stays for simpa's isDefEq to fill, as in Lean, and one in
-- an explicit one cannot be written), then its Lean printing (lnTerm)
-- elaborated the same way with the binders named v1 .. vk (lfReadBack): a
-- term Lean reads otherwise (an implicit or named argument only the
-- dropped text fixed, `(c := 1)`) is written ascribed with its type,
-- `e T :` (lfAscribed), when Lean reads `(e : T)` back to the same term,
-- else, as the statement (lfText), printed again with `@` (lfTerm's ex:
-- every argument of an application with a non-default binder among them,
-- an instance one or a metavariable as `_`; simp batch 8) and written when
-- Lean reads that back to the same term, else not written. The state is
-- put back after (lfIsolated).
def lfTermPlain (names : FVarId → Option String) (fvars : Array FVarId)
    (a : Expr × AbstractMVarsResult) : TacticM (Except String String) := do
  let lf ← match ← (lfTerm names a.1).run with | .ok s => pure s | .error w => return .error w
  let ln ← match ← (lnTerm names a.1).run with | .ok s => pure s | .error w => return .error w
  if (← lfReadBack fvars ln).any (lfSameElab a) then return .ok lf
  if let some t ← lfAscribed names fvars a lf ln then return .ok t
  return .error "a printing Lean reads as another term (an implicit or named argument the text drops, its type too)"

def lfTermText (names : FVarId → Option String) (fvars : Array FVarId) (text : String) :
    TacticM (Except String String) := lfIsolated do
  let .ok stx := Parser.runParserCategory (← getEnv) `term text | return .error "a term Lean does not parse"
  let some a ← (try some <$> lfElab stx catch _ => pure none) | return .error "a term Lean does not elaborate here"
  match ← lfTermPlain names fvars a with
  | .ok t => return .ok t
  | .error w =>
    let e ← instantiateMVars a.1
    let .ok lf ← (lfTerm names e true).run | return .error w
    let .ok ln ← (lnTerm names e true).run | return .error w
    return if (← lfReadBack fvars ln).any (lfSameElab a) then .ok lf else .error w

-- Whether Lean elaborates the Lean text of the statement to the theorem's own type.
def lnReadsSame (text : String) (type : Expr) : TermElabM Bool := do
  match Parser.runParserCategory (← getEnv) `term text with
  | .error _ => return false
  | .ok stx =>
    try
      let e ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      -- == ignores binder kinds: the printed text must give the same ones too.
      return !e.hasMVar && e == type && kindsOf e == kindsOf type
    catch _ => return false

-- An erased item `-x` as `-' NAME` (simp batch 7, task C; the front end's
-- simp/args.fs reads it as Lean's elabSimpArgs does): x a binder's name
-- only where Lean's erase takes a local (eraseLocal: simp_all, or after `*`;
-- review of simp batch 7, L1), else one global constant's, as lfItem
-- resolves a name; anything else is not written.
def lfErased (names : FVarId → Option String) (eraseLocal : Bool) (x : String) :
    TacticM (Except String String) := do
  if x.isEmpty || x.any (fun c => c == ' ' || c == '(') then
    return .error "an erased item that is no name"
  let id := x.toName
  if eraseLocal then
    if let some d := (← getLCtx).findFromUserName? id then
      match names d.fvarId with
      | some s => return .ok s!"-' {s}"
      | none => return .error "an erased item naming no binder"
  match ← resolveGlobalName id with
  | (n, []) :: _ => match ← (lfName n).run with
    | .ok s => return .ok s!"-' {s}"
    | .error w => return .error s!"an erased item: {w}"
  | _ => return .error "an erased item naming no constant"

-- A bracket item as `' NAME` or `' NAME <-`, resolved as classifyItem does;
-- a name in field notation (`h.symm`, `h.1`, `c.mp`: no binder's and no
-- constant's name) as the term it is, by lfTermText (simp batch 2, task C);
-- `*` as `'*` and `-x` by lfErased (simp batch 7, task C).
def lfItem (names : FVarId → Option String) (fvars : Array FVarId) (eraseLocal : Bool)
    (item : String) : TacticM (Except String String) := do
  let mut t := item; let mut arrow := false
  if t.startsWith "←" then arrow := true; t := strim (sdrop t 1)
  else if t.startsWith "<-" then arrow := true; t := strim (sdrop t 2)
  if t.startsWith "-" then
    if arrow then return .error "an erased item with an arrow"
    return ← lfErased names eraseLocal (strim (sdrop t 1))
  if t.startsWith "↓" || t.startsWith "↑" then return .error "a pre or post item (↓, ↑)"
  if t == "*" then return if arrow then .error "the item * with an arrow" else .ok "'*"
  if t.any (fun c => c == ' ' || c == '(') then return .error "a term item"
  let tail := if arrow then " <-" else ""
  let id := t.toName
  if let some d := (← getLCtx).findFromUserName? id then
    match names d.fvarId with
    | some s => return .ok s!"' {s}{tail}"
    | none => return .error "an item naming no binder"
  match ← resolveGlobalName id with
  | (n, []) :: _ => match ← (lfName n).run with
    | .ok s => return .ok s!"' {s}{tail}"
    | .error w => return .error s!"an item: {w}"
  | _ => match ← lfTermText names fvars t with
    | .ok s => return .ok s!"{s}{tail}"
    | .error w => return .error s!"an item in field notation: {w}"

-- simpa's `using e`, any term: lfTermText's text, a binder alone as `vK`
-- (`' vK` when its type is a function's), a constant as `' C`, `h.symm`
-- as `vK Eq.symm`, an application as lfTerm prints it (simp batch 2,
-- task C; before it, a name only was written, as `' NAME`).
def lfUsing (names : FVarId → Option String) (fvars : Array FVarId) (e : String) :
    TacticM (Except String String) := lfTermText names fvars e

-- Postfix tokens as lines below 900 characters (a LeanForth line has fewer than 1024).
def lfLines (s : String) : List String := Id.run do
  let mut out := #[]; let mut cur := ""
  for w in s.splitOn " " do
    if cur.length + w.length + 1 > 900 then out := out.push cur; cur := w
    else cur := if cur == "" then w else cur ++ " " ++ w
  return (out.push cur).toList

-- The binders' and the statement's lines, printed plainly or (ex) with `@`
-- (simp batch 8, architect section 0), or why they cannot be written: the
-- Lean printing must elaborate to the theorem's own type (lnReadsSame).
def lfStatement (i : TheoremVal) (names : FVarId → Option String) (fvars : Array FVarId)
    (g : MVarId) (ex : Bool) : TacticM (Except String (Array String)) := do
  let mut lines := #[]
  let mut lean := ""
  for h : j in [0 : fvars.size] do
    let d ← fvars[j].getDecl
    if d.isLet then return .error "a let binder"
    match ← (lfTerm names (← instantiateMVars d.type) ex).run with
    | .ok s => lines := lines ++ ((lfLines s!"{s} {lfBinderWord d.binderInfo} v{j + 1}").map ("  " ++ ·)).toArray
    | .error w => return .error s!"binder type: {w}"
    match ← (lnTerm names (← instantiateMVars d.type) ex).run with
    | .ok s => lean := lean ++ lnBinder d.binderInfo s!"v{j + 1}" s ++ " "
    | .error w => return .error s!"binder type: {w}"
  match ← (lfTerm names (← instantiateMVars (← g.getType)) ex).run with
  | .ok s => lines := lines ++ ((lfLines s).map ("  " ++ ·)).toArray
  | .error w => return .error s!"statement: {w}"
  match ← (lnTerm names (← instantiateMVars (← g.getType)) ex).run with
  | .ok s =>
    let text := if fvars.isEmpty then s else s!"∀ {lean}, {s}"
    unless ← Term.withLevelNames i.levelParams (lnReadsSame text i.type) do
      return .error "a printing Lean reads as another statement (an implicit argument the text drops)"
  | .error w => return .error s!"statement: {w}"
  return .ok lines

-- The theorem's text, or why it cannot be written, in g's context after
-- introNP: the statement printed plainly, else with `@` (lfStatement).
def lfText (i : TheoremVal) (name tac : String) (fvars : Array FVarId) (g : MVarId) :
    TacticM (Except String String) := do
  let names : FVarId → Option String := fun id =>
    (fvars.idxOf? id).map (fun j => s!"v{j + 1}")
  let univ := " ".intercalate (i.levelParams.map (s!"universe {·}"))
  let head := #[s!"theorem {name}"] ++ (if univ == "" then #[] else #[s!"  {univ}"])
  let body ← match ← lfStatement i names fvars g false with
    | .ok ls => pure ls
    | .error w => match ← lfIsolated (lfStatement i names fvars g true) with
      | .ok ls => pure ls
      | .error _ => return .error w
  let lines := head ++ body
  let mut items := #[]
  for (item, eraseLocal) in itemsLocal tac do
    match ← lfItem names fvars eraseLocal item with
    | .ok s => items := items.push s
    | .error w => return .error s!"bracket: {w}"
  -- The step's lines: the word on the last (check_simp_init.py reads an
  -- error there as the step's), a long term before it over the lines above.
  let t ← match simpaParts tac, simpAllParts tac with
    | none, some (only, its) => pure [
      if only then s!"by-simp-all-only[ {lfJoin items.toList} ]"
      else if its.isSome then s!"by-simp-all[ {lfJoin items.toList} ]" else "by-simp-all"]
    | none, none => pure [if tac == "simp" then "by-simp" else s!"by-simp[ {lfJoin items.toList} ]"]
    | some (only, its, using?), _ =>
      let word := "by-simpa" ++ (if only then "-only" else "") ++ (if using?.isSome then "-using" else "")
      let word := if its.isSome then s!"{word}[ {lfJoin items.toList} ]" else word
      match using? with
      | none => pure [word]
      | some e => match ← lfUsing names fvars e with
        | .ok s => let ls := lfLines s; pure (ls.dropLast ++ [s!"{ls.getLast!} {word}"])
        | .error w => return .error s!"using: {w}"
  return .ok ("\n".intercalate (lines ++ #[":= by"] ++ (t.map ("  " ++ ·)).toArray ++ #[s!"end {name}"]).toList ++ "\n")

-- The statement's features, walked as lfTerm prints it (explicit arguments
-- only), whether or not the text can be written: the statement-language
-- probe's (.claude/work/briefs/statement-language-architect.md), with
-- sort-numeral (a Type n or Sort n of a numeral n >= 1 alone) added.
def addF (r : IO.Ref (Array String)) (s : String) : MetaM Unit :=
  r.modify fun a => if a.contains s then a else a.push s

partial def fwalk (r : IO.Ref (Array String)) (inB top : Bool) (e : Expr) : MetaM Unit := do
  match e with
  | .mdata _ b => fwalk r inB top b
  | .sort l => addF r (if top && inB then s!"sort-binder" else "sort-term")
               if l.hasParam then addF r "sort-level-param"
               if (l.toNat.getD 0) ≥ 2 then addF r "sort-numeral"
  | .forallE _ t b bi =>
      addF r (if inB then "pi-in-binder" else if b.hasLooseBVars then "forall-stmt" else "arrow-stmt")
      if bi != .default then addF r "pi-nondefault-binder"
      fwalk r true true t; fwalk r inB false b
  | .lam _ t b _ => addF r "fun"; fwalk r true true t; fwalk r inB false b
  | .letE _ t v b _ => addF r "let"; fwalk r true true t; fwalk r inB false v; fwalk r inB false b
  | .proj _ _ b => addF r "proj"; fwalk r inB false b
  | .lit (.strVal _) => addF r "string"
  | .lit (.natVal _) => addF r "raw-nat"
  | .const n _ => fname r n
  | .app .. =>
    let args := e.getAppArgs
    match e.getAppFn with
    | .const n _ =>
      if n == ``OfNat.ofNat && args.size == 3 then
        match args[1]! with
        | .lit (.natVal k) => if k ≥ 1000000000 then addF r "big-numeral"
        | _ => addF r "ofnat-nonlit"
        return
      if n == ``Char.ofNat then addF r "char"
      if n == ``Not && args.size == 1 then fwalk r inB false args[0]!; return
      for (op, ar, _) in lfOps do
        if n == op && args.size == ar then
          let (a, b) := (args[ar-2]!, args[ar-1]!)
          if !args[0]!.isConstOf ``Nat && lfNumOnly a && lfNumOnly b && ar > 2 then addF r "num-ascription"
          fwalk r inB false a; fwalk r inB false b; return
      fname r n
      let some ci := (← getEnv).find? n | addF r "unknown-const"; return
      let (bis, unf) := lfTele (← getEnv) ci.type #[]
      if unf || args.size > bis.size then addF r "tick-app"
      for h : j in [0 : args.size] do
        if bis.getD j .default == .default then fwalk r inB false args[j]
    | .fvar id =>
      let (bis, _) := lfTele (← getEnv) (← instantiateMVars (← id.getType)) #[]
      for h : j in [0 : args.size] do
        if bis.getD j .default == .default then fwalk r inB false args[j]
    | .bvar _ => for a in args do fwalk r inB false a
    | _ => addF r "app-other"
  | .fvar _ | .bvar _ => pure ()
  | _ => addF r "mvar-or-other"
where fname (r : IO.Ref (Array String)) (n : Name) : MetaM Unit := do
  if isPrivateName n then addF r "private-name"
  else if n.hasNum then addF r "numeric-name"
  else
    let s := n.toString (escape := true)
    if s.any (fun c => c == '«' || c == ' ' || c == '»') then addF r "escaped-name"

def featsOf (i : TheoremVal) (fvars : Array FVarId) (g : MVarId) (tac : String) : TacticM (Array String) := do
  let r ← IO.mkRef (#[] : Array String)
  if !i.levelParams.isEmpty then addF r "univ"
  for h : j in [0 : fvars.size] do
    let d ← fvars[j].getDecl
    if d.isLet then addF r "let-binder"
    let t ← instantiateMVars d.type
    fwalk r true true t
    if d.binderInfo == .instImplicit then addF r "inst-binder"
    if d.binderInfo == .implicit then addF r "implicit-binder"
    if d.binderInfo == .strictImplicit then addF r "strict-binder"
    if (← isClass? t).isSome then addF r "class-binder"
  fwalk r false true (← instantiateMVars (← g.getType))
  let names : FVarId → Option String := fun id => (fvars.idxOf? id).map (fun j => s!"v{j + 1}")
  for (item, eraseLocal) in itemsLocal tac do
    match ← lfItem names fvars eraseLocal item with
    | .ok _ => pure ()
    | .error w => addF r s!"bracket: {w}"
  r.get

structure Run where
  closed : Bool
  why : String := ""
  value : Expr := default
  used : List (Origin × Nat) := []
  att : Nat := 0
  ok : Nat := 0
  items : Array Json := #[]
  lf : Except String String := .error "not made"
  feats : Array String := #[]
  helpers : Array Json := #[]

-- Every helper theorem the run made (THEOREM._simp_1_k, mkAuxLemma; runCore's
-- name generator), used by its term or not (a bracket lemma's helper is made
-- when the simp set is built, Meta/Tactic/Simp/SimpTheorems.lean
-- mkSimpTheoremsFromConst, whether a rewrite uses it or not), each with its
-- universe parameters, type (binder kinds printed) and value, as
-- elab-dump.fs's dump-aux prints the one LeanForth hands to its kernel
-- (review B3, second half; the harness compares them,
-- tests/front/check_simp_init.py). The names run k = 1, 2, ... (mkUniqueName,
-- CoreM.lean:102-111); a run makes far fewer than 64.
def helperDecls (env : Environment) : Array Json :=
  ((List.range 64).filterMap fun k => let c := `THEOREM ++ Name.mkSimple s!"_simp_1_{k + 1}"
    (env.find? c).map fun ci => Json.mkObj [("name", toJson (c.toString (escape := false))),
      ("type", toJson (univs ci.levelParams ++ sxk ci.type)),
      ("value", toJson ((ci.value? (allowOpaque := true)).map sx))]).toArray

def countingDisch (att ok : IO.Ref Nat) : Simp.Discharge := fun e => do
  att.modify (· + 1)
  let r ← Simp.dischargeDefault? e
  if r.isSome then ok.modify (· + 1)
  return r

def errClass (m : String) : String :=
  if has m "heartbeats" then "heartbeats"
  else if has m "maximum number of steps" then "max-steps"
  else if has m "maximum recursion depth" then "max-rec-depth"
  else if has m "unknown identifier" || has m "unknown constant" then "unknown-identifier"
  else if has m "ambiguous" then "ambiguous"
  else if has m "parse:" then "parse"
  else "error"

-- One run of `tac` on theorem `i`: intro, mkSimpContext, Simp.main, close.
def runSimp (i : TheoremVal) (tac : String) (withItems : Bool) (lfName : String := "") :
    TermElabM Run := do
  let stx ← match Parser.runParserCategory (← getEnv) `tactic tac with
    | .ok s => pure s | .error e => throwError "parse: {e}"
  let g0 ← mkFreshExprMVar i.type .syntheticOpaque
  let k := i.value.lambdaCount
  let (fvars, g) ← g0.mvarId!.introNP k
  let res ← IO.mkRef ({ closed := false } : Run)
  let att ← IO.mkRef 0; let ok ← IO.mkRef 0
  let _ ← Tactic.run g do
    g.withContext do
      let items ← if withItems then (itemsOf tac).toArray.mapM classifyItem else pure #[]
      res.modify ({ · with items })
      if withItems then
        let lf ← lfText i lfName tac fvars g
        let feats ← featsOf i fvars g tac
        res.modify ({ · with lf, feats })
      -- simpa and simp_all: the tactic itself (Lean's evalSimpa,
      -- evalSimpAll), its failure recorded with the text kept (a text
      -- LeanForth then accepts is a BUG).
      let whole := if (simpaParts tac).isSome then some "simpa"
        else if (simpAllParts tac).isSome then some "simp_all" else none
      if let some kind := whole then
        try
          evalTactic stx
          if (← getUnsolvedGoals).isEmpty then res.modify ({ · with closed := true })
          else res.modify ({ · with why := "unsolved" })
        catch e => res.modify ({ · with why := s!"{kind}-fails:{errClass (← e.toMessageData.toString)}" })
        return
      let r ← mkSimpContext stx (eraseLocal := false)
      let target ← instantiateMVars (← g.getType)
      let methods := Simp.mkMethods r.simprocs (countingDisch att ok) (wellBehavedDischarge := true)
      let (sr, stats) ← Simp.main target r.ctx {} methods
      let used := stats.usedTheorems.map.toList
      res.modify ({ · with used })
      if sr.expr.isTrue then
        g.assign (← match sr.proof? with
          | some p => mkOfEqTrue p | none => pure (mkConst ``True.intro))
        res.modify ({ · with closed := true })
      else
        res.modify ({ · with why := if sr.expr == target then "no-progress" else "unsolved" })
  let v ← instantiateMVars g0
  let r ← res.get
  if r.closed && v.hasMVar then return { r with closed := false, why := "mvars" }
  if r.closed && (v.find? (·.isConstOf ``sorryAx)).isSome then return { r with closed := false, why := "sorryAx" }
  return { r with value := v, att := ← att.get, ok := ← ok.get, helpers := helperDecls (← getEnv) }

def runCore (env : Environment) (ns : Name) (opens : List OpenDecl) (x : TermElabM α) :
    IO (Except String α) := do
  let ctx : Core.Context := {
    fileName := "<simp-init>", fileMap := default, currNamespace := ns, openDecls := opens,
    maxHeartbeats := 200000 * 1000, maxRecDepth := defaultMaxRecDepth, initHeartbeats := ← IO.getNumHeartbeats,
    options := ({} : Options) }
  -- Helper theorems (mkAuxLemma) named as in the theorem THEOREM's own
  -- elaboration, which LeanForth's text declares: THEOREM._simp_1_k, the
  -- child index 1 of an asynchronously elaborated proof (CoreM.lean:
  -- 102-125, MutualDef.lean:1237-1241; simp family slice 1, review B3).
  -- Not modelled: the counter's state across a restore. Async is off here,
  -- so nothing advances it after a failed alternative; that matters only
  -- for `first` or `try` in a tactic text this harness runs; each of its
  -- texts is one simp call (review simp-family-1-d L3).
  let ngen : DeclNameGenerator := { namePrefix := `THEOREM, parentIdxs := [1] }
  try
    let (a, _) ← ((x.run' {}).run' {} {}).toIO ctx { env, auxDeclNGen := ngen }
    return .ok a
  catch e => return .error (toString e)

-- Source text between two positions (columns count code points).
def slice (ls : Array String) (a b : Position) : String := Id.run do
  if a.line == b.line then return stake (sdrop ls[a.line - 1]! a.column) (b.column - a.column)
  let mut s := sdrop ls[a.line - 1]! a.column
  for l in [a.line : b.line - 1] do s := s ++ "\n" ++ ls[l]!
  return s ++ "\n" ++ stake ls[b.line - 1]! b.column

-- The text after the first `:=` outside brackets, if any and if the text
-- before it has no `where` (a structure instance's field) or `|`.
def afterAssign (t : String) : Option String := Id.run do
  let cs := t.toList.toArray; let mut d : Int := 0
  for j in [0 : cs.size] do
    let c := cs[j]!
    if c == '(' || c == '[' || c == '{' || c == '⟨' || c == '⦃' then d := d + 1
    if c == ')' || c == ']' || c == '}' || c == '⟩' || c == '⦄' then d := d - 1
    if c == ':' && d == 0 && j + 1 < cs.size && cs[j+1]! == '=' then
      let sig := String.ofList (cs.toList.take j)
      if has sig " where" || has sig "where\n" || has sig "\n  |" then return none
      return some (String.ofList (cs.toList.drop (j + 2)))
  return none

-- `simp`, `simp [..]` or `simp only [..]` with its shape, simpa's
-- one-liners (simpaParts) as the shape simpa, simp_all's (simpAllParts)
-- as the shape simp_all, or none.
def shapeOf (rest : String) : Option (String × String) :=
  if rest.any (· == '\n') || !rest.startsWith " by simp" then none else
  let tac := strim (sdrop rest 4)
  if (simpaParts tac).isSome then some ("simpa", tac)
  else if (simpAllParts tac).isSome then some ("simp_all", tac)
  else if tac == "simp" then some ("bare", tac)
  else if tac.startsWith "simp [" && tac.endsWith "]" && (sdropRight (sdrop tac 6) 1).all (· != ']') then
    some ("brackets", tac)
  else if tac.startsWith "simp only [" && tac.endsWith "]" && (sdropRight (sdrop tac 11) 1).all (· != ']') then
    some ("only", tac)
  else none

def opensBefore (env : Environment) (ls : Array String) (pos : Position) : List OpenDecl := Id.run do
  let mut out := #[]
  for j in [0 : pos.line] do
    let l := if j + 1 == pos.line then stake ls[j]! pos.column else ls[j]!
    if !l.startsWith "open " then continue
    let ws := (sdrop l 5).splitOn " " |>.filter (· != "")
    let inFlag := ws.getLast? == some "in"
    if inFlag && j + 2 < pos.line && j + 1 != pos.line then continue
    for w in ws do
      if w == "in" || w.startsWith "(" || w == "hiding" || w == "renaming" then break
      if w == "scoped" then continue
      let n := w.toName
      if env.isNamespace n then out := out.push (OpenDecl.simple n [])
  return out.toList

def oneTheorem (env : Environment) (mod : Name) (_ls : Array String) (n : Name) (i : TheoremVal)
    (line : Nat) (shape tac : String) (opens : List OpenDecl) (congrNames : NameSet) : IO Json := do
  let user := (privateToUserName? n).getD n
  let ns := user.getPrefix
  let env := env.setMainModule mod
  let base : List (String × Json) := [("name", toJson (n.toString (escape := false))), ("module", toJson mod.toString),
    ("line", toJson line), ("shape", toJson shape), ("tactic", toJson tac), ("lambdas", toJson i.value.lambdaCount)]
  let t0 ← IO.monoMsNow
  -- the probe's fields: the statement's features and universe parameters
  let feats (r : Run) : List (String × Json) :=
    [("feats", toJson r.feats), ("lps", toJson (i.levelParams.map toString))]
  let lfOut (r : Run) : List (String × Json) := match r.lf with
    | .ok t => [("lf", toJson t), ("type", toJson (univs i.levelParams ++ sxk i.type))] ++ feats r
    | .error w => [("lf", Json.null), ("lf_why", toJson w)] ++ feats r
  match ← runCore env ns opens (runSimp i tac true "THEOREM") with
  | .error m => return Json.mkObj (base ++ [("closed", toJson false), ("why", toJson (errClass m)), ("msg", toJson (stake m 300)),
      ("ms", toJson ((← IO.monoMsNow) - t0))])
  | .ok r =>
    let ms := (← IO.monoMsNow) - t0
    if !r.closed then
      return Json.mkObj (base ++ [("closed", toJson false), ("why", toJson (r.why)), ("items", toJson r.items),
        ("discharge", Json.mkObj [("attempts", toJson (r.att)), ("ok", toJson (r.ok))]), ("ms", toJson (ms))]
        ++ lfOut r)
    let ordered := (r.used.toArray.qsort (fun a b => a.2 < b.2)).toList.map (·.1)
    let mut lemmas := #[]; let mut simprocs := #[]; let mut hyps := #[]
    for o in ordered do
      match o with
      | .decl d _ inv =>
        let isProc ← match ← runCore env ns opens (Simp.isSimproc d : TermElabM Bool) with
          | .ok b => pure b | .error _ => pure false
        if isProc then simprocs := simprocs.push (Json.mkObj [("name", toJson (d.eraseMacroScopes.toString (escape := false))),
          ("family", toJson (family d.eraseMacroScopes))])
        else lemmas := lemmas.push ((if inv then "←" else "") ++ d.toString (escape := false))
      | .fvar f => hyps := hyps.push f.name.toString
      | o => hyps := hyps.push (toString o.key)
    let v := r.value
    let cs := v.getUsedConstants
    let nm (xs : Array Name) := toJson (xs.map (·.toString (escape := false)))
    let funextNested := (v.find? fun s => s.isAppOf ``funext &&
      ((s.getAppArgs.back?.map (·.find? (·.isAppOf ``funext))).join).isSome).isSome
    -- the ablation: reduceStep's proj, iota/matcher and let steps off (not
    -- for simpa and simp_all, whose run is the tactic itself)
    let abl ← if shape == "simpa" || shape == "simp_all" then pure "not-run" else
      match ← runCore env ns opens (runSimp i ("simp -iota -proj -zeta" ++ sdrop tac 4) false) with
      | .error m => pure s!"fails:{errClass m}"
      | .ok r2 => pure (if !r2.closed then s!"fails:{r2.why}" else if r2.value == v then "same" else "differs")
    let sz := treeSize v
    return Json.mkObj (base ++ [("closed", toJson true), ("lemmas", toJson lemmas), ("simprocs", toJson simprocs),
      ("hyps", toJson hyps), ("items", toJson r.items),
      ("discharge", Json.mkObj [("attempts", toJson (r.att)), ("ok", toJson (r.ok))]),
      ("binder", nm (cs.filter binderConsts.contains)), ("funext_nested", toJson funextNested),
      ("congr", nm (cs.filter congrNames.contains)),
      ("congr_simp", nm (cs.filter fun c => c.toString.endsWith "congr_simp")),
      ("helpers", nm (cs.filter fun c => match c with | .str _ s => s.startsWith "_simp_" | _ => false)),
      ("helper_decls", toJson r.helpers),
      ("casts", nm (cs.filter castConsts.contains)),
      ("reduce_ablation", toJson (abl)), ("same_as_stored", toJson (v == i.value)),
      ("size", toJson (sz)), ("ms", toJson (ms)), ("term", if sz ≤ maxSx then toJson (sx v) else Json.null)]
      ++ lfOut r)

unsafe def main (args : List String) : IO Unit := do
  -- The running binary's toolchain, never a `lean` found on PATH (an elan
  -- proxy could download a toolchain).
  let some root := (← IO.appDir).parent | throw (IO.userError "no toolchain root")
  initSearchPath root
  enableInitializersExecution
  let env ← importModules #[{ module := `Init }] {} (loadExts := true)
  let src := root / "src" / "lean"
  let only := args.head?  -- optional module-name prefix filter, for quick runs
  let congrNames : NameSet ← match ← runCore env .anonymous [] (do
      let c ← getSimpCongrTheorems
      return c.lemmas.fold (init := ({} : NameSet)) fun s _ l => l.foldl (·.insert ·.theoremName) s) with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stdout ← IO.getStdout
  let mut count := 0
  for h : idx in [0 : env.header.moduleNames.size] do
    let mod := env.header.moduleNames[idx]
    if mod.getRoot != `Init then continue
    if let some p := only then if !(mod.toString.startsWith p) then continue
    let path := mod.components.foldl (fun (p : System.FilePath) c => p / c.toString) src
    let path := path.addExtension "lean"
    let some text ← (do return some (← IO.FS.readFile path)) <|> pure none | continue
    let ls := (text.splitOn "\n").toArray
    let mut found := #[]
    for n in env.header.moduleData[idx]!.constNames do
      let some (.thmInfo i) := env.find? n | continue
      if ((privateToUserName? n).getD n).isInternal then continue
      let rs? ← match ← runCore env .anonymous [] (findDeclarationRanges? n : TermElabM _) with
        | .ok r => pure r | .error _ => pure none
      let some rs := rs? | continue
      let sel := slice ls rs.selectionRange.pos rs.selectionRange.endPos
      let last := match (privateToUserName? n).getD n with | .str _ s => s | _ => ""
      if !(sel == last || sel.endsWith ("." ++ last)) then continue
      let some rest := afterAssign (slice ls rs.selectionRange.endPos rs.range.endPos) | continue
      let some (shape, tac) := shapeOf rest | continue
      found := found.push (n, i, rs.range.endPos.line, shape, tac, opensBefore env ls rs.range.pos)
    for (n, i, line, shape, tac, opens) in found.qsort (fun a b => a.2.2.1 < b.2.2.1) do
      let j ← oneTheorem env mod ls n i line shape tac opens congrNames
      stdout.putStrLn j.compress
      stdout.flush
      count := count + 1
  IO.eprintln s!"simp-init: {count} theorems"
