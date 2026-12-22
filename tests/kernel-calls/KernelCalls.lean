/-
Hand-built declarations given to Lean's kernel entry point Lean.Environment.addDeclCore
(lean_elab_add_decl), by pinned Lean and by bin/leanforth run, where LeanForth's kernel checks them
(translation route slice 4a, docs/development/BRIDGE.md "Adding declarations"). An empty
environment gets the declarations of `base` first (each checked), then each case of `cases` alone
on top of it; a case's line is `NAME: accepted` or `NAME: refused CONSTRUCTOR` (the
Kernel.Exception's), with the message of `other`. scripts/kernel_calls.py makes the seed and
Lean's lines and compares LeanForth's with them (tests/kernel-calls/differences.txt lists the
known differences, each with its reason).
-/
import Lean
open Lean

def exName : Kernel.Exception → String
  | .unknownConstant .. => "unknownConstant"
  | .alreadyDeclared .. => "alreadyDeclared"
  | .declTypeMismatch .. => "declTypeMismatch"
  | .declHasMVars .. => "declHasMVars"
  | .declHasFVars .. => "declHasFVars"
  | .funExpected .. => "funExpected"
  | .typeExpected .. => "typeExpected"
  | .letTypeMismatch .. => "letTypeMismatch"
  | .exprTypeMismatch .. => "exprTypeMismatch"
  | .appTypeMismatch .. => "appTypeMismatch"
  | .invalidProj .. => "invalidProj"
  | .thmTypeIsNotProp .. => "thmTypeIsNotProp"
  | .other msg => "other: " ++ msg
  | .deterministicTimeout => "deterministicTimeout"
  | .excessiveMemory => "excessiveMemory"
  | .deepRecursion => "deepRecursion"
  | .interrupted => "interrupted"

-- Terms.
def nm (s : String) : Name := .mkSimple s
def c (s : String) : Expr := .const (nm s) []
def cu (s : String) (ls : List Level) : Expr := .const (nm s) ls
def u : Level := .param (nm "u")
def v : Level := .param (nm "v")
def prop : Expr := .sort .zero
def type0 : Expr := .sort (.succ .zero)
def pi (t b : Expr) : Expr := .forallE (nm "x") t b .default
def lam (t b : Expr) : Expr := .lam (nm "x") t b .default
def app (f a : Expr) : Expr := .app f a
def A := c "A"
def T := c "T"

-- Declarations.
def ax (n : Name) (ps : List String) (t : Expr) (unsafe? := false) : Declaration :=
  .axiomDecl { name := n, levelParams := ps.map nm, type := t, isUnsafe := unsafe? }
def dval (n : Name) (ps : List String) (t e : Expr) (hints := ReducibilityHints.regular 1)
    (safety := DefinitionSafety.safe) : DefinitionVal :=
  { name := n, levelParams := ps.map nm, type := t, value := e, hints, safety, all := [n] }
/-- A partial definition of type T, for mutual ones. -/
def pval (n : String) (e : Expr) : DefinitionVal := dval (nm n) [] T e (safety := .partial)
def df (n : Name) (ps : List String) (t e : Expr) (hints := ReducibilityHints.regular 1)
    (safety := DefinitionSafety.safe) : Declaration :=
  .defnDecl (dval n ps t e hints safety)
def th (n : Name) (ps : List String) (t e : Expr) : Declaration :=
  .thmDecl { name := n, levelParams := ps.map nm, type := t, value := e, all := [n] }
def op (n : Name) (ps : List String) (t e : Expr) (unsafe? := false) : Declaration :=
  .opaqueDecl { name := n, levelParams := ps.map nm, type := t, value := e, isUnsafe := unsafe?,
                all := [n] }

/-- The base every case is added to: A B : Prop, a a2 : A, T : Type, t : T, f : A → A,
F : T → Prop, Q : A → Prop, P.{u} : Sort u, dt : T := t. -/
def base : List Declaration :=
  [ax (nm "A") [] prop, ax (nm "B") [] prop, ax (nm "a") [] A, ax (nm "a2") [] A,
   ax (nm "T") [] type0, ax (nm "t") [] T, ax (nm "f") [] (pi A A), ax (nm "F") [] (pi T prop),
   ax (nm "Q") [] (pi A prop), ax (nm "P") ["u"] (.sort u), df (nm "dt") [] T (c "t")]

/-- The cases: accepted ones first, then wrong ones (each refused by Lean, or by LeanForth only,
as differences.txt says). -/
def cases : Array (String × Declaration) := #[
  ("ax-prop", ax (nm "X1") [] prop),
  ("ax-proof", ax (nm "X2") [] A),
  ("ax-arrow", ax (nm "X3") [] (pi T T)),
  ("ax-sort-u", ax (nm "X4") ["u"] (.sort u)),
  ("ax-sort-max", ax (nm "X5") ["u", "v"] (.sort (.max u v))),
  ("ax-sort-imax", ax (nm "X6") ["u"] (.sort (.imax u .zero))),
  ("ax-dependent", ax (nm "X7") [] (pi T (app (c "F") (.bvar 0)))),
  ("ax-poly-arrow", ax (nm "X8") ["u"] (pi (cu "P" [u]) (cu "P" [u]))),
  ("ax-type-2", ax (nm "X9") [] (.sort (.succ (.succ (.succ .zero))))),
  ("ax-numbered-name", ax (.num (nm "X") 1) [] prop),
  ("ax-long-name", ax (.str (.str (nm "X") "y") "z") [] prop),
  ("ax-sort-5", ax (nm "X13") [] (.sort (.succ (.succ (.succ (.succ (.succ .zero))))))),
  ("ax-of-def", ax (nm "X10") [] (app (c "F") (c "dt"))),
  ("ax-poly-zero", ax (nm "X11") [] (pi (cu "P" [.zero]) A)),
  ("thm-of-ax", th (nm "th1") [] A (c "a")),
  ("thm-id", th (nm "th2") [] (pi A A) (lam A (.bvar 0))),
  ("thm-app", th (nm "th3") [] A (app (c "f") (c "a"))),
  ("thm-dependent", th (nm "th4") [] (pi T (pi (app (c "F") (.bvar 0)) (app (c "F") (.bvar 1))))
    (lam T (lam (app (c "F") (.bvar 0)) (.bvar 0)))),
  ("thm-beta", th (nm "th5") [] A (app (lam A (.bvar 0)) (c "a"))),
  ("thm-poly", th (nm "th6") [] (pi (cu "P" [.zero]) (cu "P" [.zero])) (lam (cu "P" [.zero]) (.bvar 0))),
  ("thm-delta", th (nm "th7") [] (pi (app (c "F") (c "dt")) (app (c "F") (c "t")))
    (lam (app (c "F") (c "dt")) (.bvar 0))),
  ("thm-delta-back", th (nm "th8") [] (pi (app (c "F") (c "t")) (app (c "F") (c "dt")))
    (lam (app (c "F") (c "t")) (.bvar 0))),
  ("thm-proof-irrelevance", th (nm "th10") [] (pi (app (c "Q") (c "a")) (app (c "Q") (c "a2")))
    (lam (app (c "Q") (c "a")) (.bvar 0))),
  ("thm-higher", th (nm "th12") [] (pi (pi A A) (pi A A))
    (lam (pi A A) (lam A (app (.bvar 1) (.bvar 0))))),
  ("thm-mdata", th (nm "th13") [] A (.mdata {} (c "a"))),
  ("def-type", df (nm "d1") [] type0 prop),
  ("def-id", df (nm "d2") [] (pi T T) (lam T (.bvar 0))),
  ("def-const", df (nm "d3") [] T (c "t")),
  ("def-poly", df (nm "d4") ["u"] (.sort (.succ (.succ u))) (.sort (.succ u))),
  ("def-prop", df (nm "d5") [] prop (pi A A)),
  ("def-proof", df (nm "d6") [] A (c "a")),
  ("def-abbrev", df (nm "d7") [] type0 T .abbrev),
  ("def-opaque-hint", df (nm "d8") [] type0 T .opaque),
  ("def-let", df (nm "d9") [] T (.letE (nm "y") T (c "t") (.bvar 0) false)),
  ("def-beta", df (nm "d10") [] T (app (lam T (.bvar 0)) (c "t"))),
  ("def-fun", df (nm "d11") [] (pi T prop) (c "F")),
  ("def-applied", df (nm "d12") [] prop (app (c "F") (c "t"))),
  ("def-eta", df (nm "d13") [] (pi (pi T prop) (pi T prop))
    (lam (pi T prop) (lam T (app (.bvar 1) (.bvar 0))))),
  ("def-unused-level", df (nm "d14") ["u"] type0 prop),
  ("def-height-5", df (nm "d15") [] T (c "dt") (.regular 5)),
  ("def-mdata", df (nm "d16") [] T (.mdata {} (c "t"))),
  ("opaque-const", op (nm "o1") [] T (c "t")),
  ("opaque-type", op (nm "o2") [] type0 prop),
  ("opaque-poly", op (nm "o3") ["u"] (.sort (.succ (.succ u))) (.sort (.succ u))),
  ("opaque-proof", op (nm "o4") [] A (c "a")),
  -- Wrong: refused by Lean.
  ("bad-already-declared", ax (nm "A") [] prop),
  ("bad-already-declared-def", df (nm "dt") [] T (c "t")),
  ("bad-unknown-in-type", ax (nm "W2") [] (c "Zzz")),
  ("bad-unknown-in-value", df (nm "W3") [] T (c "zzz")),
  ("bad-value-type", df (nm "W4") [] T (c "a")),
  ("bad-proof-of-other", th (nm "W5") [] (c "B") (c "a")),
  ("bad-thm-not-prop", th (nm "W6") [] prop A),
  ("bad-level-count-few", ax (nm "W7") [] (pi (c "P") A)),
  ("bad-level-count-many", ax (nm "W8") [] (cu "A" [.zero])),
  ("bad-undeclared-level", ax (nm "W9") [] (.sort u)),
  ("bad-duplicate-level", ax (nm "W10") ["u", "u"] prop),
  ("bad-fvar", ax (nm "W11") [] (.fvar ⟨nm "x"⟩)),
  ("bad-mvar", ax (nm "W12") [] (.mvar ⟨nm "m"⟩)),
  ("bad-loose-bvar", ax (nm "W13") [] (.bvar 0)),
  ("bad-function-expected", ax (nm "W14") [] (app A A)),
  ("bad-app-type", df (nm "W15") [] A (app (c "f") (c "t"))),
  ("bad-type-expected", ax (nm "W16") [] (c "a")),
  ("bad-domain-type", ax (nm "W17") [] (pi (c "a") A)),
  ("bad-body-type", ax (nm "W18") [] (pi A (c "a"))),
  ("bad-let-value", df (nm "W19") [] T (.letE (nm "y") T (c "a") (.bvar 0) false)),
  ("bad-opaque-value", op (nm "W35") [] T (c "a")),
  ("bad-def-type", df (nm "W30") [] (app A A) (c "a")),
  ("bad-level-count-value", df (nm "W32") [] type0 (cu "P" [.zero, .zero])),
  ("bad-undeclared-level-value", df (nm "W33") ["u"] (.sort (.succ (.succ v))) (.sort (.succ v))),
  ("bad-mvar-value", df (nm "W36") [] T (.mvar ⟨nm "m"⟩)),
  ("bad-fvar-value", th (nm "W37") [] A (.fvar ⟨nm "h"⟩)),
  ("bad-thm-poly-not-prop", th (nm "W38") ["u"] (pi (cu "P" [u]) (cu "P" [u])) (lam (cu "P" [u]) (.bvar 0))),
  ("mutual-empty", .mutualDefnDecl []),
  ("mutual-safe", .mutualDefnDecl [dval (nm "M1") [] T (c "t")]),
  ("mutual-mixed", .mutualDefnDecl [dval (nm "M2") [] T (c "t") (safety := .unsafe),
    dval (nm "M3") [] T (c "t") (safety := .partial)]),
  -- Lean's relaxed mode (ADR 0023): accepted into Lean's map, proving nothing.
  ("relaxed-unsafe-ax", ax (nm "U1") [] prop (unsafe? := true)),
  ("relaxed-unsafe-def", df (nm "U2") [] T (c "t") (safety := .unsafe)),
  ("relaxed-partial-def", df (nm "U3") [] T (c "t") (safety := .partial)),
  ("relaxed-unsafe-opaque", op (nm "U4") [] T (c "t") (unsafe? := true)),
  ("relaxed-mutual-unsafe", .mutualDefnDecl [dval (nm "M4") [] T (c "t") (safety := .unsafe),
    dval (nm "M5") [] T (c "t") (safety := .unsafe)]),
  ("relaxed-unsafe-self", df (nm "U5") [] T (c "U5") (safety := .unsafe)),
  ("relaxed-partial-self", df (nm "U6") [] T (c "U6") (safety := .partial)),
  ("relaxed-opaque-self", op (nm "U7") [] T (c "U7") (unsafe? := true)),
  ("relaxed-unsafe-wrong", df (nm "U8") [] T (c "a") (safety := .unsafe)),
  ("relaxed-mutual-partial", .mutualDefnDecl [pval "M6" (c "M7"), pval "M7" (c "M6")]),
  ("relaxed-mutual-one", .mutualDefnDecl [pval "M8" (c "M8")]),
  ("relaxed-mutual-wrong", .mutualDefnDecl [pval "M9" (c "M10"), pval "M10" (c "a")]),
  ("relaxed-mutual-twice", .mutualDefnDecl [pval "M11" (c "t"), pval "M11" (c "t")]),
  ("relaxed-mutual-params", .mutualDefnDecl [pval "M12" (c "t"),
    dval (nm "M13") ["u"] T (c "t") (safety := .partial)]),
  ("relaxed-mutual-params-ok", .mutualDefnDecl [
    dval (nm "M14") ["u"] T (cu "M15" [u]) (safety := .partial),
    dval (nm "M15") ["u"] T (cu "M14" [.zero]) (safety := .partial)]),
  ("relaxed-mutual-count", .mutualDefnDecl [pval "M16" (cu "M16" [.zero])]),
  ("relaxed-mutual-type-names-own", .mutualDefnDecl [pval "M17" (c "t"),
    dval (nm "M18") [] (c "M17") (c "t") (safety := .partial)]),
  ("relaxed-mutual-declared", .mutualDefnDecl [pval "M19" (c "t"), pval "A" (c "t")]),
  ("unsupported-quot", .quotDecl)]

/-- The line of a case: its verdict on env. -/
def verdict (env : Environment) (name : String) (d : Declaration) : String :=
  match env.addDeclCore 0 512 d none with
  | .ok _ => name ++ ": accepted"
  | .error e => name ++ ": refused " ++ exName e

-- Lean's private Kernel.Environment.add, reached by its name: an insert no kernel checked.
open Lean Elab Term in
elab "kadd%" : term =>
  return mkConst (Name.append (Name.num `_private.Lean.Environment 0) `Lean.Kernel.Environment.add)
def insK : Kernel.Environment → ConstantInfo → Kernel.Environment := kadd%

inductive Step where
  | add (d : Declaration)
  | side (d : Declaration)
  | ins (ci : ConstantInfo)
  | move (n : Name)  -- the object a side add left under n, inserted unchecked here

def lit (n : Nat) : Expr := .lit (.natVal n)
def slit (s : String) : Expr := .lit (.strVal s)
def natBase (h : Nat) : List Step :=
  [.add (ax (nm "Nat") [] type0), .add (ax (nm "PN") [] (pi (c "Nat") prop)),
   .add (ax (nm "h") [] (app (c "PN") (lit h)))]
def s1 : String := "a\"b\nc\\d\u0000e é∀"
def s2 : String := "a\"b\nc\\d\u0000e é∃"
def strBase : List Step :=
  [.add (ax (nm "String") [] type0), .add (ax (nm "PS") [] (pi (c "String") prop)),
   .add (ax (nm "hs") [] (app (c "PS") (slit s1)))]
def ab1 : Name := .str .anonymous "a.b"
def ab2 : Name := .str (.str .anonymous "a") "b"
def x1s : Name := .str (nm "X") "1"
def x1n : Name := .num (nm "X") 1
def q1 : Name := .str .anonymous "x\"y\nz"
def q2 : Name := .str .anonymous "x\"y\nw"
def idThm (n : Name) (ty : Name) : Declaration :=
  th n [] (pi (.const ty []) (.const ty [])) (lam (.const ty []) (.bvar 0))
def succs : Nat → Level
  | 0 => .zero
  | n + 1 => .succ (succs n)
def mv : Level := .mvar ⟨nm "um"⟩
def axFoo (t : Expr) : Declaration := ax (nm "foo") [] t
def axInfo (n : Name) (t : Expr) : ConstantInfo :=
  .axiomInfo { name := n, levelParams := [], type := t, isUnsafe := false }
def dD : Declaration := df (nm "D") ["u", "v"] (.sort (.succ (.succ u))) (.sort (.succ u))
/-- An unsafe proof of A by itself, an unsafe name for A, and two partial proofs of A by each other. -/
def uF : Declaration := df (nm "uF") [] A (c "uF") (safety := .unsafe)
def uP : Declaration := df (nm "uP") [] prop A (safety := .unsafe)
def pG : Declaration := .mutualDefnDecl [dval (nm "pG") [] A (c "pH") (safety := .partial),
  dval (nm "pH") [] A (c "pG") (safety := .partial)]
def dvAll (n : Name) (all : List Name) : Declaration :=
  .defnDecl { name := n, levelParams := [], type := T, value := c "t", hints := .regular 1,
              safety := .safe, all }

/-- The cases of the review of slice 4a (2026-12-19), on Lean's kernel entry point
Lean.Kernel.Environment.addDeclCore (lean_add_decl): steps first (an add, a side add whose
environment is dropped, an insert through Lean's own Kernel.Environment.add that no kernel
checked, or the move of an object a side add checked), then the case. Literals, universe
order, names that print alike, level metavariables, the visible-set rule on real Lean objects
and audit order; an acceptance prints whether the object inserted is the declaration's. -/
def cases2 : Array (String × List Step × Declaration) := #[
  ("nat-big-ok", natBase (2^70), th (nm "g") [] (app (c "PN") (lit (2^70))) (c "h")),
  ("nat-big-off1", natBase (2^70), th (nm "g") [] (app (c "PN") (lit (2^70 + 1))) (c "h")),
  ("nat-big-mod64", natBase (2^70), th (nm "g") [] (app (c "PN") (lit 0)) (c "h")),
  ("nat-2pow64-vs-0", natBase (2^64), th (nm "g") [] (app (c "PN") (lit 0)) (c "h")),
  ("nat-2pow64-ok", natBase (2^64), th (nm "g") [] (app (c "PN") (lit (2^64))) (c "h")),
  ("nat-small-ok", natBase 7, th (nm "g") [] (app (c "PN") (lit 7)) (c "h")),
  ("str-ok", strBase, th (nm "g") [] (app (c "PS") (slit s1)) (c "hs")),
  ("str-diff-last", strBase, th (nm "g") [] (app (c "PS") (slit s2)) (c "hs")),
  ("str-nul-cut", strBase, th (nm "g") [] (app (c "PS") (slit "a\"b\nc\\d")) (c "hs")),
  ("name-dot-ok", [.add (ax ab1 [] prop), .add (ax ab2 [] type0)], idThm (nm "g") ab1),
  ("name-dot-bad", [.add (ax ab1 [] prop), .add (ax ab2 [] type0)], idThm (nm "g") ab2),
  ("name-dot-bad-rev", [.add (ax ab2 [] prop), .add (ax ab1 [] type0)], idThm (nm "g") ab1),
  ("name-num-ok", [.add (ax x1s [] prop), .add (ax x1n [] type0)], idThm (nm "g") x1s),
  ("name-num-bad", [.add (ax x1s [] prop), .add (ax x1n [] type0)], idThm (nm "g") x1n),
  ("name-empty-part", [.add (ax (.str .anonymous "") [] prop)], idThm (nm "g") (.str .anonymous "")),
  ("name-quote-ok", [.add (ax q1 [] prop), .add (ax q2 [] type0)], idThm (nm "g") q1),
  ("name-quote-bad", [.add (ax q1 [] prop), .add (ax q2 [] type0)], idThm (nm "g") q2),
  ("name-anonymous", [], ax .anonymous [] prop),
  ("level-mvar", [], ax (nm "W") [] (.sort mv)),
  ("level-mvar-const", [], ax (nm "W") [] (cu "P" [mv])),
  ("level-succ-2000", [], ax (nm "W") [] (.sort (succs 2000))),
  ("level-order-ok", [.add dD], df (nm "E") [] (.sort (succs 2)) (cu "D" [.zero, succs 5])),
  ("level-order-bad", [.add dD], df (nm "E") [] (.sort (succs 2)) (cu "D" [succs 5, .zero])),
  ("let-nondep-true", [], df (nm "W") [] T (.letE (nm "y") T (c "t") (.bvar 0) true)),
  ("def-all-empty", [], dvAll (nm "W") []),
  ("def-all-other", [], dvAll (nm "W") [nm "Zzz"]),
  ("def-hints-max", [], df (nm "W") [] T (c "t") (.regular 4294967295)),
  ("binder-infos", [], th (nm "W") [] (.forallE (nm "x") A A .instImplicit)
     (.lam (nm "y") A (.bvar 0) .strictImplicit)),
  ("mdata-nested", [], th (nm "W") [] (.mdata {} A) (.mdata {} (.mdata {} (c "a")))),
  ("thm-notprop-mvar-value", [], th (nm "W") [] prop (.mvar ⟨nm "m"⟩)),
  ("declared-and-dup", [], ax (nm "A") ["u", "u"] prop),
  ("dup-and-mvar", [], ax (nm "W") ["u", "u"] (.mvar ⟨nm "m"⟩)),
  ("count-then-unknown", [], ax (nm "W") [] (pi (cu "A" [.zero]) (c "Zzz"))),
  ("relaxed-then-safe", [.add uF], th (nm "g") [] A (c "uF")),
  ("relaxed-then-safe-type", [.add uP], ax (nm "g") [] (c "uP")),
  ("relaxed-then-unsafe", [.add uF], df (nm "g") [] A (c "uF") (safety := .unsafe)),
  ("relaxed-then-partial", [.add uF], df (nm "g") [] A (c "uF") (safety := .partial)),
  ("relaxed-then-opaque", [.add uF], op (nm "g") [] A (c "uF") (unsafe? := true)),
  ("relaxed-then-same-name", [.add uF], th (nm "uF") [] A (c "a")),
  ("partial-then-safe", [.add pG], th (nm "g") [] A (c "pG")),
  ("partial-then-partial-lone", [.add pG], df (nm "g") [] A (c "pH") (safety := .partial)),
  ("partial-then-partial-group", [.add pG],
     .mutualDefnDecl [dval (nm "g") [] A (c "pH") (safety := .partial)]),
  ("partial-then-unsafe", [.add pG], df (nm "g") [] A (c "pH") (safety := .unsafe)),
  ("partial-then-unrelated", [.add pG, .add uF], th (nm "g") [] A (c "a")),
  ("relaxed-backtracked", [.side uF, .add (th (nm "uF") [] A (c "a"))], th (nm "g") [] A (c "uF")),
  ("fork-replaced", [.side (axFoo A), .add (axFoo (c "B"))], th (nm "g") [] A (c "foo")),
  ("fork-kept", [.side (axFoo (c "B")), .add (axFoo A)], th (nm "g") [] A (c "foo")),
  ("unchecked-insert", [.ins (axInfo (nm "zz") A)], th (nm "g") [] A (c "zz")),
  ("unchecked-replace", [.add (axFoo A), .ins (axInfo (nm "foo") (c "B"))],
     th (nm "g") [] (c "B") (c "foo")),
  ("unchecked-replace-old-type", [.add (axFoo A), .ins (axInfo (nm "foo") (c "B"))],
     th (nm "g") [] A (c "foo")),
  ("unchecked-dep-of-visible", [.add (axFoo A), .add (df (nm "bar") [] A (c "foo")),
     .ins (axInfo (nm "foo") (c "B"))], th (nm "q") [] A (c "bar")),
  ("checked-object-moved", [.side (axFoo A), .move (nm "foo")], th (nm "g") [] A (c "foo")),
  ("checked-object-moved-bad", [.side (axFoo (c "B")), .move (nm "foo")], th (nm "g") [] A (c "foo"))]

def kexc (e : Kernel.Exception) : String := exName e

/-- The line of a case of cases2: its steps, then its verdict on the kernel environment. -/
def runCase (k0 : Kernel.Environment) (steps : List Step) (d : Declaration) : String := Id.run do
  let mut k := k0
  let mut last : Option Kernel.Environment := none
  let mut i := 0
  for s in steps do
    match s with
    | .add x => match k.addDeclCore 0 512 x none with
      | .ok k' => k := k'
      | .error e => return s!"step {i} refused {kexc e}"
    | .side x => match k.addDeclCore 0 512 x none with
      | .ok k' => last := some k'
      | .error e => return s!"step {i} refused {kexc e}"
    | .ins ci => k := insK k ci
    | .move n => match last.bind (·.find? n) with
      | some ci => k := insK k ci
      | none => return s!"step {i} nothing to move"
    i := i + 1
  match k.addDeclCore 0 512 d none with
  | .ok k' =>
    let same := match d, d.getNames with
      | .thmDecl v, [n] => match k'.find? n with
        | some (.thmInfo w) => w.type == v.type && w.value == v.value && w.levelParams == v.levelParams
        | _ => false
      | .defnDecl v, [n] => match k'.find? n with
        | some (.defnInfo w) => w.type == v.type && w.value == v.value && w.all == v.all
        | _ => false
      | .axiomDecl v, [n] => match k'.find? n with
        | some (.axiomInfo w) => w.type == v.type && w.levelParams == v.levelParams
        | _ => false
      | _, _ => false
    "accepted " ++ toString same
  | .error e => "refused " ++ kexc e

/-- The base added (every declaration must be accepted), then the line of each case of cases
from k on, then of each case of cases2 (on the base's kernel environment), printed. -/
unsafe def kernelCalls (k : Nat) : String :=
  match unsafeIO (do
    enableInitializersExecution
    let env ← mkEmptyEnvironment
    let env ← base.foldlM (fun env d => match env.addDeclCore 0 512 d none with
      | .ok env' => pure env'
      | .error e => throw (IO.userError ("base refused: " ++ exName e))) env
    for (name, d) in cases.toList.drop k do
      IO.println (verdict env name d)
    let k0 := env.toKernelEnv
    for (name, steps, d) in cases2.toList do
      IO.println (name ++ ": " ++ runCase k0 steps d)
    return "done") with
  | .ok s => s
  | .error e => "error: " ++ toString e

-- run: kernelCalls 0
