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
  ("quot-noeq", .quotDecl)]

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

/-! Inductive blocks (slice 4b-1, "Building recursors"): an accepted block's line shows every
ConstantInfo the kernel made, binder names and kinds included. -/

-- A Pi, a lambda of a body given its variable.
def bnd (mk : Name → Expr → Expr → BinderInfo → Expr) (n : String) (t : Expr) (b : Expr → Expr)
    (bi : BinderInfo) : Expr :=
  mk (nm n) t ((b (.fvar ⟨nm n⟩)).abstract #[.fvar ⟨nm n⟩]) bi
def P (n : String) (t : Expr) (b : Expr → Expr) (bi := BinderInfo.default) : Expr := bnd .forallE n t b bi
def L (n : String) (t : Expr) (b : Expr → Expr) (bi := BinderInfo.default) : Expr := bnd .lam n t b bi
def ap (f : Expr) (as : List Expr) : Expr := as.foldl .app f
def dot (a b : String) : Name := .str (nm a) b
def cn (a b : String) (ls : List Level := []) : Expr := .const (dot a b) ls
/-- A type of a block, its constructors' full names given. -/
def itn (n : Name) (t : Expr) (cs : List (Name × Expr)) : InductiveType :=
  { name := n, type := t, ctors := cs.map fun (x, ct) => { name := x, type := ct } }
def ind (ps : List String) (np : Nat) (ts : List (String × Expr × List (String × Expr))) : Declaration :=
  .inductDecl (ps.map nm) np (ts.map fun (n, t, cs) => itn (nm n) t (cs.map fun (x, ct) => (dot n x, ct))) false
def ty1 (l : Level) : Expr := .sort (.succ l)
def N := c "Nat"
def dNat := ind [] 0 [("Nat", type0, [("zero", N), ("succ", P "n" N fun _ => N)])]
def dList := ind ["u"] 1 [("List", P "α" (ty1 u) fun _ => ty1 u,
  [("nil", P "α" (ty1 u) (fun α => app (cu "List" [u]) α) .implicit),
   ("cons", P "α" (ty1 u) (fun α => P "head" α fun _ => P "tail" (app (cu "List" [u]) α) fun _ =>
     app (cu "List" [u]) α) .implicit)])]
def list0 (t : Expr) : Expr := app (cu "List" [.zero]) t
def dArray := ind ["u"] 1 [("Array", P "α" (ty1 u) fun _ => ty1 u,
  [("mk", P "α" (ty1 u) (fun α => P "toList" (app (cu "List" [u]) α) fun _ => app (cu "Array" [u]) α)
     .implicit)])]
def dProd := ind ["u", "v"] 2 [("Prod", P "α" (ty1 u) fun _ => P "β" (ty1 v) fun _ => ty1 (.max u v),
  [("mk", P "α" (ty1 u) (fun α => P "β" (ty1 v) (fun β => P "fst" α fun _ => P "snd" β fun _ =>
     ap (cu "Prod" [u, v]) [α, β]) .implicit) .implicit)])]
def dEq := ind ["u"] 2 [("Eq", P "α" (.sort u) (fun α => P "a" α fun _ => P "b" α fun _ => prop) .implicit,
  [("refl", P "α" (.sort u) (fun α => P "a" α fun a => ap (cu "Eq" [u]) [α, a, a]) .implicit)])]
def enum3 := ind [] 0 [("E3", type0, [("a", c "E3"), ("b", c "E3"), ("c", c "E3")])]
def dVec := ind ["u"] 1 [("Vec", P "α" (ty1 u) fun _ => P "n" N fun _ => ty1 u,
  [("nil", P "α" (ty1 u) (fun α => ap (cu "Vec" [u]) [α, cn "Nat" "zero"]) .implicit),
   ("cons", P "α" (ty1 u) (fun α => P "n" N (fun n => P "a" α fun _ =>
     P "v" (ap (cu "Vec" [u]) [α, n]) fun _ => ap (cu "Vec" [u]) [α, app (cn "Nat" "succ") n])
     .implicit) .implicit)])]
def treeForest (n1 n2 : String) := ind ["u"] 1
  [(n1, P "α" (ty1 u) fun _ => ty1 u,
    [("node", P "α" (ty1 u) fun α => P "val" α fun _ => P "kids" (app (cu n2 [u]) α) fun _ => app (cu n1 [u]) α)]),
   (n2, P "α" (ty1 u) fun _ => ty1 u,
    [("nil", P "α" (ty1 u) fun α => app (cu n2 [u]) α),
     ("cons", P "α" (ty1 u) fun α => P "t" (app (cu n1 [u]) α) fun _ => P "f" (app (cu n2 [u]) α) fun _ =>
       app (cu n2 [u]) α)])]
def simple (n : String) (t : Expr) (fields : List (String × Expr)) : Declaration :=
  ind [] 0 [(n, t, [("mk", fields.foldr (fun (x, d) b => P x d fun _ => b) (c n))])]
def W := c "W"
def lamT (t b : Expr) : Expr := .lam (nm "_x") t b .default
def dOpt := df (nm "optParam") ["u"] (P "α" (.sort u) fun α => P "d" α fun _ => .sort u)
  (L "α" (.sort u) fun α => L "d" α fun _ => α) .abbrev
def dOut := df (nm "outParam") ["u"] (P "α" (.sort u) fun _ => .sort u) (L "α" (.sort u) fun α => α) .abbrev
def dRel := df (nm "Rel") [] type0 (P "n" N fun _ => prop)
def dPw := df (nm "Pw") [] (P "α" type0 fun _ => type0) (L "α" type0 fun α => P "i" N fun _ => α)
def u1 : Level := .param (.str .anonymous "u_1")
def pairT (a b : Expr) : Expr := ap (cu "Prod" [.succ .zero, .succ .zero]) [type0, type0] |>.app a |>.app b
/-- Prod.mk T T, a pair of types. -/
def mkTT (a b : Expr) : Expr := ap (cn "Prod" "mk" [.succ .zero, .succ .zero]) [type0, type0, a, b]
def eqN (a b : Expr) : Expr := ap (cu "Eq" [.succ .zero]) [N, a, b]
def zeroE := cn "Nat" "zero"
def succE (e : Expr) := app (cn "Nat" "succ") e
def natRec (ls : List Level) (as : List Expr) : Expr := ap (cn "Nat" "rec" ls) as
def dRose := simple "Rose" type0 [("kids", list0 (c "Rose"))]
/-- The number of nodes of a Rose, by Rose.rec. -/
def roseSize (t : Expr) : Expr :=
  ap (cn "Rose" "rec" [.succ .zero]) [lam (c "Rose") N, lam (list0 (c "Rose")) N,
    lam (list0 (c "Rose")) (lam N (succE (.bvar 0))), zeroE,
    lam (c "Rose") (lam (list0 (c "Rose")) (lam N (lam N (succE (.bvar 0))))), t]
def leafR : Expr := app (cn "Rose" "mk") (app (cn "List" "nil" [.zero]) (c "Rose"))
/-- A type of one constructor of the type given; Y : Type → Type; metadata around e. -/
def simpleC (n : String) (t : Expr) : Declaration := ind [] 0 [(n, type0, [("mk", t)])]
def Yt (cs : List (String × Expr)) := ("Y", P "α" type0 fun _ => type0, cs)
def y (α : Expr) : Expr := app (c "Y") α
def mk (e : Expr) : Expr := .mdata {} e

def cases3 : Array (String × List Step × Declaration) := #[
  ("ind-enum", [], enum3),
  ("ind-nat", [], dNat),
  ("ind-list", [], dList),
  ("ind-vec", [.add dNat], dVec),
  ("ind-mutual", [], treeForest "Tree" "Forest"),
  ("ind-prod", [], dProd),
  ("ind-reflexive", [.add dNat], simple "W" type0 [("f", P "i" N fun _ => W)]),
  ("ind-nested-list", [.add dList], dRose),
  ("ind-nested-array", [.add dList, .add dArray], simple "W" type0 [("a", app (cu "Array" [.zero]) W)]),
  ("ind-nested-two-steps", [.add dList, .add dProd, .add dNat], simple "W" type0
    [("a", list0 (ap (cu "Prod" [.zero, .zero]) [N, list0 W])), ("b", list0 W)]),
  ("ind-nested-mutual", [.add (treeForest "Tree" "Forest")],
    simple "W" type0 [("f", app (cu "Forest" [.zero]) W), ("t", app (cu "Tree" [.zero]) W)]),
  ("ind-nested-indexed", [.add dNat, .add dVec], simple "W" type0
    [("n", N), ("v", ap (cu "Vec" [.zero]) [W, .bvar 0])]),
  ("ind-nested-param", [.add dList], ind ["w"] 1 [("Rp", P "α" (ty1 (.param (nm "w"))) fun _ => ty1 (.param (nm "w")),
    [("mk", P "α" (ty1 (.param (nm "w"))) fun α => P "x" α fun _ =>
      P "l" (app (cu "List" [.param (nm "w")]) (app (cu "Rp" [.param (nm "w")]) α)) fun _ =>
      app (cu "Rp" [.param (nm "w")]) α)])]),
  ("ind-nested-beta", [.add dNat, .add (ind [] 1 [("J", P "F" (P "_x" type0 fun _ => type0) fun _ => type0,
      [("mk", P "F" (P "_x" type0 fun _ => type0) fun F => P "x" (app F N) fun _ => app (c "J") F)])])],
    simple "W" type0 [("j", app (c "J") (lamT type0 W))]),
  ("ind-nested-function", [.add dNat, .add dList], simple "W" type0 [("f", P "i" N fun _ => list0 W)]),
  ("ind-header-unfolds", [.add dNat, .add dRel], ind [] 0 [("R", c "Rel", [("mk", P "n" N fun n => app (c "R") n)])]),
  ("ind-field-unfolds", [.add dNat, .add dPw], simple "W" type0 [("f", app (c "Pw") W)]),
  ("ind-field-let", [], simple "W" type0 [("f", .letE (nm "S") type0 W (.bvar 0) false)]),
  ("ind-field-mdata", [], simple "W" type0 [("f", .mdata {} (.mdata {} W))]),
  ("ind-field-vanishes", [.add dNat], simple "W" type0 [("f", app (lamT type0 N) W)]),
  ("ind-field-beta-twice", [], simple "W" type0 [("f", app (lamT (pi type0 type0) (app (.bvar 0) W)) (lamT type0 (.bvar 0)))]),
  ("ind-field-definition", [.add dNat, .add (df (nm "Dn") [] (pi type0 type0) (L "α" type0 fun α => α))],
    simple "W" type0 [("f", app (c "Dn") (app (c "Dn") W))]),
  ("ind-empty", [], ind [] 0 [("False", prop, [])]),
  ("ind-empty-type", [], ind [] 0 [("Empty", type0, [])]),
  ("ind-true", [], ind [] 0 [("True", prop, [("intro", c "True")])]),
  ("ind-eq", [], dEq),
  ("ind-punit", [], ind ["u"] 0 [("PUnit", .sort u, [("unit", cu "PUnit" [u])])]),
  ("ind-imax-zero", [], ind ["u"] 0 [("Z", .sort (.imax u (.max .zero .zero)), [("mk", cu "Z" [u])])]),
  ("ind-and", [], ind [] 2 [("And", P "a" prop fun _ => P "b" prop fun _ => prop,
    [("intro", P "a" prop (fun a => P "b" prop (fun b => P "left" a fun _ => P "right" b fun _ =>
      ap (c "And") [a, b]) .implicit) .implicit)])]),
  ("ind-or", [], ind [] 2 [("Or", P "a" prop fun _ => P "b" prop fun _ => prop,
    [("inl", P "a" prop (fun a => P "b" prop (fun b => P "h" a fun _ => ap (c "Or") [a, b]) .implicit) .implicit),
     ("inr", P "a" prop (fun a => P "b" prop (fun b => P "h" b fun _ => ap (c "Or") [a, b]) .implicit) .implicit)])]),
  ("ind-exists", [], ind ["u"] 2 [("Ex", P "α" (.sort u) (fun α => P "p" (P "x" α fun _ => prop) fun _ => prop) .implicit,
    [("intro", P "α" (.sort u) (fun α => P "p" (P "x" α fun _ => prop) (fun p => P "w" α fun w =>
      P "h" (app p w) fun _ => ap (cu "Ex" [u]) [α, p]) .implicit) .implicit)])]),
  ("ind-acc", [], ind ["u"] 2 [("Acc", P "α" (.sort u) (fun α => P "r" (P "x" α fun _ => P "y" α fun _ => prop) fun _ =>
      P "x" α fun _ => prop) .implicit,
    [("intro", P "α" (.sort u) (fun α => P "r" (P "x" α fun _ => P "y" α fun _ => prop) (fun r => P "x" α fun x =>
      P "h" (P "y" α fun y => P "a" (ap r [y, x]) fun _ => ap (cu "Acc" [u]) [α, r, y]) fun _ =>
      ap (cu "Acc" [u]) [α, r, x]) .implicit) .implicit)])]),
  ("ind-mutual-prop", [], ind [] 0 [("Pa", prop, [("mk", P "h" (c "Pb") fun _ => c "Pa")]),
    ("Pb", prop, [("mk", c "Pb")])]),
  ("ind-u-taken", [], .inductDecl [nm "u", .str .anonymous "u_1"] 1 [itn (nm "Bx") (P "α" (ty1 u) fun _ => ty1 (.max u u1))
      [(dot "Bx" "mk", P "α" (ty1 u) fun α => P "x" α fun _ => app (cu "Bx" [u, u1]) α)]] false),
  ("ind-binder-kinds", [.add dNat, .add dOpt, .add dOut], ind [] 1 [("K", P "α" (app (cu "outParam" [.succ (.succ .zero)]) type0)
      (fun _ => P "n" N (fun _ => type0) .instImplicit) .implicit,
    [("mk", P "α" type0 (fun α => P "x" α (fun _ => P "y" (ap (cu "optParam" [.succ .zero]) [N, zeroE]) (fun y =>
        P "k" (ap (c "K") [α, y]) (fun _ => ap (c "K") [α, y]) .strictImplicit) .implicit) .instImplicit)
      .instImplicit)])]),
  ("ind-names", [], .inductDecl [] 0 [itn (.num (nm "M") 3) type0
      [(dot "Other" "mk", .forallE (.num (nm "x") 7) (.const (.num (nm "M") 3) []) (.const (.num (nm "M") 3) []) .default)]] false),
  -- Using what was added: iota on a recursor, plain and nested; a block not in the environment.
  ("ind-iota", [.add dNat, .add dEq], th (nm "g") [] (eqN
      (natRec [.succ .zero] [lam N N, zeroE, lam N (lam N (succE (succE (.bvar 0)))), succE zeroE]) (succE (succE zeroE)))
    (ap (cn "Eq" "refl" [.succ .zero]) [N, succE (succE zeroE)])),
  ("ind-iota-bad", [.add dNat, .add dEq], th (nm "g") [] (eqN
      (natRec [.succ .zero] [lam N N, zeroE, lam N (lam N (succE (succE (.bvar 0)))), succE zeroE]) (succE zeroE))
    (ap (cn "Eq" "refl" [.succ .zero]) [N, succE zeroE])),
  ("ind-iota-nested", [.add dNat, .add dEq, .add dList, .add dRose], th (nm "g") []
    (eqN (roseSize leafR) (succE zeroE)) (ap (cn "Eq" "refl" [.succ .zero]) [N, succE zeroE])),
  ("ind-side", [.side dNat], ax (nm "g") [] N),
  ("ind-member-replaced", [.add dNat, .ins (axInfo (dot "Nat" "zero") N)], ax (nm "g") [] N),
  -- Wrong twins.
  ("bad-ind-non-positive", [], simple "W" type0 [("f", pi W T)]),
  ("bad-ind-non-positive-2", [.add dNat], ind [] 1 [("Y", P "α" type0 fun _ => type0,
    [("mk", P "α" type0 fun α => P "n" N fun _ => P "f" (pi (pi (app (c "Y") α) N) N) fun _ => app (c "Y") α)])]),
  ("bad-ind-non-valid", [.add (ax (nm "G") [] (pi type0 type0))], simple "W" type0 [("f", app (c "G") W)]),
  ("bad-ind-nested-non-positive", [.add dNat, .add (ind [] 1 [("J", P "α" type0 fun _ => type0,
      [("mk", P "α" type0 fun α => P "f" (pi α N) fun _ => app (c "J") α)])])],
    simple "W" type0 [("j", app (c "J") W)]),
  ("bad-ind-universe", [], ind [] 0 [("W", type0, [("mk", P "α" type0 fun _ => W)])]),
  ("bad-ind-return", [], ind [] 0 [("W", type0, [("mk", T)])]),
  ("bad-ind-return-2", [], ind [] 0 [("V1", type0, [("mk", c "V2")]), ("V2", type0, [("mk", c "V2")])]),
  ("bad-ind-ctor-param", [.add dNat], ind [] 1 [("Y", P "α" type0 fun _ => type0,
    [("mk", P "n" N fun _ => app (c "Y") N)])]),
  ("bad-ind-ctor-param-few", [.add dNat], ind [] 1 [("Y", P "α" type0 fun _ => type0, [("mk", app (c "Y") N)])]),
  ("bad-ind-reserved", [], ind [] 0 [("_nested", type0, [])]),
  ("bad-ind-reserved-ctor", [], .inductDecl [] 0 [itn (nm "W") type0 [(dot "_nested" "mk", W)]] false),
  ("bad-ind-reserved-const", [], simple "W" type0 [("x", cn "_nested" "W_1")]),
  ("bad-ind-reserved-proj", [], simple "W" type0 [("x", .proj (dot "_nested" "W_1") 0 (c "t"))]),
  ("bad-ind-nonuniform-mutual", [], ind [] 1 [("Y", P "α" type0 fun _ => type0, []), ("Yz", P "α" type0 fun _ => type0,
    [("mk", P "α" type0 fun α => P "y" (app (c "Y") T) fun _ => app (c "Yz") α)])]),
  ("bad-ind-duplicate-ctor", [], ind [] 0 [("W", type0, [("a", W), ("b", W), ("a", W)])]),
  ("bad-ind-ctor-in-both", [], .inductDecl [] 0 [itn (nm "V1") type0 [(nm "k", c "V1")], itn (nm "V2") type0 [(nm "k", c "V2")]] false),
  ("bad-ind-ctor-is-rec", [], ind [] 0 [("W", type0, [("rec", W)])]),
  ("bad-ind-type-twice", [], ind [] 0 [("W", type0, []), ("W", type0, [])]),
  ("bad-ind-nonuniform", [.add dList], ind [] 1 [("Y", P "α" type0 fun _ => type0,
    [("mk", P "α" type0 fun α => P "y" (app (c "Y") (list0 α)) fun _ => app (c "Y") α)])]),
  ("bad-ind-few-binders", [], ind [] 2 [("Y", P "α" type0 fun _ => type0, [])]),
  ("bad-ind-params-huge", [], .inductDecl [] (2 ^ 70) [itn (nm "W") type0 []] false),
  ("bad-ind-mutual-params", [.add dNat], ind [] 1 [("V1", P "α" type0 fun _ => type0, []), ("V2", P "n" N fun _ => type0, [])]),
  ("bad-ind-mutual-count", [], ind [] 1 [("V1", P "α" type0 fun _ => type0, []), ("V2", type0, [])]),
  ("bad-ind-mutual-universe", [], ind [] 0 [("V1", type0, []), ("V2", prop, [])]),
  ("bad-ind-empty-block", [], ind [] 0 []),
  ("bad-ind-not-sort", [], ind [] 0 [("W", T, [])]),
  ("bad-ind-name-taken", [], ind [] 0 [("T", type0, [])]),
  ("bad-ind-ctor-taken", [], .inductDecl [] 0 [itn (nm "W") type0 [(nm "t", W)]] false),
  ("bad-ind-rec-taken", [.add (ax (dot "W" "rec") [] prop)], ind [] 0 [("W", type0, [])]),
  ("bad-ind-unknown", [], simple "W" type0 [("x", c "Zz")]),
  ("bad-ind-header-self", [], ind [] 0 [("W", pi W type0, [])]),
  ("bad-ind-mvar", [], simple "W" type0 [("x", .mvar ⟨nm "m"⟩)]),
  ("bad-ind-fvar", [], simple "W" type0 [("x", .fvar ⟨nm "x1"⟩)]),
  ("bad-ind-param-twice", [], ind ["u", "u"] 0 [("W", type0, [])]),
  ("bad-ind-level-undeclared", [], ind [] 0 [("W", ty1 v, [])]),
  ("bad-ind-field-not-type", [], simple "W" type0 [("x", c "t")]),
  ("bad-ind-app-type", [.add dList], simple "W" type0 [("x", list0 (c "t"))]),
  ("bad-ind-nested-local", [.add dProd], simple "W" type0
    [("f", P "α" type0 fun α => ap (cu "Prod" [.zero, .zero]) [W, app (lamT type0 (c "T")) α])]),
  -- Metadata (review of slice 4b-1, H1): refused by LeanForth where Lean reads the syntax.
  ("mdata-ind-ctor-type", [], ind [] 1 [Yt [("mk", mk (P "α" type0 fun α => y α))]]),
  ("mdata-ind-ctor-type-0", [.add dNat], simpleC "W" (mk (P "x" N fun _ => W))),
  ("mdata-ind-ctor-inner", [.add dNat], simpleC "W" (P "x" N fun _ => mk (P "y" N fun _ => W))),
  ("mdata-ind-header", [], ind [] 1 [("Y", mk (P "α" type0 fun _ => type0), [])]),
  ("mdata-ind-header-ctor", [], ind [] 1 [("Y", mk (P "α" type0 fun _ => type0), [("mk", P "α" type0 fun α => y α)])]),
  ("mdata-ind-field-head", [], ind [] 1 [Yt [("mk", P "α" type0 fun α => P "f" (app (mk (c "Y")) α) fun _ => y α)]]),
  ("mdata-ind-field-param", [], ind [] 1 [Yt [("mk", P "α" type0 fun α => P "f" (app (c "Y") (mk α)) fun _ => y α)]]),
  ("mdata-ind-field-erased", [.add dNat], ind [] 1 [Yt [("mk", P "α" type0 fun α => P "f" (app (lamT type0 N) (app (mk (c "Y")) α)) fun _ => y α)]]),
  ("mdata-ind-reflexive", [.add dNat], simple "W" type0 [("f", mk (pi N W))]),
  ("mdata-ind-reflexive-both", [.add dNat], simple "W" type0 [("f", mk (pi N W)), ("g", pi N W)]),
  ("mdata-ind-twins", [.add dList], simple "W" type0 [("a", list0 W), ("b", list0 (mk W))]),
  ("mdata-ind-nested-one", [.add dList], simple "W" type0 [("b", list0 (mk W))]),
  ("mdata-ind-nested-head", [.add dList], simple "W" type0 [("b", app (mk (cu "List" [.zero])) W)]),
  ("mdata-ind-nested-erased", [.add dNat, .add dList], simple "W" type0 [("b", app (lamT type0 N) (app (mk (cu "List" [.zero])) W))]),
  ("mdata-ind-target", [], simpleC "W" (mk W)),
  ("mdata-ind-target-app", [], ind [] 1 [Yt [("mk", P "α" type0 fun α => mk (y α))]]),
  ("mdata-ind-target-head", [], ind [] 1 [Yt [("mk", P "α" type0 fun α => app (mk (c "Y")) α)]]),
  ("mdata-ind-target-param", [], ind [] 1 [Yt [("mk", P "α" type0 fun α => app (c "Y") (mk α))]]),
  ("mdata-ind-index-prop", [.add dNat], ind [] 0 [("R", P "n" N fun _ => prop, [("mk", P "n" N fun n => app (c "R") (mk n))])]),
  ("mdata-ind-index-type", [.add dNat], ind [] 0 [("R", P "n" N fun _ => type0, [("mk", P "n" N fun n => app (c "R") (mk n))])]),
  ("mdata-ind-field-app", [], ind [] 1 [Yt [("mk", P "α" type0 fun α => P "f" (mk (y α)) fun _ => y α)]]),
  ("mdata-ind-field-over", [.add dNat], ind [] 1 [("Y", P "α" type0 fun _ => pi N type0, [("mk", P "α" type0 fun α => P "n" N fun n =>
    P "f" (app (mk (y α)) n) fun _ => app (y α) n)])]),
  ("mdata-ind-header-second", [], ind [] 1 [Yt [], ("Yz", mk (P "α" type0 fun _ => type0), [])]),
  ("ind-header-definition-param", [.add (df (nm "Ar") [] (.sort (.succ (.succ .zero))) (pi type0 type0))], ind [] 1 [("Y", c "Ar", [])]),
  -- H2: a nested type's recursor names, looked up last.
  ("ind-rec1-unchecked", [.add dList, .ins (axInfo (dot "W" "rec_1") prop)], simple "W" type0 [("b", list0 W)]),
  ("ind-rec1-checked", [.add dList, .add (ax (dot "W" "rec_1") [] prop)], simple "W" type0 [("b", list0 W)]),
  -- M1: an ill-typed field that grows at each reduction; M2: a structure in Sort (imax u 1).
  ("bad-ind-field-grows", [], simple "W" type0 [("f", app (app (lamT type0 (ap (.bvar 0) [.bvar 0, .bvar 0])) (lamT type0 (ap (.bvar 0) [.bvar 0, .bvar 0]))) W)]),
  ("gap-ind-imax", [], ind ["u"] 1 [("Y", P "α" (.sort u) fun _ => .sort (.imax u (.succ .zero)),
    [("mk", P "α" (.sort u) fun α => P "x" α fun _ => app (cu "Y" [u]) α)])]),
  -- Accepted by Lean, not yet by LeanForth (differences.txt).
  ("gap-ind-field-proj", [.add dNat, .add dProd], simple "W" type0 [("x", .proj (nm "Prod") 0 (mkTT W N))]),
  ("gap-ind-header-proj", [.add dNat, .add dProd], ind [] 0 [("R",
    .proj (nm "Prod") 0 (ap (cn "Prod" "mk" [.succ .zero, .succ .zero]) [type0, type0, P "n" N fun _ => prop, N]),
    [("mk", P "n" N fun n => app (c "R") n)])])]

/-! `init_quot` (docs/adr/0037-quotient-in-the-session.md): what `Eq` must be, the four names, a
second time, the reduction, and constants that Lean code put there. -/
def dQuot : Step := .add .quotDecl
/-- An `Eq` of one universe parameter p, its type and constructors given. -/
def eqAs (t : Expr) (cs : List (Name × Expr)) (ps := ["u"]) (us := false) : Declaration :=
  .inductDecl (ps.map nm) 2 [itn (nm "Eq") t cs] us
def eqT (l : Level) (bi := BinderInfo.implicit) : Expr :=
  P "α" (.sort l) (fun α => P "a" α fun _ => P "b" α fun _ => prop) bi
def eqApp (l : Level) (as : List Expr) : Expr := ap (cu "Eq" [l]) as
def reflT (l : Level) (bi := BinderInfo.implicit) : Expr :=
  P "α" (.sort l) (fun α => P "a" α fun a => eqApp l [α, a, a]) bi
def reflN : Name := dot "Eq" "refl"
def axI (n : Name) (ps : List String) (t : Expr) : ConstantInfo :=
  .axiomInfo { name := n, levelParams := ps.map nm, type := t, isUnsafe := false }
/-- r : N → N → Prop, never true; Quot of it, a member, and the lift of f along it. -/
def rN : Expr := lamT N (lamT N (c "FalseN"))
def dFalseN := ind [] 0 [("FalseN", prop, [])]
def qN : Expr := ap (cu "Quot" [.succ .zero]) [N, rN]
def qmk (a : Expr) : Expr := ap (cn "Quot" "mk" [.succ .zero]) [N, rN, a]
def okN (f : Expr) : Expr := L "a" N fun a => L "b" N fun b => L "h" (c "FalseN") fun h =>
  ap (cn "FalseN" "rec" [.zero]) [lamT (c "FalseN") (eqN (app f a) (app f b)), h]
def qlift (f q : Expr) : Expr :=
  ap (cn "Quot" "lift" [.succ .zero, .succ .zero]) [N, rN, N, f, okN f, q]
def sN : Expr := L "n" N fun n => succE n
def reflAt (a : Expr) : Expr := ap (cn "Eq" "refl" [.succ .zero]) [N, a]
def quotBase : List Step := [.add dNat, .add dFalseN, .add dEq, dQuot]
def oneE : Expr := succE zeroE
def liftEq (a b : Expr) : Declaration := th (nm "g") [] (eqN (qlift sN (qmk a)) b) (reflAt b)
/-- Quot.ind at a motive that holds by reduction. -/
def indUse : Declaration := th (nm "g") [] (P "q" qN fun q => eqN (qlift sN q) (qlift sN q))
  (L "q" qN fun q => ap (cn "Quot" "ind" [.succ .zero])
    [N, rN, L "q" qN fun q => eqN (qlift sN q) (qlift sN q), L "a" N fun a => reflAt (succE a), q])
def quotInfo (n : Name) (t : Expr) (k : QuotKind) : ConstantInfo :=
  .quotInfo { name := n, levelParams := [nm "u"], type := t, kind := k }

def casesQ : Array (String × List Step × Declaration) := #[
  ("quot-ok", [.add dEq], .quotDecl),
  ("quot-ok-names", [.add (eqAs (eqT (.param (nm "w")) .default) [(nm "same", reflT (.param (nm "w")) .default)] ["w"])], .quotDecl),
  ("quot-axiom-eq", [.add (ax (nm "Eq") ["u"] (eqT u))], .quotDecl),
  ("quot-eq-two-params", [.add (eqAs (eqT u) [(reflN, P "α" (.sort u) (fun α => P "a" α fun a =>
    ap (cu "Eq" [u, v]) [α, a, a]) .implicit)] ["u", "v"])], .quotDecl),
  ("quot-eq-no-param", [.add (eqAs (eqT .zero) [(reflN, P "α" prop (fun α => P "a" α fun a =>
    ap (cu "Eq" []) [α, a, a]) .implicit)] [])], .quotDecl),
  ("quot-eq-no-ctor", [.add (eqAs (eqT u) [])], .quotDecl),
  ("quot-eq-two-ctors", [.add (eqAs (eqT u) [(reflN, reflT u), (nm "again", reflT u)])], .quotDecl),
  ("quot-eq-type", [.add (eqAs (eqT (.succ u)) [(reflN, reflT (.succ u) |>.replace fun
    | .const n [_] => some (.const n [u]) | _ => none)])], .quotDecl),
  ("quot-eq-type-mdata", [.add (eqAs (P "α" (mk (.sort u)) fun α => P "a" α fun _ => P "b" α fun _ => prop)
    [(reflN, reflT u)])], .quotDecl),
  ("quot-eq-type-definition", [.add (df (nm "Pr") [] type0 prop), .add (eqAs (P "α" (.sort u) fun α =>
    P "a" α fun _ => P "b" α fun _ => c "Pr") [(reflN, reflT u)])], .quotDecl),
  ("quot-refl-two-fields", [.add (eqAs (eqT u) [(reflN, P "α" (.sort u) fun α => P "a" α fun a =>
    P "b" α fun b => eqApp u [α, a, b])])], .quotDecl),
  ("quot-refl-mdata", [.add (eqAs (eqT u) [(reflN, P "α" (.sort u) fun α => P "a" (mk α) fun a =>
    eqApp u [α, a, a])])], .quotDecl),
  ("quot-eq-mutual", [.add (.inductDecl [nm "u"] 1 [itn (nm "Eq") (eqT u) [(reflN, reflT u)],
    itn (nm "Ot") (P "α" (.sort u) fun _ => prop) []] false)], .quotDecl),
  ("quot-eq-unsafe", [.add (eqAs (eqT u) [(reflN, reflT u)] (us := true))], .quotDecl),
  ("quot-taken-type", [.add dEq, .add (ax (nm "Quot") [] prop)], .quotDecl),
  ("quot-taken-mk", [.add dEq, .add (ax (dot "Quot" "mk") [] prop)], .quotDecl),
  ("quot-taken-lift", [.add dEq, .add (ax (dot "Quot" "lift") [] prop)], .quotDecl),
  ("quot-taken-ind", [.add dEq, .add (ax (dot "Quot" "ind") [] prop)], .quotDecl),
  ("quot-taken-by-ctor", [.add dEq, .add (ind [] 0 [("Quot", type0, [("mk", c "Quot")])])], .quotDecl),
  ("quot-taken-ctor-only", [.add dEq, .add (.inductDecl [] 0 [itn (nm "Qq") type0 [(dot "Quot" "ind", c "Qq")]] false)], .quotDecl),
  ("quot-taken-and-noeq", [.add (ax (nm "Quot") [] prop)], .quotDecl),
  ("quot-twice", [.add dEq, dQuot], .quotDecl),
  ("quot-after-type", [.add dEq, dQuot], ax (nm "Quot") [] prop),
  ("quot-after-ind", [.add dEq, dQuot], ax (dot "Quot" "ind") [] prop),
  ("quot-after-block", [.add dEq, dQuot], ind [] 0 [("Quot", type0, [])]),
  ("quot-branch", [.add dEq, .side .quotDecl], .quotDecl),
  ("quot-branch-unseen", [.add dNat, .add dFalseN, .add dEq, .side .quotDecl], ax (nm "g") [] qN),
  ("quot-lift-reduces", quotBase, liftEq zeroE oneE),
  ("quot-lift-wrong", quotBase, liftEq zeroE zeroE),
  ("quot-ind-use", quotBase, indUse),
  ("quot-before-kept", [.add dNat, .add (df (nm "k") [] N zeroE), .add dEq, dQuot], th (nm "g") [] (eqN (c "k") zeroE) (reflAt zeroE)),
  ("quot-own-lift-no-rule", [.add dNat, .add dFalseN, .add dEq, .add (ax (nm "Quot") ["u"] (P "α" (.sort u) fun α =>
      P "r" (pi α (pi α prop)) fun _ => .sort u)),
    .add (ax (dot "Quot" "mk") ["u"] (P "α" (.sort u) fun α => P "r" (pi α (pi α prop)) fun r => P "a" α fun _ => ap (cu "Quot" [u]) [α, r])),
    .add (df (dot "Quot" "lift") [] (pi (pi N N) (pi qN N)) (lamT (pi N N) (lamT qN zeroE)))],
    th (nm "g") [] (eqN (ap (cn "Quot" "lift") [sN, qmk zeroE]) oneE) (reflAt oneE)),
  ("quot-unchecked", [.add dEq, .ins (quotInfo (nm "Quot") prop .type)], .quotDecl),
  ("quot-unchecked-used", [.add dEq, .ins (quotInfo (nm "Quot") prop .type)], ax (nm "g") ["u"] (cu "Quot" [u])),
  ("quot-eq-replaced", [.add dEq, .ins (axI (nm "Eq") ["u"] (eqT u))], .quotDecl)]

/-! Unsafe inductive blocks (docs/adr/0023, Amendment 1): Lean's kernel leaves positivity out and
nothing else, so a field may name the type anywhere, and has a hypothesis only when it ends in the
type and no index names it. No safe declaration may use one. -/
def loose : Declaration → Declaration
  | .inductDecl ps np ts _ => .inductDecl ps np ts true
  | d => d
def simpleU (n : String) (t : Expr) (fields : List (String × Expr)) : Declaration := loose (simple n t fields)
def listOf (e : Expr) : Expr := list0 e
/-- X : Type 1 → Type 1 of one constructor `(f : field) → X Type`. -/
def x1 (e : Expr) : Expr := app (c "X") e
def xOf (field : Expr) : Declaration := ind [] 0 [("X", pi (ty1 (.succ .zero)) (ty1 (.succ .zero)),
  [("mk", P "f" field fun _ => x1 type0)])]
/-- J α of one constructor `(f : field (J α) α) → J α`. -/
def jOf (field : Expr → Expr → Expr) : Declaration := ind [] 1 [("J", P "α" type0 fun _ => type0,
  [("mk", P "α" type0 fun α => P "f" (field (app (c "J") α) α) fun _ => app (c "J") α)])]
def dSU : Step := .add (simpleU "S" type0 [("f", pi (c "S") N)])
def sRec (l : Level) : Expr := cn "S" "rec" [l]
def sNat : Step := .add dNat
def casesU : Array (String × List Step × Declaration) := #[
  ("unsafe-negative", [sNat], simpleU "S" type0 [("f", pi (c "S") N)]),
  ("unsafe-negative-safe", [sNat], simple "S" type0 [("f", pi (c "S") N)]),
  ("unsafe-to-itself", [], simpleU "W" type0 [("f", pi W W)]),
  ("unsafe-both-fields", [sNat], simpleU "W" type0 [("f", pi W W), ("g", pi W N), ("h", W), ("n", N)]),
  ("unsafe-twice-negative", [], simpleU "W" type0 [("f", pi (pi W W) W)]),
  ("unsafe-enum", [], loose enum3),
  ("unsafe-nat", [], loose dNat),
  ("unsafe-list", [], loose dList),
  ("unsafe-vec", [sNat], loose dVec),
  ("unsafe-mutual", [], loose (treeForest "Tree" "Forest")),
  ("unsafe-mutual-negative", [], loose (ind [] 0 [("M1", type0, [("mk", P "f" (pi (c "M2") (c "M1")) fun _ => c "M1")]),
    ("M2", type0, [("mk", P "f" (pi (c "M1") (c "M2")) fun _ => P "g" (pi (c "M1") prop) fun _ => c "M2")])])),
  ("unsafe-prop-k", [], loose (ind [] 0 [("R", prop, [("mk", c "R")])])),
  ("unsafe-prop-negative", [], simpleU "R" prop [("f", pi (c "R") (c "R"))]),
  ("unsafe-eq", [], loose dEq),
  ("unsafe-index-plain", [], loose (xOf (x1 type0))),
  ("unsafe-index-itself", [], loose (xOf (x1 (x1 type0)))),
  ("unsafe-index-behind-pi", [], loose (xOf (P "y" (x1 type0) fun _ => x1 (x1 type0)))),
  ("unsafe-index-itself-safe", [], xOf (x1 (x1 type0))),
  ("unsafe-index-result", [], loose (ind [] 0 [("X", pi (ty1 (.succ .zero)) (ty1 (.succ .zero)), [("mk", x1 (x1 type0))])])),
  ("unsafe-variable-head", [], loose (ind [] 1 [("H", P "f" (pi type0 type0) fun _ => type0, [("mk", P "f" (pi type0 type0) fun f =>
    P "x" (app f (app (c "H") f)) fun _ => app (c "H") f)])])),
  ("unsafe-param-uniform", [sNat], loose (ind [] 1 [Yt [("mk", P "α" type0 fun α => P "f" (y N) fun _ => y α)]])),
  ("unsafe-universe", [], simpleU "Big" type0 [("t", type0)]),
  ("unsafe-nested-list", [.add dList], simpleU "S" type0 [("l", listOf (c "S"))]),
  ("unsafe-rec1-unseen", [.add dList, .ins (axI (dot "S" "rec_1") [] prop)], simpleU "S" type0 [("l", listOf (c "S"))]),
  ("unsafe-rec1-checked", [.add dList, .add (ax (dot "S" "rec_1") [] prop)], simpleU "S" type0 [("l", listOf (c "S"))]),
  ("unsafe-nested-to-nat", [sNat, .add dList], simpleU "S" type0 [("f", pi (listOf (c "S")) N)]),
  ("unsafe-nested-twice-left", [sNat, .add dList], simpleU "S" type0 [("f", pi (pi (listOf (c "S")) N) N)]),
  ("unsafe-nested-arrow", [sNat, .add dList], simpleU "S" type0 [("l", listOf (pi (listOf (c "S")) N))]),
  ("unsafe-nested-in-unsafe", [.add (loose (jOf fun _ α => α))], simpleU "K" type0 [("j", app (c "J") (c "K"))]),
  ("unsafe-nested-in-negative", [.add (loose (jOf fun j α => pi j α))], simpleU "K" type0 [("j", app (c "J") (c "K"))]),
  ("unsafe-nested-by-safe", [.add (loose (jOf fun _ α => α))], simple "K" type0 [("j", app (c "J") (c "K"))]),
  ("unsafe-nested-local", [sNat, .add (loose (ind [] 2 [("JN", P "a" type0 fun _ => P "n" N fun _ => type0,
      [("mk", P "a" type0 fun a => P "n" N fun n => P "x" a fun _ => ap (c "JN") [a, n])])]))],
    simpleU "K1" type0 [("n", N), ("j", ap (c "JN") [c "K1", .bvar 0])]),
  ("unsafe-field-definition", [sNat, .add dPw], simpleU "W" type0 [("f", app (c "Pw") W)]),
  ("unsafe-mdata-field", [sNat], simpleU "W" type0 [("f", mk (pi (mk W) (mk N)))]),
  ("unsafe-mdata-param", [], loose (ind [] 1 [Yt [("mk", P "α" type0 fun α => P "f" (y (mk α)) fun _ => y α)]])),
  ("unsafe-ctor-twice", [], loose (ind [] 0 [("W", type0, [("a", W), ("a", W)])])),
  ("unsafe-quot-name", [.add dEq, dQuot], loose (ind [] 0 [("Quot", type0, [])])),
  ("unsafe-rec-names", [.add dList, .add (simpleU "S" type0 [("l", listOf (c "S"))])], ax (dot "S" "rec_1") [] prop),
  ("unsafe-name-taken", [sNat, dSU], ax (nm "S") [] prop),
  ("unsafe-ctor-name-taken", [sNat, dSU], ax (dot "S" "mk") [] prop),
  ("unsafe-rec-name-taken", [sNat, dSU], ax (dot "S" "rec") [] prop),
  ("unsafe-used-type", [sNat, dSU], ax (nm "zz") [] (c "S")),
  ("unsafe-used-ctor", [sNat, dSU], df (nm "d") [] (pi (pi (c "S") N) (c "S")) (cn "S" "mk")),
  ("unsafe-used-rec", [sNat, dSU], df (nm "d") [] type0 (app (lamT (c "S") N) (app (sRec .zero) prop))),
  ("unsafe-used-proj", [sNat, dSU], ax (nm "zz") [] (pi (.app (lamT N type0) (.proj (nm "S") 0 zeroE)) prop)),
  ("unsafe-used-theorem", [sNat, dSU], th (nm "zz") [] (P "s" (c "S") fun _ => eqN zeroE zeroE) (cn "S" "mk")),
  ("unsafe-used-opaque", [sNat, dSU], op (nm "o") [] type0 (c "S")),
  ("unsafe-used-partial", [sNat, dSU], .mutualDefnDecl [dval (nm "p") [] type0 (c "S") (safety := .partial)]),
  ("unsafe-used-field", [sNat, dSU], simple "Qt" type0 [("s", c "S")]),
  ("unsafe-used-unsafe-field", [sNat, dSU], simpleU "Qt" type0 [("s", c "S")]),
  ("unsafe-used-unsafe", [sNat, dSU], df (nm "d") [] (pi (pi (c "S") N) (c "S")) (cn "S" "mk") (safety := .unsafe)),
  ("unsafe-reduces", [sNat, .add dEq, dSU], df (nm "g") [] (pi (pi (c "S") N) prop) (L "f" (pi (c "S") N) fun f =>
    app (lamT (eqN (ap (sRec (.succ .zero)) [lamT (c "S") N, L "h" (pi (c "S") N) fun h => app h (app (cn "S" "mk") h), app (cn "S" "mk") f])
      (app f (app (cn "S" "mk") f))) (eqN zeroE zeroE)) (reflAt (app f (app (cn "S" "mk") f)))) (safety := .unsafe)),
  ("unsafe-reduces-wrong", [sNat, .add dEq, dSU], df (nm "g") [] (pi (pi (c "S") N) prop) (L "f" (pi (c "S") N) fun f =>
    app (lamT (eqN (ap (sRec (.succ .zero)) [lamT (c "S") N, L "h" (pi (c "S") N) fun h => app h (app (cn "S" "mk") h), app (cn "S" "mk") f])
      zeroE) (eqN zeroE zeroE)) (reflAt zeroE)) (safety := .unsafe))]

-- Every part of a ConstantInfo, as text.
def sl : Level → String
  | .zero => "0"
  | .succ l => "S" ++ sl l
  | .max a b => "(max " ++ sl a ++ " " ++ sl b ++ ")"
  | .imax a b => "(imax " ++ sl a ++ " " ++ sl b ++ ")"
  | .param n => toString n
  | .mvar _ => "?"
def sbi : BinderInfo → String
  | .default => ":" | .implicit => "{}" | .strictImplicit => "{{}}" | .instImplicit => "[]"
def sls (ls : List Level) : String := if ls.isEmpty then "" else ".{" ++ ",".intercalate (ls.map sl) ++ "}"
def se : Expr → String
  | .bvar i => "#" ++ toString i
  | .sort l => "Sort " ++ sl l
  | .const n ls => toString n ++ sls ls
  | .app f a => "(" ++ se f ++ " " ++ se a ++ ")"
  | .lam n t b bi => "[fun " ++ toString n ++ sbi bi ++ se t ++ ", " ++ se b ++ "]"
  | .forallE n t b bi => "[pi " ++ toString n ++ sbi bi ++ se t ++ ", " ++ se b ++ "]"
  | .letE n t v b _ => "[let " ++ toString n ++ ":" ++ se t ++ ":=" ++ se v ++ ", " ++ se b ++ "]"
  | .mdata _ e => "<" ++ se e ++ ">"
  | .proj s i e => se e ++ "." ++ toString s ++ "." ++ toString i
  | _ => "?"
def sc (c : ConstantVal) : String := toString c.name ++ toString c.levelParams ++ " : " ++ se c.type
def sq : QuotKind → String
  | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"
def si : ConstantInfo → String
  | .inductInfo v => s!"type {sc v.toConstantVal} | {v.numParams} {v.numIndices} {v.all} {v.ctors} {v.numNested} {v.isRec} {v.isUnsafe} {v.isReflexive}"
  | .ctorInfo v => s!"ctor {sc v.toConstantVal} | {v.induct} {v.cidx} {v.numParams} {v.numFields} {v.isUnsafe}"
  | .recInfo v => s!"rec {sc v.toConstantVal} | {v.all} {v.numParams} {v.numIndices} {v.numMotives} {v.numMinors} {v.k} {v.isUnsafe}"
      ++ String.join (v.rules.map fun r => s!" / {r.ctor} {r.nfields} {se r.rhs}")
  | .quotInfo v => s!"quot {sc v.toConstantVal} | {sq v.kind}"
  | ci => "other " ++ toString ci.name
/-- A block's constants in k: each type, its constructors, its recursor, then rec_1 .. -/
def blockText (k : Kernel.Environment) (ts : List InductiveType) : String :=
  let names := ts.flatMap (fun t => t.name :: t.ctors.map (·.name) ++ [.str t.name "rec"])
    ++ (List.range 6).map fun i => .str (ts.head!.name) s!"rec_{i + 1}"
  String.join (names.map fun n => match k.find? n with | some ci => "; " ++ si ci | none => "")

/-- What `init_quot` added to k. -/
def quotText (k : Kernel.Environment) : String :=
  String.join ([`Quot, `Quot.mk, `Quot.lift, `Quot.ind].map fun n => match k.find? n with
    | some ci => "; " ++ si ci | none => "; no " ++ toString n)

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
    if let .inductDecl _ _ ts _ := d then return "accepted" ++ blockText k' ts
    if let .quotDecl := d then return "accepted" ++ quotText k'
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
from k on, then of each case of cases2, cases3, casesQ and casesU (on the base's kernel environment), printed. -/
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
    for (name, steps, d) in cases2.toList ++ cases3.toList ++ casesQ.toList ++ casesU.toList do
      IO.println (name ++ ": " ++ runCase k0 steps d)
    return "done") with
  | .ok s => s
  | .error e => "error: " ++ toString e

-- run: kernelCalls 0
