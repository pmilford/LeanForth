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
  ("thm-axiom", th (nm "th1") [] A (c "a")),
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
  -- Accepted by Lean, not supported by LeanForth's kernel yet (differences.txt).
  ("unsupported-unsafe-axiom", ax (nm "U1") [] prop (unsafe? := true)),
  ("unsupported-unsafe-def", df (nm "U2") [] T (c "t") (safety := .unsafe)),
  ("unsupported-partial-def", df (nm "U3") [] T (c "t") (safety := .partial)),
  ("unsupported-unsafe-opaque", op (nm "U4") [] T (c "t") (unsafe? := true)),
  ("unsupported-mutual-unsafe", .mutualDefnDecl [dval (nm "M4") [] T (c "t") (safety := .unsafe),
    dval (nm "M5") [] T (c "t") (safety := .unsafe)]),
  ("unsupported-quot", .quotDecl)]

/-- The line of a case: its verdict on env. -/
def verdict (env : Environment) (name : String) (d : Declaration) : String :=
  match env.addDeclCore 0 512 d none with
  | .ok _ => name ++ ": accepted"
  | .error e => name ++ ": refused " ++ exName e

/-- The base added (every declaration must be accepted), then the line of each case from k on,
printed. -/
unsafe def kernelCalls (k : Nat) : String :=
  match unsafeIO (do
    enableInitializersExecution
    let env ← mkEmptyEnvironment
    let env ← base.foldlM (fun env d => match env.addDeclCore 0 512 d none with
      | .ok env' => pure env'
      | .error e => throw (IO.userError ("base refused: " ++ exName e))) env
    for (name, d) in cases.toList.drop k do
      IO.println (verdict env name d)
    return "done") with
  | .ok s => s
  | .error e => "error: " ++ toString e

-- run: kernelCalls 0
