#!/usr/bin/env python3
"""Prover batch A end to end against pinned Lean: cases (by-cases, by-cases-with: Or, Nat,
Eq, Nat.le with HEq, List.Mem's injection, an offset equation, noConfusion_of_Nat),
generalize .. at[ * ], (t; t') as by-paren .. by-end and induction .. generalizing[ ]; the harness and its usage are
tests/front/tactics/tactic_check.py's, against the patterns slice of Init
(tests/front/patterns-slice.ndjson), with this batch's own Lean twins (prover-a.lean,
prover-a-wrong.lean) and golden (prover-a.golden)."""
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "tests/front/tactics"))
import tactic_check  # noqa: E402

D = "tests/front/tactics/prover-a/"
ENV = tactic_check.Env("tests/front/patterns-slice.ndjson",
                       "tests/front/patterns-slice.elab.ndjson", "patterns-dump")
FILES = [(D + "cases.lf", ["cs_or", "cs_or_plain", "cs_nat", "cs_eq", "cs_le", "cs_list",
                           "cs_succ=propext", "cs_zero", "s_red=propext"]),
         (D + "more.lf", ["ge_all", "pa_two", "pa_then"]),
         (D + "gen.lf", ["gi_with", "gi_plain"])]

NOT_IND = ("  Nat → Nat\n\nExplanation: the `cases` tactic is for constructor-based reasoning as"
           " well as for applying custom cases principles with a 'using' clause or a registered"
           " '@[cases_eliminator]' theorem. The above type neither is an inductive type nor has"
           " a registered theorem.\n\nf : Nat → Nat\n⊢ True")
WRONG = [(D + "w-missing.lf", 207, "Alternative `inr` has not been provided", ""),
         (D + "w-unneeded.lf", 645, "Alternative `refl` is not needed", ""),
         (D + "w-dep.lf", 644, "Dependent elimination failed: Failed to solve equation",
          "  f b = f a"),
         (D + "w-not-ind.lf", 646,
          "Tactic `cases` failed: major premise type is not an inductive type", NOT_IND),
         (D + "w-gen-dep.lf", 648, "Variable `α` cannot be generalized because the induction"
          " target depends on it", ""),
         (D + "w-gen-auto.lf", 649, "Unnecessary `generalizing` argument: Variable `h` is"
          " generalized automatically", "")]
UNSUPPORTED = [(D + "x-term.lf", 99, "not supported yet")]

if __name__ == "__main__":
    tactic_check.main("prover-a", FILES, WRONG, UNSUPPORTED, env=ENV, lean=D + "prover-a.lean",
                      lean_wrong=D + "prover-a-wrong.lean", golden=ROOT / D / "prover-a.golden")
