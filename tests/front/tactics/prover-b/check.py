#!/usr/bin/env python3
"""Prover batch B end to end against pinned Lean: ext (by-ext, by-ext[ x ]: funext, Prod.ext,
propext, depth, intros), rw's side goals (a premise left open, two rules' goals in Lean's
order, a ?_ in the rule after the rule's own goals, at a hypothesis; ext's pattern rfl not
supported yet); the harness and its usage are
tests/front/tactics/tactic_check.py's, against prover batch B's slice of Init with its equation
layer (tests/front/prover-b-slice.ndjson, from prover-b-slice.roots), with this batch's own Lean
twins (prover-b.lean, prover-b-wrong.lean) and golden (prover-b.golden)."""
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "tests/front/tactics"))
import tactic_check  # noqa: E402

D = "tests/front/tactics/prover-b/"
ENV = tactic_check.Env("tests/front/prover-b-slice.ndjson",
                       "tests/front/prover-b-slice.elab.ndjson", "prover-b-dump")
FILES = [(D + "ext.lf", ["ex_fun=Quot.sound", "ex_nested=Quot.sound", "ex_prod",
                         "ex_prop=propext", "ex_intros=Quot.sound"]),
         (D + "rw-side.lf", ["rw_side=propext", "rw_two=propext", "rw_hole=propext",
                             "rw_at=propext", "rw_holes", "rw_holes_at",
                             "rw_holes_two=propext"])]
EXT_NOTE = ("  Nat\n\nNote: Extensionality theorems can be registered by marking them with the"
            " `[ext]` attribute")
WRONG = [(D + "w-rw-side.lf", 89, "unsolved goals", "n m : Nat\nh : m ≤ n\n⊢ m ≤ n"),
         (D + "w-ext-not-eq.lf", 670,
          "This extensionality tactic only applies to equalities, not", "  p ↔ p"),
         (D + "w-ext-none.lf", 671, "No applicable extensionality theorem found for type",
          EXT_NOTE)]
UNSUPPORTED = [(D + "u-ext-rfl.lf", 99, "not supported yet")]

if __name__ == "__main__":
    tactic_check.main("prover-b", FILES, WRONG, UNSUPPORTED, env=ENV, lean=D + "prover-b.lean",
                      lean_wrong=D + "prover-b-wrong.lean", golden=ROOT / D / "prover-b.golden")
