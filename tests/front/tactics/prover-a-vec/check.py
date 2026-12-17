#!/usr/bin/env python3
"""Prover batch A end to end against pinned Lean: by-cases on an equation of an indexed
family's constructors (Vec.cons, Tri.mk: injection through C.noConfusion with Eq and HEq
index equations and an HEq equation binder, mkNoConfusion's heq_of_eq); the harness and its
usage are tests/front/tactics/tactic_check.py's, against tests/front/vec-slice.ndjson (the
export of tests/reference/prover-vec.lean and what it needs from Init), with this batch's own
Lean twins (prover-a-vec.lean, prover-a-vec-wrong.lean) and golden (prover-a-vec.golden)."""
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "tests/front/tactics"))
import tactic_check  # noqa: E402

D = "tests/front/tactics/prover-a-vec/"
ENV = tactic_check.Env("tests/front/vec-slice.ndjson", "tests/front/vec-slice.elab.ndjson",
                       "vec-dump")
FILES = [(D + "vec.lf", ["vc_head", "tri_mk"])]
# (LeanForth prints v's type @Vec α n where Lean prints Vec α n, a printer difference
# noted in prover batch A's report; the goal's lines before it are compared.)
WRONG = [(D + "w-vec.lf", 89, "unsolved goals", "case refl\nα : Type\nn : Nat\na : α\n")]

if __name__ == "__main__":
    tactic_check.main("prover-a-vec", FILES, WRONG, [], env=ENV, lean=D + "prover-a-vec.lean",
                      lean_wrong=D + "prover-a-vec-wrong.lean",
                      golden=ROOT / D / "prover-a-vec.golden")
