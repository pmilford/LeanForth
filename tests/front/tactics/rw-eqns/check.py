#!/usr/bin/env python3
"""Prover batch A's rw with a definition's equation theorems end to end against pinned Lean
(Elab/Tactic/Rewrite.lean foldRWRulesSeq): the harness and its usage are
tests/front/tactics/tactic_check.py's, against the equation slice (tests/front/eqns-slice.ndjson
and its format-4.2 data, which hold Nat.pow's equation theorems), with this batch's own Lean
twins (rw-eqns.lean, rw-eqns-wrong.lean) and golden (rw-eqns.golden)."""
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "tests/front/tactics"))
import tactic_check  # noqa: E402

D = "tests/front/tactics/rw-eqns/"
ENV = tactic_check.Env("tests/front/eqns-slice.ndjson", "tests/front/eqns-slice.elab.ndjson",
                       "eqns-dump")
FILES = [(D + "rw.lf", ["rw_one", "rw_succ", "rw_local"])]
WRONG = [(D + "w-rw.lf", 647, "Failed to rewrite using equation theorems for `Nat.pow`",
          "\nHint: Try rewriting with `Nat.pow.eq_def`")]

if __name__ == "__main__":
    tactic_check.main("rw-eqns", FILES, WRONG, [], env=ENV, lean=D + "rw-eqns.lean",
                      lean_wrong=D + "rw-eqns-wrong.lean",
                      golden=ROOT / D / "rw-eqns.golden")
