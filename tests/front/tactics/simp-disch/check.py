#!/usr/bin/env python3
"""Simp rules with a side condition, proved by simp's default discharger, end to end against
pinned Lean (plan row 9.4.8z19, simp family slice 3a: src/front/simp/discharge.fs, and
src/front/infer.fs's lambda at an application's head, which a hypothesis rule's proof
applied makes). The harness and its usage are tests/front/tactics/tactic_check.py's, against
simp's slice of Init (tests/front/simp-slice.ndjson and its format-4.1 elaboration data),
with this slice's own Lean twins (disch.lean, disch-wrong.lean) and golden (disch.golden):
each theorem's statement and proof, helper theorems (THM._simp_1_k) included, equal Lean's
node for node. A condition proved through a rule of the list, by the nested simp with
another rule, by rfl, two discharges deep, and an equation theorem's hypothesis by a local
of the context; one not proved skips the rule. Wrong twins: the context not used for an
ordinary condition, a condition the nested simp cannot prove, no rfl, three discharges deep.
UNSUPPORTED are the texts LeanForth answers 99 (not supported yet) for."""
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "tests/front/tactics"))
import tactic_check  # noqa: E402

D = "tests/front/tactics/simp-disch/"
ENV = tactic_check.Env("tests/front/simp-slice.ndjson", "tests/front/simp-slice.elab.ndjson",
                       "simp-dump")
FILES = [(D + "disch.lf", ["d_hyp=propext", "d_nested._simp_1_1=propext", "d_nested=propext",
                           "d_rfl=propext", "d_skip=propext", "d_depth2=propext",
                           "d_assume=propext", "d_assume2=propext"])]
PROGRESS = "`simp` made no progress"
WRONG = [(D + "w-ctx.lf", 500, PROGRESS, ""),
         (D + "w-nested.lf", 500, PROGRESS, ""),
         (D + "w-rfl.lf", 500, PROGRESS, ""),
         (D + "w-depth3.lf", 500, PROGRESS, "")]
NOT_YET = "not supported yet: this case of the tactic"
UNSUPPORTED = [(D + "u-eqn-hyp.lf", 99, NOT_YET), (D + "u-default-set.lf", 99, NOT_YET)]

if __name__ == "__main__":
    tactic_check.main("simp-disch", FILES, WRONG, UNSUPPORTED, env=ENV, lean=D + "disch.lean",
                      lean_wrong=D + "disch-wrong.lean", golden=ROOT / D / "disch.golden")
