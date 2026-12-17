#!/usr/bin/env python3
"""by-omega end to end against pinned Lean (batch O1, src/front/tactics/omega.fs and
src/front/omega/): the harness and its usage are tests/front/tactics/tactic_check.py's,
against omega's slice of Init (tests/front/omega-slice.ndjson, its roots
tests/front/omega-slice.roots: every constant omega's tables name, tests/front/omega/
lean-names.txt), with this batch's own Lean twins (omega.lean, omega-wrong.lean) and golden
(omega.golden): each theorem's statement and proof and omega's helper theorem
(THM._proof_1_1) node for node pinned Lean's; the wrong twins refused with Lean's error 660;
a hard equality (bmod, batch O2) and a failure with constraints left (Lean's counterexample
text) not supported yet, never accepted."""
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "tests/front/tactics"))
import tactic_check  # noqa: E402

D = "tests/front/tactics/omega/"
ENV = tactic_check.Env("tests/front/omega-slice.ndjson", "tests/front/omega-slice.elab.ndjson",
                       "omega-dump")
NAMES = ["om_lt", "om_false", "om_odd", "om_int", "om_sub", "om_two", "om_ne", "om_mod",
         "om_div", "om_and", "om_split2", "om_eqs", "om_univ", "om_mul", "om_sel", "om_least"]
AX = "=propext, Quot.sound"   # pinned Lean's #print axioms of each (omega.lean)
FILES = [(D + "cases.lf", [part + AX for name in NAMES for part in (name + "._proof_1_1", name)]
         + ["om_hyp"])]
NONE = ("No usable constraints found. You may need to unfold definitions so `omega` can see"
        " linear arithmetic facts about `Nat` and `Int`, which may also involve"
        " multiplication, division, and modular remainder by constants.")
WRONG = [(D + "w-true.lf", 660, "omega could not prove the goal:", NONE),
         (D + "w-prop.lf", 660, "omega could not prove the goal:", NONE)]
UNSUPPORTED = [(D + "x-bmod.lf", 99, "not supported yet"),
               (D + "x-cex.lf", 99, "not supported yet")]

if __name__ == "__main__":
    tactic_check.main("omega", FILES, WRONG, UNSUPPORTED, env=ENV, lean=D + "omega.lean",
                      lean_wrong=D + "omega-wrong.lean", golden=ROOT / D / "omega.golden")
