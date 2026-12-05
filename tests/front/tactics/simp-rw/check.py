#!/usr/bin/env python3
"""simp_rw, Mathlib's, end to end against pinned Lean (plan row 9.4.8z19, simp family slice 3c:
src/front/tactics/simp-rw.fs). The harness and its usage are
tests/front/tactics/tactic_check.py's, against simp's slice of Init
(tests/front/simp-slice.ndjson and its format-4.1 elaboration data), with this slice's own Lean
twins (simp-rw.lean, simp-rw-wrong.lean: Mathlib's simp_rw copied, so pinned Lean needs no
Mathlib) and golden (simp-rw.golden): each theorem's statement and proof equal Lean's node for
node. Two rules in order, and simp only with the same two rules (a different goal); a rule under
a binder in the target; a rule right to left; two rules at a hypothesis; the
last rule closing the goal; at[ * ]; a step refused under by-try, rolled back. Wrong twins (Lean's messages): a rule that does not fire, in the
target and at a hypothesis (500); rules in an order where the first finds nothing (500); the goal
closed before the rule (90)."""
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "tests/front/tactics"))
import tactic_check  # noqa: E402

D = "tests/front/tactics/simp-rw/"
ENV = tactic_check.Env("tests/front/simp-slice.ndjson", "tests/front/simp-slice.elab.ndjson",
                       "simp-dump")
FILES = [(D + "simp-rw.lf", ["sr_order", "sr_order_only", "sr_binder_target",
                             "sr_symm", "sr_at_two", "sr_closes=propext", "sr_at_star",
                             "sr_try"])]
PROGRESS = "`simp` made no progress"
WRONG = [(D + "w-no-fire.lf", 500, PROGRESS, ""),
         (D + "w-order.lf", 500, PROGRESS, ""),
         (D + "w-closed.lf", 90, "No goals to be solved", ""),
         (D + "w-at.lf", 500, PROGRESS, "")]
UNSUPPORTED = []

if __name__ == "__main__":
    tactic_check.main("simp-rw", FILES, WRONG, UNSUPPORTED, env=ENV, lean=D + "simp-rw.lean",
                      lean_wrong=D + "simp-rw-wrong.lean", golden=ROOT / D / "simp-rw.golden")
