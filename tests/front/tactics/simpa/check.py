#!/usr/bin/env python3
"""simpa in its six spellings, end to end against pinned Lean (plan row 9.4.8z19, simp family
slice 3c: src/front/tactics/simpa.fs). The harness and its usage are
tests/front/tactics/tactic_check.py's, against simp's slice of Init
(tests/front/simp-slice.ndjson and its format-4.1 elaboration data), with this slice's own Lean
twins (simpa.lean, simpa-wrong.lean) and golden (simpa.golden): each theorem's statement and
proof equal Lean's node for node. using h with h : p ∧ True (Eq.mp (and_true p) h); an rfl
lemma at h (h itself); an rfl change of the target (id); with rules; only; no using, closed by
assumption; a hypothesis this; the target closed by simp alone (h never elaborated); h and this
simplified to False, which closes the goal; using a term that is no local. Wrong twins (Lean's messages): h that does not fit (517), only without
the rule, a rule left out, a type that fits only past reducible transparency, assumption
failing with and without this (381), a term that does not fit."""
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "tests/front/tactics"))
import tactic_check  # noqa: E402

D = "tests/front/tactics/simpa/"
ENV = tactic_check.Env("tests/front/simp-slice.ndjson", "tests/front/simp-slice.elab.ndjson",
                       "simp-dump")
FILES = [(D + "simpa.lf", ["sa_and_true=propext", "sa_rfl_hyp", "sa_rfl_target", "sa_rules",
                           "sa_only=propext", "sa_assumption=propext", "sa_this=propext",
                           "sa_closed=propext", "sa_false=propext", "sa_this_false=propext",
                           "sa_term=propext", "sa_rules_assume",
                           "sa_only_assume=propext"])]
MISMATCH = "Type mismatch: After simplification, term"
EXPECTED = "but is expected to have type\n  p"
ASSUMPTION = "Tactic `assumption` failed"
WRONG = [(D + "w-mismatch.lf", 517, MISMATCH, f"  h\n has type\n  p ∧ q\n{EXPECTED}"),
         (D + "w-only.lf", 517, MISMATCH, f"  h\n has type\n  p ∧ True\n{EXPECTED}"),
         (D + "w-no-rule.lf", 517, MISMATCH, f"  h\n has type\n  q\n{EXPECTED}"),
         (D + "w-reducible.lf", 517, MISMATCH, "  h\n has type"),
         (D + "w-assumption.lf", 381, ASSUMPTION, "\np q : Prop\nhq : q\n⊢ p"),
         (D + "w-this.lf", 381, ASSUMPTION, "\np q : Prop\nthis : q\n⊢ p"),
         (D + "w-term.lf", 517, MISMATCH, "")]
UNSUPPORTED = []

if __name__ == "__main__":
    tactic_check.main("simpa", FILES, WRONG, UNSUPPORTED, env=ENV, lean=D + "simpa.lean",
                      lean_wrong=D + "simpa-wrong.lean", golden=ROOT / D / "simpa.golden")
