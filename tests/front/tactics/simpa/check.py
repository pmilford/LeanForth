#!/usr/bin/env python3
"""simpa in its six spellings, end to end against pinned Lean (plan row 9.4.8z19, simp family
slice 3c: src/front/tactics/simpa.fs). The harness and its usage are
tests/front/tactics/tactic_check.py's, against simp's slice of Init
(tests/front/simp-slice.ndjson and its format-4.1 elaboration data), with this slice's own Lean
twins (simpa.lean, simpa-wrong.lean) and golden (simpa.golden): each theorem's statement and
proof equal Lean's node for node. using h with h : p ∧ True (Eq.mp (and_true p) h); an rfl
lemma at h (h itself); an rfl change of the target (id); with rules; only; no using, closed by
assumption; a hypothesis this; the target closed by simp alone (h never elaborated); h and this
simplified to False, which closes the goal; using a term that is no local; Lean's field
notation h.symm (`' h Eq.symm`), an application in the form tests/front/simp-init.lean writes
(`h hp Iff.mp`) and a field projection h.1 (`h And.left`; simp batch 2, task C); a mismatch
under by-try, rolled back. hint.lf: binderNameHint resolved in simp's, rw's and simpa's
results (src/front/binder-hint.fs), with Init's binderNameHint declared in the file (the slice
lacks it). Wrong twins (Lean's messages): h that does not fit (517), only
without the rule, a rule left out, a type that fits only past reducible transparency,
assumption failing with and without this (381), a term that does not fit, h.symm, an
application and a projection that do not fit (517: Lean prints the term in field notation,
LeanForth as the application, so the first line is compared), a term that leaves its
implicit argument open (95, at the step; each side's own text); hint.lf's three, each goal
printed resolved (89 unsolved goals after simp and after rw, 517 after simpa)."""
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
                           "sa_only_assume=propext", "sa_symm=propext", "sa_app=propext",
                           "sa_proj=propext", "sa_try"]),
         (D + "hint.lf", ["binderNameHint", "hint_simp=propext", "hint_rw",
                          "hint_simpa"])]
MISMATCH = "Type mismatch: After simplification, term"
EXPECTED = "but is expected to have type\n  p"
ASSUMPTION = "Tactic `assumption` failed"
WRONG = [(D + "w-mismatch.lf", 517, MISMATCH, f"  h\n has type\n  p ∧ q\n{EXPECTED}"),
         (D + "w-only.lf", 517, MISMATCH, f"  h\n has type\n  p ∧ True\n{EXPECTED}"),
         (D + "w-no-rule.lf", 517, MISMATCH, f"  h\n has type\n  q\n{EXPECTED}"),
         (D + "w-reducible.lf", 517, MISMATCH, "  h\n has type"),
         (D + "w-assumption.lf", 381, ASSUMPTION, "\np q : Prop\nhq : q\n⊢ p"),
         (D + "w-this.lf", 381, ASSUMPTION, "\np q : Prop\nthis : q\n⊢ p"),
         (D + "w-term.lf", 517, MISMATCH, ""),
         (D + "w-symm.lf", 517, MISMATCH, ""),
         (D + "w-app.lf", 517, MISMATCH, ""),
         (D + "w-proj.lf", 517, MISMATCH, ""),
         (D + "w-hint-simp.lf", 89, "unsolved goals",
          "p q r : Prop\nh : p = binderNameHint p p q\nhr : r\n⊢ q"),
         (D + "w-hint-rw.lf", 89, "unsolved goals",
          "p q : Prop\nh : p = binderNameHint p p q\n⊢ q"),
         (D + "w-hint-simpa.lf", 517, MISMATCH,
          "  hr\n has type\n  r\nbut is expected to have type\n  q")]
UNSUPPORTED = []
# e leaving a metavariable it made open (Lean's logUnassignedAndAbort, at simpa's step): Lean
# names the argument, LeanForth says the term leaves one, so each side's text is its own;
# plain mode checks LeanForth's error 95 at the step, --lean pinned Lean's message.
HOLE = D + "w-hole.lf"
HOLE_LEAN = [(HOLE, 95, "don't know how to synthesize implicit argument `b`", "")]
HOLE_OWN = ("error 95 at line:col 11:18 (token `by-simpa-using`): don't know how to "
            "synthesize: the term leaves a metavariable it made unassigned")


def hole(_golden):
    """w-hole.lf: exit 4, error 95 at by-simpa-using, not a later error at end."""
    code, out = tactic_check.s2.outcome(next(tactic_check.s2.run_many(
        [tactic_check.check_argv(ENV, HOLE)])))
    if code != 4 or HOLE_OWN not in out:
        raise tactic_check.Failure(f"{HOLE}: exit {code}, expected 4 and {HOLE_OWN!r}\n{out}")
    return "an open metavariable of e refused at the step (error 95)"


if __name__ == "__main__":
    tactic_check.main("simpa", FILES, WRONG + (HOLE_LEAN if "--lean" in sys.argv else []),
                      UNSUPPORTED, extra=hole, env=ENV, lean=D + "simpa.lean",
                      lean_wrong=D + "simpa-wrong.lean", golden=ROOT / D / "simpa.golden")
