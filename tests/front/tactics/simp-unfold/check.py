#!/usr/bin/env python3
"""simp only [f] of a definition f end to end against pinned Lean (simp family slice 2, plan row
9.4.8z19: src/front/simp/preprocess.fs's lf-simp-add-unfold-decl (mkSimpEntryOfDeclToUnfold),
src/front/simp/theorems.fs's toUnfold, src/front/simp/main.fs's unfold? and simpMatch, and
src/front/simp/args.fs's error 516). The harness and its usage are
tests/front/tactics/tactic_check.py's, against the equation slice (tests/front/eqns-slice.ndjson
and its format-4.2 data), with this directory's own Lean twins (simp-unfold.lean,
simp-unfold-wrong.lean) and golden (simp-unfold.golden). UNSUPPORTED are the texts LeanForth
answers 93 or 99 (not supported yet) for, which Lean accepts."""
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "tests/front/tactics"))
import tactic_check  # noqa: E402

D = "tests/front/tactics/simp-unfold/"
ENV = tactic_check.Env("tests/front/eqns-slice.ndjson", "tests/front/eqns-slice.elab.ndjson",
                       "eqns-dump")
FILES = [(D + "simp-unfold.lf", ["s_add=propext", "s_add_hyp", "s_pow=propext",
                                 "s_pred=propext", "s_erased=propext", "s_bne=propext",
                                 "s_bne_hyp"]),
         # x-text.lf until simp batch 2, task A (93: a constant of the text had no key).
         (D + "text-def.lf", ["dbl", "s_text=propext", "dbl.eq_1"])]
NO_PROGRESS = "`simp` made no progress"
WRONG = [(D + "w-symm-def.lf", 516,
          "Invalid `←` modifier: `dbl` is a declaration name to be unfolded", ""),
         (D + "w-erased-both.lf", 500, NO_PROGRESS, "")]
# x-cnt4.lf (99 until 2026-12-04) is accepted now, as tests/front/tactics/unfold/counter.lf's cnt4;
# x-text.lf (93 until simp batch 2, task A) too, as text-def.lf.
UNSUPPORTED = []

if __name__ == "__main__":
    tactic_check.main("simp-unfold", FILES, WRONG, UNSUPPORTED, env=ENV,
                      lean=D + "simp-unfold.lean", lean_wrong=D + "simp-unfold-wrong.lean",
                      golden=ROOT / D / "simp-unfold.golden")
