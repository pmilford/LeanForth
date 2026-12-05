#!/usr/bin/env python3
"""Simp rules that need Lean's preprocess and helper theorems, erased rules and '*, end to
end against pinned Lean (plan row FE9, simp family slice 1: src/front/aux-lemma.fs,
src/front/simp/preprocess.fs's lf-simp-add-const, src/front/simp/theorems.fs's origins and
src/front/simp/args.fs's -' and '*). The harness and its usage are
tests/front/tactics/tactic_check.py's, against simp's slice of Init
(tests/front/simp-slice.ndjson and its format-4.1 elaboration data), with this slice's own
Lean twins (simp-5.lean, simp-5-wrong.lean) and golden (simp-5.golden). Each helper theorem
(THM._simp_1_k) is checked and dumped like a theorem, before the theorem that made it:
its name, statement and proof equal Lean's node for node. UNSUPPORTED are the texts
LeanForth answers 99 (not supported yet) for, which Lean accepts."""
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "tests/front/tactics"))
import tactic_check  # noqa: E402

D = "tests/front/tactics/simp-5/"
ENV = tactic_check.Env("tests/front/simp-slice.ndjson", "tests/front/simp-slice.elab.ndjson",
                       "simp-dump")
FILES = [(D + "simp-5.lf", ["simp_rev_iff._simp_1_1=propext", "simp_rev_iff=propext",
                            "simp_iff._simp_1_1=propext", "simp_iff=propext",
                            "simp_iff_twice._simp_1_1=propext", "simp_iff_twice=propext",
                            "simp_not_at._simp_1_1=propext", "simp_not_at=propext",
                            "simp_ne_at._simp_1_1=propext", "simp_ne_at=propext",
                            "simp_bool_hyp=propext", "simp_and_hyp", "simp_star",
                            "simp_star_erase", "simp_star_at=propext",
                            "simp_two_helpers._simp_1_1=propext",
                            "simp_two_helpers._simp_1_2=propext", "simp_two_helpers=propext",
                            "simp_restore._simp_1_2=propext", "simp_restore=propext",
                            "simp_unerase", "simp_unerase2", "simp_rev_defeq._simp_1_1",
                            "simp_rev_defeq",
                            "simp_fwd_bwd._simp_1_1=propext",
                            "simp_fwd_bwd._simp_1_2=propext", "simp_fwd_bwd=propext",
                            "simp_erase_missing=propext",
                            "simp_erase_default=propext", "simp_star_tgt",
                            "simp_star_two=propext", "simp_star_wild"])]
SYMM_NOT = "Invalid `←` modifier: Cannot be applied to simp theorems of the form `¬ P`"
NOTE = ("\nNote: This simp theorem will rewrite `{}` to `{}`, which should not be applied "
        "in the reverse direction")
WRONG = [(D + "w-rev-not.lf", 503, SYMM_NOT, NOTE.format("n < n", "False")),
         (D + "w-rev-true.lf", 502,
          "Invalid `←` modifier: Cannot be applied to a rule that rewrites to `True`",
          NOTE.format("n ≤ n", "True")),
         (D + "w-bad-rewrite.lf", 506, "Invalid simp theorem: Equation is equivalent to",
          "  n = n"),
         (D + "w-erase-inv.lf", 500, "`simp` made no progress", ""),
         (D + "w-star-at-self.lf", 500, "`simp` made no progress", "")]
NOT_YET = "not supported yet: this case of the tactic"
UNSUPPORTED = [(D + "u-erase-local.lf", 99, NOT_YET), (D + "u-def-helper.lf", 99, NOT_YET),
               (D + "u-erase-simproc.lf", 99, NOT_YET)]

if __name__ == "__main__":
    tactic_check.main("simp-5", FILES, WRONG, UNSUPPORTED, env=ENV, lean=D + "simp-5.lean",
                      lean_wrong=D + "simp-5-wrong.lean", golden=ROOT / D / "simp-5.golden")
