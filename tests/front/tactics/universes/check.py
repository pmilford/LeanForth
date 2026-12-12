#!/usr/bin/env python3
"""Universe levels and sorts in statements end to end against pinned Lean (statement slice
A; src/front/level-syntax.fs, src/front/elab-level.fs): the harness and its usage are
tests/front/tactics/tactic_check.py's, with this folder's own Lean twins and golden. Each
accepted theorem's type and value, its universe parameters' names and order included, equal
pinned Lean's node for node. LeanForth's own refusals, whose text Lean's differs from or which
Lean's parser refuses (OWN: exit 4 and the code), are checked here too."""
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "tests/front/tactics"))
import tactic_check  # noqa: E402

D = "tests/front/tactics/universes/"
FILES = [(D + "un-names.lf", ["un_declared", "un_auto", "un_mixed", "un_skip", "un_order",
                               "un_const_args", "un_const_level", "un_const_max"]),
         (D + "un-levels.lf", ["un_max", "un_imax", "un_succ", "un_max_hole", "un_offsets"]),
         (D + "un-sorts.lf", ["un_prop", "un_type", "un_sort0", "un_sort_eq", "un_type_eq"]),
         (D + "un-instantiated.lf", ["lmv_types", "lmv_pprod", "lmv_succ", "lmv_param_max",
                                     "lmv_imax_hole", "lmv_binder", "lmv_binder_eq",
                                     "lmv_binder_by", "lmv_binder_type"]),
         (D + "un-annotations.lf", ["un_opt_param", "un_out_param", "un_out_param_by",
                                    "un_opt_param_by", "un_out_opt_param"]),
         (D + "un-level-operands.lf", ["un_max_one_hole", "un_imax_one_hole", "un_max_hole_one",
                                       "un_imax_hole_one", "un_imax_holes", "un_nested_holes",
                                       "un_max_numerals"]),
         (D + "un-prod-args.lf", ["un_list_prod", "un_prod_prod", "un_list_prod_poly",
                                  "un_list_list_prod"])]
WRONG = [(D + "w-level-term.lf", 455, "Unknown identifier `u`", ""),
         (D + "w-universe-term.lf", 455, "Unknown identifier `u`", ""),
         (D + "w-max-term.lf", 455, "Unknown identifier `u`", ""),
         (D + "w-imax-term.lf", 455, "Unknown identifier `imax`", ""),
         (D + "w-offset.lf", 520, "Universe level offset `33` exceeds maximum offset `32`", ""),
         (D + "w-imax-holes.lf", 455, "Unknown identifier `imax`", ""),
         (D + "w-max-nested.lf", 455, "Unknown identifier `u`", ""),
         (D + "w-list-prod.lf", 96, "Type mismatch",
          "  h\nhas type\n  p = q\nbut is expected to have type\n  q = p")]
UNSUPPORTED = [(D + "u-hole-eq.lf", 119, "an instance the export left out"),
               (D + "u-hidden-universe.lf", 139,
                "a variable hides the universe parameter of its name"),
               (D + "u-universe-as-term.lf", 139,
                "a variable hides the universe parameter of its name"),
               (D + "u-def-binder-level.lf", 139, "a level hole in the header")]
# LeanForth's own: Lean says "unused universe parameter 'u'"; Lean's parser refuses u + v
# and reads Type 2, which LeanForth's Type never takes (the owner's decision of 2026-12-02);
# Lean reads max _ 1 in a term's place as Max.max, which natural text has no constant for.
OWN = [(D + "w-unused.lf", 75, "unused universe parameter"),
       (D + "w-add-universe.lf", 32, "a count (a number) is needed here"),
       (D + "w-numeral-type.lf", 18, "the statement before := must be exactly one term"),
       (D + "w-max-holes.lf", 1, "unknown name: no syntax word")]


def own(_golden):
    """OWN's files: exit 4 with their code and text."""
    finished = tactic_check.s2.run_many([tactic_check.check_argv(None, path)
                                         for path, *_ in OWN])
    for path, number, text in OWN:
        code, out = tactic_check.s2.outcome(next(finished))
        if code != 4 or f"error {number} at " not in out or text not in out:
            raise tactic_check.Failure(f"{path}: exit {code}, expected 4 with error {number}, "
                                       f"{text!r}\n{out}")
    return f"{len(OWN)} refused with LeanForth's own errors"


if __name__ == "__main__":
    tactic_check.main("universes", FILES, WRONG, UNSUPPORTED, extra=own,
                      lean=D + "universes.lean", lean_wrong=D + "universes-wrong.lean",
                      golden=ROOT / D / "universes.golden")
