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
                                     "lmv_binder_by", "lmv_binder_type"])]
WRONG = [(D + "w-level-term.lf", 455, "Unknown identifier `u`", ""),
         (D + "w-universe-term.lf", 455, "Unknown identifier `u`", ""),
         (D + "w-max-term.lf", 455, "Unknown identifier `u`", ""),
         (D + "w-imax-term.lf", 455, "Unknown identifier `imax`", ""),
         (D + "w-offset.lf", 520, "Universe level offset `33` exceeds maximum offset `32`", "")]
UNSUPPORTED = [(D + "u-hole-eq.lf", 131, "a coercion"),
               (D + "u-hidden-universe.lf", 139,
                "a variable hides the universe parameter of its name"),
               (D + "u-universe-as-term.lf", 139,
                "a variable hides the universe parameter of its name"),
               (D + "u-def-binder-level.lf", 139, "a level hole in the header")]
# LeanForth's own: Lean says "unused universe parameter 'u'"; Lean's parser refuses u + v
# and reads Type 2, which LeanForth's Type never takes (the owner's decision of 2026-12-02).
OWN = [(D + "w-unused.lf", 75, "unused universe parameter"),
       (D + "w-add-universe.lf", 32, "a count (a number) is needed here"),
       (D + "w-numeral-type.lf", 18, "the statement before := must be exactly one term")]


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
