#!/usr/bin/env python3
"""Binders inside terms end to end against pinned Lean (statement slice B: forall, fun, ∃ and
the arrow; src/front/elab-binders.fs): the harness and its usage are
tests/front/tactics/tactic_check.py's, with this folder's own Lean twins and golden, dumped by
tests/front/elab-dump.fs's binders-dump, which prints each binder's name and kind. Each
accepted theorem's type and value equal pinned Lean's node for node, binder names and kinds
included. LeanForth's own refusals, which Lean's parser refuses or whose case Lean has no
counterpart of (OWN: exit 4 and the code), are checked here too."""
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "tests/front/tactics"))
import tactic_check  # noqa: E402

D = "tests/front/tactics/binders/"
ENV = tactic_check.Env("tests/front/s2-slice.ndjson", "tests/front/s2-slice.elab.ndjson",
                       "binders-dump")
FILES = [(D + "bd-forall.lf", ["bd_forall", "bd_nested", "bd_shadow", "bd_sort", "bd_instance"]),
         (D + "bd-arrows.lf", ["bd_arrows", "bd_right", "bd_type"]),
         (D + "bd-fn.lf", ["bd_fn", "bd_fn2", "bd_dep", "bd_implicit", "bd_strict",
                           "bd_header_kinds"]),
         (D + "bd-fun.lf", ["bd_fun", "bd_exists", "bd_instance_fun"]),
         (D + "bd-fun-implicit.lf", ["bd_fun_implicit"]),
         (D + "bd-default-instance.lf", ["bd_default_instance"]),
         # Unsupported (133) until simp batch 7 read the pi's explicit binder: no implicit lambda.
         (D + "u-term-against-pi.lf", ["u_term_against_pi"]),
         (D + "u-exact-arrow.lf", ["u_exact_arrow"])]
NOTE = "\nNote: Use the command `set_option checkBinderAnnotations false` to disable the check"
WRONG = [(D + "w-binder-class.lf", 521, "invalid binder annotation, type is not a class instance",
          "  Nat\n" + NOTE),
         (D + "w-local-instance.lf", 522, "invalid parametric local instance, parameter with type",
          "  Nat\ndoes not have forward dependencies, type class resolution cannot use this kind "
          "of local instance because it will not be able to infer a value for this parameter."),
         (D + "w-default-instance.lf", 97, "Tactic `rfl` failed: The left-hand side",
          "  0\nis not definitionally equal to the right-hand side\n  1")]
UNSUPPORTED = [(D + "u-anonymous.lf", 523, "a binder named _ inside a term")]
# LeanForth's own: Lean's parser refuses ∃ {x : Nat}, p; a forall with no binder of its own
# open is a postfix error Lean's syntax cannot make.
OWN = [(D + "w-exists-implicit.lf", 524, "∃ binds an explicit variable only"),
       (D + "w-forall-unbound.lf", 13, "no binder of this term is open here")]


def own(_golden):
    """OWN's files: exit 4 with their code and text."""
    finished = tactic_check.s2.run_many([tactic_check.check_argv(ENV, path)
                                         for path, *_ in OWN])
    for path, number, text in OWN:
        code, out = tactic_check.s2.outcome(next(finished))
        if code != 4 or f"error {number} at " not in out or text not in out:
            raise tactic_check.Failure(f"{path}: exit {code}, expected 4 with error {number}, "
                                       f"{text!r}\n{out}")
    return f"{len(OWN)} refused with LeanForth's own errors"


if __name__ == "__main__":
    tactic_check.main("binders", FILES, WRONG, UNSUPPORTED, extra=own, env=ENV,
                      lean=D + "binders.lean", lean_wrong=D + "binders-wrong.lean",
                      golden=ROOT / D / "binders.golden")
