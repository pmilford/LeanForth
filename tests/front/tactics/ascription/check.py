#!/usr/bin/env python3
"""Type ascriptions and string literals end to end against pinned Lean (statement slice C:
e T : is Lean's (e : T), s" text" Lean's "text"; src/front/reader.fs, src/front/elab-binders.fs,
src/front/elab-term.fs): the harness and its usage are tests/front/tactics/tactic_check.py's,
with this folder's own Lean twins and golden, dumped by tests/front/elab-dump.fs's s2-dump.
Each accepted theorem's type and value equal pinned Lean's node for node; each wrong twin is
refused with Lean's first line and detail; each file not supported yet answers exit 2 with
its code. A string with no closing quote on its line is not supported yet (525, LeanForth's
own rule: Lean's string reads on to the next quote, over several lines)."""
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "tests/front/tactics"))
import tactic_check  # noqa: E402

D = "tests/front/tactics/ascription/"
ENV = tactic_check.Env("tests/front/s2-slice.ndjson", "tests/front/s2-slice.elab.ndjson",
                       "s2-dump")
FILES = [(D + "as-ascription.lf", ["as_int", "as_var", "as_hole_type", "as_nested", "as_prop",
                                   "as_binder_type", "as_holes_sum"]),
         (D + "as-strings.lf", ["as_str", "as_str_unicode", "as_str_ascribed", "as_str_empty",
                                 "as_str_long"])]
WRONG = [(D + "w-numeral-prop.lf", 127,
          "numerals are data in Lean, but the expected type is a proposition", "  True : Prop")]
# Not supported yet: Lean's escapes; a mismatch, where Lean tries a coercion (plan FE4) and
# then answers its type mismatch; and OfNat Bool 5, which the S2 slice's instance search
# cannot refute (an instance of Init the slice leaves out, 119), where Lean answers "failed
# to synthesize".
UNSUPPORTED = [(D + "u-string-escape.lf", 526, "a backslash escape in a string literal"),
               (D + "u-string-line.lf", 525, "a string literal that does not end on its line"),
               (D + "u-mismatch.lf", 119, "an instance the export left out"),
               (D + "u-no-ofnat.lf", 119, "an instance the export left out")]

if __name__ == "__main__":
    tactic_check.main("ascription", FILES, WRONG, UNSUPPORTED, env=ENV,
                      lean=D + "ascription.lean", lean_wrong=D + "ascription-wrong.lean",
                      golden=ROOT / D / "ascription.golden")
