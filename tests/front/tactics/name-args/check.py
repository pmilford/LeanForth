#!/usr/bin/env python3
"""Library names whose conclusion is headed by a definition (≤ <, Lean's LE.le and LT.lt) end
to end against pinned Lean (batch 9 item 2, owner 2026-12-12: a name takes the arguments its
type shows, further ones with $; src/cli/check-lf.fs's lfc-arity and lfc-full,
src/front/reader.fs's lfn-const-arity and lfn-head-arity): the harness and its usage are
tests/front/tactics/tactic_check.py's, against decide's slice of Init
(tests/front/decide-slice.ndjson), with this folder's own Lean twins (names.lean,
names-wrong.lean) and golden (names.golden). Each accepted theorem's type and value equal
pinned Lean's node for node; one argument too many is LeanForth's own refusal (Lean's is
"Function expected"); a ¬ conclusion reads but, with this slice's format-3.2 data, its term
stops where the elaborator does (136, 133), never accepted (with Init's format-4.3 data the
Init harness's cases not_lt_zero_app and lt_irrefl_val are accepted, batch 11)."""
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "tests/front/tactics"))
import tactic_check  # noqa: E402

D = "tests/front/tactics/name-args/"
ENV = tactic_check.Env("tests/front/decide-slice.ndjson", "tests/front/decide-slice.elab.ndjson",
                       "decide-dump")
FILES = [(D + "names.lf", ["na_le_of_lt", "na_le_of_lt_at", "na_lt_of_le_of_lt", "na_exact",
                           "na_binder"])]
WRONG = []
UNSUPPORTED = [(D + "x-not-lt-zero.lf", 136,
                "a binder whose kind the declaration's type does not give"),
               (D + "x-lt-irrefl.lf", 133, "an implicit lambda"),
               (D + "x-not-binder.lf", 133, "an implicit lambda")]
OWN = [(D + "w-over-applied.lf", 20, "the proof after := must be exactly one term")]

if __name__ == "__main__":
    tactic_check.main("name-args", FILES, WRONG, UNSUPPORTED,
                      extra=tactic_check.own_check(OWN, ENV), env=ENV, lean=D + "names.lean",
                      lean_wrong=D + "names-wrong.lean", golden=ROOT / D / "names.golden")
