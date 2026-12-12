#!/usr/bin/env python3
"""Local instances in instance search end to end against pinned Lean (statement slice D:
src/front/instances.fs's getInstances, src/front/synth.fs's search and cache key): the harness
and its usage are tests/front/tactics/tactic_check.py's, against decide's slice of Init
(tests/front/decide-slice.ndjson), with this folder's own Lean twins (local-instances.lean,
local-instances-wrong.lean) and golden (local-instances.golden), dumped by
tests/front/elab-dump.fs's local-instances-dump, which prints each binder's name and kind. Each
accepted theorem's type and value equal pinned Lean's node for node: the instance a statement
or a tactic takes is the same local (of two, the newer; a local before a global one).

WRONG: w-li-statement.lf, which Lean refuses (its rfl cannot reduce decide True with a local
instance), and LeanForth too (97, since simp batch 2's isDefEqProj; 93, not supported yet,
before), its first line compared (the goal's printing differs in notation only).
UNSUPPORTED: u-li-pi-goal.lf, whose
goal DecidableEq α is a pi of explicit binders (no implicit lambda since simp batch 7, 133
before), whose instance problem the search does not take yet (117), which Lean accepts; u-li-detail.lf, a binder named __x, which Lean makes an implementation
detail and no local instance (139)."""
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "tests/front/tactics"))
import tactic_check  # noqa: E402

D = "tests/front/tactics/local-instances/"
ENV = tactic_check.Env("tests/front/decide-slice.ndjson", "tests/front/decide-slice.elab.ndjson",
                       "local-instances-dump")
FILES = [(D + "li-statement.lf", ["li_beq", "li_dec", "li_default", "li_shadow", "li_two",
                                  "li_through", "li_deq", "li_pi_local", "d_pi_two"]),
         (D + "li-binders.lf", ["li_forall", "li_fun", "li_intro"]),
         (D + "li-tactics.lf", ["li_have", "li_explicit", "li_hygiene", "li_have_have", "li_rw",
                                "li_exact"])]
SYNTH = "failed to synthesize instance of type class"
WRONG = [(D + "w-li-none.lf", 125, SYNTH, "  Decidable p"),
         (D + "w-li-other.lf", 125, SYNTH, "  Decidable p"),
         (D + "w-li-statement.lf", 97, "Tactic `rfl` failed: The left-hand side", "")]
NOT_YET = "not supported yet"
UNSUPPORTED = [(D + "u-li-pi-goal.lf", 117, NOT_YET), (D + "u-li-detail.lf", 139, NOT_YET)]

if __name__ == "__main__":
    tactic_check.main("local-instances", FILES, WRONG, UNSUPPORTED, env=ENV,
                      lean=D + "local-instances.lean", lean_wrong=D + "local-instances-wrong.lean",
                      golden=ROOT / D / "local-instances.golden")
