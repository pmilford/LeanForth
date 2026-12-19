/-
A module exporting a C name that tests/il/fixtures/ExportTwiceB.lean, which imports it, exports
too (review tr-p3b M2): two definitions of one symbol, which Lean's link refuses, so
scripts/dump_ir.lean refuses to dump the importing file (exit 1; tests/il/seed-fresh.py).
-/
@[export lean_il_export_twice] def exportTwiceA (n : Nat) : Nat := n
