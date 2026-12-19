/-
The second export of ExportTwiceA.lean's C name (review tr-p3b M2): scripts/dump_ir.lean refuses
this file, naming the C name and both declarations (tests/il/seed-fresh.py).
-/
import ExportTwiceA
@[export lean_il_export_twice] def exportTwiceB (n : Nat) : Nat := n + 1
def useBoth (n : Nat) : Nat := exportTwiceA n + exportTwiceB n
