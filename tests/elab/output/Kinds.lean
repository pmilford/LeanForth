import Lean.CompactedRegion
import Lean.Expr
import Std.Data.HashMap
open Lean

structure Mixed where
  a : UInt8
  b : UInt64
  c : Float
  d : USize
  s : String

unsafe def saveAs {α : Type} (n : String) (x : α) : IO Unit := do
  let dir := (← IO.getEnv "OUT").getD "."
  discard <| CompactedRegion.save (dir ++ "/" ++ n) `Key x #[] none

def two : Nat := 2
#eval unsafe do
  let big := two ^ 100
  let big' := two ^ 100
  saveAs "scalar.r" (5 : Nat)
  saveAs "bigs.r" (big, big', big, some big, some big, -(big : Int))
  saveAs "strings.r" (String.append "a" "b", "ab", ["ab", "é"], "")
  let mut a := Array.mkEmpty (α := Nat) 100
  for i in [0:5] do a := a.push i
  saveAs "arrays.r" (a, a.pop, #[a, a], (Array.mkEmpty 7 : Array Nat))
  let mut b := ByteArray.emptyWithCapacity 50
  for i in [0:5] do b := b.push i.toUInt8
  let f := (FloatArray.empty.push 1.5).push 2.5
  saveAs "sarrays.r" (b, f, ByteArray.empty)
  saveAs "mixed.r" (Mixed.mk 1 2 3.5 4 "s", (1.5 : Float), (7 : UInt64), 'c')
  let r ← IO.mkRef big
  let r' ← IO.mkRef big
  saveAs "refs.r" (r, r, r')
  saveAs "lazy.r" (Thunk.mk fun _ => two + 1, Thunk.pure "x", Task.pure "t", Task.spawn fun _ => two ^ 70)
  let p ← IO.Promise.new (α := Nat)
  p.resolve 9
  saveAs "promise.r" (p.result?, some p.result?)
  saveAs "name.r" (`a.b.c, mkConst `Nat, mkApp (mkConst `f) (mkNatLit (two ^ 64)), (`a.b).append `c)
  saveAs "map.r" ((Std.HashMap.ofList [(1, "a"), (2, "b"), (30, "c")]), (NameSet.empty.insert `x).insert `y)
  try saveAs "closure.r" (fun n => n + two) catch e => IO.println e
  try saveAs "deep/none.r" two catch e => IO.println e
