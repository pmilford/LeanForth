/-
The timing programs of the translation route (docs/user/RUN.md, "Sizes and speed"): part P2's
four (a search tree, the same with old trees kept alive, Collatz sequences on UInt64, map and
fold over a list) and slice S1's five (Array.push, Array.qsort, splitOn and intercalate over
Nat.repr, a StateT over ExceptT loop, Std.HashMap insert and find). Each is a function Nat → Nat,
so `bin/leanforth run --seed bench.seed NAME N` runs it; `main` runs the same by name for Lean's
native code and `lean --run`. scripts/il-bench.sh makes the seed and the native program and
times all three.
-/
import Std.Data.HashMap

inductive T where
  | leaf : T
  | node : T → Nat → T → T

def ins : T → Nat → T
  | .leaf, k => .node .leaf k .leaf
  | .node l x r, k => if k < x then .node (ins l k) x r else if x < k then .node l x (ins r k) else .node l x r

def sumT : T → Nat
  | .leaf => 0
  | .node l x r => sumT l + x + sumT r

def treeLoop (n : Nat) : Nat := Id.run do
  let mut t := T.leaf
  let mut s := 0
  for i in [0:n] do
    t := ins t ((i * 7919) % 100003)
    if i % 1000 == 0 then s := s + sumT t
  return s

def sharedLoop (n : Nat) : Nat := Id.run do
  let mut t := T.leaf
  let mut old := T.leaf
  let mut s := 0
  for i in [0:n] do
    if i % 100 == 0 then old := t
    t := ins t ((i * 7919) % 100003)
    if i % 1000 == 0 then s := s + sumT t + sumT old
  return s

partial def collatz (n : UInt64) (steps : UInt64) : UInt64 :=
  if n ≤ 1 then steps else collatz (if n % 2 == 0 then n / 2 else 3 * n + 1) (steps + 1)

partial def collatzLoop (i n acc : UInt64) : UInt64 :=
  if i ≥ n then acc else collatzLoop (i + 1) n (acc + collatz i 0)

def collatzN (n : Nat) : Nat := (collatzLoop 1 n.toUInt64 0).toNat

def mapFold (n : Nat) : Nat := ((List.range n).map (· * 3)).foldl (· + ·) 0

def arrayPush (n : Nat) : Nat := Id.run do
  let mut a : Array Nat := #[]
  for i in [0:n] do
    a := a.push (i * 3)
  return a.size + a[n / 2]!

def qsortN (n : Nat) : Nat :=
  let a := (Array.range n).map fun i => (i * 7919) % 100003
  let s := a.qsort (· < ·)
  s[0]! + s[n / 2]! + s[n - 1]!

def strings (n : Nat) : Nat :=
  let s := String.intercalate "," ((List.range n).map Nat.repr)
  (s.splitOn ",").length + s.length

def stStep : StateT Nat (ExceptT String Id) Unit := do
  modify (· + 3)
  if (← get) > 1000000000000 then throw "too big"

def stateLoop (n : Nat) : Nat :=
  match ((List.range n).forM fun _ => stStep).run 0 |>.run with
  | .ok (_, s) => s
  | .error _ => 0

def hashMapN (n : Nat) : Nat :=
  let m := (List.range n).foldl (fun m i => m.insert ((i * 7919) % 100003) i) (∅ : Std.HashMap Nat Nat)
  (List.range n).foldl (fun s i => s + m.getD ((i * 7919) % 100003) 0) m.size

def main (args : List String) : IO Unit := do
  let n := args[1]!.toNat!
  let t0 ← IO.monoMsNow
  let r := match args[0]! with
    | "treeLoop" => treeLoop n | "sharedLoop" => sharedLoop n | "collatzN" => collatzN n
    | "mapFold" => mapFold n | "arrayPush" => arrayPush n | "qsortN" => qsortN n
    | "strings" => strings n | "stateLoop" => stateLoop n | _ => hashMapN n
  IO.println s!"{r}"
  let t1 ← IO.monoMsNow
  IO.eprintln s!"ms {t1 - t0}"
