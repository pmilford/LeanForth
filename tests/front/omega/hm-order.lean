import Std.Data.HashMap
open Std
def ks : List (List Int) := [[1],[0,1],[1,-1],[2],[-3,4],[0,0,1],[5],[1,1],[2,-1],[7,7],[0,-1],[3],[4,4],[-1]]
def gen (n : Nat) : List (List Int) := (List.range n).map fun i => [((i * 7) % 11 : Nat) - 5, (i : Int) - 20, ((i*i) % 5 : Nat)]
def order (l : List (List Int)) : List (List Int) :=
  (l.foldl (fun (m : HashMap (List Int) Nat) k => m.insert k 0) ∅).fold (fun acc k _ => acc ++ [k]) []
def sorder (l : List (List Int)) : List (List Int) :=
  (l.foldl (fun (m : HashSet (List Int)) k => m.insert k) ∅).fold (fun acc k => acc ++ [k]) []
#eval order (ks.take 1)
#eval order (ks.take 12)
#eval order (ks.take 13)
#eval order ks
#eval order (gen 40)
#eval sorder (gen 40)
#eval order ((gen 40) ++ (gen 10))
#eval order [[], [0], [0,0], [1,0], [-7, 3, 0, 2]]
