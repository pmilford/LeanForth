import Qq
open Qq
def next (n : Q(Nat)) : Q(Nat) := q($n + 1)
def two : Q(Nat) := q(2 : Nat)
def same (n : Q(Nat)) : Q(Nat) := q(($n : Nat))
