import Lean
/-! Actions of programs, and texts with values in them. One command keeps an action as Lean text, one is all Lean text. -/
def tick (n : Nat) : StateM Nat Nat := do
  let s ← get
  set (s + n)
  return s

def sum (xs : List Nat) : Id Nat := do
  let mut total : Nat := 0
  for x in xs do
    if x == 3 then
      continue
    else if h : x = 5 then
      have k : 5 = x := h.symm
      total := total + x
    else
      total := total + x
  return total

def tick2 (n : Nat) : StateT Nat Option Nat := do
  modify (· + n)
  return n

def pairs (xs : List (Nat × Nat)) : StateT Nat Option Unit := do
  for (a, b) in xs, i in [1, 2] do
    unless a == b do
      modify (· + a)
      set (i + (← get))
  let some z := xs.head? | failure
  let (u, v) ← pure (z.1, z.2)
  let _ ← tick2 u
  match u, v with
  | 0, _ => set 1
  | n + 1, k =>
    let w ← if n == k then pure 1 else do
      let q ← get
      pure q
    set w

/-- A program with a function of its own behind `where` stays Lean text. -/
def twice : StateM Nat Nat := do
  let _ ← step 1
  step 2
where
  step (n : Nat) : StateM Nat Nat := do
    modify (· + n)
    return n

def loops : IO Unit := do
  let mut i := 0
  while i < 5 do
    i := i + 1
  repeat
    i := i + 1
    if i > 10 then break
  try
    IO.println "a"
  catch e =>
    IO.println e.toString
  finally
    IO.println "b"
  let r ← try pure 1 catch _ => pure 2
  if let some k := (some r) then
    IO.println (toString k)
  if let .ok k ← (pure (.ok 1) : IO (Except Nat Nat)) then IO.println (toString k)
  let some m ← pure (some 1) | do
    IO.println "none"
    return
  have : m = m := rfl
  let f (x : Nat) : Nat := x + m
  IO.println (toString (f m)); IO.println "c"

example : Option Nat := do
  let x ← some 1; let y ← do return 3
  guard (x == (← some 1))
  pure (x + y)

def ways : IO Unit := do
  try
    IO.println "a"
  catch e =>
    IO.println e.toString
  finally
    IO.println "b"
  let r ← try pure 1 catch _ => pure 2
  if h : r = 1 then
    IO.println "a"
  else if r = 2 then
    IO.println "c"
    IO.println "b"
  else if let 3 := r then
    IO.println "c"
  else
    IO.println "c"

def inside (x : Nat) : Option Nat := (do
  let y ← some x
  return y) >>= fun z => some z

def left (x : Nat) : Option Nat :=
  (some x).bind fun y => do
    let z ← some y
    let z' := z + 1
    let rec f := 3
    return z'

def answered (x : Nat) : Option Nat := do
  return if let 1 := x then 2 else 3

def passed (x : Option Nat) : Option Nat := x >>= fun y => return y

def fits (n : Lean.Name) (b : Bool) : Bool := b && (n matches .str _ "q" | .num _ _)

def next (n : Nat) : Nat := n + 1

def named (a b : Nat) : Option Nat := do
  if next : a = 1 then
    return a
  else if k : b = 1 then
    return b
  else
    have j : ¬ a = 1 := next
    have i : ¬ b = 1 := k
    return 3

def counted (begin again : Nat) : Option Nat := do
  let next := begin + again
  return next

open Lean Meta Elab

def told (x : Nat) : MetaM Nat := do
  logInfo m!"x is {x} and {x + 1}"
  let s := s!"{x}_def"
  let q := f!"{s} \{ b"
  trace[Meta.debug] "a {s} {q}"
  trace[Meta.debug] s
  if x == 1 then throwError "no {x}"
  if x == 2 then throwError "plain"
  if x == 3 then throwError m!"a{x}" ++ s
  if x == 4 then throwErrorAt (← getRef) "no {x}"
  if x == 5 then throwErrorAt Syntax.missing s
  if x == 6 then
    return panic! "bad"
  if x == 7 then
    return panic! s!"bad {x}"
  if x == 8 then unreachable!
  dbg_trace "b {x}"
  return x
