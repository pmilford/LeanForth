/-
The functions of tests/il/run-fixtures.sh: each `-- run: NAME ARG...` line is a run of
`bin/leanforth run --seed tests/il/fixtures/run.seed NAME ARG...`, whose output must be what
pinned Lean's `#eval NAME ARG...` prints (scripts/il_fixtures.py records it in run.expected and
dumps this file's seed). A String argument at the top is written unquoted, as run takes it.
-/

-- Nat arithmetic, a self tail call (a loop), mutual recursion through a forward word.
def double (n : Nat) : Nat := n + n
def sumTo (n : Nat) : Nat := (List.range (n+1)).foldl (· + ·) 0
def collatzSteps (n : Nat) (fuel : Nat) : Nat :=
  match fuel with
  | 0 => 0
  | f+1 => if n ≤ 1 then 0 else 1 + collatzSteps (if n % 2 == 0 then n / 2 else 3 * n + 1) f
def countdown (n acc : Nat) : Nat := if n = 0 then acc else countdown (n - 1) (acc + n)
mutual
def isEven : Nat → Bool | 0 => true | n+1 => isOdd n
def isOdd : Nat → Bool | 0 => false | n+1 => isEven n
end
-- run: double 21
-- run: sumTo 10
-- run: collatzSteps 27 1000
-- run: countdown 100000 0
-- run: isEven 7
-- run: isOdd 7

-- Constructors, cases, reset and reuse: a binary search tree.
inductive Tree where
  | leaf
  | node (l : Tree) (k : Nat) (r : Tree)
def Tree.insert : Tree → Nat → Tree
  | .leaf, k => .node .leaf k .leaf
  | .node l x r, k => if k < x then .node (l.insert k) x r else if x < k then .node l x (r.insert k) else .node l x r
def Tree.toList : Tree → List Nat
  | .leaf => []
  | .node l k r => l.toList ++ [k] ++ r.toList
def Tree.depth : Tree → Nat
  | .leaf => 0
  | .node l _ r => 1 + max l.depth r.depth
def treeSort (xs : List Nat) : List Nat := (xs.foldl Tree.insert .leaf).toList
def treeDepth (xs : List Nat) : Nat := (xs.foldl Tree.insert .leaf).depth
def buildTree (n : Nat) : Nat := ((List.range n).foldl (fun t i => t.insert ((i * 7919) % n)) Tree.leaf).depth
-- run: treeSort [5, 3, 8, 1, 4, 7, 9, 2, 6]
-- run: treeDepth [5, 3, 8, 1, 4, 7, 9, 2, 6]
-- run: buildTree 1000
-- The old tree kept alive beside the new one (review M5 of part P2): the reset of a shared
-- node must not let the reuse overwrite it.
def keepBoth (xs : List Nat) : List Nat × List Nat :=
  let t := xs.foldl Tree.insert .leaf
  ((t.insert 0).toList, t.toList)
-- run: keepBoth [5, 3, 8, 1]

-- Closures: partial application, apply, higher-order functions.
def addAll (k : Nat) (xs : List Nat) : List Nat := xs.map (· + k)
def compose (xs : List Nat) : List Nat := xs.map ((· * 2) ∘ (· + 1))
def evens (xs : List Nat) : List Nat := xs.filter (· % 2 == 0)
def total (xs : List Nat) : Nat := xs.foldr (· + ·) 0
def twice (f : Nat → Nat) (x : Nat) : Nat := f (f x)
def useTwice (n : Nat) : Nat := twice (twice (· + 3)) n
-- run: addAll 10 [1, 2, 3]
-- run: compose [0, 1, 2]
-- run: evens [1, 2, 3, 4, 5, 6]
-- run: total [10, 20, 30]
-- run: useTwice 1

-- Option, Prod, Bool, Char, UInt64, Unit.
def firstBig (xs : List Nat) : Option Nat := xs.find? (· > 10)
def splitSum (p : Nat × Nat) : Nat × Bool := (p.1 + p.2, p.1 < p.2)
def triple (n : Nat) : Nat × Nat × Nat := (n, n + 1, n + 2)
def nested (n : Nat) : Option (Option Nat) := if n = 0 then none else some (if n = 1 then none else some n)
def pairs (xs : List Nat) : List (Nat × Bool) := xs.map fun x => (x, x % 2 == 0)
def nextChar (c : Char) : Char := Char.ofNat (c.toNat + 1)
def mix (a b : UInt64) : UInt64 := a * 31 + b
def unit (n : Nat) : Unit := ()
-- run: firstBig [1, 5, 12, 30]
-- run: firstBig [1, 2]
-- run: splitSum (3, 4)
-- run: triple 5
-- run: nested 0
-- run: nested 1
-- run: nested 2
-- run: pairs [1, 2, 3]
-- run: nextChar 'a'
-- run: mix 7 9
-- run: unit 3

-- Strings.
def greet (s : String) : String := "hello " ++ s
def shout (s : String) : String := s ++ "!"
def names (xs : List String) : List String := xs.map (· ++ "?")
-- run: greet world
-- run: shout hi
-- run: names ["a", "b"]

-- Int, Bool, the fixed-width unsigned types, Unit, Array, nested lists, a
-- String's escapes and a constant.
def negate (i : Int) : Int := -i
def offsets (xs : List Int) : List Int := xs.map (· - 10)
def notB (b : Bool) : Bool := !b
def bump8 (x : UInt8) : UInt8 := x + 1
def bump16 (x : UInt16) : UInt16 := x * 2
def bump32 (x : UInt32) : UInt32 := x + 7
def bumpSize (x : USize) : USize := x * 3
def unitArg (_ : Unit) : Nat := 3
def arrSum (xs : Array Nat) : Nat := xs.foldl (· + ·) 0
def arrDouble (xs : Array Nat) : Array Nat := xs.map (· * 2)
def lengths (xs : List (List Nat)) : Nat := xs.foldl (fun a l => a + l.length) 0
def escapes (n : Nat) : String := "a\nb\tc\"" ++ String.singleton (Char.ofNat (n + 1))
def answer : Nat := 42
-- run: negate 5
-- run: negate -7
-- run: offsets [1, 20]
-- run: notB true
-- run: notB false
-- run: bump8 255
-- run: bump16 40000
-- run: bump32 4294967295
-- run: bumpSize 5
-- run: unitArg ()
-- run: arrSum #[1, 2, 3]
-- run: arrDouble #[1, 2]
-- run: lengths [[1, 2], [3]]
-- run: escapes 0
-- run: answer
def strsLen (xs : List String) : Nat := xs.foldl (· + ·.length) 0
-- run: strsLen [" a ", "b", ""]

-- Externs whose C function is a Lean function of Init (`@[export lean_string_pushn]
-- String.Internal.pushnImpl`): the seed holds the exporter, which load binds as the runtime
-- word (toString of an Option meets them; the done check of the bridge, 2026-12-19).
def optStr (n : Nat) : String := toString (some n) ++ toString (none : Option Nat)
-- run: optStr 5
def pushed (n : Nat) : String := "ab".pushn 'x' n
-- run: pushed 3
-- run: pushed 0
def prefixes (s : String) : List Bool := ["", "a", "ab", "abc", "b"].map (String.isPrefixOf · s)
-- run: prefixes ab
-- run: prefixes b
def anyDigit (s : String) : Bool := s.any Char.isDigit
-- run: anyDigit a1b
-- run: anyDigit abc
def subEq (s : String) : List Bool :=
  [s.toRawSubstring == "abc".toRawSubstring, (s.toRawSubstring.drop 1) == "bc".toRawSubstring,
   s.toRawSubstring == s.toRawSubstring.extract ⟨0⟩ ⟨1⟩]
-- run: subEq abc
-- run: subEq x
def strMisc (s : String) : List Nat :=
  [s.foldl (fun n c => n + c.toNat) 0, if s.isEmpty then 1 else 0, (s.find (· == 'b')).offset.byteIdx,
   (s.toRawSubstring.takeWhile Char.isAlpha).bsize, s.front.toNat]
-- run: strMisc ab1
-- run: strMisc xyz
-- Format's layout (posOf, offsetOfPos, pushn for the indentation) and String.quote (isEmpty,
-- foldl).
def pretty (n : Nat) : String := Std.Format.pretty (repr (List.range n, "a\"b")) 12
-- run: pretty 2
-- run: pretty 9
def quoted (s : String) : String := s.quote ++ "".quote ++ (s ++ "\"\n").quote
-- run: quoted ab

-- Run by tests/il/run-cli.fs only: an empty top-level String argument (a run line
-- cannot write one), and a constant with an init function (`initialize`), whose
-- value the function makes from its closed constants when run initialises the
-- seed (Lean's #eval cannot run code of an [init] declaration of the same module;
-- the order of the seeds of whole modules is checked by run-fixtures.py --seed-dir).
def strLen (s : String) : Nat := s.length
initialize aInit : String ← pure (String.intercalate "," ["ab", "cd", toString (List.range 3)])
def aInitLength (n : Nat) : Nat := aInit.length + n

-- Run by tests/il/run-cli.fs only: an Option argument (one ARG `some 4`,
-- which these lines cannot write).
def optOr (o : Option Nat) : Nat := o.getD 9
