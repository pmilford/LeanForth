/-
Lean's mutexes, condition variables and promises on a runtime of one thread (part P3a of the
translation route; src/rt/sync.fs): each `-- run: NAME ARG...` line is a run of
`bin/leanforth run --seed tests/il/fixtures/sync.seed NAME ARG...` whose output must equal
pinned Lean's `#eval NAME ARG...` (tests/il/run-fixtures.py). The run command calls no IO
function yet, so each test is a pure function running its IO action with unsafeIO. Locks are
taken and let go by the one thread; Lean's promise resolved twice keeps the first value, and
one freed unresolved gives its task none; a promise's task is not finished until it is
resolved (review tr-p3a H1). Made into sync.seed and sync.expected by
scripts/il_fixtures.py.
-/
import Std.Sync
unsafe def pureIO (x : IO α) (d : α) : α := match unsafeIO x with | .ok v => v | .error _ => d
unsafe def mutexCount (n : Nat) : Nat := pureIO (do
  let m ← Std.Mutex.new 0
  for _ in [0:n] do m.atomically (modify (· + 1))
  m.atomically get) 0
unsafe def tryLocks (n : Nat) : List Bool := pureIO (do
  let m ← Std.BaseMutex.new
  let a ← m.tryLock
  let b ← m.tryLock
  m.unlock
  let c ← m.tryLock
  m.unlock
  m.lock
  let d ← m.tryLock
  m.unlock
  return (List.replicate n a) ++ [b, c, d]) []
unsafe def recLocks (n : Nat) : Nat := pureIO (do
  let m ← Std.RecursiveMutex.new n
  m.atomically (do
    let w ← m.atomically get
    modify (· + w)
    get)) 0
unsafe def sharedRW (n : Nat) : Nat := pureIO (do
  let m ← Std.SharedMutex.new n
  let r ← m.atomicallyRead read
  m.atomically (modify (· * 2 + r))
  let a ← m.atomicallyRead read
  return a) 0
unsafe def condvarNotify (n : Nat) : Nat := pureIO (do
  let c ← Std.Condvar.new
  c.notifyOne
  c.notifyAll
  return n + 1) 0
unsafe def promiseValue (n : Nat) : Nat := pureIO (do
  let p ← IO.Promise.new
  p.resolve n
  p.resolve (n + 1)
  return p.result!.get) 0
unsafe def promiseDropped (n : Nat) : Option Nat := pureIO (do
  let t ← (do let p : IO.Promise Nat ← IO.Promise.new; pure p.result?)
  let v ← IO.wait t
  return v.map (· + n)) (some 0)
unsafe def promiseOpt (n : Nat) : Option Nat := pureIO (do
  let p : IO.Promise Nat ← IO.Promise.new
  p.resolve n
  IO.wait p.result?) none
unsafe def promiseState (n : Nat) : List Bool := pureIO (do
  let p : IO.Promise Nat ← IO.Promise.new
  let a ← IO.hasFinished p.result?
  p.resolve n
  let b ← IO.hasFinished p.result?
  return [a, b]) []
-- run: mutexCount 5
-- run: tryLocks 1
-- run: recLocks 4
-- run: sharedRW 3
-- run: condvarNotify 6
-- run: promiseValue 7
-- run: promiseDropped 2
-- run: promiseOpt 8
-- run: promiseState 1
