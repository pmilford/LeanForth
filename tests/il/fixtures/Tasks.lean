/-
Lean's tasks on one thread (part P3b of the translation route; src/rt/tasks.fs): each
`-- run: NAME ARG...` line is a run of `bin/leanforth run --seed tests/il/fixtures/tasks.seed
NAME ARG...` whose output must equal what pinned Lean's compiled program prints for the same call
(tests/il/run-fixtures.py). The expected output comes from the native program, not #eval: scripts/
il_fixtures.py compiles this file with a main that runs every case (lean -c, leanc), runs it five
times and keeps it only when every run prints the same (a result that depends on the timing of
Lean's threads could not be compared). Each case is a pure function running its IO action with
unsafeIO, its argument used throughout so that no task is a closed term (closedPromise excepted). Promises are always
resolved before they are let go (Promise.result! of a dropped promise sleeps forever in Lean).
-/
unsafe def pureIO (x : IO α) (d : α) : α := match unsafeIO x with | .ok v => v | .error _ => d

-- Spawn, map and bind.
unsafe def spawnGet (n : Nat) : String := pureIO (do
  let t := Task.spawn fun _ => n * 2
  return s!"{t.get}") ""
unsafe def spawnMany (n : Nat) : String := pureIO (do
  let ts := (List.range 10).map fun i => Task.spawn fun _ => i * n
  return s!"{ts.map Task.get}") ""
unsafe def spawnThousand (n : Nat) : String := pureIO (do
  let ts := (List.range 1000).map fun i => Task.spawn fun _ => i + n
  return s!"{ts.foldl (fun s t => s + t.get) 0}") ""
unsafe def mapChain (n : Nat) : String := pureIO (do
  let t := ((Task.spawn fun _ => n).map (· + 1)).map (· * 2)
  return s!"{t.get}") ""
unsafe def mapSync (n : Nat) : String := pureIO (do
  let t := (Task.spawn fun _ => n).map (sync := true) (· + 3)
  return s!"{t.get}") ""
unsafe def mapOfPure (n : Nat) : String := pureIO (do
  let a := (Task.pure n).map (· + 1)
  let b := (Task.pure n).map (sync := true) (· + 2)
  return s!"{a.get} {b.get}") ""
unsafe def bindPure (n : Nat) : String := pureIO (do
  let t := (Task.spawn fun _ => n).bind fun v => Task.pure (v + 1)
  return s!"{t.get}") ""
unsafe def bindSpawn (n : Nat) : String := pureIO (do
  let t := (Task.spawn fun _ => n).bind fun v => Task.spawn fun _ => v * 3
  return s!"{t.get}") ""
def bindsOf (t : Task Nat) : Nat → Task Nat
  | 0 => t
  | k + 1 => bindsOf (t.bind fun v => Task.spawn fun _ => v + 1) k
unsafe def bindChain (n : Nat) : String := pureIO (do
  return s!"{(bindsOf (Task.spawn fun _ => n) 5).get}") ""
unsafe def bindChainLong (n : Nat) : String := pureIO (do
  return s!"{(bindsOf (Task.spawn fun _ => n) 200).get}") ""
unsafe def bindSync (n : Nat) : String := pureIO (do
  let t := (Task.spawn fun _ => n).bind (sync := true) fun v => Task.spawn fun _ => v + 4
  return s!"{t.get}") ""
unsafe def taskOfTask (n : Nat) : String := pureIO (do
  let tt := Task.spawn fun _ => Task.spawn fun _ => n + 5
  return s!"{(tt.bind id).get}") ""
unsafe def spawnInSpawn (n : Nat) : String := pureIO (do
  let t := Task.spawn fun _ => (Task.spawn fun _ => n + 1).get + 1
  return s!"{t.get}") ""
def deep : Nat → Nat → Nat
  | 0, v => v
  | k + 1, v => (Task.spawn fun _ => deep k (v + 1)).get
unsafe def deepSpawn (n : Nat) : String := pureIO (do
  return s!"{deep 8 n}") ""
unsafe def dedicatedSpawn (n : Nat) : String := pureIO (do
  let a := Task.spawn (prio := .dedicated) fun _ => n + 1
  let b := Task.spawn (prio := .max) fun _ => n + 2
  let c := Task.spawn (prio := 100) fun _ => n + 3
  return s!"{a.get} {b.get} {c.get}") ""
unsafe def mapList (n : Nat) : String := pureIO (do
  let ts := [Task.spawn fun _ => n, Task.spawn fun _ => n + 1, Task.pure 2]
  return s!"{(Task.mapList (fun xs => xs.foldl (· + ·) 0) ts).get}") ""

-- Promises resolved before and after result!, map and bind.
unsafe def promiseBefore (n : Nat) : String := pureIO (do
  let p ← IO.Promise.new
  p.resolve n
  return s!"{p.result!.get}") ""
unsafe def promiseMapAfter (n : Nat) : String := pureIO (do
  let p ← IO.Promise.new
  let t := p.result!.map (· + 1)
  p.resolve n
  return s!"{t.get}") ""
unsafe def promiseBindAfter (n : Nat) : String := pureIO (do
  let p ← IO.Promise.new
  let t := p.result!.bind fun v => Task.spawn fun _ => v * 3
  p.resolve n
  return s!"{t.get}") ""
unsafe def promiseSyncMap (n : Nat) : String := pureIO (do
  let p ← IO.Promise.new
  let t := p.result!.map (sync := true) (· * 5)
  p.resolve n
  return s!"{t.get}") ""
unsafe def promiseInTask (n : Nat) : String := pureIO (do
  let p ← IO.Promise.new
  let _ ← BaseIO.asTask (p.resolve (n * 3))
  return s!"{p.result!.get}") ""
unsafe def promiseByMap (n : Nat) : String := pureIO (do
  let p ← IO.Promise.new
  let _ ← BaseIO.mapTask (fun v => p.resolve (v + 10)) (Task.spawn fun _ => n)
  return s!"{p.result!.get}") ""
unsafe def promiseDropped (n : Nat) : String := pureIO (do
  let t ← (do
    let p : IO.Promise Nat ← IO.Promise.new
    return p.result?.map fun o => (o.isNone, n))
  return s!"{t.get}") ""
unsafe def promiseResolvedTwice (n : Nat) : String := pureIO (do
  let p ← IO.Promise.new
  let t := p.result!.map (· + 0)
  p.resolve n
  p.resolve (n + 1)
  return s!"{t.get} {p.result!.get}") ""
-- A closed term (review tr-p3a M3): `promiseBefore 5` is extracted as closedPromise._closed_N,
-- which makes a promise; Lean refuses IO.Promise.new while the initialisers run, so the term must
-- be computed at its first read, as Lean's native code does, or the initialisation fails.
unsafe def closedPromise (n : Nat) : String := promiseBefore 5 ++ s!" {n}"

-- IO.waitAny: the first finished task of the list, in list order.
unsafe def waitAnyPure (n : Nat) : String := pureIO (do
  let p ← IO.Promise.new
  let v ← IO.waitAny [p.result!, Task.pure n]
  p.resolve 0
  return s!"{v}") ""
unsafe def waitAnyFirst (n : Nat) : String := pureIO (do
  let v ← IO.waitAny [Task.pure n, Task.pure (n + 1)]
  return s!"{v}") ""
unsafe def waitAnySpawned (n : Nat) : String := pureIO (do
  let p ← IO.Promise.new
  let v ← IO.waitAny [p.result!, Task.spawn fun _ => n + 7]
  p.resolve 0
  return s!"{v}") ""
unsafe def waitAnyError (n : Nat) : String := pureIO (do
  let p ← IO.Promise.new
  let e ← IO.asTask (throw (IO.userError s!"bad {n}") : IO Nat)
  let v ← IO.waitAny [p.result!.map (fun v => .ok v), e]
  p.resolve 0
  return match v with | .ok v => s!"ok {v}" | .error err => s!"error {err}") ""

-- IO.asTask, mapTask and bindTask, with errors and priorities.
unsafe def asTaskOk (n : Nat) : String := pureIO (do
  let t ← IO.asTask (pure (n + 1))
  return match ← IO.wait t with | .ok v => s!"ok {v}" | .error e => s!"error {e}") ""
unsafe def asTaskError (n : Nat) : String := pureIO (do
  let t ← IO.asTask (throw (IO.userError s!"bad {n}") : IO Nat)
  return match ← IO.wait t with | .ok v => s!"ok {v}" | .error e => s!"error {e}") ""
unsafe def asTaskRef (n : Nat) : String := pureIO (do
  let r ← IO.mkRef 0
  let t ← BaseIO.asTask (r.modify (· + n))
  IO.wait t
  return s!"{← r.get}") ""
unsafe def mapTaskIO (n : Nat) : String := pureIO (do
  let r ← IO.mkRef 0
  let t ← BaseIO.mapTask (fun v => do r.modify (· + v); return v * 2) (Task.spawn fun _ => n)
  let x ← IO.wait t
  return s!"{x} {← r.get}") ""
unsafe def mapTaskError (n : Nat) : String := pureIO (do
  let t ← IO.mapTask (fun v => (throw (IO.userError s!"no {v}") : IO Nat)) (Task.pure n)
  return match ← IO.wait t with | .ok v => s!"ok {v}" | .error e => s!"error {e}") ""
unsafe def bindTaskIO (n : Nat) : String := pureIO (do
  let t ← BaseIO.bindTask (Task.spawn fun _ => n) fun v => BaseIO.asTask (pure (v + 1))
  return s!"{← IO.wait t}") ""
unsafe def bindTaskError (n : Nat) : String := pureIO (do
  let t ← IO.bindTask (Task.pure n) fun v =>
    IO.asTask (throw (IO.userError s!"inner {v}") : IO Nat)
  return match ← IO.wait t with | .ok v => s!"ok {v}" | .error e => s!"error {e}") ""
unsafe def priorities (n : Nat) : String := pureIO (do
  let t := Task.spawn fun _ => n
  let a ← BaseIO.mapTask (prio := .dedicated) (fun v => pure (v + 1)) t
  let b ← BaseIO.mapTask (prio := .max) (fun v => pure (v + 2)) t
  let c ← BaseIO.mapTask (fun v => pure (v + 3)) t
  let d ← BaseIO.mapTask (sync := true) (fun v => pure (v + 4)) t
  return s!"{← IO.wait a} {← IO.wait b} {← IO.wait c} {← IO.wait d}") ""
unsafe def asTaskDedicated (n : Nat) : String := pureIO (do
  let t ← BaseIO.asTask (prio := .dedicated) (pure (n * 4))
  return s!"{← IO.wait t}") ""
unsafe def mapTasksIO (n : Nat) : String := pureIO (do
  let ts := [Task.spawn fun _ => n, Task.pure (n + 1)]
  let t ← BaseIO.mapTasks (fun xs => pure (xs.foldl (· + ·) 0)) ts
  return s!"{← IO.wait t}") ""
unsafe def syncMapChain (n : Nat) : String := pureIO (do
  let a ← BaseIO.mapTask (sync := true) (fun v => pure (v + 1)) (Task.spawn fun _ => n)
  let b ← BaseIO.mapTask (sync := true) (fun v => pure (v * 2)) a
  let c ← BaseIO.bindTask (sync := true) b fun v => BaseIO.asTask (pure (v + 1))
  return s!"{← IO.wait c}") ""

-- Cancellation and the task states.
unsafe def cancelLoop (n : Nat) : String := pureIO (do
  let t ← BaseIO.asTask (do
    repeat
      if ← IO.checkCanceled then break
    return n)
  IO.cancel t
  return s!"{← IO.wait t}") ""
unsafe def canceledOutside (n : Nat) : String := pureIO (do
  return s!"{← IO.checkCanceled} {n}") ""
unsafe def canceledInTask (n : Nat) : String := pureIO (do
  let t ← BaseIO.asTask (do return (← IO.checkCanceled, n))
  return s!"{← IO.wait t}") ""
unsafe def cancelFinished (n : Nat) : String := pureIO (do
  let t := Task.pure n
  IO.cancel t
  return s!"{t.get}") ""
unsafe def cancelPropagates (n : Nat) : String := pureIO (do
  let p ← IO.Promise.new
  let t ← BaseIO.mapTask (fun (v : Nat) => do return (← IO.checkCanceled, v)) p.result!
  IO.cancel p.result?
  p.resolve n
  return s!"{← IO.wait t}") ""
unsafe def stateFinished (n : Nat) : String := pureIO (do
  return s!"{← IO.getTaskState (Task.pure n)}") ""
unsafe def statePromise (n : Nat) : String := pureIO (do
  let p ← IO.Promise.new
  let a ← IO.getTaskState p.result?
  p.resolve n
  let b ← IO.getTaskState p.result?
  return s!"{a} {b} {p.result!.get}") ""
unsafe def stateWaiting (n : Nat) : String := pureIO (do
  let p ← IO.Promise.new
  let t := p.result?.map fun o => o.getD 0
  let a ← IO.getTaskState t
  p.resolve n
  return s!"{a} {t.get}") ""
unsafe def pollFinished (n : Nat) : String := pureIO (do
  let t := Task.spawn fun _ => n + 1
  repeat
    if ← IO.hasFinished t then break
  return s!"{t.get}") ""
-- A single look only reads, as Lean's (review tr-p3b M1): the task looked at waits for what the
-- looker makes after the look.
unsafe def stateThenResolve (n : Nat) : String := pureIO (do
  let p ← IO.Promise.new
  let t ← BaseIO.asTask (do return (← IO.wait p.result!) + 1)
  let f ← IO.hasFinished t
  p.resolve n
  return s!"{f} {← IO.wait t}") ""
/-- Two tasks looked at in turn until both have finished (review tr-p3c M1: a loop of looks
at alternating tasks must end). -/
partial def pollBoth (a b : Task Nat) : BaseIO Unit := do
  let fa ← IO.hasFinished a
  let fb ← IO.hasFinished b
  unless fa && fb do pollBoth a b
unsafe def alternatingPoll (n : Nat) : String := pureIO (do
  let a ← BaseIO.asTask (pure (n + 1))
  let b ← BaseIO.asTask (pure (n + 2))
  pollBoth a b
  return s!"{a.get + b.get}") ""
/-- Two looks at a task before the looker makes what it waits for (review tr-p3c M1). -/
unsafe def twoLooksThenResolve (n : Nat) : String := pureIO (do
  let p ← IO.Promise.new
  let t ← BaseIO.asTask (do return (← IO.wait p.result!) + 1)
  let f ← IO.hasFinished t
  let g ← IO.hasFinished t
  p.resolve n
  return s!"{f} {g} {← IO.wait t}") ""
unsafe def isResolvedPoll (n : Nat) : String := pureIO (do
  let p ← IO.Promise.new
  let q ← IO.Promise.new
  let _ ← BaseIO.asTask (do p.resolve ((← IO.wait q.result!) * 2))
  let r ← p.isResolved
  q.resolve n
  return s!"{r} {p.result!.get}") ""
-- A priority of 2^32-1 is LEAN_SYNC_PRIO once Lean casts it to unsigned (review tr-p3b L1): the
-- task runs at once, on the spawner.
unsafe def prioSyncValue (n : Nat) : String := pureIO (do
  let r ← IO.mkRef ([] : List String)
  let t ← BaseIO.asTask (prio := 4294967295) (r.modify (· ++ ["task"]))
  r.modify (· ++ ["main"])
  let _ ← IO.wait t
  return s!"{← r.get} {n}") ""

-- run: spawnGet 21
-- run: spawnMany 3
-- run: spawnThousand 2
-- run: mapChain 4
-- run: mapSync 5
-- run: mapOfPure 6
-- run: bindPure 7
-- run: bindSpawn 8
-- run: bindChain 9
-- run: bindChainLong 1
-- run: bindSync 10
-- run: taskOfTask 11
-- run: spawnInSpawn 12
-- run: deepSpawn 13
-- run: dedicatedSpawn 14
-- run: mapList 15
-- run: promiseBefore 16
-- run: closedPromise 1
-- run: promiseMapAfter 17
-- run: promiseBindAfter 18
-- run: promiseSyncMap 19
-- run: promiseInTask 20
-- run: promiseByMap 21
-- run: promiseDropped 22
-- run: promiseResolvedTwice 23
-- run: waitAnyPure 24
-- run: waitAnyFirst 25
-- run: waitAnySpawned 26
-- run: waitAnyError 27
-- run: asTaskOk 28
-- run: asTaskError 29
-- run: asTaskRef 30
-- run: mapTaskIO 31
-- run: mapTaskError 32
-- run: bindTaskIO 33
-- run: bindTaskError 34
-- run: priorities 35
-- run: asTaskDedicated 36
-- run: mapTasksIO 37
-- run: syncMapChain 38
-- run: cancelLoop 39
-- run: canceledOutside 40
-- run: canceledInTask 41
-- run: cancelFinished 42
-- run: cancelPropagates 43
-- run: stateFinished 44
-- run: statePromise 45
-- run: stateWaiting 46
-- run: pollFinished 47
-- run: stateThenResolve 4
-- run: isResolvedPoll 4
-- run: alternatingPoll 4
-- run: twoLooksThenResolve 4
-- run: prioSyncValue 0
