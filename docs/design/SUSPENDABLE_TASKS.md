# Suspendable tasks: a waiting task gives the one thread back

Status (2026-12-23): **designed, not reviewed; no code** (plan row 9.4.9a). Source references are to 6e2a41377. **M** measured (the output file is named; they are in `.claude/work/tasks/` of the main checkout), **R** read in the
source, **E** estimated. The machine was busy: times are rough. Prototypes: `proto`, `proto2` there.

## 1. For the owner, in plain words

Lean runs a file's proofs as separate tasks on several threads. We run them on one thread, and a task that has to wait starts the next one *on top of itself*, like a word that calls another. The lower one can go on only when all above
it have ended. In `WithSeminorms.lean` the upper task needs a result of the lower one: neither moves, and we stop with status 2. Lean has no such stop. The cure is the classic Forth one: a waiting task keeps its own stacks and we
switch to another task, as PAUSE does. A prototype of about 70 lines does this, and with it the file ends with status 0, every constant equal to Lean's. The kernel's verdicts must not depend on it: a switch while a declaration is being
checked is refused by the switching word itself, and the whole run then counts for nothing (section 7). Tasks still take turns; nothing runs in parallel, nothing gets faster.
**Recommendation:** build it in two slices, about 210 lines of Forth (E), the first ending with that file at status 0. No question for you now. On Gforth 0.7.3 the old way and its stop stay: it lacks guarded task stacks.

## 2. The deadlock, shown

The cause is the one the plan row names. The trace of the file (M, `ws1.out`: 17,192 tasks made, 9,853 run, 3 waits inside each other):

| Level | Who waits | For what |
|---|---|---|
| 0 | the main program | a task that has finished by now; it cannot see that, being at the bottom |
| 1 | task 9720, a theorem's proof (made by `elabMutualDef.elabAsync`) | also finished by now; it could go on, but task 9770 stands on it |
| 2 | task 9770, a later theorem's proof, made the same way | task 9752, "the kernel's environment after the declarations before", behind task 9731 |

- Lean's `Environment` has a field `checked`, a task: the kernel's environment once every earlier declaration is checked. Each declaration adds a link to that chain (R, `Environment.lean` 574, 659, 936). A proof by `decide +kernel`
  switches `Elab.async` off for its helper lemma (R, `Decide.lean` 129), so its `addDecl` waits for the chain at once, in the proof's task.
- So a later proof waits for all earlier ones. If it runs on top of an earlier one, that is a deadlock. In the small file `chain.lean` the whole chain was printed (M, `chain-t2.out`): the later proof waits for 6321, that for 6300,
  6291, 6290 and 6283, and that for a promise made in the `elabAsync` of the earlier theorem, which only the earlier proof, lying below, resolves. In the big file only the first two links were printed; that they end at 9720 is a
  conclusion (the queues were empty and 9720 was the only other task begun).
- A wait prefers tasks whose own wait is over ("woken") to new ones, which avoids most such cases. After 256 in a row (`woken-most`) a new one gets a turn; here it went to task 9770.

Small files for the tests (`lean/` of the work folder); pinned Lean ends with status 0 on the first three (M, `lean-pinned.out`):

| File | What | Today | Prototype |
|---|---|---|---|
| `chain.lean` | 120 theorems by `rfl`, then two by `decide +kernel` | status 2 (M, `chain.out`) | status 0, 122 accepted (M, `chain-p.out`, `chain-p2.out`) |
| `shake.lean` | two `IO.asTask`s, each waiting for a promise the other resolves in turn; 10 lines | status 2, also with the bound lifted (M, `shake-inf.out`) | status 0 (M, `shake-p2.out`) |
| `two.lean` | three theorems by `decide +kernel` | status 0 since 2026-12-22 (M, `two-head.out`) | the same bytes (M, `two-p2.out`) |
| `self.lean` | a real deadlock: a task waits for a promise resolved only after that task | status 2 (M, `self.out`) | status 2 (M, `pself.out`); Lean hangs, stopped after 20 s |

The prototype on `WithSeminorms.lean` with `--compare` (M, `pws.out`, `pws.time`): **status 0**, 134 declarations and 53 helpers accepted, 0 refused, 187 constants equal to Lean's and none different or missing; 9 min 30 s, 433 CPU s,
3.9 GB. 111 waits were put aside, at most 4 at once, on 4 extra stacks; 16 times a waiter went on while a newer one still waited, which is what today's scheme cannot do.

## 3. Smaller ways looked at

| Way | Verdict |
|---|---|
| Lift the bound `woken-most` (one line) | With it this file no longer deadlocked: both checks ran to their end over as many constants as with the prototype (M, `wsinf2.out`). But that run is **void** as a proof of status 0: another program overwrote the shared seed files meanwhile, and it ended with status 5 before the comparison. Not a solution. `shake.lean` still deadlocks with it (M): there the upper waiter needs the lower one itself, whatever runs first. The bound is there for chains that end only when a new task has run (`tests/rt/tasks.fs` 283-303): without it such a file runs for ever instead of stopping with a message. A larger number is a legal order and could serve as a stopgap, but it is tuned to files. |
| Run the awaited task first | Done today (`demand`). It does not help: the awaited task has already begun, lower on the stack. |
| A stack only for waits on promises | The same switch is needed, and the waits seen here are `Task.get`s inside tasks. Nothing is saved. |
| `Elab.async=false` | A user can set it today ([ELAB.md](../user/ELAB.md)). It is not Lean's default for `lean FILE`, so it may not be ours; a file's own tasks still deadlock. Not tried on this file. |
| Gforth threads, one running at a time | `newtask4` opens a pipe for each task (R, `pthread.fs` 252), and every switch goes through the system. More to go wrong, no gain. |
| Copy a waiter's stacks to the heap and back | Would work on 0.7.3 too and reserves nothing. Each switch copies what the waiter holds, up to 290 KB of locals here (M, `pws.out`). Not prototyped; the fallback if Gforth's task areas give trouble. |

## 4. The design

A **waiter keeps the stacks it is on**. The scheduler's loop goes on on another set of stacks (an *area*), runs tasks there, and switches back as soon as a waiter's condition holds. An area is taken only when somebody waits, so there
are as many as tasks waiting at once plus one (M: 4 for 11,071 tasks run), not one per task.

**Library, new `src/lib/area.fs`** (general; first caller `rt/tasks.fs`; no existing library word does it: `lib/task.fs` makes threads and jobs that run to the end):

| Word | Does |
|---|---|
| `areas? ( -- flag )` | the host has guarded areas (Gforth 1.0) |
| `area-new ( xt u-data u-return u-float u-locals -- area ior )` | stacks with guard pages by `gforth_create_thread`, no thread, no pipe; xt runs at the first switch and never returns |
| `area-go ( area -- )` | the switch: `handler`, rp, fp, lp and sp saved, `up!`, the other's restored; counts in `area-switches` |
| `area-self ( -- area )`, `area-trim ( area -- )` | the one running; an idle one's used pages given back (`madvise`; S2) |

**Runtime, `src/rt/tasks.fs`.** One word replaces the three waiting loops (`until-done`, `until-any`, `drain`): `suspend ( x test demand -- )` waits until `test ( x -- flag )` holds, working toward `demand ( x -- t|0 )`. `work`,
`demand`, `run-worker` and the queues stay. Where `areas?` is false, `suspend` is today's loop: run steps in place until the test holds.

| What a switch must carry | Where it is | At a switch |
|---|---|---|
| data, return, float, locals stacks | the area | the four pointers saved. Gforth's locals pointer is one of them, and compiled Lean code keeps its variables on that stack |
| sp0, rp0, fp0, lp0, BASE, backtrace | Gforth's user area | move with `up!`. The engine needs them to name an overflow |
| the THROW frame (`handler`) | the engine, **not** the user area (M, `t11.out`) | saved by hand; else a THROW lands in another task's CATCH |
| current task, heartbeat count, three standard streams, `woken-run` | the runtime's context record, global | saved in the waiter's record and given back (today: `finally` around each task) |
| queues, look counts, task count | the same record | shared on purpose |
| the apply frame, the exception's text | the same record | used up before any Lean code runs (R, `closure.fs` 76, `interp.fs` 105) |
| reference counts | in the objects | nothing: a switch happens only in a wait, never inside a count's change or a free |
| `el`, `kd`, `ks`, `aq` (command, kernel bridge) | context records | not saved: no wait may happen while they are in use (section 7) |
| `--times` part | `tm` | not saved: during imports only the main program runs. A wrong part would be a wrong time, nothing else |

- **THROW** stays inside its area. A THROW that no CATCH of the task takes goes to the newest waiter, as today: each waiter's `finally`s run, newest first, down to the main program. Ctrl-C (THROW -28) should take the same way (E; S1
  tests it).
- **Records held while Lean code runs** (`walk-replace`, `mv-run`) are allocated per call (R), so two tasks may be in them at once. A closed term that waits while it is computed could be computed twice, as today; Lean takes a lock
  there. Slice 2 makes the second reader wait.
- **Gforth 0.7.3** keeps today's way: its tasks have the four stacks and the switch works there too (M, `probe/p073.out`), but no guard pages, and each task has a dictionary pointer of its own, so a function compiled at first use would go to the wrong
  place (R, `tasker.fs`).

## 5. Stack sizes

- **As large as the main program's**: 64 MB data, 128 MB return, 64 MB locals, 1 MB float. These are addresses reserved, not memory. A smaller size could make the kernel refuse in a task what it accepts in the main program ("recursed
  too deep"); equal sizes exclude that.
- **Cost** (M, `probe/t8.out`, `t9.out`): 10 ns a switch; 0.15 ms and 20 KB of memory for a new area; 1,000 areas reserve 263 GB of addresses and hold 20 MB; 5,000 also work. In `WithSeminorms.lean` the largest use was 1.4 MB of locals
  (M, `pws.out`).
- **Limit:** 1,000 waiters at once (E: a judgment; Linux's older default of 65,530 mappings allows 6,500 areas of 10 each). Beyond it, or when the system refuses an area, a message and **status 3**, no switch made.
- **Overflow** in an area is a THROW with the same code as on the main stacks: -5 return, -3 data, -2058 locals, -44 float, -4 underflow (M, `t8.out`; the first four on the main stacks in `t7.out`). So it is told as it is today, never
  a crash. **Memory back:** idle areas are reused, newest first. `area-trim` gives an idle area's used pages back: 35.4 MB before, 12.0 MB after, and it runs again (M, `probe/t13.out`).

## 6. Order

- **Nobody waits:** the main program runs, tasks stay queued, exactly as today. **Somebody waits:** the next task is chosen by today's rule for the newest waiter (`work`: the one demanded, else woken ones, else the queue's next).
  Before each choice the waiters are asked, newest first, whether their wait is over; the first such goes on. This differs from today only when an older waiter is ready before a newer one, where today the older has to stay below.
- **What Lean promises** (R, `object.cpp` 1020-1042): higher priority starts first, and a pool task that waits makes room for one more worker, so a wait never starves the others. It promises no order between tasks; every order above is
  one that Lean's threads could take.
- **No busy waiting:** with no waiter ready and no task to run, nothing can change any more: a real deadlock, message and status 2, as today. The text changes: Lean would wait for ever too.
- **Looking instead of waiting** (`IO.hasFinished`): after 16 looks the looker is put aside for one task's run, so a task begun that way that waits for the looker is no deadlock any more. The 16 stays, a legal order. A task that never
  waits and never ends still keeps the thread; that needs interruption, plan row 9.4.9w.

## 7. Trust: no switch while a declaration is checked

The scheduler is untrusted. The kernel's session is one per context, "never one inside another's step" (`session.fs`). A switch in the middle of a check could let another task's `addDecl` overwrite `kd` and `ks`, and an acceptance be
booked for the wrong declaration. Today nothing excludes that either: a wait inside a check would run other tasks on top of it. So the design makes it stricter than now.

1. **Where waits belong.** `toKernelEnv`, the one call that waits by design, runs before the check begins (`add-decl.fs` 750, `ask.fs` 297), its arguments on the task's own stack. Inside, the bridge calls only pure Lean functions
   (`Kernel.Environment.find?` and `add`, `Expr` and `Level` builders) and `toKernelEnv` of the file's imports, a finished task (were it not, rule 3 stops the run).
2. **The pin.** `unswitched ( i*x xt -- j*x )` runs xt with the context's `pinned` cell true and gives the old value back, after a THROW too. It goes around the whole of `guarded` (every `addDecl`, from the first write to `kd` to the
   last read), `answered` from `aq-start` on, and `verdict-now`.
3. **The refusal.** `suspend` tests `pinned` before it touches anything, also in the nested way of 0.7.3, and is an internal panic: status 5, "nothing of the file counts". While Forth compiles (`state`) likewise.
4. **A second lock, independent of the pin.** `area-go` itself counts switches, `run-task` counts tasks (`task-runs`, exists). The three pinned words compare both counts and the current task before and after; a difference is the same
   fault, on 0.7.3 too. It catches a path that forgot the pin.
5. **Between two checks** another task may add declarations. That is so today, and in Lean: each call brings its own environment, the session checks a declaration over the constants visible in that one, and a name clash between
   environments is refused, not accepted. A file with a `module` header is judged by its second check, after the last task has ended.

- **How a test sees it broken.** *Runtime:* in `unswitched`, a wait for a queued task, for a promise and a 16th look: the first two THROW, no task has run, no waiter is left, `pinned` is back; the look only reads.
- *Bridge:* `ks-over!`'s find hook replaced by a word that waits for a queued task which itself adds a declaration: status 5, nothing booked for either. The same through a question. With the pin taken out by hand the count must still
  stop it.
- *Planted faults:* each of the three pins removed; `suspend` without its test; `pinned` not restored after a THROW; the count not compared; `handler` not saved.
- *Order:* the corpus once more with a test-only scheduler that takes the newest queued task first: verdicts, axioms and `--compare` the same.
- *Evidence so far* (M): `proto2` has the pin around `addDecl`'s check only. On `chain`, `two` and `shake` (`*-p2.out`) it never fired: no check there waited. The big file ran with `proto`, without the pin; the questions, the re-check
  and the count are not prototyped.

## 8. Slices

| | Contents | Forth lines (E, code) | Ends with |
|---|---|---|---|
| **S1** | `lib/area.fs` 60; `suspend`, the waiters, the loop, the limit in `tasks.fs` 75, less 20 removed; pin and count 20; `elab.fs`'s texts and status 3: 10 | **about 165** new; tests 220 | `WithSeminorms.lean` at `--compare` status 0; `chain`, `shake`, `two` at 0, `self` at 2; the elab corpus and its module files unchanged |
| **S2** | looks put aside; a lock held by a waiting task (`sync.fs`) and a closed term being computed are waited for; `area-trim`; 1,000 waiters | **about 45**; tests 120 | the review's probes and `Tasks.lean` equal to pinned Lean; `RUNTIME.md`'s two approximations gone |

- The row's "with the look patience removed" cannot hold on one thread: a loop that only looks must let others run at some look. Proposed: "no look can cause a deadlock".
- Afterwards, only if measured to be worth it: drop the preference for woken tasks (4 fields, about 20 lines) for Lean's plain queue order. With the prototype `chain.lean` gives the same report in that order (M, `chain-p2fifo.out`).
- Tests: `tests/lib/area.fs` (switch, THROW and nested CATCH on two areas, every overflow, refusal of an area, trim), `tests/rt/tasks.fs` (order, streams, heartbeats, current task, THROW to the newest waiter, limit, a waiter left at
  the end), the four small files in the elab corpus. About 14 planted faults. Documents with S1: ELAB.md (the deadlock paragraph), RUNTIME.md, the library lists. Independent Forth review, with section 7 as its first question.

## 9. Risks

1. **Gforth's internals.** `gforth_create_thread`, `save-task` and `throw-entry` are marked experimental or internal. Gforth is pinned at 1.0.0; `areas?` tests for all of them when it loads, and without them the old way stays. A new
   Gforth needs `tests/lib/area.fs` first.
2. **A record in use across a wait that nobody thought of.** S1 lists every context record and says why no wait falls inside (section 4's table is the start); the newest-first order test is there to find one that was missed.
3. **Measured on one large file** and the small ones. The corpus and the survey's 100 files have not been run with the prototype.
