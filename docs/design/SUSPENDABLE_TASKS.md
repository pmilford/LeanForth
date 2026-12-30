# Suspendable tasks: a waiting task gives the one thread back

Status (2026-12-23): **designed, reviewed twice (go for S1)** (plan row 9.4.9a); slices S0 and S1 written and reviewed 2026-12-23. Source references are to 6e2a41377. **M** measured (the output file is named; they are in
`.claude/work/tasks/` of the main checkout), **R** read in the source, **E** estimated. Times are rough. Prototypes: `proto`, `proto2` there.

## 1. For the owner, in plain words

Lean runs a file's proofs as separate tasks on several threads. We run them on one thread, and a task that has to wait starts the next one *on top of itself*, like a word that calls another. The lower one can go on only when all above it
have ended. In `WithSeminorms.lean` the upper task needs a result of the lower one: neither moves, and we stop with status 2. Lean has no such stop. The cure is the classic Forth one: a waiting task keeps its own stacks and we switch to
another task, as PAUSE does. A prototype of about 70 lines does this, and with it the file ends with status 0, every constant equal to Lean's. The kernel's verdicts must not depend on it: while a declaration is being checked no other task
runs at all, with or without a switch; if one does, the whole run counts for nothing (section 7). Tasks still take turns; nothing runs in parallel, nothing gets faster.
**Recommendation:** build it in three slices, about 310 lines of Forth (E): S0 the locks around the kernel, useful today, S1 the stacks, ending with that file at status 0, S2 the rest. No question for you now. On Gforth 0.7.3 the stop
stays: no guarded stacks.

## 2. The deadlock, shown

The cause is the one the plan row names. The trace of the file (M, `ws1.out`: 17,192 tasks made, 9,853 run, 3 waits inside each other):

| Level | Who waits | For what |
|---|---|---|
| 0 | the main program | a task that has finished by now; it cannot see that, being at the bottom |
| 1 | task 9720, a theorem's proof (made by `elabMutualDef.elabAsync`) | also finished by now; it could go on, but task 9770 stands on it |
| 2 | task 9770, a later theorem's proof, made the same way | task 9752, "the kernel's environment after the declarations before", behind task 9731 |

- Lean's `Environment` has a field `checked`, a task: the kernel's environment once every earlier declaration is checked. Each declaration adds a link to that chain (R, `Environment.lean` 574, 659, 936). A proof by `decide +kernel` switches
  `Elab.async` off for its helper lemma (R, `Decide.lean` 129), so its `addDecl` waits for the chain at once, in the proof's task.
- So a later proof waits for all earlier ones. If it runs on top of an earlier one, that is a deadlock. In the small file `chain.lean` the whole chain was printed (M, `chain-t2.out`): the later proof waits for 6321, that for 6300, 6291,
  6290 and 6283, and that for a promise made in the `elabAsync` of the earlier theorem, which only the earlier proof, lying below, resolves. In the big file only the first two links were printed; that they end at 9720 is a conclusion (the
  queues were empty and 9720 was the only other task begun).
- A wait prefers tasks whose own wait is over ("woken") to new ones, which avoids most such cases. After 256 in a row (`woken-most`) a new one gets a turn; here it went to task 9770.

Small files for the tests (`lean/` of the work folder); pinned Lean ends with status 0 on the first three (M, `lean-pinned.out`):

| File | What | Today | Prototype |
|---|---|---|---|
| `chain.lean` | 120 theorems by `rfl`, then two by `decide +kernel` | status 2 (M, `chain.out`) | status 0, 122 accepted (M, `chain-p.out`, `chain-p2.out`) |
| `shake.lean` | two `IO.asTask`s, each waiting for a promise the other resolves in turn; 10 lines | status 2, also with the bound lifted (M, `shake-inf.out`) | status 0 (M, `shake-p2.out`) |
| `two.lean` | three theorems by `decide +kernel` | status 0 since 2026-12-22 (M, `two-head.out`) | the same bytes (M, `two-p2.out`) |
| `self.lean` | a real deadlock: a task waits for a promise resolved only after that task | status 2 (M, `self.out`) | status 2 (M, `pself.out`); Lean hangs, stopped after 20 s |

The prototype on `WithSeminorms.lean` with `--compare` (M, `pws.out`, `pws.time`): **status 0**, 134 declarations and 53 helpers accepted, 0 refused, 187 constants equal to Lean's and none different or missing; 9 min 30 s, 433 CPU s, 3.9
GB. 111 waits were put aside, at most 4 at once, on 4 extra stacks; 16 times a waiter went on while a newer one still waited, which is what today's scheme cannot do.

## 3. Smaller ways looked at

| Way | Verdict |
|---|---|
| Lift the bound `woken-most` (one line) | With it this file no longer deadlocked: both checks ran to their end over as many constants as with the prototype (M, `wsinf2.out`). That run is **void** as a proof of status 0 (the seed files were overwritten meanwhile; status 5 before the comparison) and was not repeated. Not a solution. `shake.lean` still deadlocks with it (M): there the upper waiter needs the lower one itself, whatever runs first. The bound is there for chains that end only when a new task has run (`tests/rt/tasks.fs` 283-303): without it such a file runs for ever instead of stopping with a message. A larger number is a legal order, but tuned to files. |
| Run the awaited task first | Done today (`demand`). It does not help: the awaited task has already begun, lower on the stack. |
| A stack only for waits on promises | The same switch is needed, and the waits seen here are `Task.get`s inside tasks. Nothing is saved. |
| `Elab.async=false` | A user can set it today ([ELAB.md](../user/ELAB.md)). It is not Lean's default for `lean FILE`, so it may not be ours; a file's own tasks still deadlock. Not tried on this file. |
| Gforth threads, one running at a time | `newtask4` opens a pipe for each task (R, `pthread.fs` 252), and every switch goes through the system. More to go wrong, no gain. |
| Copy a waiter's stacks to the heap and back | Would work on 0.7.3 too, and copying is cheap (111 switches of at most 290 KB: 32 MB in all). But a task's bottom frame returns into the waiter below it, so it needs the same boundary between tasks and the same loop: about the same size, without guard pages. The fallback if Gforth's areas give trouble. |

## 4. The design

A **waiter keeps the stacks it is on**. The scheduler's loop goes on on another set of stacks (an *area*), runs tasks there, and switches back as soon as a waiter's condition holds. An area is taken only when somebody waits, so there are as
many as tasks waiting at once plus one (M: 4 for 11,071 tasks run), not one per task.

**Library, new `src/lib/area.fs`** (general; first caller `rt/tasks.fs`; no library word does it: `lib/task.fs` makes threads and jobs that run to the end):

| Word | Does |
|---|---|
| `areas? ( -- flag )` | the host has guarded areas: each experimental word it uses is tested (Gforth 1.0) |
| `area-new ( xt u-data u-return u-float u-locals -- area ior )` | stacks with guard pages by `gforth_create_thread`, no thread, no pipe; the number buffer and the start values that `newtask4` and `thread-init` give; xt runs at the first switch and never returns |
| `area-go`, `area-lend ( area -- )` | `area-lend` gives an idle area the running one's context, owner, BASE and output, before new work goes to it. `area-go` is the switch: `handler`, rp, fp, lp and sp saved, `up!`, the other's restored. Not counted here (that would be module state): one word of `tasks.fs`, used by `suspend` and by the loop, calls it and counts, and a test asks that `src/` has no second call |
| `area-self ( -- area )`, `area-trim ( area -- )` | the one running; not made: giving an idle one's pages back needs `madvise`, which the host has only in a C library |

**Runtime, `src/rt/tasks.fs`.** One word replaces the three waiting loops: `suspend ( x test demand -- )` waits until `test ( x -- flag )` holds, working toward `demand ( x -- t|0 )`. It tests `pinned` first, before it saves anything: else
it could go on with an older waiter that is ready, inside a check and without a task leaving its queue. `work`, `demand`, `run-worker` and the queues stay. The waiters are a list linked through their records, newest first (no library word
gives the newest of several). Where `areas?` is false, `suspend` is today's loop.

| State | Where it is | At a switch |
|---|---|---|
| data, return, float, locals stacks | the area | the four pointers saved; compiled Lean code keeps its variables on the locals stack |
| sp0, rp0, fp0, lp0, backtrace, `tmp$[]`, number buffer | Gforth's user area, one per area | move with `up!`; the engine needs the first four to name an overflow |
| `lf-context`, `lf-owner`, BASE, output | the user area too, a **copy from when the area was made** (M, `review/b.fs`: a reused area works in the wrong context) | each area keeps its own; the scheduler calls `area-lend` before it starts new work in an idle area. Not copied at every switch, as first planned: an older waiter may go on while a newer one waits, and would get the newer one's BASE or output (M, `review-s1a/probe/lifo.fs`) |
| the THROW frame (`handler`) | the engine, **not** the user area (M, `t11.out`) | saved by hand; else a THROW lands in another task's CATCH. Beside it `first-throw` decides only about a backtrace and `wraphandler` serves callbacks from C, which we have none of: not carried |
| current task, heartbeat count, streams, `woken-run` | the runtime's context record | saved in the waiter's record and given back |
| queues, counts, waiters, idle areas | the same record | shared by a context's tasks on purpose |
| `el` | context record | in use for the whole run, by the main program only |
| `kd` `ks` `aq` `cl` `bx` `ib` `lx` `rb` `cp` `apart` `ks-over` `exported-view` `rv` `meant` `mp` `st` `mx` `bare` `alike` | the bridge's context records | not saved: used in a pinned check, or with no wait while in use (R, each entry read) |
| `co` (with `lx`, in `mk-cases-on`), `program` and its emitter, `missing-last`, `io-state`, `exception`, the apply frame, `tm` | context records | not saved: only pure Lean functions, or no Lean code, run while they are in use; `tm` is time only |

- **THROW** stays inside its area. One that no CATCH of the task takes goes to the newest waiter, as today: the `finally`s run, newest first, down to the main program. Ctrl-C (THROW -28) should go the same way (M, `tests/rt/test_waits.py`).
- **Objects half done:** a thunk being computed has neither closure nor value; a second task that forces it waits for the value, and so does one that wants a reference that `ST.Ref.take` emptied (`fill-wait`, `io.fs`). A closed term is at worst computed twice, with the same value. **Counts and frees:** a free can resolve a promise and run its `sync` dependent, which may wait (M, `review/a.fs`). The free's work list is on the stack, so it bears a switch, as it bears a nested run today.
- **Gforth 0.7.3** keeps today's way: the switch works there (M, `probe/p073.out`), but there are no guard pages, and a dictionary pointer per task sends code compiled at first use to the wrong place (R, `tasker.fs`). It gets S0's locks.

## 5. Stack sizes and the life of an area

- **As large as the main program's**: 64 MB data, 128 MB return, 64 MB locals, 1 MB float: addresses, not memory. A smaller size could make the kernel refuse in a task what it accepts in the main program ("recursed too deep").
- **Cost** (M, `probe/t8.out`, `t9.out`): 10 ns a switch; 0.15 ms for a new area and about 40 KB (20 of stack, 19 of page tables); 4,000 areas reserve 1.05 TB of addresses and take 99 MB of memory (M, the review of the bound). `WithSeminorms.lean` used at most 1.4 MB (M, `pws.out`).
- **Limit:** 4,000 waiters (a judgment; an area takes 10 of the 65,530 mappings of Linux's older default, and `WithSeminorms.lean` by itself has under 200, M). `area-new` looks at its guard pages, as the engine does not say that Linux refused one. Beyond it, or when the system refuses an area, a message and **status 3**, no switch made.
- **Overflow** is a THROW with the main stacks' codes: -5 return, -3 data, -2058 locals, -44 float, -4 underflow (M, `t8.out`; the first four on the main stacks in `t7.out`).
- **Never unmapped.** Idle areas are kept for reuse, newest first, until the process ends: the engine adds a signal stack whose size depends on the processor, and no Forth word tells the length. Most they can hold: 4,000 areas, so 1.05 TB of
  addresses; of memory each one's deepest use so far (about 40 KB if hardly used, 257 MB if its stacks were once full). A context's teardown leaves its areas (only tests do that).
- **Waiters left over.** When the main program throws, or ends first, the others are dropped: nothing of them runs, their areas and what they held stay until the process ends; the slots they had written are whole, as each was written under
  one pin. `finalize-task-manager` returns only when the queue is empty *and no waiter is left*; one that can never go on is a deadlock, status 2 (Lean's own finalizer would hang). `recheck` refuses to begin while a waiter remains: status
  5, as `finalize-task-manager` has just promised that there is none.

## 6. Order: who goes next

**The rule.** One task runs until it waits, looks for the 16th time, gives back what another waits for, or ends. Then the loop chooses (`loop-turn` in `tasks.fs`):

1. *The newest waiter whose wait is over.* It is nearest to what the others wait for, and stacks are freed soonest.
2. *Else a task for the newest waiter:* the one it waits for, as far as it has not begun; else, inside a task, a woken one (its own wait is over); else the queue's first.
3. *Else* one who only looks goes on, as his look needs no answer; and with none of those it is a real deadlock: a message, status 2, where Lean would wait for ever.

**The exceptions**, each for a file that else never ended or was stopped:

- *Every 256th choice* that passes over the queue's first goes to the oldest waiter whose wait is over, and the next to the queue's first; then the count begins again (`passed-most`). Else two tasks that wake each other, or one that starts a task and
  waits for it again and again, keep all others waiting (M, `review/c.fs`, `review/d.fs`: a third ran after 1,999 of 2,000 rounds). With 1,024, as first written, a chain of tasks that each wait met the limit on waits first.
- *From 2,000 waits on* no woken task goes before the queue's first (`woken-first?`): several chains need several of its turns before the limit of 4,000.
- *Of several who wait for one lock or reference the oldest goes first*, not the newest (`its-oldest`): else two who take it by turns keep it from a third. Only one who could go on counts: a reader may pass a writer who still has to wait.
- *Who gives a lock or a reference back goes to the end of that line* (`steps-aside`), if someone in it could go on: no other task runs between giving and taking again, so he would have it for ever. To wait only until anything went on is not enough: a third
  task's turn would do for that. He wants nothing but his turn, so his wait is always over, and when the others have had theirs he goes on.
- *One who gave it back before him is in the line too* (`taker?`): the other may ask through the lock, again and again, for what that one writes next.
- *A looker* is put aside until something else went on (`went-on?`), so a task that his looks began may wait for him.
- *Nobody is put aside* for a lock or a look while a declaration is checked, while Forth compiles, or at 4,000 waits (`may-switch?`): it is a courtesy, and there it would stop the run. A wait that is needed is refused there (section 7).

What the rule does not reach: a task that neither waits, looks nor gives back keeps the thread (9.4.9w), also a loop that only reads a reference. A further order in which a file only waits longer than in Lean is a plan row.

- **An endless handshake** runs for ever, as in Lean, where today it stops; the main program still ends if a queued task or a ready waiter can make what it waits for. After a million resumptions since a task last began, one line on
  standard error says that tasks only wake each other. ELAB.md names the case.
- **Bytes:** the report lists declarations in the order they were accepted, and that can change for a file that passes today when an older waiter is ready first. The proof is the elab corpus on S1's own code, each difference explained.
- **What Lean promises** (R, `object.cpp` 1020-1042): higher priority starts first, and a waiting pool task makes room for one more worker. Every order above is one its threads could take.

## 7. Trust: no other task runs while the kernel is at work

The kernel's session is one per context, "never one inside another's step" (`session.fs`). Another task's `addDecl` in the middle of a check would overwrite `kd` and `ks`. Nothing excludes that **today** either: no switch is needed for it.
Three doors: a wait, which runs tasks on top of itself; the 16th look; and a `sync` dependent, run at once by whoever finishes or merely *frees* a promise (M, `review/a.fs`). So these locks are slice S0, before any area.

1. **The pin.** `unswitched ( i*x xt -- j*x )` runs xt with the context's `pinned` cell true and gives the old value back, after a THROW too. It goes around every entry of the bridge into the kernel: the whole of `guarded` (every
   `addDecl`), a question from `aq-start` on, and **the whole of `recheck`**, whose session and imports' checks decide a `module` file's verdicts too. `toKernelEnv`, the one call meant to wait, precedes it.
2. **While pinned nothing runs.** A wait for an unfinished task is refused before a task leaves its queue: an internal panic. A look only reads. A `sync` task is queued at the highest level instead of run; a known difference: in Lean that
   task has run when `addDecl` returns, here it runs at the next wait, which file code could see by asking or by the task's effect.
3. **The count, independent of the pin.** `unswitched` compares the number of tasks run (from S1 also of switches) and the current task before and after. As nothing runs in a pin, a difference is a pure alarm.
4. **The fault sticks.** Some CATCHes swallow a THROW: `answer-read` in a question (the file then goes on), the kernel's own guard. So a refusal and a wrong count set a cell of the context that nothing clears, and the report and `.stop`
   test it before they print a verdict: status 5, "nothing of the file counts", whoever caught the THROW.
5. **Between two checks** another task may add declarations, today and in Lean: each call brings its own environment, the session checks over the constants visible in that one, and a name clash is refused. A `module` file is judged by its
   second check, after the last task and waiter.
6. S1 also refuses a switch while Forth compiles (`state`), with the sticky cell, as `emit.fs` turns a THROW into "does not compile".
- **How a test sees it broken.** Every test asks that *no task ran* (`task-runs`, the task still queued) and only then for the status; else the count hides a missing pin. *Runtime:* a wait, a wait for any of several, 16 looks, a resolved
  and a freed promise with a `sync` dependent. *Bridge:* a wait planted in a Lean function that each entry calls (for `recheck` a hook of its own, as it sets `ks-over!`'s itself).
- *Planted faults:* the pin missing at each entry; each of the three tests of point 2; `pinned` not given back after a THROW; the count not compared; the cell not set, not tested. In S1: `suspend`'s test of `pinned` missing (an older waiter
  ready, no task queued, a wait in a pin), `handler`, the context or BASE not lent, the bound, a waiter left over.
- *Order:* the corpus once more with a test-only scheduler that takes the newest queued task first: verdicts, axioms and `--compare` the same (S1).

## 8. Slices

| | Contents | Forth lines (E, code) | Ends with |
|---|---|---|---|
| **S0** | section 7, points 1 to 4: pin, the three doors, count, sticky cell | **about 40**; tests 120 | no task's code can run inside a check; the elab corpus byte for byte as before; mergeable without S1 |
| **S1** | two commits, each with its Forth review: (1) `lib/area.fs` 80; (2) `suspend`, waiters, loop, bound, limit, idle areas in `tasks.fs` 130, less 20 removed; `elab.fs`'s texts, status 3 and `recheck`'s refusal 15 | **about 205 to 225**; tests 300 | `WithSeminorms.lean` at `--compare` status 0; `chain`, `shake`, `two` at 0, `self` at 2; the corpus's verdicts unchanged |
| **S2** (written 2026-12-23) | looks put aside; waits for a lock held by a waiting task, for a reference taken by `ST.Ref.take`, for the recursive mutex (it let two tasks in) and, not planned but of the same kind, `Condvar.wait`; who gives a lock or a reference back steps aside for one who waits for it (its review). **Left out:** the wait for a closed term (inside a kernel check it would be refused, status 5; computing it twice gives the same value) and `area-trim` (`madvise` is only in a C library, a new dependency at run time) | **about 60**; tests 150 | the review's probes and `Tasks.lean` equal to pinned Lean; `RUNTIME.md` lists the 16 looks as one legal order of tasks |

- Tests of S1: `tests/lib/area.fs` (switch, THROW and nested CATCH, every overflow, refusal, reuse, two contexts, another BASE), `tests/rt/tasks.fs` (order, streams, heartbeats, THROW to the newest waiter, limit, the bound's two cases, a
  waiter left), the four small files in the corpus. Documents with S1: ELAB.md, RUNTIME.md, the library lists.

## 9. Risks

1. **Gforth's internals** are marked experimental. Gforth is pinned (1.0.2; the words are the same in 1.0.0); without one of the words the old way stays.
2. **State changed and put back in last-in-first-out order** breaks, because a lower waiter may go on before an upper one. Section 4's table lists every record of today; a new one must be added. The newest-first test looks for a missed one.
3. **Measured on one large file** and small ones, with prototypes that lack the locks of section 7 or have one pin.
