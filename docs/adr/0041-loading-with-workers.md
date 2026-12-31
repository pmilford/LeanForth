# ADR 0041: module files loaded by several threads

Approval status: proposed 2026-12-30, **accepted** 2026-12-31 with the owner's yes to the merge of batch seven, four threads without a switch named in the question ([OWNER_DECISIONS](../project/OWNER_DECISIONS.md), section "Batch seven: loading with four threads, all of `Init`, the check of the texts, Gforth 1.0.0 out (2026-12-31)"). Built on branch `tr-load`. It changes how the checker's input is read, so it had a trust review of its own ([done](../development/forth-reviews/2026-12-31-load-trust.md)).

## For the owner, in plain words
Before any proof is looked at, a run reads the module files behind the file's imports: 54,880 files, 7.7 GB, for `import Mathlib`. Each is read into our memory, hashed when the run needs its SHA-256, and every object in it is looked at. That is 10 to 19 of the 17 to 33 seconds of such a run, and it was done by one processor. Now up to four do it at once. Nothing is taken over from an earlier run and nothing is skipped, so it serves `--final` too. The processor time does not fall; the wait does.

## Decision
1. **Who.** The threads of LeanForth's job pool (`src/lib/task.fs`, ADR 0009), which `check --jobs` uses. One job is one module with all its parts, because a part may point into the earlier parts of its own module and nowhere else.
2. **When.** After the header is read and before the imports are made, so before any code of the file or of an import runs. The pool is stopped before the first copy of the process is made (`copies.fs` demands that no other thread runs) and before Lean's own loop begins.
3. **Which files.** The first process walks the imports by the rules of Lean's `importModulesCore` and asks Lean's own `findOLean` for each path.
4. **What a worker does.** The words of `region.fs` that a run without workers uses: read, header, hash, walk. It makes no Lean object and reports no error.
5. **Handing over.** Lean's loop runs as before and asks for one file after the other. If the file lies ready, and the parts that Lean gives with it are the very ones it was walked with, it gets that; its name and its SHA-256 are told to the lists of `--kept` and `--final` at that moment, so in Lean's order.
6. **Everything else as today.** A file that the reader refuses in a worker, or for which there is no memory there, that was not foreseen, or that has no hash though one is wanted, is read by Lean's loop itself, with today's messages in today's order.
7. **What is left over** is let go when the imports are made, before the file's own code runs.
8. **How many.** `--loaders N`, 0 for none, else `LEANFORTH_LOADERS`, else 4, and never more than the machine has processors. None with one processor, on Gforth 0.7.3, where LeanForth cannot hold Ctrl-C (point 9: any processor but x86-64), and where Linux gives no SHA-256 of its own though hashes are wanted. `build` has no such option: its files import only what it keeps in memory. With `--all LIST --separate` each file's process is given the option.
9. **Ctrl-C.** A THROW out of `pthread_cond_wait` leaves the condition variable unusable, and the run then waited for ever (6 of 6 tries; `check --jobs` too). So the job pool (`src/lib/task.fs`) does each start, submission, wait and stop whole and lets Ctrl-C THROW after it, for all its users. The loading does each of its rounds whole in the same way, since a THROW between two steps would lose a job or a path, and hears Ctrl-C after each. So does `check --jobs` with a job and its record (`src/kernel/env-schedule.fs`), and its clean-up stops the pool, so that no worker lives when the program ends. Where Ctrl-C cannot be held (any processor but x86-64) no command uses the pool. Not repaired, and older than this change (plan 9.4.9zzzw): a Ctrl-C inside the C library's `malloc` can leave it half done, and after a load with threads the next ALLOCATE may then wait for ever (2 in 6,300 strikes in a test); and at about 1 s of a run a Ctrl-C is sometimes not heard. Requests to end (SIGTERM, SIGHUP, Ctrl-\) are not held: at them Gforth ends the program at once. The workers never get Ctrl-C (Gforth blocks it in them). The price: with `check --jobs` a Ctrl-C is heard only when the jobs under way are over.
10. **Copies afterwards.** The system counts a thread for a moment after `pthread_join` has returned (10 of 2,000 pools), and a copy is made only when no other thread is counted, so `copies.fs` asks again for up to a second.

## What a verdict rests on
| Danger | Why it does not happen | Shown by |
|---|---|---|
| Two threads use one variable | each job has a context of its own; what words share is only read | the job is run with the whole dictionary closed to writing (`mprotect`): one write by a worker ends it (`tests/bridge/load-closed.fs`, on the files tried there; the memory from `ALLOCATE` is not closed: the trust review compared it before and after) |
| A result is read before it is whole | it is read after `job-wait`, which goes through the pool's lock | planted fault |
| A file that failed counts as read | only a job that ended without a THROW gives its files | damaged files, with and without workers |
| A fault that no file explains (a memory fault, a stack out of balance) is lost with the file | only the reader's own refusals and want of memory are passed over; any other THROW of a worker ends the run with status 5, "internal fault", as with 0 workers | a bad write in a worker; planted faults |
| Other bytes than those hashed | the hash is made of the buffer that is then walked and used; the disk is not looked at again | a file changed during the loading |
| A hash that is missing | then the file is not taken, but read again | planted fault |
| A part walked with other parts before it | the buffers are compared when Lean asks | planted fault |

## Rejected
- *Copies of the process with shared memory:* the memory would have to be closed to the file's code, and its addresses would have to be the same in all.
- *Mapping the files* ([ADR 0038](0038-mapped-module-files.md)) *and going by an earlier run's look* ([ADR 0039](0039-checked-module-files.md)).
