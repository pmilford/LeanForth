# Trust review: module files loaded by several threads (tr-load at 5f19f6acd, base af66a9d73), 2026-12-30

**Verdict: FIX FIRST.** No run was found in which the threaded load accepts, or reports otherwise, what the load with 0 workers refuses.
One thing stands against a GO: a fault inside a worker is dropped without a word (finding 1). The repair is a few lines.
Findings: high 0, medium 1, low 5. Reviewed is the commit only. The worktree has uncommitted changes in 23 files (Ctrl-C, pool settings,
`build --loaders`), seen in passing and **not reviewed**: they need a look of their own when committed, above all `interrupts` and `loading`.

## Findings

### 1. Medium: a crash or an unforeseen THROW in a worker is lost, and the run says `accepted`
`src/rt/region-ahead.fs:75-76` (`catch ... if drop rd discard false`) and `src/bridge/load-ahead.fs:165-166` (`job-wait if ahead-refused exit`)
treat every code alike: a damaged file, no memory, but also a memory fault (-9), a stack overflow, an unbalanced stack.
- *Run:* private copy, a write to address 8 planted at the end of each worker's read. `elab --loaders 4 --no-kept` and `--final`: status 0,
  `t: accepted`, nothing said (only `--times` lacks its line "read by workers"). The same write planted in `read-parts` with `--loaders 0`:
  "internal fault; nothing of the file counts", status 5.
- The file itself is never taken for good: Lean's loop reads it again. But a -9 in a worker alone is the one sign that two threads did
  disturb each other, or that the heap is damaged, and the run goes on in that same heap to a verdict.
- *Repair:* pass over in silence only what the reader itself says (`ours?` of region.fs) and `rt-internal-panic` (no memory). Any other code
  goes on out of the job, and `load-over` throws it, so the run ends with status 5 as with 0 workers. A test and a planted fault for it.
  (The test in load-ahead.fs in which `ir-read` throws -77 expects the silence and has to change.)
  *Answer (tr-load, 2026-12-31):* `ahead-passed` (region-ahead.fs), used in the job and by `load-over`: refusals and want of memory pass, any other code is thrown. Tests: a bad write, -77 and a wrong stack in a job, a bad write in the reading; faults `ahead-fault-silent`, `ahead-panic-ends`, `load-fault-unheard`.

### 2. Low: `regions-only-kept` before `made-elsewhere` is untested
`src/rt/region.fs:514-516`. The checking copies of a list may read only what was kept; files that lie ready are asked for after that lock.
With the two lines exchanged `tests/rt/region.fs` still passes. The order in the code is right. Wanted: one test (kept only, a word that
offers a region, the answer is still the refusal) and the planted fault.
  *Answer (tr-load, 2026-12-31):* tests/rt/region.fs, fault `region-asked-before-lock`.

### 3. Low: `build --loaders N` is offered and refused
Help, usage and `docs/user/BUILD.md:60` name it; `src/cli/build.fs:71-84` does not take it. Run: `build --loaders 4 --source S -o D Two`:
usage error; without it the two modules are built. By reading, it would also do nothing there: a built module's imports are in memory
already. (Seen as being repaired in the uncommitted changes.)
  *Answer (tr-load, 2026-12-31):* the option is taken out of `build`.

### 4. Low: planted faults were deleted whose code still exists
By a comparison of the two lists: `tr5a-mpz-limbs-unchecked` and `region-tells-changed-bytes` (region.fs), `kept-short-is-damage`,
`kept-old-format`, `kept-store-no-limit` (kept-store.fs), `list-kept-unsaid` (elab-all.fs), `write-throw-leaves-partials` (elab-output.fs).
Their text had changed for the mapping, so they went with it. I planted all seven again in today's text: **the tests find each one**, so no
protection is lost today, only its record. Put them back. (`elab-limit-still-counted` also went; another fault covers its line.)
  *Answer (tr-load, 2026-12-31):* the seven are back in tr-load.toml with today's text.

### 5. Low: ADR 0041 names a planted fault that is not there
Row "a result is read before it is whole ... planted fault": none in `tr-load.toml` does that. I planted it (`job-wait` left out in
`load-over`): load-ahead.fs finds it at once. Add it, or change the row.
  *Answer (tr-load, 2026-12-31):* added: `load-before-wait`.

### 6. Low: `load-closed.fs` proves less than its first lines say
It closes the dictionary up to HERE: not PAD and the number buffers above it, not the heap, and it tries no big number, no bad string and not
sha256.fs. I closed and compared all of that (below) and **the claim holds**; the test should take over the first (close to
`usable-dictionary-end`) and a module with a big number.
Also untested, and costing time only: a wrong `pa-first` for the `.ir` files, `hashes-quick?` always true, Ctrl-C unheard inside
load-ahead.fs (the author's Ctrl-C test is in elab_loaders.py).
  *Answer (tr-load, 2026-12-31):* load-closed.fs closes up to `usable-dictionary-end`, tries PAD and a module with a big number, and says that ALLOCATEd memory is not closed. `pa-first`, the slow hash and Ctrl-C have tests and faults (see the Forth review, M4).

## The four questions
**1. Bad files, lost failures.** The worker runs `read-parts`, the same word as the one-thread load, on a buffer that nobody else has; the hash
is made of that buffer before a pointer in it is changed, and it is the buffer handed over. No check is left out. A failure is never taken for
success; it can be lost (finding 1).
- *15,000 random damages as Forth on gforth-fast and 6,000 as machine code* (1 to 3 cells changed, or cut, in one of Q's five files; then all
  files of Q and of P, which it imports, read as Lean reads them, with 0 and with 2 workers; error text, root and every byte compared, with
  addresses made relative): **0 differences**. The harness sees faults: a walk's refusal ignored, and the range checks left out for workers
  only, both gave differences within 300 rounds.
- *`bin/leanforth elab`, 0 against 4 workers, 22 pairs of runs:* an import's name with NUL, 0xFF, `/`, `.`, a line feed, a wrong length; a
  module that imports itself (status 5 both ways); two bad files at once (the same one is named first); `.private`, `.server`, `.ir` missing;
  parts of another module in the place of Q's: same status, same text; some also with `--kept` and `--final`.
- *Stacks:* data, return and locals' stack overflowed in a worker with the small stacks: each a THROW, the pool goes on, nothing ready.
- *Descriptors:* `ulimit -n` 24, 26, 28: the same as with 0 workers.

**2. Shared state.** With the whole dictionary closed (PAD too) and the heap compared before and after a job, over whole files, `Init.Prelude`,
damaged big numbers and strings, a missing file, and sha256.fs in place of the system's hash: the worker wrote to its own record alone.
As machine code the same, but for sha256.fs, which could not be exchanged there. *Order of writes (by reading):* a job is given and its result
taken under the pool's lock, on both sides; nothing is read before `job-wait`. So it holds for ARM64 too, as far as this file goes; the
system call numbers are those of x86-64, as before.

**3. Timing.** No dependence found. Lean's own loop alone reports, in its order. `--all` over whole files with `--no-kept`, `--kept`, `--final`; with a file
cut short (`--no-kept`, `--kept`) and a missing `.ir` (`--no-kept`): the same with 0 and 4. `warm`: the same five answers, a module file exchanged between two attempts among them
(`imports-changed`, status 3).
*A.olean exchanged all the time, by rename and in place, `--final --rested-on`:* 8 runs with 4 workers, 4 with 0. In each the verdict is that
of the file whose SHA-256 is in the list (accepted with A1, refused with A2); no list has a sum of neither.
What lies ready is let go when Lean marks the environment, before an import's initialisers; a copy that checks cannot reach it.

**4. The deletions.** No option, variable or word is left that maps a file or goes by a list (searched for all their names in src, schemas,
scripts, bin). What went with them watched mapped files only. The store of kept proofs is back at format 3; a file of format 4, or of
another LeanForth, is not used (by reading; the tests have both). Faults: finding 4.

## Not checked
- The author's recorded runs were not repeated; nothing was run over `import Mathlib`, only over Init and small modules.
- Ctrl-C and little memory (`ulimit -v`): read, and the author's tests read, not run. A refused thread by a real `ulimit -u`: tried, but the
  start script could not start either; only the author's `spawn-limit!` shows it.
- ARM64: by reading only. Gforth 0.7.3 not run. `check --olean` not run.
- No thread-race tool (helgrind) was used: that workers do not disturb each other inside Gforth's engine or glibc rests on the runs above.
- Lean 4.35.0 itself was not run beside these cases; the comparison is with the load with 0 workers.

## Files
All in `.claude/work/speed/review-load-trust/`: `new/` (the commit; its src is as committed again) with my tests `tests/bridge/rv-fuzz.fs`,
`rv-closed.fs`, `rv-stack.fs`; `att/` with `run1.py`, `run2.py`, `run3.py`, `plant.py` and their logs.

## Second look: 5f19f6acd..96efa0650, 2026-12-31

**Verdict: GO.** Findings 1 to 6 are closed. New: 2 low, neither can give a wrong verdict. Reviewed is the commit 96efa0650. The worktree has
uncommitted changes again (seen: Makefile, ADR 0041, PROJECT_PROGRESS.md, `env-schedule.fs`, `process.fs`; I listed five names only): **not reviewed**.

### The first findings
1. **Closed.** The write to address 8 planted again in each worker's read: `elab --loaders 4` with `--no-kept`, `--kept`, `--final`, `--all`: status 5,
   "internal fault", no `accepted`. Faults `ahead-fault-silent`, `ahead-panic-ends`, `load-fault-unheard`: planted, found.
2. **Closed.** `region-asked-before-lock`: planted, found.
3. **Closed** by reading: `build` and its manual no longer name the option.
4. **Closed.** The seven are in tr-load.toml (46 faults, each text occurs exactly once in its file). I did not plant the seven again.
5. **Closed.** `load-before-wait`: planted, found.
6. **Closed.** load-closed.fs passes with PAD closed and a big number, and says what it does not show.

### Ctrl-C and SIGTERM
- *In the process, the load struck by SIGINT at random moments, each in a copy; 6,300 strikes on gforth-fast in runs that finished, 400 as machine code.*
  Except for those that struck before my CATCH (74) and the 2 hangs of finding 7, each heard -28, with the pool stopped, the mask back, nothing left
  in the load's tables, and a next load whole with the right bytes. SIGTERM 60, SIGQUIT 40, SIGHUP 40: ended at once, 128 + signal.
- *`bin/leanforth elab --loaders 4`, struck while worker threads were seen:* 12 SIGINT: status 5, no `accepted`; 6 SIGTERM: ended by the signal; all
  within 0.2 s; `--no-kept`, `--kept`, `--final`. (The signal went to the whole process group, as from a terminal.)
- *`-o`:* 16 strikes, no file and no partial file left. *`--all --jobs 2 --final`:* 14 strikes, no `accepted`, no process left.
- `load-round-cut`, `pool-wait-cut`, `interrupts-not-back`: planted, found.
- *A Ctrl-C that is not heard, older than this change:* at about 0.8 to 1.3 s of a run, before any thread, the run goes on to status 0, with 0 workers as
  with 4. Where I compared the output it was that of an undisturbed run. Once at 3.8 s, one thread: "machine code refused, run as Forth: 1 of Lean's functions", then
  accepted. Two runs at 3.0 and 3.4 s also went on; I had not recorded their threads or output, and 28 more strikes from 0.9 to 3.6 s did not repeat it.
  Also old: Ctrl-C while the seed is read says "no room for the seed", status 3 (seen with 0 workers too).

### 7. Low: after a load with threads, a Ctrl-C inside `malloc` can hang the run
Outside the hold Gforth's THROW can leave glibc's `malloc` in its middle. Once threads have run, glibc takes a lock there, and the next ALLOCATE waits for
ever. *Run:* 2 hangs in the 6,300 strikes above. A copy that only ALLOCATEs and FREEs: 8 hangs in 150 after a load with 3 workers, 0 in 150 with 0; the futex
waited for lies in libc's `.data` (offset 0x203ac0), where malloc keeps its main arena. With 0 workers the same strikes damage the heap instead (glibc: "Fatal glibc error:
malloc.c", 40 lines in 1,500 strikes), so the cause is old and only its look is new. Never seen in `bin/leanforth` (about 115 SIGINT with 4 workers). No verdict comes
of it. Whether SIGTERM ends a run that hangs so I did not try. Proposal: a plan row, and a line in ADR 0041 point 9; not a reason to wait.
**Answer:** plan row 9.4.9zzzw, for this and the Ctrl-C that is not heard at about 1 s; ADR 0041, point 9, says both. Not repaired here.

### 8. Low: a job handle is waited for twice after a late Ctrl-C (`check --jobs`)
`src/kernel/env-schedule.fs:613` clears `lf-sch-job` only after `job-wait`. That now THROWs -28 after it has freed the job, and `lf-sch-free-worker` (:473) waits for
the same handle again: freed memory is read, and `context-release` writes through it. *Run:* the same two calls in a test of their own: -9 each time. In
`check --jobs 3` (12 SIGINT, 8 struck in time) I did not hit it: each status 5. A -9 there is status 5 too, so no verdict changes. Repair: take the handle
out of the table before the wait, as `load-over` does with `cell-take`.
**Answer:** repaired so (`lf-sch-job-over`), and submission and wait are done whole with their record; one repair with N1 of the Forth review. Test `tests/core/schedule-interrupt.fs`, faults `sched-submit-cut`, `sched-settle-cut`, `sched-settle-unheld`.

### Not checked in the second look
`warm` under signals; signals to Gforth alone, not its group; a second Ctrl-C during the clean-up; ARM64 (there no threads are used now); the author's
recorded runs, elab_loaders.py among them. Tests run by me: load-ahead, load-closed, lib/task, lib/process, rt/region (pass), and 4,000 more random damages with 0 differences.
Files: `review-load-trust/new2/tests/bridge/rv-int.fs`, `rv-malloc.fs`, `rv-twice.fs`; `att/sig.py`, `sigc.py`, `siga.py`, `thr.py`, `o.py`, `faults.py`.
