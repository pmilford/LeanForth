# Forth review of tr-load

Range: `af66a9d73..5f19f6acd` (`git diff af66a9d73...5f19f6acd`). Reviewer: independent AI review of the Forth, 2026-12-30.
**Verdict: FIX FIRST.** Findings: 1 high, 4 medium, 7 low. (An opinion on `tr-load-index` c985823db is at the end.)

The reading itself I could not break: worker, hand-over and clean-up are right on every path that I traced or ran.
What is wrong is around it: `build` refuses its new option, and the Ctrl-C repair sits in one caller of the pool.

## Findings

### High
**H1. `build --loaders N` is refused, though its usage, `--help` and BUILD.md list it.** (run)
`bin/leanforth build --seeds S --loaders 4 --source src -o out C` prints the usage line, which names `[--loaders N]`, and ends with status 4.
Without the option the same build accepts its 3 modules. `build-option` (`src/cli/build.fs:82`) does not ask `loaders-option`; only elab's
`value-option` (`src/cli/elab.fs:365`) does. No test gives `build` the option. PLAN 9.4.9zzzv says "Built and tested: ... `build`".
And accepting it would change nothing. A build's files import only regions kept in memory: `regions-only-kept` (`build.fs:260`, `:473`) refuses every other
path before `made-elsewhere` is asked (`region.fs`, `compacted-region-read`), and `imports-loaded` (`elab.fs:606`) skips when regions are kept.
With a print in `load-ahead`, the 3-module build called it once, for the first module, which imports nothing.
`LEANFORTH_LOADERS=many` nevertheless makes that build accept none of its modules.
*Repair:* take `--loaders` out of `build-usage` (`elab.fs:315`), `cli-build-form.` (`leanforth.fs:1864`), BUILD.md:60, COMMAND_LINE.md:441, and the sentence
in ELAB.md ("`convert`, `warm` and `build` take the option too"), ADR/PLAN likewise; and do not ask `loaders` in a build:
`: imports-loaded ( -- ) el el-build @ regions-kept# or 0= if ... then ;`
  *Answer (tr-load, 2026-12-31):* taken out of usage, help, BUILD.md, COMMAND_LINE.md, ELAB.md and the ADR; a build asks for no loaders and looks at no LEANFORTH_LOADERS (`imports-loaded`); tests/cli/build.fs has the refusal.

### Medium
**M1. Ctrl-C while waiting in the job pool is repaired in the caller, not in the pool; the other caller still hangs.** (run; blocking by the rule "library first")
`src/lib/task.fs`: `job-await`, `jobs-await` and `pool-drain` wait in `pthread_cond_wait`, and a THROW out of it leaves the next `pool-stop` waiting for ever.
- `task.fs` alone, a job of 0.8 s, SIGINT during `job-wait`: 6 of 6 runs hang in `pool-stop`. With the signals held: 0 of 6.
- `bin/leanforth check --jobs 4`, with 200 ms added to each job so that the driver really waits: 3 of 3 hang (killed after 12 s).
  With tiny declarations and no delay 3 of 3 ended, as the driver was then hardly ever in the wait. So a user meets it with dear declarations.
The fault is older than this branch, but PROJECT_PROGRESS.md:36 says it is "repaired there", which holds for `elab` alone.
*Repair:* hold in the pool, once, and let a caller nest it by giving the old mask back:
```forth
: interrupts-held ( -- old )     \ process.fs: rt_sigprocmask's third argument
: interrupts-back ( old -- )     \ lets one that waited THROW, if old lets it
\ task.fs, the host with threads:
: held-wait ( i*x xt -- j*x ) interrupts-held >r execute r> interrupts-back ;
: job-await ( job -- ) ['] job-awaited held-wait ;     \ jobs-await and pool-halt the same
```
The THROW then comes after `pool-unlock`, never in the wait. `load-ahead.fs` keeps its outer hold for `load-end` only. Needed besides: a test
in `tests/lib/task.fs` (SIGINT in `job-wait`, `job-wait-any`, `pool-stop`) and a planted fault. If it is not done here: a plan row, and the sentence in PROGRESS corrected.
  *Answer (tr-load, 2026-12-31):* repaired in `task.fs`: each start, submission, wait and stop is `uninterrupted` (process.fs, nests). tests/lib/task.fs strikes in all three waits; fault `pool-wait-cut`. `check --jobs 4` with your 200 ms and your checkint.py: 3 of 3 end after 0.1 s. SIGTERM, SIGHUP, SIGQUIT are no longer held: Gforth ends the program at them. load-ahead.fs keeps one use: a round is done whole, since a THROW between `cell-take` and `job-wait` would lose the job.

**M2. Without the system calls the hold does nothing, but the workers run.** (by reading) `interrupts-held` goes through `system-call`, which exists on x86-64
only; elsewhere it gives ENOSYS and "nothing is held" (`process.fs`). `loaders-most` (`load-ahead.fs`) asks for threads, processors and, only when hashes are
wanted, SHA-256. So on ARM64 with Gforth 1.0 `elab --no-kept` starts workers, and Ctrl-C hangs as in M1.
*Repair:* `: threads-safe? ( -- flag ) task-host task-threads =  process-copies? and  task-cores 1 > and ;` in `loaders-most`, or `pthread_sigmask`, which
Gforth's own `unix/pthread.fs` already links. Say it in ADR 0041 point 8 and ELAB.md. The order of memory writes itself is right on ARM64: everything
passes through the pool's mutex both ways (job queued, job done), and nothing is read before `job-wait`.
  *Answer (tr-load, 2026-12-31):* `threads-safe?` in `loaders-most` as you wrote it; ADR points 8 and 9, ELAB.md. Not tested: `process-copies?` is a constant on this machine. `check --jobs` on such a processor keeps the old fault; said in task.fs and PROJECT_PROGRESS.

**M3. `elab --all LIST --separate` drops `--loaders`.** (run) With `--loaders 0 --separate` the file's process still asked for 4 workers.
`way+`/`flags+` in `src/cli/elab-all.fs` pass on `--json`, `--no-machine-code` and others, not this one. ELAB.md advises `--loaders 0` for little memory,
and `--separate --jobs J` then has 4 J threads. *Repair:* in the options: `s" --loaders " byte+ loaders count+ s"  " byte+`, and a case in `tests/cli/elab-all.fs`.
  *Answer (tr-load, 2026-12-31):* `loaders-option+`; tests/cli/elab-all.fs, fault `separate-loaders-lost`.

**M4. Seven of nine faults of mine pass the unit tests; four of them I see caught by nothing.** (run on `tests/bridge/load-ahead.fs` / `load-closed.fs`)
| Fault | Unit tests | Elsewhere (by reading, not run) |
|---|---|---|
| `load-end` without `false stacks-least!`: later pools keep the small stacks | not caught | nothing |
| `heard` does nothing: Ctrl-C is heard only when all is read | not caught | nothing: `elab_loaders.py` allows 60 s |
| `load-dropped` does not let the parts go: what was read is lost after a THROW | not caught | nothing |
| `hashes-quick?` always true: hashing at 70 MB/s where Linux has no SHA-256 | not caught | nothing |
| `loaded-from` without `interrupts-held` | not caught | the Ctrl-C runs of `elab_loaders.py` |
| `told-of` without `bytes-wanted` | not caught | perhaps "what a final run rested on" |
| `same-before?` with `i` for `first i +`: no `.ir` is handed over | not caught | "each file ready is used" |
| `sum-place` a VARIABLE | caught (`load-closed.fs`) | |
| `main-root` without the `.ir` root | caught | |
*Repair:* after a load, also one that throws: `task-pool pool-least @` is 0, and `live-blocks` is as before (`short-of` runs already; compare there);
a `bytes-wanted!` listener beside `listen`; `.ir` asked for with its `.ir.sig`; `system-sha256` replaced by one that gives false, then `loaders-most` is 0;
the time from Ctrl-C to the end bounded in `elab_loaders.py`. Put the four in `tr-load.toml`.
  *Answer (tr-load, 2026-12-31):* all seven are tested now and in tr-load.toml (`load-stacks-stay-small`, `load-heard-at-end`, `load-dropped-kept`, `load-hashes-slow`, `load-round-cut`, `ahead-unasked-before`, `ahead-first-of-all`); elab_loaders.py bounds the time after Ctrl-C to 20 s.

### Low
- **L1. `src/cli/kept-run.fs`, header:** the descriptions of `rows-ready`, `keeping-ended`, `saving-due?`, `keeping?` and `unwritten-why` went out with the
  deleted parts, though the words are there and used. They stood there before the mapping too (`a345240ff^`). Put them back.
  *Answer (tr-load, 2026-12-31):* put back.
- **L2. Reuse:** `hashes-quick?` (`load-ahead.fs:202`) asks the system for the SHA-256 of "abc", as `system-sums?` does (`file-sums.fs:86`). One word
  `system-sha256? ( -- flag )` in `lib/span-sha256.fs` for both.
  *Answer (tr-load, 2026-12-31):* `system-sha256?` in span-sha256.fs, for both.
- **L3. `one-thread?` (`lib/copies.fs`)** also waits a whole second when the system does not tell the number (`proc-status` false) or a thread
  really runs. In the first case it can say no at once.
  *Answer (tr-load, 2026-12-31):* `threads-now` gives 0 when nothing is told, and nobody waits; test and fault `copies-wait-untold`. A thread that really runs is still waited for a second: the system does not tell it from one that has just ended.
- **L4. `process.fs`, `interrupts`:** `1 1 1- lshift 1 2 1- lshift or ...`, and `0`/`1` for block/unblock. Names, beside `signal-kill`:
  `: signal-bit ( n -- x ) 1- 1 swap lshift ;  signal-hangup signal-bit signal-user signal-bit or ... constant interrupts`.
  *Answer (tr-load, 2026-12-31):* `signal-user`, `mask-more`, `mask-this`; only one signal is left.
- **L5. `load-begin` starts pool and contexts before it knows that there is anything to read:** also for a file without imports (seen in the build above).
  `looked-again` and a look at `la-loads` first would spare it.
  *Answer (tr-load, 2026-12-31):* `workers-begin` begins nothing when `la-loads` is empty; test and fault `load-pool-for-nothing`.
- **L6. `pool-workers!` leaves `task-workers` at the loaders' number** for whoever starts the pool next in that process; `stacks-least!` is put back, this is
  not. Nobody is hurt today (`env-schedule.fs` sets its own). Put it back, or say so at `load-ahead`.
  *Answer (tr-load, 2026-12-31):* put back by `workers-end`; test and fault `load-workers-stay`.
- **L7. Pages:** WARM.md:95 and its list of options lack `--loaders`, which `warm`'s usage has. `LEANFORTH_LOADERS` stands in one line of ELAB.md only.
  A wrong value is reported after the seeds are loaded, not with the command line.
  *Answer (tr-load, 2026-12-31):* WARM.md has it; LEANFORTH_LOADERS stands with the option and in ELAB.md's section; a wrong value is refused with the command line, before the seeds.

## What I looked at and found right
- **Module state:** none new. Context records only: `la`, `load-own`, `rah`, `sum-place`, `marked-xt`, `known-sum`; one field in `/kept`. One new field in the
  shared `/pool` (`pool-least`), written by the driver while no worker runs. `el-loaders`, `el-header-wrong` are in `/el`.
- **Who runs what:** a worker runs `load-run` and below it `region.fs`'s reading words; it writes its context, its parts record and its own blocks. The
  driver alone calls Lean's `findOLean`, compiles, and touches counts of objects. `load-closed.fs` shows it with the dictionary closed to writing, and
  caught a VARIABLE that I planted. What that test cannot see, C's own buffers, I probed: 6 workers, 120,000 rounds of open, size, read, allocate: no mix-up.
- **Stacks:** newtask4's sizes are data, floating point, return, locals, against Gforth's own manual: four different sizes and the resulting
  addresses show it. The branch's correction of `worker-stacks` is right; before it the return stack was not what `task-return-cells` said.
- **Clean-up:** no thread, one thread, no context, no job, refused memory (`memory-swept`), a job that throws: no worker is left, the files are read as ever.
- **Lean's rules:** `need-of` against `importModulesCore` (Environment.lean 2108 on): the same least fixed point, `meta` and `import all` included.
- **Real runs** (gforth-fast 1.0.2, `--loaders 2`): `Init` alone 3,265 files ready, 3,265 used; `import Lean` 11,870 and 11,870. `convert` and a list work.
- **Taken-out parts:** no unused word, option, schema field, ratchet row or make target of theirs found in `src`, `scripts`, `Makefile`, `schemas`,
  `docs/user`; the end of a stopped run (`.stop`) has again the meaning that it had before the mapping. The store's format is 3 again.

## Reuse
Searched: LIBRARY_WORDS.md, FORTH_LIBRARY.md; `grep` over `src/` for pool users, `s" abc"`, one-line slab and memo idioms, names defined twice in the bridge's
word lists; `check-duplicates.py` (192 groups, none new), `check-lib-callers.py` (holds). The pool, slabs, memo, name map and `texts` are used, nothing is
written again but L2. M1 is the other direction: a general repair inside one caller. New library words all have callers.

## Forth style
`forth-metrics.py` on the 14 main files: 1,522 words, 64 % of 1-2 lines, 35 % of 3-5, none longer; none without a stack comment; no long line.
`load-ahead.fs`: 57 words, 12 locals, 1 deep shuffle; `region-ahead.fs`: 31 words, 11 locals. No VARIABLE in either. `check-forth-quality.py` and
`check-portable-forth.py` hold; the one raised row (elab.fs, globals 13 to 14) is a seed import. Comments are true where I checked them, but for L1.
The three-letter-prefixed records (`met-`, `load-`, `wk-`, `la-`) read well; `heard`, `worker` and `load-end` are general names in a list that all of the bridge shares.

## tr-load-index, c985823db (`git diff 5f19f6acd...c985823db`)
**Sound; merge it when it is measured in whole runs, not before.** `sorted-rows.fs` belongs in the library, has a caller, falls back to halving without memory,
and its two test files pass here. It does what the owner expected: one or two rows in place of 19. But the gain is small: I counted 62,972 searches in a run over
`Init` and 71,753 over `import Lean`. By the author's times (0.12 against 0.54 to 0.64 us; 8.5 ms to make the table) that is about 20 to 30 ms of 2 to 7 s.
Two remarks: `rows-indexed` a second time on one record loses the first table (`t rows-free` first, or say so); the FORTH_LIBRARY row should
give the searches per run, since the table pays only after some 20,000 of them.

## What was run, and what not
Gforth 1.0.2 (gforth and gforth-fast), one process at nice 15, `ulimit -u 1200`, private copies in `.claude/work/speed/review-load-forth/`. Run: 7 changed test
files (load-ahead, load-closed, task, bytes-used, process, region, externs), 10 planted faults (one of them turned out to change nothing: `marked-xt @` for `cell-take`),
the probes above, 5 whole `elab` runs or more on two small files, `convert`, three builds of 3 tiny modules.
Not run: Gforth 0.7.3 (not found here), ARM64 (M2 is by reading), `elab_loaders.py`, `tests/lib/copies.fs`, the tier, coverage, `warm --loaders`, `import Mathlib`,
memory limits, seconds with and without loaders (the machine was busy). The trust side is the other reviewer's. This review does not replace the owner's.

## Second look (2026-12-31)

Range: `5f19f6acd..96efa0650`, three commits. **Verdict: FIX FIRST, and it is small.** New: 1 medium, 2 low. Of the first look everything is closed
(H1, M1 to M4, L1 to L7), but for what N1 and N2 say of M1 and M2.

### The author's question: must `load-ahead.fs` keep its own `uninterrupted`?
**Yes, that is right, and the pool cannot do it for the caller.** `job-wait` frees the job and `job-submit` queues it; the THROW at their end takes away the result that
says so. Only the caller can bring his record and the pool's step into one piece, and `uninterrupted` nests for just that. `task.fs`'s header says it well.
`load-round` also leaves Ctrl-C late by one job only. But the same reasoning holds for the pool's other caller, and there nobody did it:

### N1 (medium). `check --jobs`: Ctrl-C during a submission or a `job-wait` now ends in a fault of the clean-up
`src/kernel/env-schedule.fs` keeps its handles as `load-ahead.fs` would without its hold:
- `lf-sch-settle`: `dup lf-sch-job @ job-wait 0 2 pick lf-sch-job !`. The THROW comes after the job is freed and before the cell is cleared; then
  `lf-sch-free-worker` (from `lf-sched-free`, `ck-release`) waits for the freed job. Ctrl-C sent inside `job-wait`: 12 of 12 end with THROW -9.
- `lf-sch-submit`: the job is queued, its handle lost; `context-free` then aborts, "owned by a job". Sent inside `job-submit`: 12 of 12 THROW -2.
- Sent inside `job-wait-any`: 12 of 12 end as they should, THROW -28.
It needs no planted signal: with tiny declarations and Ctrl-C at random moments 2 of the 10 that met the check itself ended with -2. No wrong verdict comes of it: each
run ended with status 5. But memory is used after it was freed, and before this branch a signal at the same moment had another effect (the hang of M1), so it belongs to
this change. *Repair, tried on a copy (behaviour otherwise the same):*
```forth
: lf-sch-job-over ( k -- ior ) lf-sch-job cell-take job-wait ;
\ in lf-sch-settle:  dup ['] lf-sch-job-over uninterrupted  -1 lf-sched lf-sch-running# +!
: lf-sch-handed-out ( d k -- ) ... the body of lf-sch-submit as it is ... ;
: lf-sch-submit ( d k -- ) ['] lf-sch-handed-out uninterrupted ;
```
With it 55 of 58 strikes in `job-wait` and 15 of 15 in `job-submit` gave THROW -28; the other 3 are the crash of N3, which is older. Best also `lf-sched-free` whole under `uninterrupted`,
for the user who presses twice. Needed besides: a test that strikes in both (as `struck` of `tests/lib/task.fs`), and a planted fault for each.
**Answer:** done as written, `lf-sched-free` whole too. Test `tests/core/schedule-interrupt.fs` (strikes in a submission, at a job's start of waiting, at its end, in the wait for the first); faults `sched-submit-cut`, `sched-settle-cut`, `sched-settle-unheld`. Found with it: my `uninterrupted` wrote shared cells of `process.fs`, which `tests/core/contexts-main.fs` forbids in a parallel check (it failed on 96efa0650); the cells are locals now, fault `interrupts-in-shared-cells`.

### N2 (low). "On other processors `check --jobs` can still hang": told, but not so
On a processor other than x86-64 `check --jobs` starts no pool: `lf-sched-host-ok` (`env-schedule.fs:692`) is false there, `ck-workers` goes to the serial run, and
COMMAND_LINE.md:504 speaks of such hosts. The loaders are off there too (`threads-safe?`). So no command of today meets the fault. (By reading; no such machine here.)
- PROJECT_PROGRESS.md: "with Gforth 1.0 on another processor it stays" is wrong. Say: no command uses the pool there.
- `task.fs`'s header is right and is where a porter of the pool looks. The other place is `lf-sched-host-ok`: whoever opens it to ARM64 reads only of the order of
  stores. One line there: "and Ctrl-C must be held during a wait: process.fs, `process-copies?`". Better, make it part of the condition, so that it cannot be forgotten:
  `... lf-sch-x86? process-copies? and or constant lf-sched-host-ok`. A user needs no word of it.
**Answer:** both done; ADR 0041, point 9, says it too.

### N3 (low, older than the branch). After Ctrl-C `check --jobs` now and then ends with a segmentation fault
About 6 of 180 struck runs, on 5f19f6acd (2 or more of 60) as on the new head; never in 40 runs without a signal. Status 5, no verdict changed. Likely cause, by reading: the THROW passes by
`lf-sched-run`'s `pool-stop`, and `cli-leave` uses `(bye)`, not `bye`, so the workers still live while C takes the process down. With `pool-stop` added to
`lf-sched-free` on a copy: 0 of 110. That supports it and is no proof at such a rate. In this branch or as a plan row; `ck-release` is the natural place.
**Answer:** in this branch: `lf-sched-free` stops the pool where it had workers. The test asks that none is left; fault `sched-pool-left`. The crash itself I did not count again.

### Looked at and right
`uninterrupted`: nests, passes on results and THROWs, and the mask is as before after a Ctrl-C (asked of the system twice). A wait in the pool alone: 0 of 6 hang (6 of 6 before);
SIGTERM, SIGHUP and SIGQUIT during it end the program at once with 143, 129, 131. A fault in a worker that no reading foresees now ends the load, which is better than what I reviewed.
Pool settings put back, no pool for nothing, `threads-now`: as answered. My faults again on the new head: least-stays, wanted-untold, ir-other-first, round-cut, dropped-leaks,
and two new ones (a wait not held; a worker's fault passed over in silence): 7 of 7 caught.
Style: 5 files, 401 words, none over 5 lines, no new global; duplicates, library callers, portability and quality checks hold. Reuse: nothing new to report.

### Run, and not run
Gforth 1.0.2, one process at a time, nice 15, private copies. The tests load-ahead, load-closed, task, process, copies, file-sums; the faults and strikes above.
Not run: `tests/cli/*`, `elab_loaders.py`, a real `elab`, 0.7.3, ARM64, the tier. Not looked at again: tr-load-index.

## Last look (2026-12-31)

Range: `96efa0650..66577586c`, one commit. **Verdict: GO.** No new finding; N1, N2 and N3 are closed.
- **N1:** submission and end of a job are done whole with their record, and so is `lf-sched-free`. Ctrl-C struck inside `job-wait` 40 times, `job-submit` 40, `job-wait-any` 50:
  each run ended with THROW -28 and status 5. At random moments of the check: 20 of 20 the same. `tests/core/schedule-interrupt.fs` asks for the record, the clean-up,
  the workers and the next check; four planted faults stand beside it (read, not run by me).
- **N2:** `process-copies?` is part of `lf-sched-host-ok`, its header says why, and PROJECT_PROGRESS is right now.
- **N3:** `lf-sched-free` stops the pool where it had workers. No segmentation fault in these 150 struck runs, against about 3 in 100 before.
- **The author's own repair, `signals-mask` with cells of its own: right.** The two sets are on the locals' stack, which each Gforth task has for itself, and a context has no part in
  it, so neither threads nor contexts meet there. Each nested call has a frame of its own. A THROW out of the system call (the Ctrl-C itself) leaves by CATCH, which puts the locals' stack
  back, and nothing in the frame is needed after it. Tried on gforth and gforth-fast: six workers, 30,000 rounds each of three nested `uninterrupted`, a third of them
  ended by a THROW, while the main task was struck twice: every result, every code and every mask right.
  The same probe on 96efa0650, with the shared cells: 109,150 wrong. So the fault was real, and the repair was needed.
Run: that, `schedule-interrupt`, `contexts-main`, `process`, `task` on Gforth 1.0.2; duplicates, quality, portability and layer checks hold. Not run: 0.7.3 (where `signals-mask` is
the plain form without such cells), ARM64, the tier, `tests/cli/*`, `elab_loaders.py`.
