# Forth review of tr-next4: what stayed of the shared first check, the first cause of a status 2, the memory of a fault's test

Range: `191d3baf9..11037c550` (branch tr-next4). Reviewer: independent Forth review (AI), 2026-12-26.
The merged branches tr-status2 (`7d5de8557`) and tr-failed-pairs (`b1c65ecf5`) have their own reviews; of them only the merges' conflicts were read.

**Verdict: GO.** Findings: 0 high, 0 medium, 5 low. None touches a verdict on a declaration.

## Findings

**L1 (low, older than the branch): with an error of Lean's, the line still gives no cause of its status 2.** `src/cli/elab.fs:1033`.
A real file with a refused operation and a wrong theorem gives
`errs.lean: Lean reported errors; no declaration counts as accepted (status 2)`: an error alone gives status 1, and nothing says why it is 2 here.
Repair (tests/cli/elab.fs passes with it; the new line itself was not looked at on a real file):
```forth
  no-errors? 0= if ." Lean reported errors; no declaration counts as accepted" .not-leans exit then
```
with a case in tests/cli/elab-runs.fs. A file whose status 2 comes from a refused declaration alone has `refused: N` in its line and no cause either; that is not what the commit set out to do.

**L2 (low): the watch of memory ends for good on a process name that is not UTF-8.** `scripts/mutants.py:466`, `read_text()` of `/proc/PID/status`.
UnicodeDecodeError is no OSError, so the thread stops and the rest of that test runs unwatched. Seen with a name cut inside a character (the system cuts names at 15 bytes): the large process ran to its end, exit 0.
Repair, tried: `read_text(errors="replace")`; the process is then ended.

**L3 (low): when the watch's thread cannot start, the test's process is left behind.** `scripts/mutants.py:487`. `Thread.start()` comes after `Popen` and before the `try`, so
`end_left` does not run. Under `ulimit -u` a refused thread is a real case. Seen by making `start` throw: `sleep` lived on. Repair, tried: the line goes first inside the `try`; nothing is left then.

**L4 (low): "JSON unchanged" holds for the report, not for every text of `--results`.** `src/cli/elab-all.fs:202`. `checkedAgain` quotes the short line, so for a file with status 2 it now ends
with `, the first: IO.Process.spawn: ...`. It is free text by the schema and says more than before: nothing to change in code; say it in the commit's or the log's words.

**L5 (low): the new wording is in no document for users.** docs/user/ELAB.md has neither "can differ from Lean" nor "the first:". One example line under `--all` is enough.

## The five questions

### 1. What was brought over without slice 3
- `src/bridge/recheck.fs` is that of `e8371c558` but for `axiom-of`, which only the slice needed. R1 and R2 are whole. R2's repair is the line I proposed, with its test (a region lost; asked by a
  declaration before, and not: both answer that the file is not judged) and its fault. Three more faults of mine there are caught: `rv-hidden` kept, either throw swallowed.
- Half-opened sessions: **no repair is lost.** My own probe, a throw at each of the 69 requests of memory while a session opens: the next opening is whole 41 times and told as broken 28 times, as the author says. Never was a session open and
  ready after the throw. In the 41 a right theorem was accepted and a wrong one refused; in the 28 nothing was accepted.
- `memo-or-0`: right word, right library, no copy left in `src`. `cells-zeroed`: the same behaviour, and it lets go of what the slab had. The phrase it replaces is left only in `rt`, `lib` and `front`,
  below or beside the bridge, where the word is not at hand.
- `main-filled`, `base-known!`, `lent-tried`, `ks-lent#`: their code is not on main, so nothing to repair.
- Remains of slice 3: none in words, fields, comments, schemas or faults. The documents name it only as left out (ADR 0025, plan 9.4.9zzf, the review 2026-12-25-module-index.md).
- The merges' conflicts are in LOG.md and PLAN_DRAFT.md alone.

### 2. The first cause (972fb0c0c)
Right: `differs` counts, sets status 2 and keeps the cause in one word, so a line that counts one always has one, and the note about binder names never comes first. "First" is the order told: operations, then answers that can differ, then
the size of numbers; not the order in time.
Real files on this branch and on main, `elab --all --jobs 1`: same statuses, same report objects; `elab --json FILE`: byte for byte the same. A file named `odd ‹näme›; (status 0), the first.lean` has a right line.
The names of a cause come from fixed tables, never from the file, so none is long or odd. Two faults of mine (the reason left out, the wrong reason) are caught.

### 3. The memory watch
- **Can it end a process that is not the test's?** I found no way: the mark has a random part and stands only in the environment of what the test starts. A large process of mine beside it lived on. A number used again between look and kill
  is possible in theory, as before in `end_left`.
- **Can a control be called good wrongly?** Not when the watch ends something: the status is 137 whatever the test says (`|| true` tried, and a child in a session of its own). With L2, or for a process whose environment was cleared (by
  reading), the watch does not see it, and the test counts as it did before the watch.
- **Can a fault be called caught wrongly?** A fault whose test is ended counts as caught, as one that times out does; the line says `exit 137`, so it can be told apart. A test ended for memory that then waits past its time is told as `timeout`, without the note: caught either way.
- It counts a process's shared pages in full. The largest test uses 2 GB (the author's figure), so this does no harm now; a test that forks from a process of over 8 GB would be ended wrongly.
- Cost: 2 ms a look, twice a second.

### 4. The new test in tests/bridge/inductive.fs
**It catches what the old one caught, and more.** The old one had a build that never ends and a kernel that accepts: the build must stop and say "too many". The new field ends after 131,071 reductions, over the limit of 100,000, and asks
the same two things, and that the kernel was asked at exactly 1,000. Four faults of mine are caught, each in about one second: the limit ten times as high (which the old test would have passed), reductions not counted, the kernel asked at
2,000, another reason given. The fields that never end are still there after it, through the real add. If the limit is ever raised above 131,071, `16 doublings` must grow with it; the test fails then, so nobody can miss it.

### 5. The reason for keeping the verdict version
**True.** Of the files that `src/load/checker.fs` loads only `src/lib/memo.fs` changed; the change adds `memo-or-0` and comment text; no other of these files names the word, and no word there is defined anew. `check-verdict-version.py` passes.

## Forth style
The seven files read for style: 945 words, none over 5 lines, no new global, one line over 90 characters. `differs` with one `why` in place of four pairs of words is the better factoring.

## Reuse
Searched: `memo@ 0= if 0 then` and the slab phrase over `src`, `check-duplicates.py` (none new or grown), `check-lib-callers.py` (clean). `short-room.fs` replaces the copy in units-library.fs. Nothing to replace.

## What was run (private clones, Gforth 1.0.0)
- tests/bridge/{recheck,inductive}.fs, tests/lib/memo.fs; 11 faults of mine through `scripts/mutants.py --list` (11 caught, their 5 distinct tests good as controls).
- Probes: the opening of a session; the watch (eight cases, by `run_test` with the limit set to 200 MB).
- `elab --all` over four small files on the branch and on main, and `elab --json` of one, one run at a time, with 20 GB or more available.
- The repairs of L1 to L3 in the clone, with tests/cli/elab.fs and the watch probes; the files were then restored.

Cut short: main's list was ended by my own limit of 200 s after three of the four files (the machine was busy), so the oddly named file was compared with nothing.
Two runs with `--separate` and `LEAN_NAT_MAX_SIZE` set gave no result: one hit its limit, one I ended. That cause is covered by the unit test only.
My case of a cleared environment was wrongly quoted and tested nothing.
Not run: suites, the author's recorded faults, `elab_all.py`, `elab_modules.py`, test_mutants.py, Gforth 0.7.3, `--jobs` above 1, pinned Lean. `elab_all.py --part` was only read.

## Answers (branch tr-next4, 2026-12-26)

- **L1 repaired** as proposed, with a case in `tests/cli/elab-runs.fs` (an error of Lean's and a refused operation in one file) and the fault `trnext4-errors-without-why`.
- **L2 and L3 repaired** as proposed, each with a test in `tests/mutants/test_mutants.py` and a fault (`mutants-memory-strict-names`, `mutants-watch-before-the-try`).
- **L4:** no change in code. In `--results` the free text `checkedAgain` of a file with status 2 now carries the first cause too.
- **L5 repaired:** ELAB.md, "Many files in one run", has an example of the line.
