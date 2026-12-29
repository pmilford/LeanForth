# Review: import checks by copies of the process, and kept proofs by default (branch tr-parallel)

Range reviewed: `45dc3d324..a8c62bc52` (branch tr-parallel: ADR 0031; ADR 0029 slice 4), and `d5ed67deb..3255ad9a2` (branch tr-batch-3: `--ss-number=0` in `scripts/leanforth-run.sh`).
Findings: 0 high, 2 medium, 5 low. Verdict: **GO WITH CHANGES** (M1 and M2 before the merge; the launcher commit is GO as it is).
Reviewer: independent Forth reviewer (Opus 5.6, high effort). An AI review does not replace the owner's approval. Whether a copy's word may be believed is the other reviewer's question; I met nothing false accepted.

## Findings

**M1. The time of a copy is kept by a clock that jumps.** `src/lib/copies.fs:171-174` (`clock-now!`, `overdue?`).
They read `wall-clock`, the time of day. It goes forward when WSL sets the clock or a laptop wakes up, and then every running copy with a limit is ended although it did nothing wrong. Before this branch only the system's alarm kept that time, and the alarm does not count such a jump.
Run: a copy that works 1.5 s, limit 600 s, the clock set forward by 11 minutes meanwhile: `no message`, `copy-over?` true. Without the jump: its message.
Who sees it: `elab --all --max-seconds N` says that a file "passed its limit of time" when it did not. A helper of `--jobs` only costs time, as its steps are checked again. Set back, the clock lets a stopped copy hold the run longer.
Repair: `lib/process.fs`, which this file loads, has the clock for it, `steady-us`. One cell is then enough. Tried: `tests/lib/copies.fs` (its `long-ago` stores one 0) and `tests/bridge/ahead.fs` pass.

```forth
  field: copy-since         \ when it was made, or something last came of it, by steady-us
: clock-now! ( copy -- ) steady-us swap copy-since ! ;
: overdue? ( copy -- flag )
  dup copy-of @ cs-wall @ dup 0= if nip exit then  1000000 * copy-grace-us +
  swap copy-since @ +  steady-us < ;
```

**M2. A THROW out of the walk leaves all as it was.** `src/bridge/ahead.fs:241, 250` (`walked-ahead`, `ahead-over`).
The header says "its copies end before ahead-over does". Run: a walk of 29 steps that then throws, 2 copies, 9 steps each: 2 copies still run, `ks-ahead` is still set, the slabs are held, 20 slots are open, and `cl-ok?` says true. The next library step would be written ahead and answered ok, and nobody would publish it. Nothing false can follow, as an open slot is never used, and in the program the THROW ends the checking copy and so its helpers. But the promise is broken for any caller that catches, and this is the one place where "written" is answered as ok.
Repair, tried (no copy left, hook 0, the THROW passed on, `tests/bridge/ahead.fs` passes); add the case and a planted fault:

```forth
: ahead-over ( xt -- )
  ah ah-jobs @ 2 < if execute exit then  walk-begun? 0= if execute exit then
  dup ['] walked-ahead catch  0 ks-ahead!  walk-ended  throw
  ahead-refused? if execute else drop then ;
```

**L1. No test sees that a helper keeps its maker's way out.** `src/cli/elab-all.fs:593-594`.
ADR 0031 D11 (F6) asks that a copy of a copy closes the pipe by which its maker sends its message. The word `copies-own-shut` is tested; that `elab` gives it is not. My fault `['] noop` in the place of `['] message-way-shut` survives `tests/cli/elab.fs`, and `elab_parallel.py` compares only reports, which stay the same.
Repair: let the edited program of `elab_parallel.py`, which already writes a line for each walk, also write how many pipes a helper holds (`/proc/self/fd`), and plant this fault.

**L2. The unit test does not ask whose slot it is.** `tests/bridge/ahead.fs:60` (`slot-hash`).
It hashes `ks-library?`, one bit of the owner. My fault `rot drop 1 owned` in `step-settled` (`src/bridge/ahead.fs:152`) survives, though it loses the constant and the mark of a kept proof's statement (`stated-bit`). Repair, tried (passes, and catches the fault): `dup owner@` in the place of `dup ks-library?`.

**L3. A message names a switch that was not given.** `src/cli/elab-kept.fs:34-36`.
`elab --free 2 FILE.lean` and `elab --max-memory 4000 FILE.lean` now say "--kept is not given with the options of a list of files", status 4. The user gave no `--kept`; it became the default in this branch. Repair: when `kept-default` chose the way, give `?plain-options`' text ("a list's options with --all").

**L4. A fault of ours is passed over in silence.** `src/cli/elab-kept.fs:62` (`plain-instead`).
When the check of the imports ends in a fault, the run with `--no-kept` answers, and nothing tells that there was a fault, or why the run took twice as long. The old text said it. As this is now the way of every run, such faults would never reach us. Repair: one line on standard error first, "the check of the imports ended in a fault; checking again without kept proofs". For two proofs of one theorem, which is no fault, a line of its own.

**L5. Tables without a teardown.** `src/bridge/ahead.fs:38` (header, "State") and `:78`.
The slabs and the list `ah-known` have no `context-teardown`, unlike `bx` and `kept`. With M2 repaired they are empty whenever no walk runs; say so in the header, or register `walk-ended`.

## The room in the dictionary

I measured what is left of Gforth's 8 MB after each entry:

| Loaded | left |
|---|---:|
| `src/main.fs` | 1,962 KB |
| `src/load/cli.fs` | 2,064 KB |
| `src/load/elab.fs` | 3,289 KB |
| `src/load/olean.fs` (`check --olean`) | 3,720 KB |
| `src/main.fs` and `src/load/elab.fs` together | 68 KB |

- **Only one program loads both:** `tests/core/words-in-place.fs`, and it has `-m 32M` since this branch. So nothing is short today, and no word should be made smaller for it.
- **The note is wrong in one point:** `run`, `elab` and `convert` take 1 GB, but `bin/leanforth check` takes Gforth's 8 MB. It has 1.9 MB left.
- **Sensible answer:** no work now. Before `src/main.fs` has less than 1 MB left, put `-m 32M` into `scripts/gforth-options`, the one place that `bin/leanforth check`, the Makefile, coverage and the test tools read. It costs no memory: `src/load/checker.fs` takes 18.9 MB with 8, 32 and 256 MB alike. A line in `tests/cli` or `check-layers.py` that fails below 1 MB (`unused` after `src/main.fs`) tells when.

## What was asked, and what I found

| Question | Answer |
| --- | --- |
| Pipes, processes, memory on every way out | Right, but for M2: refusal, lost copy, no copy and end all stop, wait for and free. `copies-stop` ends each and waits for each |
| `process-stop` | Read only, not called by me but through the authors' tests. Its number comes from a copy not yet let go; 0 and below are refused |
| Partial reads and writes | Right: writes go on until all is written, a message counts only whole, with its length and number; a part for each slot in turn and nothing after it |
| Copies that wait on each other | None: a full pipe is read every 16 steps and while waiting; a long message does not count as late |
| "Not known" taken for ok | The repaired `process-closed?` is right. I looked for others: a poll that fails, a status that cannot be had, a score that cannot be read, a kill that fails: each ends in "no message" or in waiting on. Only M2 is of this kind |
| Chunks after a chunk that was refused | Closed unread; the second walk finds the refusal. With one processor's words, as tested |
| Addresses kept while a table grows | None: steps and chunks are found again by number after each growth, or no table grows meanwhile |
| Gforth 0.7.3 | `process`, `copies`, `env-told`, `ahead` pass there (no copies are made); `prctl` that is not there is not "closed" |
| Module-level state | None new: `ah` is a context record, the rest are fields |
| `3255ad9a2` | Right: only `gforth-fast` on x86-64, before the first file, `check` left out; its test passes here; Gforth 0.7.3's gforth-fast takes the option |

## Planted faults

Caught: the assumed way left on, look-ups with names of the copy's own told, the recipe not filled in, a warned slot taken, bytes after the message passed over. `0` helpers in place of N survives the unit tests and is caught by `elab_parallel.py`, which counts what helpers found (read, not run). Not caught: L1, L2. No gaps: the chunk's number left out of the seed (the slot is in the print too); the count of steps not set back (it is only shown by `check` of a library, which has no helpers). One was badly aimed (the memory limit: my own `ulimit -v` did its work).

## Reuse

Searched: `LIBRARY_WORDS.md`, `src/lib/{slab,bounds,outcome,process,copies,message}.fs`, `src/bridge/names.fs` and all of `src/` for a cell or cells at the end of a slab, a hash of cells, tests over n items, waits, clocks. M1 is the one place where a library word was there and not taken. The new words use `all?`, `ok-each`, `cell-take`, `murmur64a`, `mix-hash`, `slab-claim`, `slab-append`, the messages of `copies.fs`. `cell-told` (a cell at the end of a slab of bytes) and `cells-hashed` stand once each; a second user should move them into `slab.fs` and `hash64.fs`. `check-duplicates.py` and `check-lib-callers.py` pass, no baseline grew.

## Forth style

`forth-metrics.py --words 10` over the 8 changed files: 579 words, 62 % of one or two lines, 37 % of three to five, none longer, none without a stack comment; `ahead.fs` 66 words, `env-told.fs` 31. `known-again` moves a `/memo` by its bytes, which is right only because the old one is made new at once; a word `memo-taken ( from to -- )` in `memo.fs` would say so. `one-at-a-time` moves `--jobs`' number to the helpers: a name like `jobs-to-helpers` would tell. Both are suggestions.

## Run and not run

Run: `tests/lib/{process,copies}.fs`, `tests/core/env-told.fs`, `tests/bridge/ahead.fs` on Gforth 1.0 and 0.7.3; the probes and faults above in private clones; `elab` on one small file with `--final --jobs 3`, with no switch, and with six wrong sets of options; the launcher's own test; `check-duplicates`, `check-lib-callers`, `check-portable-forth`, `check-layers`. `check-forth-quality.py --strict` asks for the log row.
Not run: the tiers, `test-elab-parallel`, `test-elab-kept`, any file over Mathlib, any measurement of speed, a real change of the system's clock (the clock's word was replaced).

## Answered (2026-12-28, by the author; not yet looked at again)

- **M1, done.** `copy-since` is one cell by `steady-us`. `tests/lib/copies.fs` sets the time of day 11 minutes forward while a copy works; fault `copies-by-the-time-of-day`.
- **M2, done, and a little more than the repair proposed.** With that repair alone a caller that caught the THROW and walked again was told "ok" with 20 slots open, as their names still counted as known (tried). So the THROW now takes the way of a refusal: copies ended, unpublished slots closed, names forgotten; then it is passed on (`finally`, `lib/bounds.fs`). The test walks again after it and has the right answer. Faults `ahead-throw-leaves-copies`, `ahead-throw-leaves-names`.
- **L1, done.** `tests/cli/elab-all.fs` runs what a helper is given and sees one descriptor fewer (fault `helper-keeps-makers-pipe`); `elab_parallel.py` counts what a real helper holds: 9 names in `/proc/self/fd`, each accounted for, and 10 with your fault.
- **L2, done** as proposed; fault `ahead-owner-lost`.
- **L3, done.** `kept-default` refuses a list's option in `?plain-options`' words (`without-list`); fault `kept-default-names-its-switch`.
- **L4, done.** A line on standard error, one text for a fault and one for two proofs; fault `kept-fault-told-as-two-proofs`.
- **L5, done** by the header: with M2 the tables are empty whenever no walk runs.
- **The dictionary:** the note is corrected; `-m 32M` for every run is plan row 9.4.9zzzd, not done here, because it changes how every Forth run starts.
- The two suggestions of names (`memo-taken`, `jobs-to-helpers`) are not taken up.

## Second look

- Range `a8c62bc52..cff4336ed` (`tr-parallel`, five commits), 2026-12-28, the same Forth reviewer (Claude Opus 5.6, effort high).
- **GO.** M1, M2 and L1 to L5 are answered. New: 0 high, 0 medium, 4 low (S1 to S4). None has to hold up the join; S1 and S2 are one line each.
- An AI review does not replace the owner's approval.

### The answers

| Finding | Answer | Seen |
|---|---|---|
| M1 clock | `steady-us`, one cell; a test sets the time of day forward by 11 minutes | right |
| M2 THROW | `finally` with a `walk-ended` that also closes and forgets what is not published. That goes further than my repair, and rightly: a slot left open would count as known | the hook left on, and the forgetting left out: both caught |
| L1 a helper's way of the message | test in `tests/cli/elab-all.fs`; the end-to-end test asks the file's own process too | `['] noop` is caught now |
| L2 whose slot | `owner@` in the hash | the wrong owner is caught now |
| L3 words of a refusal | `elab --free 2 FILE` is told "a list's options with --all" | run |
| L4 silent second run | a line on standard error at once, and one in the report (text and JSON), which also says that the file's code ran twice | read; tests there |
| L5 tables | the header says why they need no teardown; true with M2 | read |

### New findings

**S1. On Gforth 0.7.3 the usual folder of the kept proofs is not closed.** `src/cli/kept-closed.fs`, `lies-in?`.
`folder-of` ends in `/`, the store's folder does not. Where the system can be asked that makes no difference; on 0.7.3 `same-file?` has only the text, and they differ.
Run there with a private HOME: `~/.cache/leanforth/kept-1.bin` and every new name in that folder are open, the file of `LEANFORTH_KEPT` is closed. No proofs are kept by a run
on 0.7.3, but a run on 1.0 of the same user believes what lies there. Repair, tried (closed on 0.7.3, `kept-closed.fs` passes on 1.0):

    : lies-in? ( c-addr u folder-addr folder-u -- c-addr u flag )
      {: a u f n :}  a u  a u folder-of plain-name f n same-file? ;

Links stay unseen on 0.7.3, as the header of `ways.fs` says; `kept-closed.fs` should say it too.

**S2. No working folder is taken for the root.** `src/lib/ways.fs`, `here-gone`.
When the folder cannot be told (its name is longer than 4,096 bytes, or it was removed) `get-dir` gives an empty text, and `x` is asked about as `/x`. In the long folder a file can be
made all the same (tried), so a guard is asked about the wrong name. The header promises true where the answer cannot be had. Rare. Repair, tried:

    : here-gone ( i*x way text -- i*x flag )   \ true: the system names no working folder
      name-most get-dir dup if rot way-along else 2drop drop true then ;

**S3. Three faults in `ways.fs` that no test sees.** The most links set to 2 in place of 40: a chain of three links to the store would then be open. The name not given back; the room for a
link's text not given back. Tests, tried: they pass on the code, and catch 39 links and both losses.

    \ Forty links one after another, as many as the system goes by, lead to the file.
    s" echo x > end; ln -s end n1; for i in $(seq 2 40); do ln -s n$((i-1)) n$i; done" in-shell
    T{ s" /n40" in-top file-opens?  s" /n40" goes  s" /end" by? -> true true }T

and, with `dup 0= negate blocks +!` after the test's own `allocate` and `: free ( addr -- ior ) -1 blocks +! free ;` after it:

    T{ blocks @  s" src/lib" way  blocks @ rot - -> false 0 }T

**S4. Small things.** `src/rt/io.fs` has `lf-rt set-current` twice in a row before `alloc-external`. In `tests/lib/ways.fs`, `s"  /home " passes?  drop` tests nothing.

### What was asked

- **Is `ways.fs` general?** Yes. It knows nothing of Lean or of the store: a name, a question, each name on the way. It has a caller, a header with an example, a test, and rows in both library lists.
- **Does it repeat something?** No. `folders.fs` compares two places and makes folders, `process.fs` asks about one name; neither follows links. It takes `before-char`, `after-char`,
  `slab-append`, `finally` and the new `link-text` from where they belong. `up?` and `folders.fs`'s `goes-up?` share only the text `..`.
- **Are its words right?** But for S2, yes. Its 40 links are the system's: 40 lead to the file; at 41 the way ends, and the system opens nothing either. A link of 800 parts that names itself ends after 32,062 names, 0.12 s. The
  nested use (a way inside a way) is sound: each has its own block. `defer way-along` is a forward reference, set once while loading.
- **`kept-closed.fs`:** asks the disk each time and keeps no state. Run as a user would: a file whose code writes, renames and removes the store gets "permission denied" three times; the report says so,
  status 2; the store stays whole and the next run uses it.
- **`io.fs`:** `io-state` is moved up, its bit 62 is far above the operations and tested against their number, and `io-closed!` is per context (the runtime makes no other). Its xt is asked before each open to write, remove,
  rename and save of a module file; `src/rt` has no other word that changes a file by name.
- **`process-stop`:** right. For a number that is no copy's it now sends signal 0, which reaches nobody, where before a branch returned. I would have kept the branch, which is easier to read; the reason given (no branch that no test can run) holds.
  `let-go` is marked before the copy's text is read, so no way out signals a number that the system may have given away.
- **The test left out on 0.7.3:** the reason is good for the test itself (there is no `setenv`). "There are no kept proofs there" is true of what 0.7.3 writes, not of what lies there: it hid S1. The guard is also loaded and set there.
  With HOME set by the shell, four names can be asked on 0.7.3 too.

### Faults, checks, style

15 planted, 12 caught, 3 are S3. No number was signalled but the two processes that one of my faults left behind, by their own numbers.
Passing on 0.7.3: `tests/lib/{ways,process,copies}.fs`, `tests/rt/io.fs`, `tests/bridge/ahead.fs`. `check-duplicates`, `check-lib-callers`, `check-portable-forth`, `check-layers` and `check-doc-links` pass; `check-forth-quality.py --strict` asks for
the log row of these five commits. `forth-metrics.py` over 10 files: 1,103 words, 59 % of one or two lines, 40 % of three to five, one of six (`planning-ended`), none without a stack comment. No new module-level state.
Not run: tiers, the end-to-end scripts, any file over Mathlib, any speed. Whether the guard is enough is the trust reviewer's question.

### Answered (2026-12-28, by the author)

- **S1, done** as proposed. `tests/cli/kept-closed.fs` asks it on 1.0 with `same-file?` comparing texts, as 0.7.3 does (fault `kept-closed-folder-as-text`); and on Gforth 0.7.3 itself, by hand with a private HOME: the store, a new name in its folder, the folder and the file of `LEANFORTH_KEPT` closed, two others open. The header says that links are not seen there.
- **S2, done** as proposed; the header names the case. Test: a working folder that was removed (fault `ways-nowhere-is-the-root`).
- **S3, done:** both tests, with three planted faults (39 links in place of 2).
- **S4, done.**
