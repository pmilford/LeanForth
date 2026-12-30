# Forth review: `leanforth warm` (branch tr-warm)

Range reviewed: `5b14c87ef..579986050` (for the log `18b876645..579986050`, with the answers to W1 to W6 of the review of tr-wait).
Reviewer: the independent Forth reviewer (Opus 5.6), 2026-12-29. Read only; all runs in private clones.
Findings: 0 high, 4 medium, 6 low. **GO WITH CHANGES** (M1 to M4 before the merge; M4 is duplication, which blocks by our rules).

No case was found in which a wrong attempt was accepted, answers changed places, or a process stayed behind.

## Medium

**M1. Each question leaks its text, in both processes that live long.** `src/lib/helper.fs:87` (`hp-sent`) and `:101` (`hp-anew`) call `slab-init` on
a slab that already holds memory. `slab-init` erases the record; `src/lib/slab.fs` says "It must not be given a slab that holds memory: slab-free first".
Measured with real runs (private memory of the clean and of the waiting process):

| Attempts | clean process | waiting process |
|---|---|---|
| 200 with a text of 100 bytes | 1003 to 1003 MB | 1056 to 1057 MB |
| 40 with a text of 2 MB | 1010 to 1085 MB | 1058 to 1133 MB |
| 6 that print 16 MB each | 1065 to 1145 MB | 1106 to 1187 MB, 16 MB for each |

A message may have 256 MB (`copy-most`), so a few attempts that print much can fill the machine; `--max-memory` does not count it.
Repair, tried: the six attempts then stay at 1065 and 1106 MB, and `tests/lib/helper.fs` and `tests/cli/elab.fs` pass.

    \ in helper-init, once:
      1 copy-most 256 + 2dup hp hp-came slab-init throw  hp hp-frame slab-init throw
    \ in hp-sent, in place of its first line's slab-init:
      {: a u hp :}  hp hp-frame slab-clear
    : hp-anew ( helper -- ) 1 over hp-serial +!  hp-came slab-clear ;

Test: ask twice with a long text and compare `slab-block @` (or the process's memory) after both. My fault "helper-free does not free the frame" passed too: no test asks about memory.

**M2. Ctrl-C while the file of an attempt is read is lost.** `src/cli/warm-request.fs:121` has `['] slurp-file catch`, which also takes Gforth's -28. Case: the request `fifo`
(a named pipe), then signal 2 to the command: the answer is `line-refused`, "the file cannot be read", and the command goes on. WARM.md: "so does Ctrl-C at any time".
Repair, tried (status 130 then): `['] slurp-file catches?` of `src/lib/outcome.fs`, made for this. Test and planted fault with it.

**M3. The memory limit of an attempt can be lost and no test sees it.** I set the limit to 0 (none) in `question-read` (`src/cli/warm-attempt.fs`) and in `check-limits` (`src/cli/warm.fs`):
`tests/cli/elab.fs` passes with either, and `tests/elab/elab_warm.py --part asks` with both ends with "0 failures". Its attempt wants some 16 GB, and the
test takes any of four statuses, so it passes whatever ends that attempt. Repair: an attempt that needs some 600 MB, accepted without `memoryMB` and not accepted with `"memoryMB":200`; for the check, a double that asks
`copies-limits!`'s values. Two planted faults.

**M4. Two things are written again.**
- `text-among` (`src/cli/warm-request.fs:55`) is `texts-index` of `src/lib/texts.fs`, and slower (`texts-at` walks from the start for each entry). Tried, tests pass, with a field `2 cells +field rq-sought`:

      : same-text? ( a-addr c-addr u -- flag ) rot 2@ compare 0= ;
      : text-among ( c-addr u table -- i | -1 )
        -rot rq rq-sought 2!  rq rq-sought ['] same-text? rot texts-index ;

- `-28 constant ctrl-c` (`src/cli/warm.fs:323`) is `user-interrupt` of `src/lib/outcome.fs`.

## Low

- **L1. A question has no time limit.** `helper-ask` writes with `fd-write-all`, which waits for as long as the waiting process does not read. Case: that process stopped by signal 19, a text of
  300 KB, `--max-seconds 5`: no answer in 40 s, and the end of the input does not end the command (Ctrl-C does). With a small text the answer `limit` comes after 7 s, as it should. I know of no
  way in which that process stops by itself. Repair: `helper-ask ( ms c-addr u helper -- outcome )`, writing at most 4096 bytes after each `polls-wait` for room.
- **L2. A named pipe as `file` stops everything:** the open waits until somebody writes, no limit applies, and the end of the input does not end the command. A folder, `/dev/zero`, `/dev/stdin` and
  `/proc/self/environ` are refused at once. Repair: ask `name-stat` first and take regular files only.
- **L3. A memory limit is answered `fault`, 5,** ("INTERNAL PANIC: out of memory"), while WARM.md has `limit`, 3, "a limit of time or memory". Seen with an attempt that doubles an array under 1500 MB,
  and with `"memoryMB":1`. Correct the table, or tell such an end by `copy-over?`.
- **L4. Three more faults that no unit test sees:** `check-limits` gives the check the whole time in place of what is left (WARM.md promises the rest); `hp-named` does not clear the descriptors of an
  earlier start, so a helper made again may keep one of its maker's; `copies-heard` does nothing (`tests/lib/copies.fs` passes; `tests/cli/elab.fs` does see its absence where the index is made).
- **L5. `file` and the module's name.** A file `nul.lean` is refused by `elab --kept` and by Lean ("module name 'nul' is not portable") and accepted by `warm`, which takes the start file's name.
  WARM.md says so for `text` only, beside "the same verdicts". One sentence at `file`.
- **L6. A reader who has gone is noticed when the attempt ends:** 18.9 s with a limit of 20 s. Nothing stays after it. Say so in WARM.md, or look for the closed way in `hp-looked`.

## What was tried and holds
- **Many attempts:** 200 small ones with one `warm`, all accepted, each with its own id; time for one 0.8 s for the first ten and 0.5 s for the last ten (other programs ran too). At most 40 descriptors were allowed, so none leaks.
- **Order:** six attempts, `status`, `end` and one more sent at once: eight answers in order, then the end; what follows `end` is not answered.
- **About 50 requests:** empty and blank lines, no such file, NUL, bytes that are not UTF-8 in the line, in the name and in the file (accepted there, as Lean and `elab` do), CRLF, cut JSON, 100,000 open brackets, double and
  escaped keys, all limits at their edges, ids of 0, 1, 200 and 201 bytes, a line of 4 MiB and one byte more, no last line feed. Each got one answer that fits.
- **Ends:** an attempt that loops, sleeps, prints without end or takes memory; signal 9 to the attempt, to the waiting process during an attempt and at rest, to the clean process; the input closed during an attempt (it is
  answered, then status 0); Ctrl-C while nobody reads the answers (130). One second after the end no process was left.
- **The answers to W1 to W6:** read; seven of the branch's faults for them run, all caught. Closed.
- **My faults:** 21 planted, 14 caught, 7 missed. Six are in M1, M3 and L4 (two of them are M3's). The seventh, no `?rows-saved` after an attempt, changes little: `all-copied` does the same.
- **Tests run:** `tests/lib/{helper,fd-lines,message,process,copies}`, `tests/bridge/{kept,kept-store,module-view}`, `tests/cli/{warm-request,elab}` on gforth 1.0.0: status 0. On 0.7.3 the five libraries, `warm-request` and `module-view`: status 0.

## Reuse
Searched: `LIBRARY_WORDS.md`, all of `src/` by name and shape for text tables, JSON members, line readers, ways to a process; `check-duplicates.py` (none new) and `check-lib-callers.py` (all used).
M4 is what came out. `helper.fs` rests on `copies.fs` and `message.fs` and copies neither; `fd-lines.fs` has no twin, since the other line readers need a fileid. As a library pair `helper.fs` is fit for others once M1 is repaired.

## Forth style
`forth-metrics.py` on the five new files: 181 words, 43% of one or two lines, 56% of three to five, none longer, no word without a stack comment, no `VARIABLE`; state is in four context records with teardown.
The ratchet file grew by the entry of `warm-attempt.fs` (4 deep shuffles, 4 return-stack uses, 3 `import:` lines for Lean's functions, which the script counts as globals); nothing existing grew. `check-portable-forth`, `check-layers`, `check-doc-links`: clean.

## Not looked at
`import Mathlib` (all my runs import a part of Init), the parts `same`, `closed` and `ends` of `elab_warm.py`, `--jobs` above 1, gforth-fast for the unit tests, the figures under "Measurements". Main's own changes in the range's sources. A review of trust is separate.

## Answered

By the author, on the branch; no reviewer has seen it. Faults are in `tests/mutants/faults.d/tr-warm.toml`.

- **M1** taken as proposed. `tests/lib/helper.fs` asks twice with 300,000 bytes and compares the two blocks, in this process and in the helper, and looks that nothing is left after `helper-free`. Faults `warm-frame-made-anew`, `warm-came-made-anew`, `warm-frame-not-freed`.
- **M2** taken: `catches?`. Test in `tests/cli/warm-request.fs`; fault `warm-ctrl-c-swallowed`.
- **M3** taken: an attempt that asks the system for 300 MB, given under 1000 and refused under 100; a loop that must end by its own limit and not by the late answer; the three limits that the check gets. In `elab_warm.py` an array of 640 MB, accepted without `memoryMB` and not with 200. Faults `warm-attempt-no-memory-limit`, `warm-attempt-no-time-limit`, `warm-check-no-memory-limit`, `warm-check-whole-time`.
- **M4** taken: `texts-index`, `user-interrupt`.
- **L1** taken: `helper-ask` has a limit and writes pieces of 4096 bytes when there is room (`poll-room!`). Fault `warm-question-waits`.
- **L2** taken: only a plain file is opened. Fault `warm-pipe-opened`.
- **L3**: the table of WARM.md is corrected, as `elab` gives 5 there too (ELAB.md).
- **L4** taken: tests of the three; faults `warm-check-whole-time`, `warm-kept-ways-stay`, `warm-prints-unread`.
- **L5, L6**: said in WARM.md.
