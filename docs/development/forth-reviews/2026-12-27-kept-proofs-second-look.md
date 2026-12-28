# Forth review, second look: kept proofs, slices 2 and 3 (`elab --kept`, `--kept --all LIST`)

Range: `7150de7ed..0c3e2091b` (branch tr-kept-3); new since the first look: `7fff0fbfb..0c3e2091b`. Reviewer: the same
independent Forth reviewer (Opus 5.6), in private clones. The first look and the author's answers are in
[2026-12-27-kept-proofs.md](2026-12-27-kept-proofs.md).

**Findings: 8. High 0, medium 3, low 5.** Verdict: **GO WITH CHANGES**: S1 to S3 before `main`; S4 to S8 before `main` or
as plan rows. K6 at the join with tr-write, as agreed. An AI review does not replace the owner's gate.

## Findings

**S1, medium. K1 holds for what is in the place when it is asked, not for a race, nor for the names beside it, nor for a link.**
`src/bridge/kept-store.fs`. All three run, on this head:
- *Race.* `kept-write` asks `kept-place?` once, then reads, joins and writes, then `renamed` renames over whatever is there.
  With the place free at the question and a text of the user's put there afterwards (`keys-known all-out path me put-mine`, as the
  author's own test does it with a folder), the answer is ok and the text is replaced by the store. In a list the code of
  files runs at that time, so ADR 0029, amendment 11 ("one that the file's own code put there while the run went on stays
  too") is true only outside this window.
- *The names beside it.* `sections.fs` opens `PATH.PID.partial` with `create-file`, which empties a file of that name and
  follows a link. With `k.bin.PID.partial` a link to `precious.txt`, `kept-write` gave no reason, `precious.txt` had become
  the store, and `k.bin` was the link. The number must be guessed, so by accident this is very unlikely; in a folder that others
  can write it is a known attack. On tr-write `partial.fs` deletes an old file of that name instead: better for the link,
  but it still deletes what is not ours.
- *A link in the place.* `kept-place?` follows it: a `k.bin` that is a link to a store elsewhere (or to nothing) passes,
  and the rename puts a plain file in place of the link. The store it named stays, unused, and the user's link is gone.

Repair, tried (`repair-second-look.patch` beside this file; the three cases then leave every file and link as it was, and
`tests/bridge/kept-store.fs` passes). In `src/lib/process.fs`:
```forth
\ A new empty file for this user alone: not 0 when anything has that name, a link too.
: file-claimed ( z-addr -- errno | 0 )
  193 384 nr-open call-3 dup 0< if negate else fd-close 0 then ;   \ write, create, new
```
In `kept-store.fs` both names are claimed before the writing (`names-claimed?`), the place is asked again directly before
the rename (`put-there`), and `kept-place?` asks the link itself (`file-stat` with false). What is left is the moment between
that last question and the rename; `renameat2` with "no replace" (`file-placed` in the patch, not called there) closes it where
nothing was in the place. At the join `partial.fs` should claim its name in the same way (a `partial-made` that does
not delete), and then the unlikely remainder is gone for tr-write's files too.

**S2, medium. When the list saves is almost untested.** Planted, each missed by the test named:
- `copies-served` without `?rows-saved` (`src/cli/elab-all.fs:526`; `tests/cli/elab.fs`): no save while the library is planned, which can take
  minutes; the test double has no `Eq`, so its runs have no library.
- `keeping-ended` without `epoch-seconds kr kr-saved !` (`src/cli/kept-run.fs`; `elab.fs`, `elab-kept.fs`): after the first minute the store is
  read and written, and every slot looked at, at every step. Test: `70 saved-ago keeping-ended saving-due? -> false`.

The code itself is right here: with `save-every` 0, so a save at every step also in the middle of a plan, a list of three
files with built modules gave the verdicts and counts of an ordinary `--kept` run (first 1648 constants, then 469 and 62 by
statement), and the two stores had the same 688 rows of 34 modules.

**S3, medium. Three more faults that no test sees.**
- `kept-on` without clearing the reason (`src/bridge/kept.fs:169`; `kept.fs`, `elab.fs`): a list whose store was damaged says "kept proofs not
  used: its file is damaged" for later files that did use rows. Test: `s" a reason" kept-off kept-on kept-why nip -> 0`.
- `library-checked#` without `library-stated# -` (`elab-all.fs`; `elab.fs`): the statements are counted as checked. That is a sentence
  to the user on what was checked. `elab_kept.py` asks only for "fewer", which 469 + 62 is as well. Assert the sum.
- `file-read` without `false ksf st-short !` (`kept-store.fs`; `kept-store.fs`): after one lack of memory at the reading the first write is
  refused too. Test: a short reading, then memory, then `write silent?`.

**S4, low. `rows-said` and Ctrl-C, a broken library.** `rows-said` with `catch` in place of `caught` and `library-rows` without
`library-broken? 0= and` are missed as well (`elab-kept.fs`, `elab.fs`). The second is a second bar beside `rows-possible?`; test or say so.

**S5, low. `kept-place?` takes every failure of the system's answer for "nothing is there".** A folder it may not enter
(tried: true), and a host without the call (errno 38: 0.7.3, or not x86-64). The writing fails, or `--kept` is refused before,
so nothing is lost today; the word's own text promises more. Only errno 2 and 20 are "nothing" (in the patch: `nothing-there?`).

**S6, low. The minute is measured by a clock that can be set.** `saving-due?` takes `epoch-seconds`; set back by an hour, a
list writes nothing for an hour but at the end. `steady-us` (`src/lib/process.fs`) is there for this: `steady-us 1000000 /`.

**S7, low. `caught` is general and in the bridge.** It has no Lean in it, and `src/bridge/words.fs` is not where the next one looks.
Move it with `user-interrupt` to `src/lib/outcome.fs`. One copy is left that still takes Ctrl-C for a fault: `?two-proofs`,
`src/cli/elab-all.fs:393`: `['] item-imports catch 0<>` should be `['] item-imports caught`.

**S8, low. `open#`** (the descriptors open in this process) is now written the same in `tests/bridge/kept-store.fs:171` and
`tests/lib/file-sums.fs:57`, and in other forms in `tests/lib/task.fs:318`, `tests/rt/io.fs:276` and `tests/cli/elab-runs.fs:23`. One word in `tests/support/`.

## The answers to the first look

| | Holds? |
| --- | --- |
| K1 | In the ordinary case yes: status 4 before a check, a text, folder, pipe and unreadable file stay, mark and format 2 as proposed. The rest is S1 |
| K2, K3 | Yes. Every THROW but -28 is a reason; the report stands once; a short reading does not write. SIGTERM is not swallowed by `caught`: it ends the process (tried) |
| K4 | Yes: the test makes the session again, the `equivalent` is gone, the new reason is right |
| K5 | Yes: each of the seven has a test and a planted fault, by reading; I did not run the author's faults again |
| K6 | Open by agreement. `epoch-seconds` replaced its three copies; check-run.fs:861 is a difference of times, no fourth copy, my first report was wrong there. `limbs-or!`, `there?`, the slab words, `folder-made` and the renaming words are still twice |
| K7 | Yes, in ELAB.md |
| K8, K9 | Yes |
| K10 | Yes, and a fault in the limit is caught |

## The list part

- One process reads and writes. The copies never call `keeping-ended`; they are made when no save goes on (one thread, and a
  save is a word that ends before the next `copy-made`), so no copy is born with the store open or with the changed umask.
- *Full disk*, a real one of 24 KB: "its file could not be written", the old store byte for byte as before, nothing left beside it.
- *Killed:* the old store stays; `PATH.PID` or `PATH.PID.partial` can stay beside it, which ELAB.md says.
- A write believes nothing that it finds (`st-found` is read only by `joined-row`), as amendment 2 says.

## The four blocks after the last coverage run

Of the commits after it only `2364ccf99` and `85c4fb489` change what source does. `begins-ours?` lost its branch for a read
error and counts one byte in its place: the same answer, "no such file". `?kept-place` had its words in the wrong order and now names
the file, with a test. `8d3df8df1` only splits words. Nothing that a user needs was taken out. I did not repeat the coverage run.

## Reuse

Searched by name and shape in `src/`, LIBRARY_WORDS.md and tr-write: catching with a flag, seconds and clocks, owner and umask, lists of names dumped.
`stat-owner`, `process-user`, `file-rights!`: no earlier word; in the right library beside `file-stat`. `all-dumped`: its two copies are gone,
no third. `library-stated#`: over `count-index`, as its neighbours. `epoch-seconds`: over `wall-clock`, right. `caught`: S7.
`check-duplicates.py` (none new) and `check-lib-callers.py` are clean.

## Style, state, hosts

Metrics of the 12 changed files outside the kernel: 601 words, 59 % of one or two lines, 40 % of three to five, none longer, each with a stack comment. New
state: `kr-saved`, `st-found`, `st-short`, all in context records with a teardown; no new global. Outcomes are of the one vocabulary.
`tests/hosts-excluded.txt`: both reasons are true. On 0.7.3 `kept-store.fs` stops at its first store that should be believed, and
`elab-kept.fs` at `>string-execute`. `tests/bridge/kept.fs` and the tests of dates, process and file-sums do run there, and pass.

## Run and not run

Run (Gforth 1.0, `nice -n 5`, one or two processes, own stores): the probes of S1 with and without the repair; SIGTERM in `caught`;
the full disk (a tmpfs in a user namespace); two lists of three files, `--kept` twice each with saves each minute and at each step, plain once;
12 faults of mine for 10 places: 3 caught, 7 places missed (S2 to S4); `kept-store.fs`; the five test files above on 0.7.3; metrics, duplicates, callers,
`--strict` with the row of `LOG-row-2.md`.

Not run: the tier, coverage, `tests/elab/*.py`, the author's 44 faults, two lists at once, a kill during a write, long lists, a clock
set back. The walk through whole blocks (V1, `module-view.fs`) I read for form only: it belongs to the trust review.

## Answers (2026-12-27, by the author, on tr-kept-3)

In `aef28c629` and the commits after it; not looked at again yet. The second look of the trust reviewer (X1 to X4) is answered with them: ADR 0029, amendments 8 to 11 of slice 3, and ADR 0025, amendment of 2026-12-27.

- **S1** done for the store, the module files of `-o` and all of `sections.fs`, by `src/lib/partial.fs`: the unfinished file is made with `O_EXCL` (`name-claimed`), put in place by a rename that replaces nothing (`rename-new` over `name-placed`), and what is there is asked about (`may-place?`, `lstat`, so a link is no file of ours) directly before the plain rename (`partial-place-if`). What remains is said in the header of partial.fs. Hosts without the calls use the File words. The converter is on another branch and takes `partial-place-if` at its join.
- **S2, S3** done: the tests that the review names, each with a planted fault; `library-checked#` by its value.
- **S4** done: both have a test and a fault (`rows-said-takes-the-stop`, `rows-of-a-broken-library`).
- **S5** done in `may-place?`: only errno 2 and 20 are "nothing there"; what cannot be looked at is refused; a host without the call asks the File words.
- **S6** done (`steady-us`). **S7** done: `caught` and `user-interrupt` in `src/lib/outcome.fs`, `?two-proofs` uses it. (At the join the word became `catches?`: as a public word of the library `caught` hid the helper of that name in ten older tests, of which at least five then failed.)
- **S8** done: `tests/support/open-files.fs`, in four tests. `elab-runs.fs` keeps its own word, which counts something else (files that can be sought in, not pipes).
- **K6** done: `folders-made`, one unfinished name, `bits-join` for `limbs-or!`, `file-opens?`, `slab-open`.
