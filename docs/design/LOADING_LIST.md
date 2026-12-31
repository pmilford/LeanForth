# A list of the last run's module files, to read them early

**Status: a design, 2026-12-31. Nothing is built.** A private trial gives the seconds; the paths and guards below were not in it. Whether it is built is decided by its seconds on a quiet machine, after the two smaller steps of branch `tr-speed-9` ([ADR 0041](../adr/0041-loading-with-workers.md), point 11). It would then need an ADR of its own or a new point in 0041, a trust review and the owner's yes.

## What it is for
A run of `elab` first makes the seeds ready (0.85 s, one thread) and only then learns from the file's header which module files it needs. Until then three of four processors have nothing to do. If the run knew at its start what the last run of this file read, the loading threads could begin at once.

Trial, busy machine (load 17 to 22), `--kept`, on top of the other two steps, middle of 3 or 4 runs: `import Mathlib` 16.3 to 14.0 s, `CategoryTheory/Core` 10.4 to 9.4, a small file 5.6 to 5.0. The same reports in every run. In the trial the list also had the files that only the judge needs (1,044 for Core), which today are read one after another; that part alone gave no clear gain.

## The rule
**The list says what to read early. It never says that anything is good, that a file is there, or that it is needed.** Each file is read once, or again by Lean's own import, in this run, into this process's own memory; it is hashed and walked there, as today. A file read early is handed over only when Lean's own import asks for it by exactly that path, with the same earlier parts (ADR 0041, points 5 and 6). What nobody asks for is let go and appears in no report and in no list of `--final`. So a wrong list can never make a verdict better than it is. It can cost time and memory; and, unless it is prevented, it could end a good run: the table below says how.

## Who writes it, and where
- The first process, which runs no code of a Lean file. It writes the list when its loading has ended and before the first copy is made, from what Lean's import rules asked for (the modules that `load-ahead` met), not from what a copy reports.
- In the folder of the kept proofs (`leanforth` in `XDG_CACHE_HOME` or `~/.cache`). `kept-closed.fs` already refuses a file's code to write, rename or remove anything there, by its name or through a symbolic link. A second name of a list made outside the folder (a hard link) it does not know, as it does for the kept proofs by their first bytes; a list would need such a beginning too. It does not stop other programs of the user. So the reader trusts nothing in the list.
- One list for each Lean file, named by the SHA-256 of its real path, written beside and then renamed (`partial.fs`). At most 100 lists; the oldest goes. For `import Mathlib` the trial's list, with whole paths, had 10,976 lines and 1.3 MB; names are shorter.
- With `LEANFORTH_KEPT` naming a file, or without a home folder, there is no list.

## What is in it
1. A first line with the format's version and the SHA-256 that says whose kept proofs are believed (LeanForth's source, seeds, Gforth).
2. The text of the Lean file up to the end of its header, as it was.
3. The number of files and the sum of their bytes.
4. A line for each module: a digit for what is needed of it, and its **name**, not its path.

It is used only if the first line is this LeanForth's, and the Lean file still begins with that header text. An import that was added after it is read as today; with one removed or changed the list is not used.

## What a bad list can do
| The list is | What happens | Guard |
|---|---|---|
| **wrong**: names modules that are not needed | they are read for nothing: time and memory | the header's text must be the same; the limits below |
| **old**: module files changed since | the new bytes are read, hashed and walked, as today | none is needed: no hash and no size of a file is taken from the list |
| **old**: a file is gone, or lies in another folder of `LEAN_PATH` now | the early read fails silently or is not asked for; Lean's import reads or reports as today | errors of early reads are never shown |
| **long** | time, memory | the list itself at most 4 MB and 100,000 lines, else not used. Before a file is read its size is asked and added to those of all threads; no more is read when that sum passes the recorded one, or half of what the system has free, or half of what this process may still take (`ulimit -v`) |
| **hostile**: names files outside `LEAN_PATH` | cannot be said | names, not paths. Each part of a name is refused if it is empty, `.` or `..`, or has a `/`, a `:` or a 0 byte. The path is made from a folder of `LEAN_PATH`, the name and one of the five endings. A link inside a folder of `LEAN_PATH` is followed, as Lean does |
| **hostile**: leads to a pipe or a device, by a link or a planted file | today's reader would wait at a pipe for ever | only a plain file is opened (`plain-file?`), and the opened file is asked again by its number; opened without waiting |
| **hostile**: names one file many times | read once | the table of names already met |
| **hostile**: names a module file made to crash the reader | the walk refuses it, and it is passed over. But a fault that is none of the reader's own refusals (a memory fault) ends the whole run today, with status 5: right for a file that Lean asked for, wrong for one that only the list named | such a fault in an early read ends the early reading and nothing else; the file is read again if Lean asks for it, and then counts as today |
| **not whole**, or not a list | not used | the count of lines must agree |

A module file that is replaced by another (renamed over) between the early read and Lean's request gives the older bytes, whole; one that is written in place during the read can give a mixture. Both can happen today too, with a shorter time between: the hash and the walk are of the bytes in memory, whatever they are.

Memory that is taken early can also be missing later, so that a run ends with "a resource limit" that would have accepted without the list. That is what the limits on the bytes are for.

## `--final`
**A final run neither reads nor writes a list.** Nothing in it could change the verdict, by the rule above. But a final run's promise is that it opens nothing that an earlier run left behind, and that is worth more in one short sentence than about a second. If the owner wants the second, the rule holds there too.

`warm` reads its imports once, so it gains the same second at its start and nothing later. A list of files (`--all`) and `build` do not use it.

## What is hard about it
1. **Threads beside a working main thread.** Today the main thread only waits and hands out jobs while the workers read, and a test runs the workers with the whole dictionary closed to writing. With this the main thread makes the seeds ready meanwhile: it compiles, writes the dictionary, and changes words from "compile me first" to their code. Every word and variable that the reader uses must be shown to be untouched by that. The trial ran without a fault 28 times; that shows little. The test would close to writing the pages of the reader's own words and data, and let the main thread go on.
2. **Ctrl-C.** The loading does its rounds whole (ADR 0041, point 9), the making of the seeds does not. Each way out of it, by Ctrl-C, by an error or by a status, has to stop the pool first.
3. **Copies.** None may be made while a thread runs. The first one, which reads the header, waits until the early reading has ended; for a large list that is after the seeds are ready.
4. **Memory.** For a file that stops at its header (a mistake in line 1) up to 7.7 GB would be read for nothing.

## Size and decision
About 150 lines with the guards (60 in the trial without them), as many of tests. **Recommendation:** build it only if, on a quiet machine and on top of the two steps of `tr-speed-9`, it saves at least 1 s of `import Mathlib` or half a second of a small file. Its cost is point 1, which is a new kind of sharing between threads in the process that the judge is copied from.
