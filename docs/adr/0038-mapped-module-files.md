# ADR 0038: module files mapped, not copied, in runs that are not final

Approval status: proposed 2026-12-30, **tried and rejected** the same day; never approved. *Why, in short:* a change on the disk can go unseen (two holes were found, one gave a false theorem as accepted), and no question to the system closes the second. Every run reads each module file once into its own memory, as before. The code was built on `tr-speed-8`, switched off in batch 6, with which it came to `main` unused (2026-12-31), and taken out on `tr-load`, for batch 7; the last commit in which it is at work is a38d1c7e1. K14 of [ADR 0029](0029-kept-results.md) stands unchanged.

## Why it was rejected
A mapped file is read again from the disk whenever the system has dropped a page. So every use rests on the promise that a change on the disk is noticed (point 3 below). It is not, in two ways:

1. **A write through an older mapping.** A program of the same user that mapped the file for writing before us, and has already written to that page, changes a byte that our mapping sees too, and the system gives no new time of change (seen). The trust review had `False` accepted with `--kept` this way. The lease of point 1 closed it, since such a file is then refused and read; so the design needed one more promise of the system for each hole found.
2. **Exchanged blocks.** ext4 lets any user who may write two files exchange their blocks (the ioctl `EXT4_IOC_MOVE_EXT`, made for defragmenting). The file then has other bytes and the same number, size, time of writing **and time of change**. The review of batch 6 did it (Linux 6.18 on WSL2, no administrator's right; [review](../development/forth-reviews/2026-12-30-batch-6-joins.md), finding 10): `elab --no-kept` said `accepted`, `"proved":true`, status 0, of a theorem that is false of the module that was opened and that pinned Lean refuses. `False` itself was not reached; that it cannot be is not shown. `--final`, which never mapped, refused the theorem.

No question about the times of a file can find the second, so asking more often is no repair. Nor is a hash of the pages after the last use: a page can be dropped and read again between two exchanges, and the hash sees only the bytes of its own moment.

**Reading in place was tried instead** (2026-12-30, evening, not built): the file is read once into private memory at the address it was saved for, so that no pointer needs a change and the disk no longer matters. That closes both holes, but gains almost nothing by itself: 0.3 to 1.3 % of the instructions of `--final` and `--no-kept`, no time. With the list of [ADR 0039](0039-checked-module-files.md) it gains instructions and hardly any seconds; the figures are there. What takes the time is loading 7.7 GB, and that is shared among processors instead ([ADR 0041](0041-loading-with-workers.md)).

What follows is the design as it was built.

## Context
A run of `elab` over all of Mathlib reads 54,880 module files, 7.7 GB, into memory of its own. Copying them costs no instructions of ours but much time of the system: 8 to 9 of 30 s in a run of one `ring` proof (load 10), 2.1 million page faults, and 8.5 GB of memory. Lean maps the files instead: each was saved for an address of its own, and when it lies there, no pointer in it needs a change. A trial (`.claude/work/speed/REPORT-NEXT.md`, step 3) brought the system's time to 3 to 4 s.

## Decision
1. **When.** In `elab`, `convert` and `warm`, but never with `--final`, in its processes or its `--all`: a final run reads every file into its own memory as before, hashes those bytes and uses them. Other commands do not map. A file is mapped only when all of this holds; else it is read as today, with today's messages:
   - the host is Linux on x86-64 (`process-copies?`), so that the system call is there;
   - the header is whole, Lean's, of version 2 and of the pinned build;
   - the base address in it is one that Lean gives: a multiple of 64 KiB below 0x7f0000000000;
   - the file is on ext2, ext3 or ext4, as the system says of the open file (`fstatfs`). There rule 3 was tried (`tests/rt/region-mapped.fs`). Another file system joins when that test has passed on it;
   - nobody has the file open for writing, or mapped so. The system tells: it gives a lease for reading (`fcntl`, `F_SETLEASE`), handed back at once, only then. It refuses one for a file of another user too; such a file is read;
   - the last change of the file is more than 2 seconds past (else a change right after could have the same time);
   - the system gives exactly that address.
2. **How.** `mmap` with `MAP_PRIVATE` and `MAP_FIXED_NOREPLACE`, as Lean does (`module.cpp` 520-540). What the run writes (the 2,415 big numbers of Mathlib, brought into our layout) goes to pages of its own, never to the file. Every object is still looked at and refused by the same walk; where a pointer is right already it is not written.
   The order counts: the clock, the file's record, the lease, the mapping. At the lease all writes are over, so what is mapped is whole. A write between the record and the lease gave a time that the record does not have; a later one has to open the file anew, and its time is at least the clock's reading, 2 seconds past the record's. So each is found, also when this process is held up for seconds between two steps. The first repair, `sync_file_range` before the record, saw the old mapping but not the slow write; with the lease it has nothing left to do, and is gone.
3. **A change on the disk is found before a verdict.** What the system says of a file (its number, size, times of writing and of change) is noted when it is opened. Each process that is about to report asks again for every file that was mapped. Is one another, or gone, nothing counts: the run says that a module file changed while it was used, and ends without a verdict (status 2). When Lean reported errors, the question is asked again before that is said. The same is asked before rows of kept proofs are written; then none is written.
   A run that stops early gives a report too, of what the kernel took until then. All such ends lead through one word, `.stop` in `src/cli/elab.fs`: it asks before it tells or counts a declaration, and once more after it told them. When the question cannot be asked any more, the answer is that the file changed. (Until the review of the joins of batch 6 `.stop` did not ask: a file that wrote over an import and ended its own process had a theorem "accepted" that the new bytes gave, with status 2.)

## What can go wrong
| Case | What happens |
|---|---|
| The address is taken, by another file or by our own memory | `MAP_FIXED_NOREPLACE` refuses and replaces nothing: the file is read as today. A kernel before 4.17 does not know the flag and gives another address: that mapping is given back, and the file is read |
| The base address in the file was altered | Outside Lean's range: read as today. Inside: it is mapped there if the place is free, and every pointer must then name an object of the file or of a part read before, as today; one that does not is refused. A base chosen to be in our way can take no memory that we have, only an address that we would have got later; the system then gives another |
| The file is written over while it is mapped | Pages not yet looked at, and those not written by us, show the new bytes. A write sets the file's time of change, so the question before the report finds it: no verdict. (Not so an exchange of blocks, above) |
| The file is replaced by another of its name (what Lake and Lean do: they write beside it and rename) | The mapped file stays whole, but the question finds another file: no verdict, run again. Today such a run went on, with the old bytes. That is stricter, not wrong |
| The file is cut short | Touching a page past its end is a signal (SIGBUS), which Gforth makes a THROW: the run ends as an internal fault, without a verdict. If no such page is touched, the question finds the change |
| The file is changed and put back before the question, bytes and times | Found when it is written in the ordinary ways: a program can set the time of writing back, not the time of change (ten ways tried, the review of the joins). **Not found when its blocks are exchanged with another file's** (above) |
| The THROW falls where a THROW is caught | The question before the report is asked in any case, and finds the change: that is the guard. (The checker's own catches also make an internal fault of a code that they do not know, but nothing rests on that) |
| A program of the same user has had the file open for writing, or mapped so, since before the run, and writes to it during the run | The lease is refused, and the file is read into memory of our own. (The trust review had `False` accepted with `--kept` through such a mapping, M1; the Forth review's second look saw one slow `write` unseen, N1: ext4 gives the new time when a write begins, and its bytes can come seconds later) |
| A program changes the file after the last question | Not found; no verdict rests on what is read after it |
| A device writes straight into the file's pages for a program that has closed and unmapped the file already (direct input still under way) | Not found, and not tried. Such a program must have begun it before the run |
| Another file system than ext2 to ext4 (network and Windows drives, memory, xfs, btrfs) | Nothing is mapped: read as today |

## Every way a run ends, and its test
| End | What asks | Test |
|---|---|---|
| The file's own end; Lean's errors | `report`, `errors`, `accepted-all` | `tests/cli/elab.fs` (`changed-at-n`); `elab_mapped.py` |
| The file ends its process (`IO.Process.exit`), before or after an error | `.stop` | `tests/cli/elab.fs` (`ends-late`); `elab_mapped.py`, `ends` |
| A runtime word that is missing, code that cannot be compiled or needs the interpreter, a deadlock, too many waiting tasks, a seed that cannot be read | `.stop` | `tests/cli/elab.fs`, one case each (`silent?`) |
| No stack left, a wrong address, an uncaught exception, an internal fault | `.stop`, which counts nothing after a fault anyway | the same; no stack left also in `elab_mapped.py` |
| A limit of time or memory, a signal, a checking process or helper that dies | nobody: that process has no report. The one that waits for it says that it was lost, and counts nothing | `elab_mapped.py` ("no end", `--max-seconds`); lost processes: `tests/elab/elab_all.py` |
| `--no-kept`, `--json`, `-o`, `--compare`, `--kept`, `--all` | the process that gives the verdict asks for all files mapped in it or in the one it is a copy of | `elab_mapped.py`, each with each end above |
| The lease | is handed back before the file is mapped; nothing rests on it later | `tests/rt/region-mapped.fs` |

## What it gives (2026-12-30)
`elab --no-kept`, gforth-fast 1.0.2 with machine code, one processor, each pair of reports the same byte for byte. The instructions stay the same: what goes is the system's work, copying and clearing pages. The machine was busy (load 11 to 18), so the seconds are rough.

| File | page faults | the system's time |
|---|---|---|
| two short proofs after `import Mathlib` | 2,133,000 -> 405,000 | 8.5 -> 4.2 s; 11.5 -> 7.6 s |
| `Mathlib/Data/Nat/Digits/Defs.lean` | 681,000 -> 224,000 | 2.6 -> 1.3 s |
| one `omega` proof | 205,000 -> 120,000 | 0.9 -> 0.7 s |

(Measured with the mapping on; none of it is gained while it is off.)

The lease costs 0.05 s for the 7,632 files of Lean's library (the Forth review's run).

Memory that is mapped belongs to the system's file cache, so runs beside each other share it.

## What it does not change
Which files are refused, and the texts; what a final run does; Gforth 0.7.3, other processors and systems, where all is read as before. `CompactedRegion.isMemoryMapped` is now true for a mapped file, as in Lean.

## How it is tested
The tests of whole runs below are those of 73be63ee1; since it is switched off `tests/elab/elab_mapped.py` shows that a change on the disk does nothing.

`tests/rt/region-all-mapped.fs`: all of the reader's tests on mapped files, over 200 of them, each malformed one refused with the same text. `tests/rt/region-mapped.fs`: the address taken; a base outside the range or not a multiple; a young file; one of another size; a file written over, replaced, deleted and cut short after it was mapped; open for writing or mapped so by another; one on a file system in memory. `tests/elab/elab_mapped.py` (`make test-elab-mapped`): whole runs whose own code writes over, replaces, cuts short or deletes an import, or beside which another program spoils it, by `--no-kept -o`, `--kept` and `--all`: no verdict, no module file, nothing kept; `--final` is not disturbed. Planted faults: `tests/mutants/faults.d/tr-speed-8.toml`.

## Alternatives
- *Hash the pages after use.* 1 to 6 s for Mathlib, and no proof of what was read before (above).
- *Map and touch every page for writing.* That is the copy we want to save.
- *Ask only at the end of the import*, as `--kept` does today: the pages are read all through the run.
