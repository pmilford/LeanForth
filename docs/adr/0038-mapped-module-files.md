# ADR 0038: module files mapped, not copied, in runs that are not final

Approval status: proposed 2026-12-30. It changes how the input of the checker is read, so it goes into `main` only with the owner's yes. It amends rule A4 of the draft ADR 0032 (branch `tr-start`, never merged), "a file is never mapped", for runs without `--final`, and K14 of [ADR 0029](0029-kept-results.md): the sums of kept proofs are still made of the bytes in memory, but those are now the mapped ones, so point 3 below asks once more before a row is written.

## Context
A run of `elab` over all of Mathlib reads 54,880 module files, 7.7 GB, into memory of its own. Copying them costs no instructions of ours but much time of the system: 8 to 9 of 30 s in a run of one `ring` proof (load 10), 2.1 million page faults, and 8.5 GB of memory. Lean maps the files instead: each was saved for an address of its own, and when it lies there, no pointer in it needs a change. A trial (`.claude/work/speed/REPORT-NEXT.md`, step 3) brought the system's time to 3 to 4 s.

## Decision
1. **When.** In `elab`, `convert` and `warm`, but never with `--final`, in its processes or its `--all`: a final run reads every file into its own memory as before, hashes those bytes and uses them. Other commands do not map. A file is mapped only when all of this holds; else it is read as today, with today's messages:
   - the host is Linux on x86-64 (`process-copies?`), so that the system call is there;
   - the header is whole, Lean's, of version 2 and of the pinned build;
   - the base address in it is one that Lean gives: a multiple of 64 KiB below 0x7f0000000000;
   - the file is on ext2, ext3 or ext4, as the system says of the open file (`fstatfs`). There the question of rule 3 was tried against a program that writes through a mapping it has had since before (`tests/rt/region-mapped.fs`); on tmpfs that write stays unseen. Another file system joins when that test has passed on it;
   - what others have written to the file is on the disk: `sync_file_range` (wait, write, wait) on the open file, *before* its record is taken. A page that a program wrote to through a shared mapping is otherwise written to again without a new time, until the system has saved it. The first draft lacked this, and the trust review had a proof of `False` accepted with `--kept` that way (REVIEW-speed-8-trust.md, M1);
   - the last change of the file is more than 2 seconds past (else a change right after could have the same time);
   - the system gives exactly that address.
2. **How.** `mmap` with `MAP_PRIVATE` and `MAP_FIXED_NOREPLACE`, as Lean does (`module.cpp` 520-540). What the run writes (the 2,415 big numbers of Mathlib, brought into our layout) goes to pages of its own, never to the file. Every object is still looked at and refused by the same walk; where a pointer is right already it is not written.
3. **A change on the disk is found before a verdict.** What the system says of a file (its number, size, times of writing and of change) is noted when it is opened. Each process that is about to report asks again for every file that was mapped. Is one another, or gone, nothing counts: the run says that a module file changed while it was used, and ends without a verdict (status 2). When Lean reported errors, the question is asked again before that is said. The same is asked before rows of kept proofs are written; then none is written.

## What can go wrong
| Case | What happens |
|---|---|
| The address is taken, by another file or by our own memory | `MAP_FIXED_NOREPLACE` refuses and replaces nothing: the file is read as today. A kernel before 4.17 does not know the flag and gives another address: that mapping is given back, and the file is read |
| The base address in the file was altered | Outside Lean's range: read as today. Inside: it is mapped there if the place is free, and every pointer must then name an object of the file or of a part read before, as today; one that does not is refused. A base chosen to be in our way can take no memory that we have, only an address that we would have got later; the system then gives another |
| The file is written over while it is mapped | Pages not yet looked at, and those not written by us, show the new bytes. The change has set the file's time of change, which no program can set back, so the question before the report finds it. No verdict |
| The file is replaced by another of its name (what Lake and Lean do: they write beside it and rename) | The mapped file stays whole, but the question finds another file: no verdict, run again. Today such a run went on, with the old bytes. That is stricter, not wrong |
| The file is cut short | Touching a page past its end is a signal (SIGBUS), which Gforth makes a THROW: the run ends as an internal fault, without a verdict. If no such page is touched, the question finds the change |
| The THROW falls where a THROW is caught | The question before the report is asked in any case, and finds the change: that is the guard. (The checker's own catches also make an internal fault of a code that they do not know, but nothing rests on that) |
| A program of the same user has had the file mapped for writing since before the run, and writes to it during the run | Its write gives the file a new time, as all it wrote before is on the disk (rule 1): the question finds it, no verdict |
| A program changes the file after the last question | Not found, but nothing is read after it. |
| Another file system than ext2 to ext4 (network and Windows drives, memory, xfs, btrfs) | Nothing is mapped: read as today |

## What it gives (2026-12-30)
`elab --no-kept`, gforth-fast 1.0.2 with machine code, one processor, each pair of reports the same byte for byte. The instructions stay the same: what goes is the system's work, copying and clearing pages. The machine was busy (load 11 to 18), so the seconds are rough.

| File | page faults | the system's time |
|---|---|---|
| two short proofs after `import Mathlib` | 2,133,000 -> 405,000 | 8.5 -> 4.2 s; 11.5 -> 7.6 s |
| `Mathlib/Data/Nat/Digits/Defs.lean` | 681,000 -> 224,000 | 2.6 -> 1.3 s |
| one `omega` proof | 205,000 -> 120,000 | 0.9 -> 0.7 s |

The two calls for each file (kind of file system, writing out) cost 0.035 s for the 7,632 files of Lean's library, all unchanged and in the cache (the trust review's run).

Memory that is mapped belongs to the system's file cache, so runs beside each other share it.

## What it does not change
Which files are refused, and the texts; what a final run does; Gforth 0.7.3, other processors and systems, where all is read as before. `CompactedRegion.isMemoryMapped` is now true for a mapped file, as in Lean.

## How it is tested
`tests/rt/region-all-mapped.fs`: all of the reader's tests on mapped files, over 200 of them, each malformed one refused with the same text. `tests/rt/region-mapped.fs`: the address taken; a base outside the range or not a multiple; a young file; one of another size; a file written over, replaced, deleted and cut short after it was mapped; written to by a mapping from before the run; one on a file system in memory. `tests/elab/elab_mapped.py` (`make test-elab-mapped`): whole runs whose own code writes over, replaces, cuts short or deletes an import, or beside which another program writes to it, by `--no-kept -o`, `--kept` and `--all`: no verdict, no module file, nothing kept; `--final` is not disturbed. 18 planted faults in `tests/mutants/faults.d/tr-speed-8.toml`, all caught.

## Alternatives
- *Hash the pages after use.* 1 to 6 s for Mathlib; the times say the same for a file system that keeps them.
- *Map and touch every page for writing.* That is the copy we want to save.
- *Ask only at the end of the import*, as `--kept` does today: the pages are read all through the run.
