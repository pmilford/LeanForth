# ADR 0039: module files that an earlier run found good are not looked at again

Approval status: proposed 2026-12-30, **tried and rejected** the same day; never approved. *Why, in short:* it needs the mapped files, which are rejected ([ADR 0038](0038-mapped-module-files.md)); without them it saves a third of the instructions but at most 2 seconds. Every run looks at each object of each module file. The code was built on `tr-checked-files`, switched off in batch 6, with which it came to `main` unused (2026-12-31), and taken out on `tr-load`, for batch 7; the last commit in which it is at work is a38d1c7e1.

## Why it was rejected
- It held for mapped files alone, and those are rejected ([ADR 0038](0038-mapped-module-files.md), with the two holes).
- It would work without mapping, over files read in place into private memory. That was tried on 2026-12-30 (gforth-fast 1.0.2, load 10 to 19, two runs each, second run with `--kept`; billions of user instructions, then user and system seconds together):

| File | without the list | read in place, with the list |
|---|---|---|
| one `ring` proof after `import Mathlib` | 93.4 G, 27.0 s | 63.6 G, 25.3 s |
| one theorem after `import Mathlib` | 93.2 G, 23.9 s | 63.4 G, 24.1 s |
| Mathlib's `CategoryTheory/Core.lean` | 63.8 G, 12.4 s | 56.6 G, 11.8 s |
| a small theorem | 25.8 G, 4.7 s | 24.2 G, 4.6 s |

  A third of the instructions, but 0 to 2 s: the time goes into reading and hashing, which the list needs too.
- For that it is one more file to trust: a false number in it can make an ordinary run accept a proof of `False` (next section).

What follows is the design as it was built.

## For the owner, in plain words
Every run looks at each object of each module file, 7.7 GB for Mathlib, though the files did not change. This writes down "the file with exactly these bytes was looked at and found good", and a development run goes by it. The SHA-256 of each file is still made in every run. `--final`, `check` and `warm` never go by the list.

**What can go wrong at worst: a program of yours that writes one false number into the list can make an ordinary run accept a proof of `False`, status 0, although no module file was changed.** The reviewer did it: `theorem boom : False`, "accepted; axioms: none", with an honest library and an honest kept proof. (The library must hold a number of a fitting shape; his was made for it, by Lean, unaltered.) `elab --final` refused the same file. Whoever can do this can do the same today with a forged kept proof, or by changing LeanForth's source. New is that the checking process itself then works on memory that nobody looked at.

What it gives, a second run with `--kept`, the same day and seeds, without the list and with it (user instructions; the processor's seconds, mean of three, on a busy PC):

| File | `--kept`, no list | `--kept`, list | `--no-kept` |
|---|---|---|---|
| one `ring` proof after `import Mathlib` | 92.5 G, 23.4 s | 63.7 G, 20.9 s | 68.5 G, 14.2 s |
| one `omega` proof after `import Mathlib` | 92.2 G | 63.4 G | 70.3 G |
| Mathlib's `CategoryTheory/Core.lean` | 63.4 G | 56.5 G | 59.6 G |
| one `omega` proof after `import Lean` | 38.2 G | 31.3 G | 35.0 G |

So the list saves 31 % of the instructions after `import Mathlib`, but only 11 % of the time: what stays is mostly the hashing of 7.7 GB, few instructions and slow ones. For a file with few imported proofs to check `--no-kept`, which hashes nothing, is still the quickest. The reports are the same but for the line of C13.

## Rules
- **C1 When.** Only in `elab --kept` and its lists, on a host that maps files, and only in the clean process while it reads the modules (`modules-begun` to `modules-ended`). Only when the sum of a file is there at once, by the system or our own words; where `sha256sum` is asked at the end, nothing is believed (F4). The `.ir` files, and whatever a file's code reads, are always walked.
- **C2 Never elsewhere, by construction (F8).** `region.fs` knows no list and no switch. It has three execution tokens, set together by `known-good!` and 0 at the start: a question before a walk, a word that is told of each file read to its end, and one that is told that files are read anew. `src/cli/parts-known.fs` alone sets them, when `modules-begun` in `kept-run.fs` says so, after `keeping?`; for `warm` the question's answer is always no. `build` does not set them either, and asks the same question as `elab` before it gives a module out. `modules-ended` sets them back to 0 before anything else it does, so no copy inherits them. `region.fs` counts what was believed (`regions-believed#`). `--final`, `check` and `warm` end with an internal fault, no verdict, when that is not 0. `tests/core/check_believing.py` looks that no other source file names the words that set them.
- **C3 `warm` walks (F7).** Every answer of a day rests on its one reading, and its page promises clean checks. It may write rows.
- **C4 A row.** For a part of a module and all parts before it: the key, a SHA-256 over the SHA-256s of parts 1 to k in their order; the day of the walk; the number of its big numbers and their offsets, strictly ascending.
- **C5 Who writes a row.** The clean process, with the kept proofs. Only when *this* run mapped each part at its header's address, hashed those bytes itself and walked them to the end, and the question of ADR 0038 (is each file still the one that was opened?) was answered yes after that. A row that was only believed is copied with its old day. A refused file, or one read into a buffer, gives none.
- **C6 When a part is believed.** The order is: map, header as today (marker, version, Lean's git hash, base), hash, question, and only then the walk or not. Part k is believed when the key over the sums made in this run has a row, every part before it was believed *or walked in this run*, the parts before it are those whose bytes were hashed (their buffers' addresses are compared), and the row is not too old: at most 30 days. Its root must lie at a cell in the file or in a part before it (as that of `Init.olean.server` does). A day in the future, or none (no clock), counts as too old. That is no damage: the part is walked, the row replaced, and nothing else of the file is lost (S2). The walk of a part whose row was too old is compared with it as in C10, and the new row wins over the old one when the file is joined.
- **C7 A module is believed from a point on, never the other way (F3).** A part that must be walked needs the object maps of the parts before it. If one of those was believed, all parts of the module are let go, mapped anew and walked, with the question off for this module. (The parts cannot be walked as they are: their big numbers are changed already, and a good file would be refused.) What was taken from the first reading of the main part is taken again.
  **Before the second reading everything goes back to where it was before this module (S1):** its regions out of those that are kept by their paths (else the same believed region would come back) and let go, with ADR 0038's question asked of each; the parts read before, the list of files with their folders, and the sums, each cut to the length noted before the main part. Is one of them not of that length then, the run ends with an internal fault. Then the parts are mapped, *hashed* and walked anew, and the second sums alone go into the row and into the key of the module's kept proofs. (With the first sum left in the list, the key would be made of main, main and `.server`, and a changed `.private` would go by the old proofs.)
- **C8 The big numbers.** The walk changes 2,415 of them in Mathlib to our layout, in the process's own pages. For a believed part this is done at the row's offsets, each through the definition's `object-step`. That step sees only whether the bytes *look like* a big number. **It is no protection against a false offset (F1)**: 16 bytes in the middle of another number can look so. Against our own mistakes: offsets are kept as numbers of cells; not ascending, or more or fewer than the section holds, and the file is damaged (C11); outside the module file, or where there is nothing like a big number, and the module is refused and C10's alarm raised. An offset that is *missing* is not noticed here, only by C10.
- **C9 A believed part has an object map of zeros, and says so (F2).** "No map" means "let go" in `region-map.fs`: such a file would not be asked for at the end, and its memory would go to `free`. So each mapped file keeps a map. All maps of mapped files are cut from large pieces of untouched zero pages (`zero-pages` in `process.fs`, for walked files too), so a believed one costs no memory but for the marks of its big numbers. (Not a piece for each file: Linux gives a process 65,530.) A field `mapped-believed` is set only by the believing way. A walk that meets a dependency with it stops: "not supported: a file read over a module file that was not looked at in this run", status 2, no verdict. By C6 and C7 our own reading never comes there; what can is a file's own code that reads another file with such a region as its part, where `--final` goes on (S3; the user page says so). Zeros are never taken for an answer.
- **C10 One in a hundred is looked at again.** Before the main part of a module is read, the clock picks one in 100: it is walked. And whenever a part with a row is walked, for this or for another reason, the offsets found are compared with the row's. If they differ, or the walk refuses what the list calls good: no verdict (status 5), the file is named, and the kept file is renamed `….doubted` (not deleted) and not used. This finds a lasting mistake of ours or of the disk in one module in 63 of 100 cases after 100 runs; the 30 days of C6 bound the rest. It does nothing against a forger. A run that began before the alarm and had believed the wrong row writes it into a new file, with its old day (ran): the 30 days bound that too.
- **C11 The place (F9).** Two more sections, the rows and their numbers, in the kept proofs' file, with a new format number (4). So ADR 0029's K11, K12, K15 and K16 hold: the user's own file that nobody else can write; of *this* LeanForth, Gforth, machine-code setting, seeds and Lean; each section under its SHA-256; written beside and renamed. A mistake in the walk that we repair empties the list. One of these damaged: nothing of the file is used. The writer writes also when there are no rows of proofs. When 64 MB are full, this run's rows stay in any case, then others' rows of proofs, then others' rows of parts.
- **C12 The kept file is read before the modules (F4)**, and with it whether its place is fit, which is asked after them today. No code of any file has run by then (K8).
- **C13 What the report says (F10).** Whenever a part was believed, be it only a module's `.server` or `.private` part (the module counts then), also when no kept proof was:
  `development run: 10873 of 10976 modules were found good by an earlier run (oldest: 2026-12-02) and not looked at again. For the final check: elab --final FILE`
  In JSON `modulesBelieved` and `modulesFrom` (the oldest day of all rows used); the schema refuses both beside `"final": true`.

## Who can write the list
Any program that runs as the user. That includes a program that a Lean file's code starts, also when Lean itself builds a library (`lake` runs the files' code), and one that is left behind and writes later. K10 stops only our own words. No sum in the file helps: whoever writes it makes the sum. Not enough by itself: a made or downloaded module file, since a row needs our own walk of its bytes.

## The worst that a forged line can do
| Forged | What follows in an ordinary run | `--final` |
|---|---|---|
| One offset too many, honest module file, honest kept proof | 16 fitting bytes of the library are changed after they were hashed. **`False` accepted, status 0** (ran, F1) | refused (ran) |
| The same without the kept proof | Our kernel refused the theorem, status 1 (ran) | refused |
| A row for a made file | Objects that nobody looked at in the memory of the clean process, which also writes into them (counts, ran). A pointer to elsewhere makes that a write to elsewhere; any verdict is thinkable (not shown). Wild pointers: internal fault, no verdict (ran). A name that is its own prefix: the run does not end (ran) | refused, as the walk refuses it |
| An offset missing | A number with a wrong size; no verdict by luck, not by a check (ran) | not used |
| A day or a number | A wrong line in the report; a day in the future only leads to a walk | not used |

Today's equal is a forged kept proof: the same writer, the same `False`. The list is wider, as said above. `--final`, `check` and `warm` read none of it.

## Races
- *A file changes after it was hashed.* ADR 0038's question finds it before a verdict and before a row is written. That holds also for a program that has held a writable shared mapping of the file since before the run: a file is mapped, and so believed or given a row, only on ext2 to ext4, and only while nobody has it open or mapped for writing (rule 1 there).
- *A file is replaced while it is opened.* The open file is asked, mapped and hashed; its name plays no part until the question at the end.
- *Two runs write at once.* The later rename stays; rows of the other are lost, not mixed.

## Where it is
| Part | What |
|---|---|
| `src/lib/process.fs`, `src/lib/file-sums.fs` | `zero-pages`; `sum-now`, `sums-cut` |
| `src/rt/region-map.fs`, `region.fs` | the maps, `mapped-believed`; the question, its count, the believing way, the big numbers noted by a walk |
| `src/bridge/module-parts.fs` | the module let go and read anew (C7) |
| `src/bridge/good-parts.fs`, `kept-store.fs` | a table of rows; the two sections, the order when full |
| `src/cli/parts-known.fs`, `kept-run.fs` | who is asked, ages, C10; when |
| `src/cli/elab-all.fs`, `elab.fs`, `library.fs` | the order of C12, the stops of C2 and C10, C13 |

No change in the kernel, in the import of declarations, or in what `--trust-imports` means.

Tests: `tests/rt/region-mapped.fs` (the same bytes in memory by both ways; lists that do not fit; a walk over a believed part), `tests/bridge/good-parts.fs`, `kept-store.fs`, `parts-anew.fs` (S1), `tests/cli/parts-known.fs` (ages, chains, C10), `elab-kept.fs`, and whole runs in `tests/elab/elab_checked.py`, with the reviewer's proof of `False` as a **recorded limit**: the ordinary run accepts it with the forged number, `--final` must refuse. Planted faults: `tests/mutants/faults.d/tr-checked-files.toml`.

## Other ways
- *Several processes that walk side by side*: no trust; perhaps the same seconds on a free machine, not fewer instructions. Not tried.
- *Rows by time and size, without a sum*: a wrong time would make an unchecked file good for good. No.
- *A list shipped for a known Mathlib*: the user would believe our machine. Not proposed.

## Part A, remembered sums: not built, not approved
*The file with this device, inode, size, time of writing and time of change had this SHA-256.* It would save hashing 7.7 GB in each run (40 % of the first process's time in the earlier profile). It needs a yes of its own, and first:
- **A file can change with all five numbers the same (F5, ran on ext4 and tmpfs).** A program that has a writable shared mapping and wrote to a page before writes to it again, and the system notes no new time until the page has gone to the disk. In one run that is ADR 0038's limit; in a list it would last. For one run that is repaired (`nobody-writes?`, ADR 0038); for a list that outlives the run it is to be tried whether the same question, before the hash and after it, is enough. Tried so far, by the design's review: `fsync` of the open file, then its record, the hash, and the record again. That helped on ext4 and **not on tmpfs**. xfs and btrfs were not tried; its cost for 54,880 files is not measured. So the list of file systems would hold only those on which this test ran, today ext4.
- **What is concluded under a remembered sum is written under it (F6).** One wrong sum would put new kept proofs and rows under the key of other bytes for good, and end K14's promise, "a row can never stand under the key of other bytes". So a row of the list above only ever comes from a sum made in the same run (C5), whatever becomes of A; for kept proofs the owner would have to give up K14's promise or take the same rule.
- After a power cut, new data beside an old time of change is thinkable (not tried).
- `file-sums.fs` says that no program can set the time of the last change. True, but a change need not set it: by the first point, and because ext4 exchanges the blocks of two files without it (ADR 0038). The sentence is to be corrected, and remembered sums cannot rest on that time.
