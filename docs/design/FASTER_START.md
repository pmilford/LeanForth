# A faster start for one theorem

**Status: design with a private trial (2026-12-28), not reviewed. Step 1 is built on branch `tr-batch-3` (plan 9.4.9zzza), not merged; steps 2 and 3 are not built.**

**For the owner.** Checking one small theorem over Mathlib (proved by `linarith`, imports trusted) takes about 26 seconds today. About half of the work
is done before the theorem's first line: starting LeanForth, and bringing in Mathlib's files. Three steps make that part smaller:

1. **One option of Gforth's** (`--ss-number=0`): Gforth then spends less time choosing machine code. 2 to 10 % less work. One line in our launcher.
2. **A record of each module file's walk.** Today we go through every object of every file, in every run, to check it and to move its pointers. We would
   do it once, write down that it was sound, and next time put the file at the address it was made for. 19 % less for the theorem, over half for `import Mathlib`.
3. **A saved LeanForth**, as Forth systems have always saved an image: 12 % less for the theorem, and an empty file takes 0.8 seconds instead of 3.4.

Together: 34 % fewer instructions, 26 to about 21 seconds, before the cost of the checks named below (0.6 to 1.9 seconds). What is accepted does not change, and `--final` uses
neither 2 nor 3. **Recommendation:** 1 now, then 2, then 3. Steps 2 and 3 need your yes, since the checker would then read something we stored.

## Counted

Instructions of the process in G (10^9), without the system's own; seconds by the clock at load 6 to 8. Same machine, same day, `gforth-fast`, imports trusted. All three steps
are private trials on `a393dcf5a`; every report compared was equal to today's (apart from Gforth's warnings while it loads our source).

| | today | 1 | 1 + 2 | 1 + 2 + 3 | the same, with Lean's functions ready |
|---|---|---|---|---|---|
| an empty file | 26.5 G, 3.4 s | 23.1 G, 3.2 s | | 2.5 G, 0.8 s | 4.5 G, 1.2 s |
| one theorem (`New5`, clock: median of 3 in turns) | 167.5 G, 25.6 s | 161.9 G, 24.0 s | 130.1 G | 110.1 G, 20.6 s | 107.2 G, 18.8 s |
| only `import Mathlib` (one run) | 197.6 G, 39.0 s | | | 61.3 G, 20.3 s | 58.6 G, 19.2 s |
| Mathlib's `CategoryTheory/Core` (one run) | 146.6 G, 21.0 s | 135.7 G, 19.6 s | | 86.2 G, 15.7 s | 76.3 G, 14.9 s |
| `BigOperators/Group/List` (one run) | 104.8 G, 14.5 s | 94.8 G, 14.2 s | | 45.9 G, 9.3 s | 37.6 G, 8.4 s |
| `Convex/Radon` (one run) | 168.4 G, 24.1 s | 159.1 G, 22.3 s | | 98.2 G, 17.9 s | 89.7 G, 18.1 s |
| 47 files in one run, imports checked | 2,572 G | 2,519 G | not run | not run | not run |

Memory: `New5` 3.03 GB today, 2.77 with 1 to 3; `import Mathlib` 8.88 and 8.65. A run over many files starts once and reads each module file once, so 2 and 3 give such a run little.

**Not in the figures:** the SHA-256 checks. By the system's own SHA-256: saved LeanForth 583 MB, 0.4 s; seeds 231 MB, 0.2 s; the 2.04 GB of module files of one import about 1.3 s (estimated
from 1.6 s for 2.5 GB). The last is nothing extra where the run hashes them anyway for the kept results ([ADR 0029](../adr/0029-kept-results.md), K14).

## 1. The option

`gforth-fast` looks for the best of its ready-made combinations of words for each piece of code it compiles. We compile about 94,000 of Lean's functions for one small theorem.
With `--ss-number=0` it does not look. `gforth` and Gforth 0.7.3 take the option too. Over 47 files 2.1 % fewer instructions (0.8 % fewer cycles), 2,582 declarations, none different.
It changes the machine code that the checker runs as, so it gets one full tier. `check` does not get it: over three exports it gained 1.8, 0 and 0 %.

## 2. The record of the walk

- **What it says**, for one module file: under the SHA-256 of its bytes, "each object was checked by our reader of version V, and the big numbers are at these places".
- **Used:** the file is read (not mapped) into fresh memory at the address in its header. Then no pointer moves; only the big numbers are converted (497 in one import of 12,145 files).
- **Else as today:** another hash or version, no record, the address taken, a file that depends on one that had to be moved, Gforth 0.7.3, a processor other than amd64.
- **Alone, the address gives nothing:** with the check still made it is 78.9 G against 77.4. The gain is the check that is not repeated: 33 G of an import's 51.
- **Why not mapped, as Lean does.** In the trial it saved 0.5 to 1.3 GB and 1 to 4 seconds more. But a mapped page that we have not written follows the file on disk. Shown with a small program: another program wrote the
  file after it was checked, and the page changed under us; it cut the file short, and we ended with a bus error. A file's own Lean code can do both, and our kernel would read the result.
- **Limit:** Linux allows 65,530 pieces of memory for a process; `import Mathlib` makes about 54,900 reads. Pieces side by side are joined; a refusal must lead to today's way.

## 3. The saved LeanForth

- **What:** Gforth's own way to save an image, and beside it the memory where the seeds' records lie, at one fixed address. Made on the user's machine at the first run (22 to 38 s, two processes), never downloaded.
- **How it is made safely:** the state is saved twice at different addresses and compared. Each cell that differs must be a pointer we know; any other cell, and there is no image. The trial had
  2 to 17 left: left-over bytes behind short strings (to be cleared), and the seed of Lean's random numbers (to be drawn at each start, with everything else that asks the clock, the system or the environment).
- **When it is thrown away:** its name is the SHA-256 of the seeds, our source, the engine, its C library files and the options. A small program outside the image compares them and the image's own hash before it starts it.
- **Kept apart from a file's code:** the seeds' part is read, not mapped (the trial mapped it; reading 0.4 GB costs a little more). Gforth maps the image file itself, as it maps its own `gforth.fi` today; so each page is written once at the start, which makes it ours (not tried).
- **Lean's functions ready:** 25 to 28 G of a single Mathlib file go into compiling Lean's functions again. A list from three Mathlib files (94,250 functions) had all but 33 of `New5`'s 77,504. It saves 8 to 10 G for such
  files and 3 G for `New5`, and costs 2 G at each start. Without the option of step 1 it is a loss (120.3 G against 115.4 for `New5`). A small addition to step 3, last.
- **Not taken:** an index beside the seeds, to read only the records needed. It would help with 13.9 of the 26.5 G of a start; the image helps with nearly all.

## What could break, and how it would be seen

| | |
|---|---|
| A record or an image that somebody changed | As with the kept results (K9): whoever can write there can change LeanForth itself. `--final` starts from the source and walks every file. The guard of K10 covers the new files too. |
| A record made by a reader with a mistake | The reader's version is in the key; a change of `region.fs` ends all records. |
| A state in the image that should be new in each run | Test: every module of the unit tests that keeps a context, from the image and from the source, equal; two starts give different random numbers. |
| Two runs that make the image at once | Made under another name, then renamed. |
| Disk | 0.6 GB for each image; only the newest is kept. Gforth's debugging records are about half of the dictionary and may be left out (not tried). |

New code: one word that calls the system with six arguments (`process.fs` has five), in the trial a few lines of machine code for amd64; both trial files have 80 lines of Forth.

## What an import still costs after step 2

One import, 18.9 G: finding the files 1.8, reading 0.2, the table of constants 1.2, marking 1.7, the extensions 13.3 (4.2 of it compiling the modules' functions, 2.4 Lean's own, 2.3 the table of `Specialize`),
rest 0.5. `import Mathlib`, about 60 G: extensions 29.6, finding files and lists 13.9, marking 7.5, constants 3.5, reading 3.5 (3 of it the trial's search in its record, since repaired), rest 2.
No single part stands out. A saved state after the import, one for each list of imports, could take up to 19 G more from `New5`; it is not designed here, and it would be the largest thing we ever stored unread.

## Order

1. The option: the launcher and any place that starts the engine again, a test that it is given, a tier. 2. The record: an ADR (what the checker reads), then `region.fs` with tests for each "else as today" and planted
faults for the key, the address and the version. 3. The image: an ADR, the maker in Forth, the starter in the launcher, the tests above. After each: the same files as in the table, and stop when a step gives less than 10 %
of a single theorem (step 1 is below that and is taken because it costs one line).

**Questions.** (a) May the checker trust its own earlier walk of a module file, under the file's SHA-256? Recommended: yes; it is the same trust as the kept results, and `--final` does without.
(b) May the first run take half a minute longer and 0.6 GB of disk, to save about 2 seconds at each later start? Recommended: yes, with a switch to leave it out.
