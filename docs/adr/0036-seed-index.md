# ADR 0036: an index beside the seeds

Approval status: accepted 2026-12-30, gate: none of its own, since the index never changes a verdict, [OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md) section "Batch five: the index beside the seeds, two warm processes, `init_quot`, the new spellings (2026-12-30)": the merge once the tests of the batch are clean. Building it on a branch of its own (tr-index) was the owner's yes of 2026-12-29.

## Context
Lean's own functions reach LeanForth as three seed files, 231 MB of text ([SEED.md](../development/SEED.md)). Each run of `elab` reads them whole, passes over 381,548 bodies to learn their names and places, and then uses about 70,000. That costs 10.3 G of the 38.5 G instructions of a file without imports. It also computes all 27,568 constants that Lean computes when it starts, of which most runs read few.

## Decision
One file more in the seeds' folder, `seeds.index`. With it a run learns of a function when something first asks for it.

1. **Who makes it.** `scripts/make-seeds.sh` makes the three seeds, by LeanForth (`bin/leanforth seeds`, since 2026-12-31) or with `--lean` by pinned Lean, and then the index; `scripts/make-seeds.sh --index DIR` makes only the index, for seeds that are there. The maker is Forth (`src/il/index-make.fs`) and reads the seeds with the reader of every run, so both have one idea of what a record is. It writes the file whole or not at all. **A user's run never writes it.**
2. **What it holds.** A sectioned file ([SECTIONED_FILES.md](../programming/SECTIONED_FILES.md)), each section under its SHA-256:
   - the size and the SHA-256 of each seed;
   - a row for each function and constant with a body: the hash of its name, the hash of its text, its place (seed, offset) and whether it is a closed term. The rows are in the order of the names' hashes;
   - for each seed the other records (externs, exported names, signatures, initialisers) as a small seed text of its own, read by the reader of today.
3. **What a run does with it.** It reads the seeds into memory as today, looks a name up in the rows when a body, an initialiser or a program first names it, reads the first line of its record, and compiles the body at its first use as today.
4. **Constants.** With the index, a constant without an initialiser of its own is computed at its first read, as closed terms are today. Lean computes it at the start; its value is the same, and Lean's count of heartbeats is put back, so that no limit is met earlier. Constants *with* an initialiser (`initialize`, `builtin_initialize`: 5,072 records) are run at the start, in Lean's order, as today.
5. **One index is accepted, no other.** LeanForth's own source has the SHA-256 of the one right index (`index-pinned`, since 2026-12-30 in `src/il/seed-pins.fs`), as it has the version and git hash of the one Lean. That index holds the SHA-256 of the three seeds, and every run that uses it hashes the seeds that it read and compares. The seeds and the index are the same bytes whoever makes them, so there is only one.
6. **When it is not used.** Not by `leanforth run`. (Until 2026-12-31 not by `--final` either: amendment below.) Not when a run of 12 files or more compiles all bodies before it starts its copies. Not when it is missing or refused: then the run says why on standard error and reads the seeds whole.

## Who can write it
Whoever may write in the seeds' folder: the person who runs `scripts/make-seeds.sh`, and any program that runs with that person's rights, the code of a Lean file that is checked included. No command of LeanForth writes it but that script. So nothing rests on who wrote it: a run uses an index only when its bytes are the known ones.

## What a wrong index does
**It never changes a verdict. It is refused before anything of it is used, the run says why on standard error, reads the seeds whole as without an index, and has the same report and status.** The SHA-256 of its header is compared first, before a section is read: the header fixes the sizes and the SHA-256s of all of them, so a forged index costs neither time nor memory.

| The index is | Refused because | Test |
|---|---|---|
| missing | there is none | `tests/il/seed-index.fs`, `tests/elab/elab_index.py` |
| cut short, or longer | its size is not the one that its table gives | the same |
| damaged | a SHA-256 of it does not match (a byte between two sections, which is never read, has no effect) | the same, a byte of each section |
| old: of another version of its form, of an older LeanForth or Lean | the version, or its SHA-256 is not the known one | the same |
| no file: a folder, a pipe | it cannot be read, or would never be opened | `tests/il/seed-index.fs` |
| of other seeds | its SHA-256 is not the known one; or it is the known one and a seed's size or SHA-256 is another | the same, another size and the same size |
| forged, with right SHA-256s inside | its SHA-256 is not the known one | `tests/il/seed-index-forged.fs`, `tests/il/seed-index-record.fs`, `tests/elab/elab_index.py` |

What is compared is what is used: the header read once, each section after it is in memory, and the bytes of the seeds that are in memory. A file written over later changes nothing of that run.

**Behind that, a second lock.** The tests also make LeanForth take a forged index for the known one. Then a function's text must still have the hash of its row and be a record, or its use is refused and the run ends without a verdict; a record of another name than the one asked for is taken for none; and no record of the index can declare a function. But a forged record could give a constant another initialiser, so that Lean's elaborator works differently and proves another statement than the one written. That is why an index must be the known one and not merely sound in itself.

**Names with the same hash.** The rows go by a hash of 64 bits that anyone can compute backwards, so a file can declare a name with the hash of one of Lean's functions. The known index has no wrong row; so a row whose record has another name means that the name asked for is not in the seeds, and the file has the same status as without an index (`tests/elab/elab_index.py`).

**What stays as it is.** The known SHA-256 protects the index, not the *seeds*. Changed seeds are read whole today without a comparison with known hashes, and that is so with an index too: the index is refused, the run says that the seeds are not those the index was made from, and goes on as today (a list with `--separate` says it once, not in each file's text). That line is to be taken seriously: with changed seeds Lean's code can give the kernel another statement than the one in the file, and the kernel, which checks every proof of what it is given, accepts it, in `--final` too, which only lists the seeds' hashes. *(Changed 2026-12-30 by [ADR 0040](0040-pinned-seeds.md), branch `tr-seed-pin`: LeanForth knows the seeds' SHA-256 too, `--final` refuses others and every other run says so. The words before this describe the time before it.)*

A kept proof does not name the index: nothing that a run finds rests on whether it was used, and runs with and without it share one file of kept proofs.

## What it costs to keep
When `scripts/dump_ir.lean`, the form of the index or Lean's version changes, the known SHA-256 has to be changed with it; `make test-elab-index` fails until then. Hashing the seeds costs nothing in a default run, which does it anyway, and about 0.2 s with `--no-kept`; on a system without a hash of its own (not Linux) about 3 s.

## What it gives (2026-12-29)
Instructions in G (10^9) of `elab --no-kept` on gforth-fast 1.0.2 with machine code, one processor, each report the same byte for byte:

| File | whole | by the index | memory, whole and by the index |
|---|---|---|---|
| four lines without an import | 38.5 | 28.4 | 1.06 and 0.80 GB |
| the same `--kept`, first and second run | 46.9, 40.2 | 36.7, 30.0 | the same |
| `Mathlib/CategoryTheory/Core.lean`, imports not checked | 66.7 | 57.0 | |
| `import Mathlib` and nothing else | 80.7 | 70.5 | |
| the same and two short proofs | 150.7 | 140.7 | |
| `Mathlib/Data/Nat/Digits/Defs.lean` | 170.6 | 160.9 | |

`--final` is as before (52.2). The index takes 10.7 MB of disk and is made in 3 s.

## Amendment (2026-12-31): `--final` reads by it
Approval status: accepted 2026-12-31, gate: what a final run reads, [OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md) section "Four questions: a faster final run and a faster `warm`; ProofWidgets' JavaScript (2026-12-31)". Trust review the same day: yes with three conditions, all below.

`--final` looks functions up by the index as every other run does, when the index's SHA-256 is the one in LeanForth's own source (`src/il/seed-pins.fs`). It saves about 1.7 s for each file.

- **Why it was kept out, and why no longer.** A final run was to rest on as little as possible. But what the index says follows from the three seeds, and all four files are fixed by hashes in our source: that it says what the seeds hold is a fact that can be checked once, for good. `tests/elab/seed_index_rows.py` checks it: every row and record, by a reader of its own that uses nothing of LeanForth's. It is part of `make test-elab-index`, so of `make tag-check`, and it runs when `src/il` changes.
- **What is hashed is what is used.** The index's first 4,096 bytes are read once and compared with the known hash; each section is read once and compared with the header; each seed is read once, hashed whole and compared with the known hash and with the index. All reading after that is from the same memory, so a file changed on the disk during the run changes nothing.
- **It is not in the list of `--rested-on`**: a machine without an index gets the same number. The list has the hash of `seed-pins.fs`, and so of the index.
- **Any other index** is refused, said on standard error, and the seeds are read whole, as in every run. Strange seeds end a final run with status 4 as before ([ADR 0040](0040-pinned-seeds.md)).
- A constant without an initialiser is computed at its first read, by the judge itself where it needs one. The judge ran none of the file's code, so the value is the same.

## Considered and not taken
- *Seeds without the bodies, a second set of files*: saves 2.5 G only.
- *The seeds mapped into memory and not read* saves about 0.1 s more. A mapped file that is written over during a run changes under the reader, or ends the program when it gets shorter. And the default run hashes every byte anyway.
- *Bodies stored compiled* (ADR 0032, on hold).
- *Constants run from a list of steps and not compiled*: about 100 lines for about 1 G; looked at again when the start is the largest part.
