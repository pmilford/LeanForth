# ADR 0036: an index beside the seeds

Approval status: proposed 2026-12-29. The owner said yes on 2026-12-29 to building it on a branch of its own (tr-index); whether it goes into `main` is a question of its own, after the reviews.

## Context
Lean's own functions reach LeanForth as three seed files, 231 MB of text ([SEED.md](../development/SEED.md)). Each run of `elab` reads them whole, passes over 381,548 bodies to learn their names and places, and then uses about 70,000. That costs 10.3 G of the 38.5 G instructions of a file without imports. It also computes all 27,568 constants that Lean computes when it starts, of which most runs read few.

## Decision
One file more in the seeds' folder, `seeds.index`. With it a run learns of a function when something first asks for it.

1. **Who makes it.** `scripts/make-seeds.sh DIR` makes the three seeds with pinned Lean and then the index; `scripts/make-seeds.sh --index DIR` makes only the index, for seeds that are there. The maker is Forth (`src/il/index-make.fs`) and reads the seeds with the reader of every run, so both have one idea of what a record is. It writes the file whole or not at all. **A user's run never writes it.**
2. **What it holds.** A sectioned file ([SECTIONED_FILES.md](../programming/SECTIONED_FILES.md)), each section under its SHA-256:
   - the size and the SHA-256 of each seed;
   - a row for each function and constant with a body: the hash of its name, the hash of its text, its place (seed, offset) and whether it is a closed term. The rows are in the order of the names' hashes;
   - for each seed the other records (externs, exported names, signatures, initialisers) as a small seed text of its own, read by the reader of today.
3. **What a run does with it.** It reads the seeds into memory as today, looks a name up in the rows when a body, an initialiser or a program first names it, reads the first line of its record, and compiles the body at its first use as today.
4. **Constants.** With the index, a constant without an initialiser of its own is computed at its first read, as closed terms are today. Lean computes it at the start; its value is the same, and Lean's count of heartbeats is put back, so that no limit is met earlier. Constants *with* an initialiser (`initialize`, `builtin_initialize`: 5,072 records) are run at the start, in Lean's order, as today.
5. **When it is not used.** Not by `--final`, which reads and hashes the seeds whole as today. Not by `leanforth run`. Not when a run of 12 files or more compiles all bodies before it starts its copies. Not when it is missing or does not fit: then the run says why on standard error and reads the seeds whole.

## What is asked, and when

| | Asked | Found out |
|---|---|---|
| every run | the index's own SHA-256s; its version; the size of each seed; Lean's version in the first line of each text | at the start: seeds read whole, with a message |
| a run that hashes the seeds anyway (`--kept`, the default; `warm`) | also the SHA-256 of each seed against the index's | the same |
| every run | the text of each function used, against the hash in its row; the name in the text against the name asked for | at its first use: a message, and the run ends without a verdict |

## What a bad index can do

| The index is | What happens | Test |
|---|---|---|
| missing | seeds read whole, with a message | `tests/il/seed-index.fs`, `tests/elab/elab_index.py` |
| cut short, or longer | the container's layout rule refuses it: whole, with a message | the same |
| damaged in any byte that is used | a SHA-256 does not match: whole, with a message | the same, a byte of each section |
| of another version of the format, or made on a machine with another order of bytes | whole, with a message | the same |
| of other seeds | another size, or in a run that hashes them another SHA-256: whole, with a message. Same size and the run does not hash: every function used is compared with its row; the first one that differs ends the run without a verdict. A difference in a function that is not used has no effect; one in the other records means that the records in the index count | the same (hashed), `tests/il/seed-index-stale.fs` (not hashed) |
| forged | It cannot give a function the text of another one: the text at the place must begin with the name asked for. It can leave a function out (the run ends, or an answer "not checked"), call a constant a closed term (no effect on its value), and change the other records: bind a C name to another function, or give a constant another initialiser. Lean's elaborator then works differently: an error, another proof, or **another statement than the one written** | rows: `tests/il/seed-index-forged.fs`; a record: `tests/il/seed-index-stale.fs` |

**What this means for trust.** The kernel checks every proof of what it is given, whatever the index says; nothing of it reaches the checker. Whoever can write into the seeds' folder can do all of the last row today by changing a seed, so the index gives an attacker nothing new. A kept proof is filed under the index too (its header, which holds the SHA-256 of every section), as it is under the seeds. `--final` rests on what it rested on before, and its list names no index.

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

## Considered and not taken
- *Seeds without the bodies, a second set of files*: saves 2.5 G only.
- *The seeds mapped into memory and not read* saves about 0.1 s more. A mapped file that is written over during a run changes under the reader, or ends the program when it gets shorter. And the default run hashes every byte anyway.
- *Bodies stored compiled* (ADR 0032, on hold).
- *Constants run from a list of steps and not compiled*: about 100 lines for about 1 G; looked at again when the start is the largest part.
