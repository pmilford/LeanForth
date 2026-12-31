# Trust review of tr-speed-8, `adc6b0710..0ab3d19bf`, 2026-12-30

Read-only on the repository. All runs on private clones (deleted), one process at nice 15 (QUIET was there), `ulimit -u 1200`, a private LEANFORTH_KEPT, Gforth 1.0.2 fast,
Linux 6.18 under WSL2, ext4. **Ran** marks what was run, **read** what was only reasoned from the source.

## Verdict
1. **Mapped module files (ADR 0038): GO WITH CHANGES.** One medium finding with a small repair that I tried (M1), and what follows from it (M2). Then the ADR to the owner as it says itself.
2. **Kept instructions and `markPersistent`: GO.** No finding that must be repaired.

**Worst case, for the owner:** a program of yours that holds a module file open for writing in a certain way since before the run can change it during an ordinary run, and LeanForth then accepted a proof of
`False` with status 0. `--final` never maps a file and is not touched. With the repair M1 the same attack ended with status 2 on ext4.

## Findings

### M1. MEDIUM: a writer with a shared mapping from before the run is not seen, and `False` is accepted
`src/rt/region-map.fs`, `right-file?` and `regions-same?`; ADR 0038, table, "holds the file mapped for writing ... or without a new time: Not found".
A page that such a program has written to already is written again without the system noting a time, until the page has gone to the disk.

**Ran.** `Hon.lean`: `theorem differ : (7001 : Nat) ≠ 7002 := by decide`, compiled by pinned Lean. `Fine.lean` uses it: `elab --kept`, the proof of `differ` kept, all honest.
`Boom.lean`: `import Hon`, `theorem boom : False := differ rfl`. A Python program maps `Hon.olean` shared and writable, writes the byte that is there already, waits 2.6 s, starts
`elab --kept Boom.lean`, and writes 7001 over 7002 when the module files have been read and hashed (a marker file, written by one line added after `modules-ended` in my clone, gave the moment; it changes nothing else).

| Reader | Result (written 0 s and 0.05 s after the marker, the same both times) |
|---|---|
| this branch, `--kept` | **status 0, `boom: accepted; axioms: none; ... 1 proofs kept from earlier checks`**; device, inode, size and both times unchanged |
| the reader before it (adc6b0710), `--kept` | status 1, Lean's type error: the bytes read are the process's own |
| this branch, `--no-kept`, written while the file was mapped | status 1: our kernel checks the altered proof itself and refuses it |
| this branch, `--final` | status 1; the file is never mapped |
| this branch **with the repair below**, `--kept` | **status 2, "a module file changed on the disk while it was in use"**, nothing kept |

So against today's reading it is new: until now such a program could do nothing once the file was read. With `--no-kept` it can still change objects after the walk, so that unchecked objects are in the checker's
memory (**read**; the walk's promise is then gone, as in REVIEW-checked-files.md, finding 1). It is the same writer as the one who could forge a kept proof. But the repair is cheap, so the limit should not be kept.

*Repair.* Before `fid-stat` in `right-file?`: the system call `sync_file_range` (277) on the open file, offset 0, length 0, flags 7 (wait, write, wait). It writes the file's changed pages out, and from then on each write
through any mapping is noted. My trial: `: file-settled ( fid -- ) fileno 0 0 7 277 call-4 drop ;`. When the call fails, do not map. Its place matters: before the record, so that a write in between makes the file "young" and it is read.
Cost, **ran**: 0.035 s for the 7,632 module files of Lean's library, all in the system's cache and unchanged; so about 0.3 s for Mathlib's 54,880 (reckoned, not run). `fsync` does the same; I did not time it.
*Test.* In `region-mapped.fs`, with the clock ahead: map the file shared (`mmap`, flags 1) and write a byte; `part-of`; write once more; `regions-same?` must be false. *Planted fault:* the call left out.
Then correct the ADR's table: what remains is a change after the last question, and file systems that do not note it.

### M2. MEDIUM: map only on file systems where the question is known to work
Every file system is mapped today; ELAB.md:433 only warns of network and Windows drives. On **tmpfs** the repair of M1 does not help (**ran**: neither `sync_file_range` nor `fsync` makes the later write visible).
*Repair.* `fstatfs` on the open file, and map only on ext2/3/4, whose question I ran; anything else is read as before, which costs time and no answer. xfs and btrfs may join when M1's test has run on them. This is the list that part A of
DESIGN-CHECKED-FILES.md would need too. If the owner prefers the warning, at least leave out tmpfs.

### L1. LOW: the new layer refuses distances a few bytes earlier
`asm.fs`, `lea-abs,`, `ld-abs,`, `call-abs,`, `call,`: `near` measures from the instruction's start. An address 2^31 bytes ahead, less at most 7, is refused now (`native-far`) and was taken before. Refused means Forth, not wrong code. Nothing to do; it is the only difference that I found.

### L2. LOW: the ADR on SIGBUS
"Such a THROW is never an acceptance" holds because the question is asked in any case. Say it in that order: the question is the guard, the THROW is not.

## Part 1: what I tried without a finding
- **Every way to status 0** asks the question (**ran**, an import written over by the file's own code): `--no-kept`, `--json`, `--kept --json`, `--all --separate`, `--all --kept --jobs 2`, `--trust-imports`, `--no-machine-code`, `convert`: status 2, "changed", in each; of the list with
  `--separate` the file read afterwards got 0, rightly. `warm`: accepted before, `imports-changed` and status 3 after. `--final`: 0, from its own copy. `convert` leaves its text there with status 2, as it does for a file that Lean refuses.
  **Read:** `summary` is reached only through `accepted-all`, which asks last; a checking copy inherits the list and `maps-changed`; `-o` asks before the parts are put in place; `keeping-ended` before rows are written; `check` and `leanforth run` never call `regions-map`.
- **Addresses** (**ran**): the dictionary, heap, data stack, return stack and Gforth's code: refused by the system, what lay there unchanged; the same file twice: the second is read; the lowest address (64 KiB) and the last one below the top: mapped, harmless. A kernel without the flag: `landed?` gives the mapping back (**read**).
  An enormous file: the object map's `allocate` fails, a THROW, no verdict, as before (**read**).
- **Damaged files, mapped against read** (**ran**): 20,000 altered copies of the test's module and 700 of `Init/Data/Nat/Basic.olean` (cells changed, mostly near the end; cut, often exactly at a page, so that nothing readable follows): 4,181 taken, 16,519 refused.
  Each time the same decision, the same text, the same memory but for the address, and no foreign THROW. So `fields-there` does what `fields-moved` does, and the walk never reads past the last page.
- A file written over, its times set back, replaced, linked, cut: seen each time (**ran** for the design review the same day).
- A file's code that changes the working folder, which would lead relative names astray: not supported by the runtime (**ran**).

## Part 2: what I tried without a finding
- **600,000 random instructions** through the old and the new `asm.fs`, all 68 instruction words, each at least 8,600 times, with small, large, unusable and extreme operands, short and far targets, 44,932 of them refused: **every byte, length and refusal the same** (**ran**; the stream leaves out L1's edge).
- **All machine code of one `elab` run** (LeanForth's words, the checker's among them, and Lean's functions for `omega` and `simp`), at fixed addresses, table on and off: 14.6 MB, 2,793,695 instructions copied. 114 bytes differ, in 18 places, **all behind a `ret` and before the next aligned start**:
  leftovers of attempts that were taken back, never executed. The same between two runs with the same setting (0 differ). (**ran**)
- **Read:** the whole operand set is compared, not its hash; a THROW inside the assembler keeps no form, and whoever catches it resets the assembler; the 16-byte copy needs room for 16; no word outside `asm.fs` uses `long`, `short` or `byte`; a copied process has a table of its own.
- **`markPersistent`.** An object that is counted lives as long or longer, never shorter: the imported Environment has a count of its own that nobody gives back, so nothing it reaches is ever the only reference and none of it is changed in place. **Ran:** a file that sets all module names of the imported Environment and inserts into its map gets copies;
  `getEnv` afterwards shows the old ones, and the report is the same as before the change. A wrongly declared `@[extern]`, which could give an object back twice, cannot be run ("Could not find native implementation"). Helper processes are copies with their own counts (**read**); the price is only more pages of their own.

## Not looked at
Mathlib, any timing but M1's call, the full suites and the author's 24 planted faults (not run again), Gforth 0.7.3, ARM, xfs, btrfs, network and Windows drives, a kernel before 4.17, a real SIGBUS in a whole run, the raw addresses near the C stack. The Forth style of the change: the Forth reviewer's.
