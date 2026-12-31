# Forth review of tr-speed-8

Range `adc6b0710..0ab3d19bf` (branch tr-speed-8; own commits c116456cd to 0ab3d19bf, 38 files). Findings: **0 high, 3 medium, 9 low.**
Reviewer: independent Forth reviewer (Opus 5.6), 2026-12-30, read-only. The trust side of ADR 0038 has another reviewer. An AI review does not replace the owner's yes that ADR 0038 asks for.

**Verdict: GO WITH CHANGES.** No wrong byte, no wrong object and no stack fault was found. M1 to M3 before the merge; M2 blocks by the reuse rule (step 3a) and is one line. The full tier on the final head is still owed (see "What must run again").

## Findings

### Medium

**M1. A size prefix said before a kept instruction gives wrong machine code, in silence, from then on.** `src/lib/native/asm.fs:146` (`laid-down`).
`long`, `short` and `byte` are public in `lf-native`. The table does not know of them: the form made after `long` is kept under the plain operands. Run (`review-speed-8-forth/long.fs`, one process each):

    \ long rsi rdi mov,   rsi rdi mov,   rdx rcx add,   long rdx rcx add,   r8 r9 add,
    before:  8BFE         488BFE         4803CA         03CA                4D03C8
    now:     8BFE         8BFE           4803CA         4803CA              4503C8

The 2nd is a 32-bit move where 64 bits were asked; the 4th loses its prefix, which then falls on the 5th. Before the branch all five were right. **No word of src/ does this today** (searched: src/lib/native, src/il/native), and the comment at `kept:` tells the author of asm.fs, but nobody who loads it, and no test has it. Fix, either one:

- make `long`, `short` and `byte` private (asm.fs is their only user in src/; its test uses `byte` and `short`), or
- let `laid-down` go straight to the assembler, and keep nothing, when a prefix is waiting.

With a test and a planted fault.

**M2. Reuse (blocking by step 3a): `map-noted` writes by hand what `lib/blocks.fs` has.** `src/rt/region-map.fs:65`, `u map-bytes dup allocated tuck swap erase m mapped-bits !` is `block-zeroed ( u a-addr -- outcome )`:

    u map-bytes m mapped-bits block-zeroed ok? 0= if out-of-memory then ;

It is one more copy of a shape that `src/rt/` already has in region.fs:413 (`views-zeroed`), region.fs:482 (`new-reading`) and region-write.fs:241. Those three are older: replace them too, or give them a plan row (a word `zeroed ( u -- addr )` beside `allocated` would serve all four).

**M3. The hash of a form adds its operands up, so their order does not count.** `src/lib/native/asm.fs:135`, `hash-cell hash-cell hash-cell hash-folded`.
`hash-cell ( h x -- h' )` is `h * golden + x`. With `( a b c xt )` on the stack the first one takes c as h and xt as x, the next b as h, so the result is `(a+b+c) * golden + xt`. `rax rbx mov,` and `rbx rax mov,` have one place and push each other out; so have `8 rsi rax`, `rsi 8 rax`, `rax 8 rsi` and `0 7 7` of `ld,` (checked: all at place 1631). The bytes stay right, since `form-of?` compares whole operands. The cost, counted in one run of `elab --no-kept` over a small `omega` theorem (2.9 million instructions laid down):

| | copied | written by the assembler |
|---|---|---|
| as it is | 2,692,164 | 207,836 |
| operands hashed in order | 2,828,173 | 71,827 |

By the author's own figures (27.00 to 24.35 G for 2.7 million copies, about 1,000 instructions each) that is roughly 0.13 G of 24 G more; this is an estimate, not measured. Fix (the second row and a pass of tests/lib/native/asm.fs are of the same sum written with locals):

    : form-at ( a b c xt -- form )
      >r >r hash-cell r> hash-cell r> hash-cell hash-folded forms# 1- and /form * forms + ;

### Low

**L1. New module state written after loading: `forms`** (`asm.fs:133`, 512 KB `CREATE`d). Writer: `form-kept`, whenever an instruction is laid down, also after the first `context-new`, when `src/il/native/compile.fs` makes Lean's functions. By the letter of rule 4a this blocks. I rate it low because it is a cache compared by its whole key, and it stands beside the region's pointer and the assembler's own variables, which one task alone may use and which are as old as ADR 0034. But no line exempts it: say so in ADR 0034 or a plan row, with the reason. `maps` (region-map.fs) is a context record, as it should be. No other new global.

**L2. `regions-same?` answers "the same" where it knows nothing.** `maps` belongs to a context, the mapping to the process. Run (`review-speed-8-forth/ctx.fs`): a file mapped and then written over gives false in its own context, **true in a new context, and true after the teardown**. No path of `elab`, `convert` or `warm` that I read asks in another context, so nothing is wrong today. Say it in the header ("of the current context; ask where the files were read"), and add a test.

**L3. The teardown leaves the mappings.** `region-map.fs:74`, `maps-free` frees the table alone: the files stay mapped, their object maps and names are lost, and a region let go afterwards gives its mapped address to FREE (run: THROW -9). `lib/context.fs` asks a teardown to free exactly what its member holds. Let go of each file still mapped (what `map-end` does after its question) before `memo-free`.

**L4. A THROW between the mapping and its record leaves a file mapped that nobody knows of.** `map-made` maps, then `map-noted` can end in `out-of-memory`. Nothing reads such a page (rd-buffer is not set), and the test's comment admits it for a process that ends. Taking the entry and the object map first, and mapping last, needs no excuse.

**L5. `again` in `lf-native` hides Forth's `AGAIN`.** `asm.fs:155`. The five files of src/il/native and most of src/lib/native search that list first; the next `begin ... again` there compiles a call of this word. None has one now. Name it `kept-again`, or make it private with `dropping`, `form-*` and `laid-down`.

**L6. The end of the report is not asked for on the way of errors.** `elab.fs:1249`: `errors` prints and ends without the second question, while ELAB.md ("before it says a word of a verdict and again at the end") and the ADR say that every run asks twice. It never says accepted. Ask there too, or say it in the two documents.

**L7. `mapped-size` is `mapped-stat stat-size`** (`right-file?` has just compared the two): one field and one store less.

**L8. `map-base` is a chain of three `if drop 0 exit then`** (region.fs:369):

    : mappable? ( header -- flag )
      dup olean? 0= if drop false exit then
      dup compatible? swap hdr-version c@ olean-version = and ;
    : map-base ( header -- base | 0 ) dup mappable? if hdr-base @ else drop 0 then ;

**L9. Documents.** MACHINE_CODE.md:59 says 1.3 MB for our words, the commit says 2.67 MB; and 284 lines for asm.fs, which has 286. The header of asm.fs should say why the table is not `memo.fs` (fixed size, the last one stays, no growth while code is made).

## Questions of the task

- **Does the owner's rule still hold, that every instruction comes from Gforth's assembler? Yes.** Each opcode, prefix and operand byte is written by it once and copied. Only numbers and distances are put in by us, as the place of a forward jump always was. Checked beside the old asm.fs with 400,000 random instructions of all 69 kinds, registers, offsets and numbers at their limits, about 168,000 of them copied: **all bytes equal**. One difference: 1,628 of them with a distance within 7 bytes of 2^31 are now refused (native-far) where they were just in reach. That is the safe side, and the region has 256 MB.
- **The return stack in the kept instructions: right.** 0c978b16f uses locals; no kept word leaves or takes anything there, and `kept:` hands over exactly n operands.
- **A THROW in the middle: right.** `laid-down` keeps a form only after its word has ended; the test has it. `system-call` keeps the data stack's address on the C stack and gives it back on its one way out; all callers now give six arguments. For the mapping see L3 and L4.
- **Gforth 0.7.3 and other systems:** nothing is mapped there; the tests pass on 0.7.3.
- **cover-changed and the 28 faults on 84ad29a28: enough for the sources.** No file of src/ that this branch changes differs between 84ad29a28 and 0ab3d19bf; the merge brought src/bridge/{library-session,replaced,second-proofs,session,settled}.fs and src/cli/library.fs, covered in batch 5. Of the tests only tests/rt/region.fs changed (its smallest count without mapping).

## What must run again
1. `make tier` once on the final head, after the changes above: the branch and second-proofs.fs have never run together. It must include `test-elab-mapped`, `test-elab-ways` and the kept, final and warm parts, with seeds.
2. After M1 to M3: `tests/lib/native/asm.fs`, `tests/rt/region-mapped.fs` and `region-all-mapped.fs`, `mutants.py --base` for the faults touched, and `make cover-changed` for the lines touched. Not all 28 faults.

## Tests and planted faults
Classes: pass and fail, malformed files (all of region.fs on mapped files), interfaces, resources (refused allocations), state, whole runs: present. Missing:
- a prefix before a kept word (M1); another context and the teardown (L2, L3);
- a module file reached through a symbolic link: `same-still?` with `false name-stat` in place of `true` **survives** all three region tests (it would call every linked file changed);
- an address once mapped and then used by ordinary memory: `map-at` without its question for `mapped-bits` **survives**; `maps-free` not registered **survives**;
- the short form of `jump,` and `jump-if,` to a known place: `soon?` always false **survives** (longer, still right); asm-bytes.txt has only far ones. Two lines, at -128 and 127.
- `warm` with `false regions-map` **survives** tests/cli/elab.fs, which holds the warm tests: nothing wrong is told, only the gain is lost unseen;
- no planted fault for `landed?` (its test catches mine).

Of the branch: `mutants.py --check` 8,733 entries, 0 stale. The 101 older faults of asm.fs, region.fs, externs.fs and process.fs, with the branch's one through region-all-mapped.fs (its test changed after 84ad29a28), run by me on 0ab3d19bf: 99 caught, 2 listed as equivalent, 0 others.
Of my own, 22 and a control that changed nothing: 15 caught (each operand, both number holes, the reach of `ld-abs,`, any base below the top, the name not counted, a dirty object map, a pointer to no object in the mapped file, `walk-there` always true, the file not rewound, any version, a mapped buffer given to FREE, a file elsewhere not let go, the rename's sixth argument). 7 survived: `soon?` three ways (at its limits the assembler gives the same bytes; always false is the gap above), the four gaps named above (`map-at`, the link, the teardown, `warm`). The sixth argument is caught by tests/lib/partial.fs, not by process.fs's own test.

## Reuse section
Searched: LIBRARY_WORDS.md and FORTH_LIBRARY.md for map, mapped, cache, zeroed, cells=, seek, stat words; all of src/ by name and shape for `allocated .. erase`, `parse-name dup while`, `reposition-file`, one-place tables, `named-in`, `system-call`. `check-duplicates.py`: 193 groups, none new; `check-lib-callers.py` and `check-layers.py` clean. Found: M2, L7. Well used: memo.fs, dates.fs, the stat words of process.fs, `replace-word`, `named-in`. `forms` against `memo.fs`: a table of its own is right here (L9). The two new rows of the duplicates baseline have true reasons (`fields-moved`/`fields-there`, `map-bits`).

## Forth style section
`forth-metrics.py --words 10` over the 9 source files: 1,114 words; 68 % of 1-2 lines, 31 % of 3-5, none longer; none without a stack comment; no line over 90 characters. asm.fs 93 % of 1-2 lines; region-map.fs 53 %, one context member, no global. `check-forth-quality.py --strict` asks only for the LOG rows; its baseline was not raised. `form-kept` (six items) and `map-made`/`map-noted` (four) take more than three; all by locals with a reason in sight, no change asked. The `if` nest of `form-of?` is balanced on each way.

## What was run (one process, nice 15, QUIET there)
- The changed test files on gforth and gforth-fast 1.0.2, gforth 1.0.0, 0.7.3 and machine code: all exit 0 where the file is meant for the host. (elab-output.fs is a part of elab.fs and does not run alone; elab.fs and elab-kept.fs are excluded on 0.7.3 by hosts-excluded.ratchet; machine-code.fs run as the Makefile does.)
- The comparison of the two assemblers, the counts of M3, the probes of M1 and L2.
- Not run: the full tier, test-elab-mapped, Mathlib, page faults, instruction counts.

# Second look: `0ab3d19bf..9bd9458ba`

2026-12-30, the same reviewer, read-only, ext4 under WSL2, Linux 6.18. This also covers the trust side of 9d943f394. New findings: **0 high, 1 medium, 2 low.**

**Verdict: GO WITH CHANGES.** M1 to M3 and L1 to L9 are answered. The trust review's attack is closed, but a neighbour of it is open on ext4 (N1).

## N1. MEDIUM (trust): one long `write` over a file of the same size changes a mapped file unseen
`src/rt/region-map.fs`, `file-noted`. ext4 gives a file its new time **once, when a `write` call begins**. The bytes follow, and when the source of the bytes is slow, seconds later. `sync_file_range` does not wait for such a call, `fstat` does not either, and after 2 seconds the file is no longer young. The rest of the write then changes pages that are mapped, and no time tells of it.

**Ran** with the branch's own words (`review-speed-8-forth/look2/stall.fs`, `writer.py`): a file of 200 MB, written over by one `write` whose source comes slowly from the disk (about 5 s):

    mapped while the write goes on: -1   last byte o, then N   regions-same?: -1

So `map-made` maps it, the byte changes under the mapping, and `regions-same?` says true. **Not run:** a whole `elab`. By reading, `--kept` can be led to accept a false theorem as in the trust review's M1, since the sums are made early and the changed bytes used later. The writer is of the same kind: a program of the same user, begun before the run, now with an ordinary `write` and no mapping. Common tools write in small pieces, or empty the file first (its size then changes, which is seen), so an accident is unlikely. `--final` is not touched.
ADR 0038 ("its write gives the file a new time") and ELAB.md, which no longer names any limit, promise more than holds.

*Repair, tried as a trial:* ask the system whether **anybody has the file open for writing**, before the record is taken: `fcntl` (72) on the open file, `F_SETLEASE` (1024) with `F_RDLCK` (0), then at once `F_UNLCK` (2). The system refuses while a writer has it open, and also while only a shared writable mapping is left (both **ran**). With it the file above was mapped only after the write had ended, and did not change any more. A writer that opens the file later gives it a new time when it begins, which is found.
- It covers the trust review's M1 too; whether `sync_file_range` then stays is the author's choice.
- Refused, for whatever reason (another owner's file too): read, not mapped.
- Cost for the 7,632 files of Lean's library: 0.05 s, none refused.
- If somebody opens the file for writing in the instant between the two calls, the system sends SIGIO, which ends a process that does not handle it. Choose a signal that is ignored first (`F_SETSIG`, 10, with SIGURG, 23), and look at what Gforth does with it. My cost run did set it; I did not provoke the signal.
- *Test:* a file held open for writing is not mapped, and is once it is closed. The present test with the old mapping must then expect "read". *Planted fault:* the question left out.
- *What stays* (reasoned, not run): a device that writes straight into pages a program had mapped and has since let go (direct input still under way). Name it in the ADR as the limit.

If the owner prefers no repair, the ADR and ELAB.md must name this limit again.

## N2. LOW: `lit,` after a prefix lays down broken code
`asm.fs`, `keep-lit,`. `short 5 rax lit,` makes a form with a number of 2 bytes, and then 4 bytes are filled in, over the opcode: before the table `66B80000`-like bytes, now `01000000`. `long` with a number of 8 bytes likewise. Found with 300,000 random instructions after random prefixes: 1,817 cases, all in `lit,` and `keep-lit,`; every other instruction has the old bytes. (`call-abs,` differs twice, after a prefix left over by a `mov,` of a register to itself: the new distance is the right one.) No word of src/ does it. One line: `prefixed? if native-form throw then` in `keep-lit,`, with a test.

## N3. LOW: the ADR's table says of a change after the last question "nothing is read after it"
True of the mapped files as far as I read (`summary` prints counts). Say "no verdict rests on what is read after it", which is what must hold.

## The first look's findings
| | |
|---|---|
| M1 | answered at the root: `prefixed?` asks the assembler's own variables, so no caller must know. Tested for all three prefixes; two faults. N2 is what is left |
| M2 | answered: `zeroed` stands beside `allocated` in object.fs, on `allocate0`; all four copies replaced (region.fs:366 clears only a part, rightly left) |
| M3 | answered: the order counts; tested, planted |
| L1 | ADR 0034, note with the reason |
| L2, L3 | header, tests with a second context, `maps-free` lets go of each file; two faults |
| L4 | the record and the memory come before the mapping |
| L5 to L9 | done: `kept-again`, the second question on the way of errors, `mapped-size` gone, `mappable?`, documents |
| trust M1, M2 | answered as proposed there; see N1 |

**Read, not mapped, when a step fails: yes** (read, each path). `fstatfs` refused gives 0, another system; `sync_file_range` or `fstat` refused gives false; an address with a live record gives false; `mmap` refused gives the object map back and leaves a record that every asker takes for none. Each ends in `from-start`. Want of memory is a THROW before anything is mapped.
**Place and style: right.** The two system questions are in process.fs, each with its answer for other hosts; `file-noted` says why its order matters. `map-tried` takes five items by locals, no change asked. 72 % of the words of the 7 files have 1-2 lines, none more than 5; no new global. Reuse: `block-free`, `allocate0`, `call-4` used; duplicates 193 groups, none new; callers and layers clean.
**The tests fail without the repairs: yes.** 34 planted faults run by me on 9bd9458ba, every one of tr-speed-8.toml but five of the first look, and `walk-last-view-missing`: 34 caught, among them `map-unsettled`, `settled-half`, `map-on-any-system`, `form-after-prefix`, `maps-outlive-context`, `warm-reads`, `errors-over-changed-files`.

**What was run** (one process, nice 15, QUIET there): 7 changed or reached test files on gforth and gforth-fast 1.0.2, 1.0.0, 0.7.3 and machine code: all exit 0 (elab-kept.fs is excluded on 0.7.3). Not run: tests/cli/elab.fs by itself (its faults ran), test-elab-mapped, the tier, Mathlib. What must run again is as in the first look, on the final head.

# Third look: `9bd9458ba..b606a90cc` (N1 to N3)

2026-12-30, the same reviewer, read-only. New findings: **0 high, 0 medium, 0 low. Verdict: GO.** The full tier with seeds on the final head is still owed, and the owner's yes to ADR 0038.

## N1: is every write either over at the lease, or given a time that the record lacks?
**Yes, on ext4, for every case asked.** Order: clock C, record R (taken only if its time is more than 2 s before C), lease L, mapping. Reasoned from how Linux counts writers (a count for each file, held by every descriptor open for writing, every writable shared mapping and every call under way); **ran** where marked.

| Case | |
|---|---|
| a write begun and ended before L | what it wrote is all there when the file is mapped. If it began after R, its time is not the record's: "changed" at the question, needlessly but safely |
| a write under way at L, whenever it began | the descriptor counts as a writer: refused, the file is read (**ran**: the slow writer) |
| a program that opened the file before and writes after | still open at L: refused (**ran**, second look) |
| a write that begins between L and the mapping | needs a new opening after L, so its time is C or later: found |
| a writable mapping made after L | the first write to each page goes through the system, which gives the file a new time; later silent writes do not bring the old time back: found |
| a truncate | counts as a writer while it runs, also by name without opening: refused if under way at L; after L a new time (and mostly another size): found |
| a coarse file clock | the file's clock can lag by some thousandths of a second, against 2 whole seconds between the record's time and C. The ADR's "at least the clock's reading" is off by that much, without effect |
| the system's clock set back during the run | the new time would have to equal the old one to the nanosecond |

`sync_file_range` is rightly gone. What stays is the direct input that the ADR names, and which nobody tried. Lean and other runs of LeanForth only read, and leases for reading do not hinder each other.

**The slow writer once more (ran):** never mapped while its write went on; mapped after it with the last byte N, which stayed N.

## Is SIGCHLD harmless?
**Yes.** It can come only if somebody opens the file for writing in the instant between the two calls. Gforth 1.0.2 neither catches nor ignores signal 17 (/proc/PID/status), and the copies set it to the default (`process-signals-plain`, `limited` in copies.fs). By default the system drops it: no handler runs and no waiting call is cut short. Nothing in src/ waits for a child by this signal: `process-ended` and `process-ended-now` ask `wait4` by number, copies.fs waits on pipes; a signal too many tells them nothing. This holds alike for `--jobs`, `--separate`, `warm` and the helpers of `-o` (read).
**Ran** on gforth and gforth-fast: the lease held for 1 s with a child running, another program opening the file for writing: the process went on, the child was still counted as running, and its code 7 was read afterwards; the same after `process-signals-plain`.
(My own proposal, SIGURG, would have been wrong: Gforth catches it, and SIGIO too.)

## N2, N3
N2 answered: `?no-prefix` in `lit,` and `keep-lit,`, before anything is laid down; tested for all three prefixes. N3 answered as proposed. Style: words of 1 to 3 lines, constants named, answers for other hosts there; no new global; duplicates and callers clean. The check in elab_mapped.py that looked for "accepted: b_one", which the report never prints, now looks for the right text.

**What was run** (one process, nice 15, QUIET there): process, region, region-all-mapped, region-mapped and native/asm tests on five hosts, all exit 0; the 31 planted faults of tr-speed-8.toml in process.fs, region-map.fs and asm.fs, all caught, with `map-while-written`, `lease-of-no-meaning` and `lease-kills`. Not run: test-elab-mapped, whose expectations changed here (a file open for writing is now read, status 0), the tier, Mathlib.
