# Machine code for our own words and for Lean's functions

**Status: reviewed 2026-12-28 ([review and answers](../development/design-reviews/2026-12-28-machine-code.md)); slice 1 built on a branch, not yet reviewed as Forth; building approved by the owner, the checker's words included; merge not.** Decisions and trust: [ADR 0034](../adr/0034-machine-code.md). Figures are counted instructions (G = 10^9), unless marked E (estimated).

## How it works, for a Forth programmer

**What is made faster.** LeanForth has two halves, and both run as Forth:

1. *Lean's elaborator and tactics, translated to Forth.* They read your file, run its tactics and build a proof term. Lean's authors wrote them; Lean's compiler turned them into its small intermediate language, and in that form they are in the data you download (the seeds). LeanForth makes Forth words of it. No Lean program runs, and none has to be installed.
2. *Our own words,* among them the checker (`src/kernel/`), which takes the finished proof term and says yes or no. This is the proof checking.

The generator checks nothing itself. The same words run in the same order with the same answers, only faster.

**What is Gforth's and what is ours.** Gforth's: the engine `gforth-fast` with its compiler, the assembler that writes every instruction, and the disassembler. Its compiler already puts the machine code of `dup`, `+`, `@` one after the other. It stops at each call and keeps most of the stack in memory between words. Ours, new: the generator, a second pass, written in Forth, over definitions that are already finished.

**When.** Our own words: once, after LeanForth has loaded and before it reads your file, in about half a second (with `elab` and `convert`; not with `run`, where a small function takes less time than that). Lean's functions: each at its first call, as they are compiled to Forth today. Nothing is stored on disk or made anew for each proof.

**What stays the definition:** the colon word. Its source, name and execution token stay. Only the first cell of its body is changed, so that it leads to the machine code.

**An example,** run in the trial:

```forth
: larger ( a b -- n ) 2dup < if swap then drop ;
```

| `gforth-fast` today: 20 instructions | from the generator: 9 |
|---|---|
| `2dup`: 2 `mov` | `mov rsi,[r13+8]` (a) |
| `<`: `cmp`, `setl`, `movzx`, `neg` (makes a flag) | `cmp rsi,r8` (a with b) |
| `?branch`: `add`, `test`, `jnz`, `mov`, `jmp` (tests the flag) | `jge` over the swap |
| `swap`: 3 `mov` | `mov rcx,r8`; `mov r8,rsi`; `mov rsi,rcx` |
| `drop`: `mov`, `add` | `mov r8,rsi`; `lea r13,[r13+8]` |
| `;s`: `mov`, `add`, `mov`, `jmp` | `ret` |

The stack's items stay in registers, and the comparison jumps by itself. A call of a short word like this one disappears: its code stands inside its caller.

## Slices, each with something a user can run

Whole runs as a user starts them, imports believed (`--trust-imports`), trial, G:

| Slice | A user gets | Core | Group/List |
|---|---|---|---|
| today | | 135.9 | 95.0 |
| 1 our words outside the checker | `elab` and `convert` in less time, the same report; `--no-machine-code` | 108.9 (built: 103.3) | 72.4 (built: 68.9) |
| 2 Lean's functions, the runtime's words in place | the same | 92.0 | 61.6 |
| 3 the checker's words | the same, and long runs of `check` | 76.1 | 58.5 |

A slice that gives less than half of its gain in the finished code stops the work. `--final` gains nothing in any slice: the generator is not loaded there.

## Files

`src/lib/native/` knows nothing of Lean. Only `src/load/elab-native.fs` loads it; the launcher chooses that entry. Any other entry that loaded it would fail `check-layers`.

| File | What | Lines |
|---|---|---|
| `noted.fs` | the primitives noted while words compile, by Gforth's hook `prim-check`; loaded before everything else | 64 |
| `asm.fs` | Gforth's assembler under names of our own, its faulty forms repaired, jumps, the code region (8 MB; a sixth is used) | 176 |
| `engine.fs` | change of stacks; calls between threaded and machine code | 88 |
| `body.fs` | a finished body read as a list of primitives, short words spliced | 164 |
| `regs.fs`, `labels.fs` | which register holds which stack item, spilling; labels | 286 |
| `prims.fs` | one table: a primitive and its instructions | 290 |
| `known-engine.fs`, `small-words.fs` | whether this is the engine it was made for: its bytes, then twenty small words run both ways | 90 |
| `translate.fs` | one word; all words; the first cells changed | 266 |
| `src/cli/machine-code.fs` | which words: those of the checker's folders (`src/kernel`, `src/core`, `src/import`) never, whichever entry loads them; the library's for the calls of others only, the checker runs the definition | 47 |
| `src/il/native*.fs` | slice 2: Lean's functions, today's emitter being the reference | 800 (E) |

## Gforth's assembler writes every instruction (owner, 2026-12-28)

`arch/amd64/asm.fs` is in every `gforth-fast`. Against the trial's own byte writers it costs 3.5 to 7.7 % more instructions, so it is fast enough. It writes through a table of words, `>codes`; ours leads to our region while a word is translated. Its state is one set of variables for the process. A THROW in the middle of an instruction leaves a remnant that changed the next one in silence, so each translation begins with its reset, `sclear`. Its names (`and`, `if`, `here`) hide Forth's, so only `asm.fs` opens its word list. Seven forms are wrong in 1.0.0; each has a repair out of its own inner words, or is refused. The test holds 3,079 instructions as GNU `objdump` read them back. Examples, and changes for Gforth's authors: [GFORTH_ASSEMBLER_NOTES.md](../development/GFORTH_ASSEMBLER_NOTES.md).

| Fault | Repair |
|---|---|
| `movzx`: a prefix in the wrong place | `>mod` and `finish0F` |
| `sil`, `bpl` give `dl`, `cl` | `.b` with `si`, `bp` |
| `rel) call` and `jmpIF` land one byte too far | `-rex` before it |
| `DI)` loses the high bit of an index `r8` to `r15` | `I)`, then `disp` and `disp#` |
| `R#)` takes the distance, not the address | the distance is computed before |
| `r12` as a base reads another address | refused |

*ARM64* would need an assembler first: Gforth's file for it holds only the licence text. It has a disassembler.

## The engine facts it rests on (gforth-fast 1.0.0, amd64)

- `rbx` is the instruction pointer, `r8` the top of the data stack, `r13` the data stack, `r14` the return stack, `rbp` the locals; `next` is `mov rax,[rbx]; jmp rax`. A colon word's body holds addresses of machine code.
- In our code `rsp` is Forth's return stack, so `call` and `ret` use it. `CATCH`, `THROW` and a change of task work unchanged.
- **Another build is recognised** by the bytes of every primitive that we replace and of one for each role (one hash). Then twenty small words run both ways. Only one build was looked at (GCC 13.3); another gets threaded code until its hash is recorded.
- **Otherwise** all runs as today. The report says once `machine code not used:` and why: another Gforth, test words that gave other results, or no room. With plain `gforth`, 0.7.3, another processor or `--final` the launcher does not load the generator, and nothing is said. `elab` itself refuses `--final` when words have machine code, whoever loaded it.

## How a wrong generator is caught

1. **Random programs,** by class of primitive, run threaded and translated on eight inputs; stack, memory and THROW code compared. The test says which primitives it does not reach. Slice 2: the same in the intermediate language (cases, joins, tail calls, reuse, closures with too few and too many arguments), reference counts compared.
2. **Words written for a rule:** a local whose address is taken, a caller's return address reached through `DEFER`, loops left early, `CATCH`, long jumps, a full region.
3. **Unit tests both ways** for the files that a change reaches: `make test-hosts` runs each also with all words of `src/` that it loads as machine code, the checker's too (`tests/support/gforth-native.sh`). A file for which no word gets machine code fails there; none passes in silence. All 341 unit test files, tried on 28 December 2026: 320 pass; 20 are listed with their reasons (16 put another word in place of one of ours, one compares compiled cells, three test the generator itself, on gforth-fast); one, `tests/rt/waits.fs`, needs more address space than that run was allowed, as Forth too, and passed in an earlier run without the limit. (An earlier text said 290 of 298 files: 62 of those had run as plain Forth.) *Not built yet:* all unit tests that way each night (plan 9.4.9zzzh).
4. **Reports of whole files** equal byte for byte: `make test-elab` runs each file of its corpus and each wrong twin a second time on machine code and compares all that is printed.
5. **Planted faults in the generator,** at least one for each class and rule. A comparing test must first catch a planted difference: in the trial two of them compared nothing, as a word of the assembler had hidden Forth's.

What all of these can miss: a stray write that hits nothing a test looks at. No guard stands against that; writing past the region's end alone is refused, by the word that lays down each byte.

## What happens when

| | |
|---|---|
| Stack overflow, bad address, division by zero | The same THROW codes. When the region is full, the rest stays threaded. |
| Signals | Gforth handles them on a stack of its own; 1,600 in two seconds changed nothing. |
| Copies of the process (`--jobs`, `--all`) | They share the code. Generating happens before the copying, or in the copy for itself. |
| Real threads | Only `check --jobs` has them (slice 3): all is translated before the first starts. |
| Coverage, counting, tracing | The generator is off. In its own tests it runs on plain `gforth` too, and what it makes is left unused. |
| A name defined again; `IS` | As in Forth: old callers keep the old word; a deferred word is read at each call. |
| `replace-word` (tests) | Refused after translating, with a message. |
| Words that use their caller's return address | Not translated, nor are their callers. A word whose reading stopped early counts as one of them. Reached from machine code through a deferred word, they stop with a message. |
| An error's backtrace | Does not name words inside machine code. For a full one: the switch. |
| Kept results | The mode is in the store's name, so rows made with and without the generator do not mix. |

## Made at each start, or in advance and loaded? (plan row 9.4.9zzzb)

| | our words | Lean's functions for a small theorem (79,300) | all of Lean's (383,000) |
|---|---|---|---|
| made at the start or at first use | 0.4 to 0.5 s | 1.0 to 1.1 s | 8.7 s |
| on disk | 3.2 MB | 17.6 MB | 126 MB |
| read and fixed up | 4 ms | about 20 ms | 0.15 s (E) |

It would save at most 1.5 of 13.7 seconds, and add a file that any program of the user can change. **Recommendation:** make it at each start.

**An AI tool that tries a proof again and again** keeps LeanForth in memory, and each attempt runs in a copy (`fork`). The parent makes the code once. The functions that a copy still makes (0.4 to 0.7 s) can be learned: it sends back their names, and the parent makes them for the next one. The rest of an attempt's 5 to 7 seconds is mostly each copy building Lean's environment of the imports; that is work on the server, not on the generator.
