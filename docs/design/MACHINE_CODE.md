# Machine code for Lean's functions and our own words

**Status: design with a private trial (2026-12-28), not reviewed, nothing built; building approved by the owner, 2026-12-28, the checker's words included; merge not.** Decisions and trust: [ADR 0034](../adr/0034-machine-code.md).

## How it works, for a Forth programmer

**What is made faster.** LeanForth has two halves, and both run as Forth:

1. *Lean's elaborator and tactics, translated to Forth.* They read your file, run its tactics and build a proof term. Lean's authors wrote them; Lean's compiler turned them into its small intermediate language, and in that form they are in the data you download (the seeds). LeanForth makes Forth words of it. No Lean program runs, and none has to be installed.
2. *Our checker:* ordinary colon words (`src/kernel/`) that take the finished proof term and say yes or no. This is the proof checking.

The generator checks nothing itself. It only makes the words of both halves run faster: the same words, in the same order, with the same answers.

**What is Gforth's and what is ours.**

- *Gforth's:* the engine `gforth-fast` with its own compiler, the assembler and the disassembler. The compiler already puts the machine code of `dup`, `+`, `@` one after the other in a colon definition. It stops at each call and keeps most of the stack in memory between words. The assembler writes every instruction of ours.
- *Ours, new:* the generator. It is not part of Gforth. It is a second pass, written in Forth, over definitions that are already finished. It decides which instructions to write.

**From what, and when:**

| | made from | when |
|---|---|---|
| our own words, the checker's among them (21,000) | the finished body in the dictionary, cell by cell | once, after LeanForth has loaded, before it reads your file: about half a second |
| Lean's elaborator and tactics (one theorem can need 80,000 functions) | Lean's intermediate language in the seeds | each at its first call, as they are compiled to Forth today |

Nothing is made in advance or stored on disk, and nothing is made anew for each proof. It lasts as long as the run.

**What stays the definition:** the colon word. Its source, its name and its execution token stay. Only the first cell of its body is changed, so that it leads to the machine code. Take that away and you have today's LeanForth.

**An example,** run in the trial:

```forth
: larger ( a b -- n ) 2dup < if swap then drop ;
: gap ( a b -- n ) 2dup larger -rot + swap - ;
```

| `larger` in `gforth-fast` today: 20 instructions | `larger` from the generator: 9 |
|---|---|
| `2dup`: 2 `mov` | `mov rsi,[r13+8]` (a) |
| `<`: `cmp`, `setl`, `movzx`, `neg` (makes a flag) | `cmp rsi,r8` (a with b) |
| `?branch`: `add`, `test`, `jnz`, `mov`, `jmp` (tests the flag) | `jge` over the swap |
| `swap`: 3 `mov` | `mov rcx,r8`; `mov r8,rsi`; `mov rsi,rcx` |
| `drop`: `mov`, `add` | `mov r8,rsi`; `lea r13,[r13+8]` |
| `;s`: `mov`, `add`, `mov`, `jmp` | `ret` |

The stack's items stay in registers, and the comparison jumps by itself. `gap` today is 23 instructions, 7 of them for the call, plus the 20 of `larger`. From the generator it is 14 in all: `larger` is short, so its code stands inside and there is no call.

## Counted in the trial

G instructions, whole runs, same machine and day, `--ss-number=0` on all sides; seconds by the clock at load 10 to 18, so only a rough guide. All verdicts equal. These runs used the trial's own byte writers; with Gforth's assembler expect 4 to 8 % more in the last two columns for a single file, less for a list (next section but one).

| | today | all but the checker | with the checker |
|---|---|---|---|
| 47 files of `Mathlib/Logic`, `--all`, one job | 2,566 (495 s) | 1,852 (449 s) | 1,128 (224 s) |
| 12 of them, `--jobs 2` | 897 (121 s) | 634 (96 s) | 410 (49 s) |
| `--final` `CategoryTheory/Core` | 204 (48 s) | 141 (40 s) | 102 (30 s) |
| `--final` `BigOperators/Group/List` | 140 (35 s) | 89 (34 s) | 74 (28 s) |
| memory of its own for a file of the 47, mean | 685 MB | 380 MB | 380 MB |

With G4 a user's `--final` stays in the middle column: its checker is never translated. Lean's functions alone, without our own words, gave 15 to 16 % after import.

## Layers and files

| Layer | File | Lines (E) | Rests on |
|---|---|---|---|
| Gforth's assembler for our use: the instructions under names of their own, repairs, forward jumps, code space with a limit | `src/native/asm.fs` | 130 | Gforth's `arch/amd64/asm.fs`; `lib/bounds.fs` |
| The engine: fingerprint, change of stacks, calls between threaded and machine code | `src/native/engine.fs` | 200 | asm |
| Primitives noted while words compile | `src/native/noted.fs` | 60 | Gforth's hook `prim-check` |
| Translator of Lean's functions, second end of the emitter | `src/il/native.fs` | 550 | asm, engine, `il/emit.fs`'s walk |
| The runtime's words in place of a call, one table | `src/il/native-words.fs` | 250 | the same |
| Translator of finished colon bodies: registers, labels, one table of primitives | `src/native/colon.fs`, `src/native/prims.fs` | 550 | asm, engine, noted |

## Gforth's assembler writes every instruction (owner, 2026-12-28)

The trial first wrote its bytes itself. A second copy of it uses `arch/amd64/asm.fs`, which every `gforth-fast` loads (`lib/process.fs` uses it too). Counted, reports equal:

| G instructions | own bytes | Gforth's assembler | |
|---|---|---|---|
| our 18,000 words at the start | 3.23 | 3.64 | 0.4 more, under 0.1 s |
| New5, Lean's functions at first use | 84.5 | 87.4 | +3.5 % |
| `CategoryTheory/Core` | 69.8 | 74.3 | +6.4 % |
| `BigOperators/Group/List` | 52.7 | 56.7 | +7.7 % |

So it is fast enough as it is, and no templates are needed.

- **Into our own region:** yes. The assembler writes each byte through a table of words, `>codes`. We give it a table that writes to our region, and put the old one back afterwards, after a THROW too.
- **What it lacks or gets wrong** (1.0.0, and the vendor's present source is the same). Each has a short repair out of its own inner words, in `asm.fs`, with a test:

| Fault | Repair |
|---|---|
| `movzx` puts a prefix in the wrong place: another instruction, each time | `>mod` and `finish0F` |
| `sil` and `bpl` give `dl` and `cl` | `.b` with `si` and `bp` |
| `rel) call` lands one byte too far | `-rex` before it |
| `DI)` loses the high bit of an index `r8` to `r15` | `I)`, then `disp` and `disp#` |
| `R#)` takes the distance and not the address | the distance is computed before |
| `r12` as a base reads another address | not used; refused |

- **How that was found:** 28,265 instructions, all registers and offsets that we use, written both ways: 26,132 have the same bytes and 2,133 are another form of the same instruction (a needless prefix, the short shift by one). The random programs (below) found the fault of `DI)`; after the repairs 2,400 of them ran, none different. In the product the trial's bytes are gone, so the test compares with the text of Gforth's *disassembler*, which is separate code, and runs the random programs.
- **Its state** is some 20 global variables, one set for the process, that hold an instruction until it is written. A copy of the process has its own set. A task never waits in the middle of an instruction. A THROW there leaves a remnant: the next `mov` then wrote another instruction, in silence. So each translation begins with its reset, `sclear`, and a test throws in the middle. Real threads would need the lock named below.
- **Its names** (`and`, `or`, `if`, `here`) hide Forth's. Only `asm.fs` opens its word list. It gives each instruction that we use a name of its own in our own word list, which no other file and no test puts into the search order for good.

**ARM64 later.** The design carries over, but not the assembler: Gforth's `arch/arm64/asm.fs` holds only its licence text, in 1.0.0 and in the present source. There is a disassembler (526 lines). An assembler for the 40 or so instructions that we use would have to be written, in Gforth's style and best offered to its authors. The engine's registers and the table of primitives would also be new. Other processors with an assembler in 1.0.0: 386, ARM (32 bits), RISC-V, Power, MIPS.

## Made at each start, or in advance and loaded? (plan row 9.4.9zzzb)

(E: estimated; the rest was measured.) Tried with the second copy: the code region written to a file by two processes, whose dictionaries lie at different addresses. One file, with its addresses fixed up, was then compared with the other. Times at load 8 to 12.

| | our own words (21,000) | Lean's functions, those of New5 (79,300) | all of Lean's (383,000) |
|---|---|---|---|
| made at the start or at first use | 0.4 to 0.5 s, 3.6 G | 1.0 to 1.1 s, 9 to 16 G (E) | 8.7 s, about 70 G (E) |
| a file with `import Mathlib` and one small theorem | the same | 1.05 s, 79,600 functions | |
| on disk, unpacked | 3.2 MB | 17.6 MB | 126 MB |
| read, and addresses fixed up | 4 ms, 42,000 places | 17 to 23 ms with our own words, 159,000 places | 0.15 s (E) |

- **What it would save:** at most 1.5 s of New5's 13.7 s, once for each process. The fixing-up is exact but for nine places, which hold addresses of the heap and would need a name. Not tried: the table that leads from each function to its code, and the records in the dictionary, which such a file needs too (E: 0.1 s more).
- **How it would be made and checked:** by LeanForth itself at the first run, in the user's own folder. Its name is a hash of our source, the seeds, the engine's own file and the processor's kind; its content has a hash too. Any difference: not used, made anew. A trial file of notes that did not fit its program gave wrong code in silence, so this check must be strict.
- **Trust:** today the machine code comes from source that you can read, in the same process. A file on disk can be changed by any program of yours. A hash beside it shows damage, not intent. For the checker's words that is a new thing to trust, to save half a second. For Lean's functions it is less grave, but they run in the checking process too (ADR 0034).
- **Recommendation:** make it at each start. The design keeps the other way open: one word in `asm.fs` writes every full address, and can note its place.

**An AI tool that tries a proof again and again.** LeanForth stays in memory and each attempt runs in a copy (`fork`). Then the difference above does not matter: the parent makes the code once.

- **Nothing in the generator stands in the way.** Copies share the code region; what a copy adds is its own and goes with it. The parent makes no code while it forks.
- **Functions first used in a copy** are made again in each copy. For New5 the parent has made 70,700 while it starts; each copy makes 8,585 more, 0.4 to 0.7 s. The parent can learn them: a copy sends back the names, and the parent makes them from its own seeds before the next copy. Tried with a list of names: 1,803 were left (terms that my trial word could not make ahead), 0.11 to 0.16 s. Only names travel, so a copy cannot give the parent code. Making all of them ahead costs 8.7 s and 126 MB; `--all` does that from 12 files on.
- **New5 again in a warm process** (`--all --kept`, the same theorem four times): 12.5 s for the first, then 5.3 to 6.7 s. Of that, 4.2 to 5.1 s are the copy that elaborates, and the rest is the check. In a run of its own Lean's code for the theorem takes 0.4 s, its own proof 0.03 s, and the imports 5.2 s: each copy still builds Lean's environment of the imports for itself. If the parent holds that environment and the facts already checked, an attempt should take 0.5 to 1.5 s (E). That is work on the server, not on the generator.

## Slices, each with something a user can run

| Slice | A user gets | Tests | After import (counted) |
|---|---|---|---|
| 1a Lean's functions, 900 lines | `elab`, `run`: less time, the same report; the switch | fingerprint, `run`'s suites both ways | -15 % |
| 1b the runtime's words in place, 250 | the same | each word against its definition | -20 to -22 % |
| 1c our other words, 600 | the same | random programs, unit tests both ways | -30 to -42 % |
| 2 the checker's words, 50 (building approved) | `check` too; `--final` as after 1c | ADR 0034, "Trust" | -57 to -60 % |

Each slice stops the work if it gives less than half of its figure in the finished code.

## The engine facts it rests on (gforth-fast 1.0.0, amd64)

- `rbx` is the instruction pointer, `r8` the top of the data stack, `r13` the data stack, `r14` the return stack, `rbp` the locals; `next` is `mov rax,[rbx]; jmp rax`. In a colon word's body each cell holds the address of a piece of machine code; its first cell can be changed to a piece of ours, so that execution tokens and threaded callers reach the new code.
- In our code `rsp` is Forth's return stack, so `call` and `ret` use it. `CATCH`, `THROW` and a change of task work unchanged.
- **How another build is recognised.** The addresses' own bytes say it: `+` must be `add rbx,8; add r13,8; add r8,[r13]; mov rax,[rbx]; jmp rax`. About 20 primitives, among them `;s`, `>r`, `@local0`, `?branch` and the entry of a colon word, are compared with recorded bytes before anything of ours runs. Plain `gforth`, looked at, differs in all ten that were compared.
- *Open, first task of 1a:* users build Gforth with their own C compiler, and another compiler may choose other registers. We have looked at one build only (GCC 13.3). Build with two more, and record a second fingerprint only if the registers are the same.
- **Otherwise:** threaded code, and once in the report `machine code not used: this Gforth is not the one it was made for`. Plain `gforth`, `gforth-itc`, Gforth 0.7.3, other processors and coverage runs never load the generator's second half, and run as today.

## How a wrong generator is caught

In the trial a name's hash was read 8 bytes too early. The result was no crash but a wrong answer: "unknown parser category `term`". It was found by halving the table of 71 words until one was left. A product needs tests that find such a thing at once:

1. **Each word in place against its Forth definition,** on every pair from a list of typed values, each value built twice. (Values built twice matter: the fault above only shows for equal names at different addresses.) With the fault put back, 84 of 2,048 pairs differ; with the right code none.
2. **Random programs of primitives, by class:** stack, arithmetic, compare, memory, branches, loops, return stack, locals, calls, `EXECUTE`. Each program runs threaded and translated on eight inputs, and stack, memory and THROW code are compared. Trial: 7,200 programs, 57,600 runs, none different; they reached 76 of the generator's 135 primitives by name. The product's test must reach all of them, and says which it does not.
3. **Whole suites both ways:** all unit tests with their words translated first (trial: 160 files, 153 with equal output, 5 fail in the trial copy without translation too, 2 were the arrangement's), and the reports of a list of Mathlib files.
4. **Planted faults in the generator,** in `tests/mutants/`: at least one for each class of primitive and each rule of the translator. Trial: 14 real ones (signed for unsigned, a shared register changed, a known local kept over a call, a swap of registers at a label, ...), 13 seen as different results and one as a stop; one of them needed more than one set of 400 programs. Two more changed nothing, because the code they broke is not needed; it goes.

The comparing tests hold the project's worst trap: both times that my own test compared nothing, a word of the trial's assembler had hidden Forth's (`st`, `compare`). So the instruction words stay out of the tests' search order, and each comparing test must first catch a planted difference.

## What happens when

| | |
|---|---|
| A stack overflows, bad address, division by zero | Counted on in the trial: the same THROW codes. The code space has a limit, and beyond it functions stay threaded. |
| Signals | Gforth handles them on a stack of its own. Trial: 1,600 signals in two seconds change no result, and an interrupt is caught as -28, as in threaded code. |
| Copies of the process (`--jobs`, `--all`, `--final`) | Run in the trial, results equal. Each copy makes what it needs after the copying. |
| Tasks that change stacks | They change `rsp` as they change `r14` today; the repository's tests of waiting tasks passed. *Real threads in one process* would need a lock around generating. Branch `tr-parallel` must say if it brings them. |
| Coverage, counting, tracing | These change the words' bodies, so the generator is off, as `in-place?` is. |
| A name defined again later | Nothing changes: old callers keep the old word, as in Forth. |
| `IS` on a deferred word | Read at each call, so it works. |
| `replace-word` (tests only) | After translating it would reach threaded callers only. It must refuse then, with a message. |
| An error's backtrace | No longer names words inside machine code. The message and the THROW code stay. For a full one: the switch. |

## What a user meets

- **When and how long.** A Lean function is translated at its first call, as it is compiled today, and in less time (a header alone 62 to 39 G). Our own words are translated once at the start: about half a second (0.4 to 0.6 s for 21,000 words). For this each primitive must be noted while the words are compiled. Gforth's hook does that at no cost we could see: 183,258 cells noted, all equal to what the slow search finds. The trial still used the search and a file; the hook was compared, not built in. *The file must go:* when I used one file for two test programs, stale notes described other words. A wait of five seconds then ended at once, with no error.
- **Memory.** 3 MB for our words. A file's own memory falls, because the threaded form of Lean's functions is larger.
- **`--all`, `--jobs`.** The first process translates our words, the copies share them. With `--separate` each process pays the half second. **Kept results:** as today in slice 1; G6 in slice 2.
- **Saved image (on hold).** Machine code holds absolute addresses. To leave the way open, every address is written through one word, which can later note its place. Code then either goes to a fixed address or is adjusted by that list.

## What of the trial must be written anew

The trial is 1,300 lines, 397 words, made to find numbers. None of it can go to review as it stands:
- 113 globals and tables of fixed size: one record for a translation, `lib/` slabs and tables that grow. One limit gave a wrong count before it was found.
- 144 lines over 90 characters, 21 words of more than five lines, 184 uses of locals, 28 words without a stack comment.
- Its own instruction words and bare bytes (`$48 b, $3b b,`, 167 places): gone, Gforth's assembler instead.
- Object offsets as numbers (the fault above): the runtime's field names.
- The list of primitives found by names in text, and choices by environment variables: tables, options, or gone.
- The file with the noted primitives: the hook. The end of a translation by THROW with bare numbers: outcomes.

## Not tried

Other compilers for Gforth; all of Mathlib; `check` of exports and the arena; the noted primitives in use; a quiet machine for the seconds (load was 10 to 18 all day); arguments kept in registers across calls (an estimated 10 to 25 % more, for later).
