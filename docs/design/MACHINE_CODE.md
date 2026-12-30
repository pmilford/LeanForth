# Machine code for our own words and for Lean's functions

**Status: reviewed 2026-12-28 ([review and answers](../development/design-reviews/2026-12-28-machine-code.md)); slice 1 built on a branch and [reviewed as Forth](../development/forth-reviews/2026-12-28-native-1.md); slice 2 built on a second branch and [reviewed as Forth](../development/forth-reviews/2026-12-28-native-2.md); slice 3, the checker's words, built on a third (2026-12-29), it waits for its reviews; building approved by the owner, merge not.** Decisions and trust: [ADR 0034](../adr/0034-machine-code.md). Figures are counted instructions (G = 10^9), unless marked E (estimated).

## How it works, for a Forth programmer

**What is made faster.** LeanForth has two halves, and both run as Forth:

1. *Lean's elaborator and tactics, translated to Forth.* They read your file, run its tactics and build a proof term. Lean's authors wrote them; Lean's compiler turned them into its small intermediate language, and in that form they are in the data you download (the seeds). LeanForth makes Forth words of it. No Lean program runs, and none has to be installed.
2. *Our own words,* among them the checker (`src/kernel/`), which takes the finished proof term and says yes or no. This is the proof checking.

The generator checks nothing itself. The same words run in the same order with the same answers, only faster.

**What is Gforth's and what is ours.** Gforth's: the engine `gforth-fast` with its compiler, the assembler that writes every instruction, and the disassembler. Its compiler already puts the machine code of `dup`, `+`, `@` one after the other. It stops at each call and keeps most of the stack in memory between words. Ours, new: the generator, a second pass, written in Forth, over definitions that are already finished.

**When.** Our own words: once, after LeanForth has loaded and before it reads your file, in about half a second (with `elab`, `convert` and `warm`, and, when the checker is translated, `check --olean` and `check` of an export of 2 MB or more; not with `run` and a small `check`, which take less time than that). Lean's functions: each at its first call, as they are compiled to Forth today. Nothing is stored on disk or made anew for each proof.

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
| 1 our words outside the checker | `elab` and `convert` in less time, the same report; `--no-machine-code` | 108.9 (built: 104.4) | 72.4 (built: 70.0) |
| 2 Lean's functions, the runtime's words in place | the same | 92.0 (built: 92.5) | 61.6 (built: 63.5) |
| 3 the checker's words | the same, and long runs of `check` | 76.1 (built: 74.2) | 58.5 (built: 60.3) |

(The built figures of slice 3 contain the third batch too; that day slices 1 and 2 took 84.7 and 63.6.)

A slice that gives less than half of its gain in the finished code stops the work.

## Files

`src/lib/native/` knows nothing of Lean. Only `src/load/elab-native.fs`, `check-native.fs` and `olean-native.fs` load it; the launcher chooses them. Any other entry that loaded it would fail `check-layers`.

| File | What | Lines |
|---|---|---|
| `noted.fs` | the primitives noted while words compile, by Gforth's hook `prim-check`; loaded before everything else | 64 |
| `asm.fs` | Gforth's assembler under names of our own, its faulty forms repaired, each form written once and then copied, jumps, the code region (256 MB of addresses or a quarter of a smaller dictionary; only what is written takes memory: 2.7 MB for `elab`'s words, 126 MB if all of Lean's functions were made) | 292 |
| `engine.fs` | change of stacks; calls between threaded and machine code | 88 |
| `body.fs` | a finished body read as a list of primitives, short words spliced | 168 |
| `regs.fs`, `labels.fs` | which register holds which stack item, spilling; labels (the stack pointer moves at one only when a later jump has it elsewhere than the first) | 286 |
| `prims.fs` | one table: a primitive and its instructions | 290 |
| `known-engine.fs`, `small-words.fs` | whether this is the engine it was made for: its bytes, then twenty small words run both ways | 90 |
| `translate.fs` | one word; all words; the first cells changed | 283 |
| `src/cli/machine-code.fs` | which words: all of ours, the checker's only when `checker-translated?` says so (slice 3); Gforth's own for the calls of ours only, Gforth itself runs the definition | 65 |
| `src/il/native/routines.fs` | slice 2: the execution token that Lean's functions share; routines that all of them call: a small object's memory, an object that dies, a constant's value, a function's first call | 130 |
| `places.fs`, `calls.fs` | where a variable is: a register or its home in the frame; arguments put in place, calls, counting of references | 185 |
| `values.fs`, `words.fs`, `statements.fs` | each form of the language: its instructions; the runtime's words put in place of a call | 407 |
| `compile.fs` | a function in two passes; its record; back to `src/il/emit.fs` when it is refused or the region is full | 131 |

### What belongs to the processor, and what does not (for ARM64 later)

Looked up on 29 December 2026: which words use a register or an instruction of `asm.fs`. Nothing is rebuilt for it now.

| | Files and words |
|---|---|
| **x86-64 alone:** to be written anew | `asm.fs`: all but the region (`region-of` to `far-throw`) and `with-codes`. `engine.fs`: all; it also belongs to the build of Gforth (which register is which stack). `prims.fs`: the table's right-hand sides, the instructions for each primitive; which primitives there are, and `refused:`, stay. `src/il/native/routines.fs`, `values.fs`, `words.fs`: the instructions, in most words |
| **mixed:** the bookkeeping stays, the words named are new | `regs.fs`: the numbers in its pool of registers, `plain-move`, `store-reg`, `store-number`, `from-memory`, `far-item`, `fitting`, `owned`, `number?`, `alone?`, `only-r8`, `canonical`, `stack-settled`, `locals-settled`, and the words for the return stack and the locals. `labels.fs`: `aside`, `goes`, `goes-if`, `arrived`, `jump-landed`. `known-engine.fs`: `jump-rax?`, how a primitive ends, and the recorded sums. `places.fs`: `put-home`, `loaded`, `number-in`, and those that store. `calls.fs`: `call-xt,`, `call-late,`, `last-in-r8`, `up,`, `down,`, `unless-scalar,`. `statements.fs`: `arm-if`, `many-arms`, `again,`, `returned,`, `set-tag`, `deleted,`. `compile.fs`: `frame-touched,`, `frame-made,`, `last-param-in`, `constant-made`, `stub-made` |
| **no processor:** stays as it is | `noted.fs` but for the processor's name in `native-host?`; `body.fs` (a body as a list of primitives), `small-words.fs`, `translate.fs` (which words, in which order, calls, first cells; of `asm.fs` it uses the region, `with-codes` and `lands-at`), `src/cli/machine-code.fs`, `code-mode.fs`, `checker-way.fs`, and the comparisons: random programs, calls, memory, reports, `make test-machine-code` |

ARM64 also differs in kind: instructions with three operands where x86-64 changes one of its two, shorter numbers and offsets within an instruction, and new code must be made known to the processor before it runs. The launcher names `x86_64` in three places.

## Lean's functions (slice 2)

`src/il/emit.fs` makes a Forth word of each function when it is first called. With machine code its deferred word `compile-decl` is `src/il/native/compile.fs`'s, which makes instructions from the same text and gives every body that it refuses back to `emit.fs`: a closure applied to more than 16 arguments at once, for one.

- **A function's frame** is on the data stack: one cell for each variable that needs a home. A variable lives in one of eight registers from where it is made; it is written to its home only when a call comes before its last use. How often each variable is used is counted first, so one that is not used again costs nothing.
- **An execution token** of a function is a nameless word of one cell, which holds the address of its code. Forth runs it by `EXECUTE`; machine code calls through the cell. Until the body is made, the cell leads to code that makes it. So nothing has to be changed in the callers later.
- **In place of a call:** counting a reference up and down, a new small object from its free list, fields, tests of a constructor; adding, comparing and shifting numbers of fixed size; small natural numbers, with a call of the runtime's word when a number is large. All else of the runtime is called. Its words have machine code from slice 1.
- **What was tried and left out:** arrays, hashes and closures in place (1 % together).

## The checker's words (slice 3)

**Switched on by the owner on 2026-12-29:** `checker-translated?` in `src/cli/code-mode.fs` says `true`, for ordinary runs and for `--final`. With `false` the checker would stay Forth, whoever calls it, and a test walks all that it can reach to see that; both settings stay tested.

Nothing in the checker's source is changed, and the generator has no rule for it: its words are finished colon words like all others. Of 7,449 words in `src/kernel/`, `src/core/` and `src/import/` 11 stay Forth: three use their caller's return address, one a word of Gforth's that is not translated, and seven call those. They belong to the staged import, a snapshot's tier and the manifest.

**In plain words, what this adds to trust.** Until slice 3 a verdict rests on the checker's Forth source, Gforth and the processor. With slice 3 it rests on the generator too: *a wrong translation could make a run accept a false proof,* `--final` too. A run with `--no-machine-code` loads no generator and could not; `--final --no-machine-code` is the independent second answer. The report's last line says which way the checker ran.

**What was compared** (29 December 2026), machine code against Forth:

| What | How much | Result |
|---|---|---|
| every call of every word: inputs, results, order (`tests/cli/words-both-ways.fs`) | 957 of the 980 exports named below, 565 of which are refused, and 100 rounds of random calls of single kernel words on random terms: 1.41 billion calls of 5,605 words (18 exports over 1 MB, four whose checking takes minutes and an endless one are left out) | none differs |
| all writable memory after a check, whether or not a word reads it (`tests/cli/test_memory_both_ways.py`) | 1,500 exports made by changing one of the recorded ones at random, 1,288 of which are refused, and the 957 exports above, each in the product's own machine code | no cell differs, but for the stacks, the code itself and the first cells that lead to it; cells that two runs of Forth do not agree on are left out |
| `check` of 980 exports, those of `tests/` and the arena | 28,130 declarations; 292 exports end with a refusal, 265 are malformed | verdict, reason, axioms and number of steps the same for each: 547,035,499 steps |
| 805 hostile declarations given to `addDecl`, against pinned Lean 4.35.0 as well | 470 taken, 335 refused | the same three ways; for the 8,144 declarations of the whole run, imports included, the fuel left and the diagnostic are the same |
| a stack that ends within the checker, at each cell from 2 to 200 left | a right and a wrong proof, return stack and data stack | the right answer or a fault; the wrong proof never accepted, no hang |
| the unit tests with every word as machine code (`make test-hosts`) | 330 of 352 files; the rest put another word in place of one of ours, compare compiled cells, or test the generator itself | 327 pass; 3 stop where they put another word in place, and are listed with the others now |
| faults planted in the generator (`tests/mutants/faults.d/native.toml`) | 46, one of which translates the checker's *no* to two types that differ (`lf-mconvert-no`) as a *yes* | all caught; with that one 10 of 44 wrong exports are accepted, and each of the three comparisons (calls, memory, reports) sees it by itself |

The ends of the stacks, the fuel left of the 8,144 declarations and the unit tests were run at `a7cb30e77`, all else at `48e6a8f98`; between the two the generator changed only in which words it refuses. (After `48e6a8f98` it changed in one step more: where it asks whether its twenty small words have machine code.)

**That each comparison compares the two.** The first one of single calls did not: by a mistake of the test its Forth side ran machine code too, and the kernel review found it. Its figures are withdrawn; those above were made anew. Now either side stops unless its words lead to what it is to run (`tests/support/two-ways.fs`), and the Forth side overwrites the machine code. Faults planted in the test itself, so that it compares one way with itself, are caught.

**What this cannot show.** A word that no run calls: 267 of the 2,841 words in the kernel's rule files (all of `src/kernel/` but the environments' stores, sessions and snapshots) were never called in the comparison of calls, most of them for setting up, for full stores and for asking one step at a time; of all 11,964 words 6,359, most of which belong to other commands. The whole reports run some of them, how many was not counted. An input that no run had: for the words that were called, the comparison is only as good as the inputs. Several workers: single calls are compared with one worker, so the words that share out the work and publish its results are compared only by whole reports, one of them a large export with 495 wrong proofs and four workers. And the comparison of single calls has its counting inside the words, so its machine code is not to the byte the product's (the short words that the product puts in place of their calls are put there too, with their counting); the whole reports are the product's own. The machine code was looked at on one processor (x86-64) and one build of Gforth.

## Which runs use it

- **Machine code, the checker too:** `elab` and `convert`, `--final` as well; `check` of an export of 2 MB or more, with `--olean` or with `--machine-code`. Every such report with verdicts says so: `the checker ran as machine code; to check all of it as Forth: --no-machine-code`.
- **Forth, whatever is asked:** `check --save-snapshot` and `--record`, whose files other runs believe or replay (`--machine-code` with either is refused); `--checked`; a LeanForth text given to `check`; `run`; every other Gforth and processor. A small `check` runs as Forth unless asked, and says nothing.
- **`--no-machine-code`** runs everything as Forth, with every command and with `--final`. No generator is loaded.

**No room.** Where the system refuses the addresses for the region (a small `ulimit -v`), all stays Forth and the report says `there was no room to make it`. Where the region is full, the words that found no room stay Forth and the report gives their number.

## What a stray write could reach, compared with today

The same as today. Lean's functions run in the same process as the checker, with all memory writable, whether Forth or machine code does it, and `emit.fs`'s words too store fields by address without asking. What is new:

- a second translator that can make such a mistake. The random programs compare the count of every object in the answer and all free memory with those of the Forth words;
- a frame's cells are written on the data stack, which the checker uses as well, no longer on the locals stack. The two never run at once: a frame is left before its caller goes on. A function writes below its own frame's top only;
- the region with the code is writable, as Gforth's own dictionary and its machine code are.

`--no-machine-code` loads none of this, with `--final` too, and `--compare` compares the result with Lean's own file.

## Copies of the process, `--jobs`, `--all`, and tasks that wait

- **A function first used in a copy** (`fork`) is made there, for that copy: the region, the records and the dictionary are its own from the first write on. The parent and the other copies do not see it, and each makes it for itself at its first call, as the Forth words are made today.
- **A task that waits** stops in the middle of its functions, on stacks of its own ([SUSPENDABLE_TASKS.md](SUSPENDABLE_TASKS.md)). All tasks take turns on one thread, so two never make a function at once. The switch is a Forth word, reached from machine code by a call that puts the engine's registers back; the frames of a task stay on its own data stack (64 MB, with a guard page).
- **A recursion without end** meets the end of a stack, and the guard page there gives a THROW, as with Forth words. Which stack ends first has changed. As Forth, Lean's functions fill the locals stack first (-2058, *locals stack overflow*). As machine code a frame lies on the data stack, with at least about two cells there for one on the return stack, and the data stack (64 MB) is half as large as the return stack (128 MB): so the data stack ends first (-3). In a function of more variables the first write beyond may fall further down and give -9 (invalid memory address) in place of -3. Tried with a recursive `#eval` in five shapes (plain, in `IO`, with values kept, through closures, in a task) at every depth around the end, and with a term 30 million deep given to `addDecl` (there our own walk fills the return stack first, -5): the right answer up to one depth, status 5 from the next on, no hang.
- **Every frame meets the guard page.** A function of Lean writes a cell in each half page of its frame before it uses the frame (`frame-touched,`). Our own words move the data stack by at most 64 bytes at a time and the locals stack by at most one page, as in Forth; the return stack grows by pushes and calls alone.
- **A `CATCH` that begins at the very end of the return stack** hung for ever in Gforth 1.0.0, and does in 1.0.2. `src/lib/portability.fs` cures it for all of our words, whichever stack ends first ([GFORTH_ASSEMBLER_NOTES.md](../development/GFORTH_ASSEMBLER_NOTES.md)).

## Gforth's assembler writes every instruction (owner, 2026-12-28)

`arch/amd64/asm.fs` is in every `gforth-fast`. Against the trial's own byte writers it costs 3.5 to 7.7 % more instructions, so it is fast enough. It writes through a table of words, `>codes`; ours leads to our region while a word is translated. Its state is one set of variables for the process. A THROW in the middle of an instruction leaves a remnant that changed the next one in silence, so each translation begins with its reset, `sclear`. Its names (`and`, `if`, `here`) hide Forth's, so only `asm.fs` opens its word list. Gforth 1.0.0 and 1.0.2 get some forms wrong (the assembler is the same file). Those that we would meet are repaired out of its own inner words, or refused: [GFORTH_ASSEMBLER_NOTES.md](../development/GFORTH_ASSEMBLER_NOTES.md). The test holds 5,790 pieces of code as GNU `objdump` read them back: every instruction word of `asm.fs`, those of two registers over all pairs. An instruction word without a line there fails the test.

**Each form is written once (2026-12-30).** The assembler takes some hundred words for an instruction, and a run lays down the same few thousand forms again and again. So an instruction word of `asm.fs` keeps the bytes that the assembler wrote for its operands, in a table of 8,192 places of 64 bytes, and copies them the next time (`laid-down`; `kept:` names the words that go through it). A number or a distance is a hole in such a form, filled in after the copy, as the place of a forward jump always was. An instruction before which `long`, `short` or `byte` was said goes to the assembler and is not kept. The bytes stay the assembler's: the test lays down each of its pieces twice, written and copied, and the machine code of all our words was the same with the table and without. A run that compiles much gains most: a small `omega` theorem without imports 27.0 to 24.4 G instructions. A port to another processor can leave the table out.

| Fault | Repair |
|---|---|
| `movzx`: a prefix in the wrong place | `>mod` and `finish0F` |
| `sil`, `bpl` give `dl`, `cl` | `.b` with `si`, `bp` |
| `rel) call` and `jmpIF` land one byte too far | `-rex` before it |
| `DI)` loses the high bit of an index `r8` to `r15` | `I)`, then `disp` and `disp#` |
| `R#)` takes the distance, not the address | the distance is computed before |
| `r12` as a base reads another address | refused |

*ARM64* would need an assembler first: Gforth's file for it holds only the licence text. It has a disassembler.

## The engine facts it rests on (gforth-fast 1.0.0 and 1.0.2, amd64)

- `rbx` is the instruction pointer, `r8` the top of the data stack, `r13` the data stack, `r14` the return stack, `rbp` the locals; `next` is `mov rax,[rbx]; jmp rax`. A colon word's body holds addresses of machine code.
- In our code `rsp` is Forth's return stack, so `call` and `ret` use it. `CATCH`, `THROW` and a change of task work unchanged.
- **Another build is recognised** by its version, 1.0.0 or 1.0.2, and by the bytes of every primitive that we replace and of one for each role (one hash, the same for both). The version is asked for because Gforth's compiler, which lays down the bodies that we read, is Forth and not in the hash; between these two its files do not differ. Then twenty small words run both ways. Only builds with GCC 13.3 were looked at; another gets threaded code until its hash is recorded.
- **Otherwise** all runs as today. The report says once `machine code not used:` and why: another Gforth, test words that gave other results, or no room. With plain `gforth`, 0.7.3, another processor or `--no-machine-code` the launcher does not load the generator, and nothing is said.

## How a wrong generator is caught

1. **Random programs,** by class of primitive, run threaded and translated on eight inputs; stack, memory and THROW code compared. The test says which primitives it does not reach. Slice 2 has the same for the intermediate language (`tests/il/native/`): well-typed programs that count their references right, of cases, joins, tail calls, reuse, unboxed fields and closures with too few and too many arguments, run as Forth words and as machine code. Compared: the answer with the reference count of every object in it, the heartbeats, and the free memory, which must also be the same after a second run. One such program, kept in a file with its answers (`random.fs`), and all forms of `tests/il/il.fs` (`forms.fs`) run on every Gforth; where the engine is not known the machine code is made and thrown away (`unused.fs`), so that the coverage check sees the generator.
2. **Words written for a rule:** a local whose address is taken, a caller's return address reached through `DEFER`, loops left early, `CATCH`, long jumps, a full region.
3. **Every test of LeanForth both ways** in the full tier and each night: `make test-machine-code` runs all targets, end-to-end ones too, that `make test` and `make check-rest` run as Forth, but for those whose row says `once:` ([TESTING_STRATEGY.md](../development/TESTING_STRATEGY.md), "Both ways"). And **unit tests both ways** for the files that a change reaches: `make test-hosts` runs each also with all words of `src/` that it loads as machine code, the checker's too (`tests/support/gforth-native.sh`). A file for which no word gets machine code fails there; none passes in silence. All 341 unit test files, tried on 28 December 2026: 320 pass; 20 are listed with their reasons (16 put another word in place of one of ours, one compares compiled cells, three test the generator itself, on gforth-fast); one, `tests/rt/waits.fs`, needs more address space than that run was allowed, as Forth too, and passed in an earlier run without the limit. With slice 2, so with Lean's functions as machine code too: 322 of 344 pass, 21 are listed, and `waits.fs` as before; `tests/bridge/report.fs` needed a larger data stack, where these functions keep what Forth words keep on the locals stack (`elab` has 64 MB for each). (An earlier text said 290 of 298 files: 62 of those had run as plain Forth.)
4. **Reports of whole files** equal byte for byte: `make test-elab` runs each file of its corpus and each wrong twin a second time on machine code and compares all that is printed.
5. **Planted faults in the generator,** at least one for each class and rule. A comparing test must first catch a planted difference: in the trial two of them compared nothing, as a word of the assembler had hidden Forth's.

What all of these can miss: a stray write that hits nothing a test looks at. No guard stands against that; writing past the region's end alone is refused, by the word that lays down each byte.

## What happens when

| | |
|---|---|
| Stack overflow, bad address, division by zero | The same THROW codes. When the region is full, the rest stays threaded. |
| Signals | Gforth handles them on a stack of its own; 1,600 in two seconds changed nothing. |
| Copies of the process (`--jobs`, `--all`) | They share the code. Generating happens before the copying, or in the copy for itself. |
| Real threads | Only `check --jobs` has them: all is translated before the first starts. |
| Coverage, counting, tracing | The generator is off. In its own tests it runs on plain `gforth` too, and what it makes is left unused. |
| A name defined again; `IS` | As in Forth: old callers keep the old word; a deferred word is read at each call. |
| `replace-word` (tests) | A word replaced before the translation stays Forth, as the notes are the old body's (seen on 29 December 2026: it got wrong machine code). Refused after translating, with a message. |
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
