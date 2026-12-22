# Review of ADR 0025, "an imported constant is checked once in a run" (6ec038f8), 2026-12-22

Independent review of [ADR 0025](../../adr/0025-library-checked-once.md) at 6ec038f8. The ADR's section "What the review changed" answers each finding.

M = I ran it, R = read in source, E = estimate. Sources: tr-s2 (recheck.fs, closure.fs, module-parts.fs, region.fs, env-session.fs), d55141e9
(session.fs, feed.fs), ADRs 0012, 0020, 0024, the survey 92e623e05e9a. Nothing in the repository was changed but this file.

## Verdict, in plain language

**Build it, with changes. Do not start slice 2 or 3 from this text.** The idea is right: one process checks the library once, a copy of it
serves each file, no kernel rule is loosened. Slice 1 can start now. Four things must change first:

1. **As written, a wrong theorem could be reported as accepted (finding 1).** The ADR compares only the constants a file names directly. What *those*
   rest on is taken from the library's own table, which then agrees with itself. With two library modules that define one name differently, a
   file's theorem can be checked against the wrong one. All of Mathlib can be imported together, so I expect no such case there; a prepared
   library has it. The cure is cheap: compare every constant used, not only the first layer.
2. **A file can write its own "accepted" (finding 2).** I did it with three lines of ordinary Lean, no unsafe code: the file opened the
   descriptor that would carry the result and wrote into it.
3. **The exposure to a file's own code does not get smaller, as the ADR says; in one point it is larger (finding 3).** Today the tables that give the
   verdicts are made after the file's code has run. In the plan they lie in the same memory while it runs.
   One change cures 2 and 3: the copy that runs the file only *hands over* its declarations; a second, fresh copy, in which no file code ever ran, checks
   them and gives the verdict. That would be safer than today.
4. **Whether the whole library fits in one process is not shown (finding 4)**; the plan would see it in slice 3 only. Measure it at the end of slice 1.

## Findings

**1. CRITICAL (soundness of meaning). D3, D4, D6: "What it rests on needs no comparison of its own" is false (R).** D4 puts into the set each slot that
a recorded lookup answered with. Rule (iv) then asks the same lookups in that set and finds the same slots. It shows that the set agrees with itself, not
that its names mean what they mean in the file. Example: modules A and B cannot be imported together; A has `def n := 2`, B has `def n := 1`,
`def X := n` and `theorem t : X = 1`. The library process keeps A's `n` ("the first slot"). B's `X` is well typed over A's `n`, is accepted, and is published under
the address of B's object. A file that imports B and holds `theorem foo : ... X ...` names X only: X is known by address, the walk adds A's `n`,
the kernel admits the set, and a statement that is true of `X = 2` is accepted in a file where X is 1. A proof of `False` does not come out of this (the set is what one
run without branches would accept), but the theorem reported is not the file's. Rule (i) helps only if the file also names `n`. D6 speaks of equal theorems only; what the library process
does with two *different* constants of one name is nowhere said.
*Change, both parts:*
(a) In the file: **every** slot of the walk is compared, not only its first layer: the constant that ADR 0024 R4 finds for the slot's name *in this file*, among the
modules this file's imports reach, must be the slot's owner. One failure: that slot and all that rest on it are not known (D5). E 13,500 look-ups a file, well under a second.
(b) In the library process: a name in a constant of module M is looked up among the modules M reaches, never in one index of everything (`mp-find` is
such an index). A second constant of a name is "not in the library", with what rests on it; it is not "refused".
Three places need the same care: a member of a **block** (`ks-owner` gives 0 today: each needs its owner); the **base** (Eq and the quotient, written from the
library's objects, in every set by rule (ii): compare them by address too, else no library slots for that file); and **what the file saw** (R6 asked once is enough only if the
file's environment holds the very exported object that R6 compared).
Planted faults to add: only the first layer compared; one index for all modules; the base not compared.

**2. HIGH. D9: the record on the pipe can be forged by safe Lean code (M).** `IO.FS.Handle.mk "/proc/self/fd/9" .write` in an `#eval`, then `putStr`:
the text arrived in a pipe inherited as descriptor 9; `elab` went on and ended 0. The length, the SHA-256 and the end mark are no secret. The file then loops
until its time limit, or crashes, and the parent holds one complete record. The attack table's row "a printed report, an early exit, a kill half way: D9" is wrong. The
file needs no `unsafe`, so "as today" is no answer: today a file that prints a false report still gets the true one after it. *Change:* finding 3's
clean copy. If that is not taken: the pipe is made by the parent, but the file process gets it only after elaboration; more than one record, or a record from a process that was stopped, is "died".
Also close the results file and every other pipe in the copy, for the same reason.

**3. HIGH. "That risk gets smaller" is not true as designed (R).** Today `recheck` closes the first session and builds the second one after the file's code has ended
(recheck.fs, `started`): a stray write during elaboration can spoil Lean's objects, which are then checked, and our code, but not a verdict that does not exist yet. With D2 the
finished verdicts of 800,000 constants, the owners by address and the set tables lie writable beside the running file. `mprotect` (D10) covers the module files only.
For other files and the library process the risk is smaller, as the ADR says.
*Change (recommended):* two copies a file. The *elaborating* copy runs Lean's code and the first check, then writes its units: the export lines it writes today (`bx-cinfo`), for
each imported name the address of the object it means, the order and the uses. Addresses mean the same in both, as both are copies of one process. A fresh *checking* copy, made
from the library process afterwards, reads them as untrusted input, asks finding 1's questions, checks, runs `--compare`, and alone gives the record.
What a file's code can then do is to misstate which declarations the file has, and `--compare` in the clean copy shows that; it can no longer get
a false theorem accepted. Cost E 1-2 s a file and E 120 lines more. It also removes a gap in slice 3: `ks` and `kss` hold one session a context, so with one copy the first check
needs a second context from slice 3 on, not only in slice 4.
Independent of that: `mp-free` and `CompactedRegion.free` must do nothing for a library region, in every process. Otherwise memory is freed and used again, and another
object gets a known address. "The very object" holds only while nothing read is ever let go.

**4. MEDIUM. Memory: the 17 GB is too low, and the peaks are not known (M, one file).** `SesquilinearForm` with d55141e9, in its second check, read at each 1,000 steps: from 1,488 to 14,298 slots the
process grew by 113 MB: 8.8 kB a slot, 102 bytes an expression. For Mathlib's 106.1 million expressions that is E 11 GB, near the ADR's 9.5. But between two later readings (14,298 to 15,326 slots) it grew by
240 MB at once: a table doubled or one heavy check, I did not find out which. Such jumps grow with the tables. (`PosLog`: 102 expressions a constant at 44,000 slots and still rising; all of Mathlib has 145.) The ADR's sum also leaves out the process with the seeds (0.95 GB, M, a file
that needs only Init), the index of names and the owners by address. So E 20 GB between jumps, and E 26-30 GB of 39 with four files; a doubled table could go past the rest. *Change:* finding 9, and the measurement below as
the gate of slice 1. The ADR's own gate there (time a step at 1,000 and 40,000 slots) does not look at memory.

**5. HIGH. The system's memory killer takes the wrong process (R).** Linux ends the process with the most memory: the library process, not the file that grew. One bad file
then costs E 15 hours. *Change (D8):* each copy raises its own `oom_score_adj` and sets its own limits (`setrlimit`, memory and processor time) before
it runs anything. The processor limit also answers how a file is stopped: with ended children collected by the system, their number may be used again, and a `kill` from the parent could
hit a stranger.

**6. HIGH. One library check that throws ends the library process (R).** The failure table has refused, unsupported and out of fuel, but not a throw: it spends the
context (`lf-env-thrown`), the session is broken, every later step is invalid. "Memory is full" for one heavy constant also stops the whole run.
*Change:* at intervals the library process makes a copy that goes on in its place and waits itself; if the copy dies, the waiting one goes on from there and marks that constant "limit".
It needs no stored form and nothing new to trust. Test: a planted throw at constant k.

**7. MEDIUM. D11 is right only for slots at the end, and does not make a file's sets cheap (R).** Amendment 3's argument needs everything below the first new slot unchanged. A library slot added
to a set that already has later slots lies in the middle: the later ones' lookups must be asked again. `kss-set-grow` must refuse unless `first` is at or above the old set's
length; plant that fault. For the file: first the walk for *all* its declarations, then one set, then the missing constants, then its own (`library-needs` has this order). Added one at a
time, each new library constant asks up to 13,500 slots again (1 to 2 s each time).
And `pick-each` asks each slot of the session: 0.13 us x 800,000 = 0.1 s for each own declaration, E 9 s a file and 20 h in all, not in the table. A unit's set is not the last one plus a step
(`visible-now?`: only the units it rests on), so `kss-set-grow` does not serve it: the walk must give the list. Keep one last set for units with a twin and one for those without.

**8. MEDIUM. Twins may cost the 90% (D6; M by the K3 review: 100 names in two or more modules below `Order/Basic` alone).** The first slot often belongs to a module
that a later file does not import; then all that rests on it is checked again in that file. The plan sees this after 500 lines. *Change:* count it before slice 3, from the module files
alone (`mp-read`, `mp-twins`), for the ten files. If it is more than a few per cent, the library process keeps a slot for each twin.

**9. MEDIUM. Copies during a table's growth (R).** Our tables double (`slab-resize`; the hash table is filled anew). A copy made just below a limit doubles in *each* file process, E 1-2 GB
each for the expression table; a doubling in the library process leaves the old table to every copy still at work. *Change:* size the tables for the whole library first (`lf-term-table-room`; the
count is known, 106.1 million), and add "every table has room for a file" to D8.

**10. MEDIUM. Write protection needs its own memory (R).** region.fs takes its memory from the heap, where pages are shared with other blocks. It needs one large `mmap` area, filled in order and
protected as a whole. One area a file (E 26,000 module files) would come near Linux's usual limit of 65,530 areas; this machine allows 1,048,576 (M).

**11. LOW, text.** D1 lets the library process run "Lean's import code": it needs none (`mp-read` is ours); leave it out, then no Lean code runs there but the seeds' start. D7 reads the file's own built
module to plan the work: say that a wrong or missing one costs time only. "Not tried again: ends the same way" holds for fuel, not for memory. Module files not read yet can still be changed by a file's code: sound, as they
are checked for what they say, but the hashes must be taken from the bytes read, as D3 says.

## The questions, briefly

- **Which constant when.** The library process runs no code of the modules it loads. A file of Mathlib itself is handled if finding 1 is: its own built constants, and those of modules that import it, are not
  in the reach of its imports. By the ADR's text only "not named" keeps them out.
- **Set rules.** Axioms (from the slots), relaxed marks (no slot for an import) and unsafe or partial constants: enough. Visible names and the header's view: not enough, finding 1. All 8,624 files of Mathlib have the
  `module` header (M), so all verdicts come from the second check. The report's sentence "checked in this run, before the file" is true. Add to the summary: a file may rest on Lean's constant `foo` although our own `foo`, made
  from the source, was refused.
- **Process model.** Buffers, threads, seeds' file positions and children are thought of; missing are findings 5, 6 and 9. No process can be started from Lean code here (no such word in src/rt, R), and
  this machine forbids a child to write its parent's memory (`ptrace_scope` 1, M); neither is promised elsewhere.
- **Numbers.** The arithmetic is right: 3,783 s; 22 ms; 885, 867, 154, 114 h; 60% of the time in two files. Left out: finding 7's 20 h and the second copy (E 2-5 h). E 170 becomes E 175-195 h. The weakest assumption for *hours* is that ten
  files stand for all: after slice 3 a file's cost is Lean's code and the first check, known from ten files only. For *whether it works at all* it is the memory.
- **The one measurement to make first:** one process, slice 1's session, library constants one after another up to 100,000 and then as far as it goes: GB, ms a step and refusals at each 10,000. It shows at once whether 17 GB, 15-20 h and
  "a throw never happens" hold.

## Slices, as I would order them

1. `kss-set-grow` with finding 7's condition, the room (d55141e9 has it), **and that measurement**, as a command: the library checked in one session. Gate: GB and hours.
2. Copies *and* checked once, together, with the clean checking copy. Copies alone save 2% (885 to 867 h) and would be built twice. Count the twins before.
3. The first check's constants (slice 4), if still above 15%.

`elab PosLog.lean` is no longer a goal for slice 1: d55141e9 alone gives it (M: 3 declarations accepted, 44,049 imported constants, 4.5 million expressions, 1,285 processor seconds, 4.8 GB).

## Alternatives

- **Mathlib in order in one process, each file compared with its built module and that taken as checked:** no. It keeps verdicts in a process that ran file code, and Lean's state cannot be taken back.
- **Lower the 22 ms first:** worth doing beside it, not instead: at a tenth of the cost the second check would still be E 70 h, and the library's check gains from the same work.
- **Missed: a tree of copies.** If the whole library does not fit, the process that holds the common part makes a copy for each branch of Mathlib, which checks that branch's constants, serves its files and ends. Same
  words, no new trust, less memory, and the library's check runs on several processors. Name it as the way out instead of "stop and look".
- **Reuse overlooked:** `check --olean MODULE --jobs N` already checks a whole library from module files in parallel; `mp-read`, `mp-find-in`, `mp-home` (which module a constant is of), `mp-each-file` (the files to hash); `compare-with`.

## What I checked

- *By running:* finding 2 (`fd.lean`, Lean's Init only, status 0; a harness of mine held the pipe, as the ADR's parent is not built); `PosLog.lean` whole; the count of `module` headers; finding 4's probe (one run with memory; its first 3,000 steps and the jump are not in the slope). Copy and outputs: `/tmp/claude-1000/s/332615979086/scratchpad/adr25/`.
- *By reading:* all else. Finding 1 follows from the rules' text; I did not build the two modules.
- *Not checked:* `fork` itself, `mprotect`, the set and copy times of the ADR, how many constants rest on twins, Lean's own C++ or Lean sources behind ADR 0024, the slices' line counts.

## Second look: the revised ADR (7e3c19f9), 2026-12-22

By reading, and two small runs (`dump.py`, `eof.py` in the folder named above; Python, not Gforth).

**May slices 2 and 3 be built from this text? Slice 1 yes. Slice 2 after A to D below are in the text: they are changes of wording and of one mechanism, no new design. Slice 3 has nothing open of its own.**
Finding 1 is closed for library slots. The two copies are the right answer to findings 2 and 3; how the first hands over to the second is not yet specified.

## 1. Is finding 1 closed? For library slots yes; one sentence is missing for the file's own names

I tried these against D3 and D6 (R):
- *A's `n` under B's `X`*, also two levels deep: refused. The wrong slot is in the walk, and its name gives another object in the file.
- *A name that only the kernel asks for* (`Nat.gcd` and the like, which no text names): its lookup is recorded, so it is in the walk and compared.
- *A lookup that found nothing* when the library checked it: rule (iv) asks it below the slot, with the same answer. The slot was checked without it: right.
- *Block members, a wrong owner, the base:* the slot's name gives another object: not known. A false owner fails on the safe side.
- *An exported object in place of the private one:* another address, refused; R6 is tied to the object seen.

**A. HIGH: a case that still passes D3's letter.** D3 speaks of library and base slots. An elaborating copy hands over a declaration of its own `def X := 2` and `theorem foo : X = 2`, where the file's imports have `X := 1`. In the units `X` means the file's
own, so the library's `X` is not in the set, no rule is broken, and both are accepted. Today Lean's own environment refuses the second `X` before that; the checking copy has only the units. *Add to D3:* a unit may not declare a name that any module among the file's imports has, but for ADR 0024 R7's
equal theorem, asked in the checking copy over *all* those modules (today's index holds only the modules read so far). With a test and a planted fault.

*Two texts disagree (MEDIUM).* D6 says the first twin serves every file that imports its module; D3 wants the object that R4 gives, and `mp-find` gives the *later* twin. As D3 stands it is safe, but a file that imports both finds the first unknown, and all that rests on it is checked again.
*Say:* the slot's owner is one of the constants of that name among the file's imports, and all of them are one theorem by R7. If two differ, none is known. In D5's check in the copy, names also go by module, as in D6, not only "in the library process".

## 2. The hand-over and who can reach whom

**B. HIGH: the units have no channel, no end and no reader for half of what is asked of them (R).**
- *Channel and end.* The text gives the record a form and an end mark, the units none. A copy that dies half way must not leave a shorter file that is "accepted". Same form as the record: length, count, end mark, exactly one; a largest size, as the library process holds them in memory. Not a file on disk, which another file's code could change.
- *More than declarations.* `elab`'s status also rests on Lean's error messages, the first check's refusals and the end audit (constants put into the map without the kernel). They must be handed over, and are what the file's process says.
- *The reader.* `compare-with`, `same-theorem?` and `agrees?` take ConstantInfo *objects*. The checking copy has export *lines*, and nothing in src makes objects from them (there is no region writer either). So "compares with the built module" is not reuse and not in the 560 lines. *Proposal (R, not tried):*
  the session's stage gives equal expressions one number, binder names included (terms.fs, stage.fs). So write the built module's constant with `bx-cinfo` into the same stage, take it back afterwards, and compare the numbers; the same for a twin's type. Comparing the written bytes does not work: the writer
  numbers by pointer, and Lean's module files share more than a fresh file does. What the lines leave out (metadata, a `let`'s nondep flag; export.fs) can no longer be compared: the full `--compare` can still run in the elaborating copy, as a statement of that copy.
- *The source and its header:* read once by the library process before the first copy; a file's code can change its own source on disk. Lean's header parser runs in the checking copy, not in the library process.

**C. Use `prctl(PR_SET_DUMPABLE, 0)` in the library process, before anything else; then the sockets can go (M).** Copies inherit it. Same user, no privileges, `ptrace_scope` 1:

| From one file's process | as now | with dumpable 0 |
|---|---|---|
| open another process's pipe, `/proc/PID/fd/N` | **allowed** | refused |
| `/proc/PID/mem` of the library process or a sibling | refused (by `ptrace_scope`) | refused |
| `pidfd_getfd`, which also takes a *socket* | refused (by `ptrace_scope`) | refused |
| its own `/proc/self/mem` | **allowed** | refused |
| send a signal | allowed | allowed |

It is one call, made as `prlimit` is, and by Linux's rules does not depend on `ptrace_scope` (I could test only with 1). It replaces the loopback sockets, whose listening end any local program could reach first, and the refusal to start at `ptrace_scope` 0. A plain pipe is then enough. Order: a copy could not raise its `oom_score_adj` either (M: refused). So each copy sets dumpable 1,
raises the score, sets 0 again, before it runs any code of the file. Test that from Gforth first.

*What is left, for a hostile file only:* machine code made by unsafe memory writes can send signals, change another process's limits, write any file of the user (our source, the seeds, Gforth, the shell's start files) and leave a process behind that writes to the terminal. Signals and limits only stop things, on one condition: Gforth turns some signals into a throw,
so a signal's throw in the library process must end that process and never be caught as one check's result. The files on disk cannot be defended from the same user. Lean has the same exposure. The answer is another account or a container, said in the documentation; no user namespace in our code.

| Part | Careless or odd file | Hostile file | Worth it? |
|---|---|---|---|
| two copies, results only from the clean one | yes | yes | yes, the main point |
| closing the other channels; one complete record | yes | yes | yes |
| limits, `oom_score_adj` | yes | - | yes |
| dumpable 0 | rarely | most of what needs no machine code | yes, one call |
| hashes of module files, seeds and source | yes (a build beside the run) | partly | yes |
| loopback sockets, the `ptrace_scope` refusal | no | covered by dumpable 0 | no |

## 3. The waiting copy, the limits, `--final`

**D. HIGH: the waiting copy and channels made beforehand do not go together (M).** D9 opens the channels "once for each place, before any file's code runs", so the waiting copy holds them too. While any process holds the writing end, the reader never sees the end: in `eof.py` a copy died without a record and the parent noticed nothing. "No record means died" would wait for ever. After a change-over, copies started by
the dead process may still write into a place that has been given to another file. *Change:* a new pipe for each copy, made just before it; the waiting copy closes all; each record names the run, the file and a serial number.
Also to say: (a) how the waiting copy learns *which* constant was being checked: its number sent before each check and read at once, else the pipe fills; (b) the older waiting copy ends when a newer one stands, by a byte on its pipe, else they pile up with their old pages; (c) memory: what the
library writes after the copy exists twice, and a hash table is written all over, so E 1-2 GB more: count it in slice 1's 28 GB.

*Limits (MEDIUM).* A processor limit does not end a file that sleeps or waits: set a wall-clock `alarm` in the copy too. The hard limit must be above the soft one, as Gforth may handle the soft one's signal. The address-space limit counts the 20 GB that are inherited: set it to the size at the copy plus the allowance.

*`--final` refusing `--resume`:* right, keep it. The price is a run of about two days that a restart of the machine throws away. The way out needs no code: several final runs over separate parts of the list, each with its own complete report; the sum names the runs. Say so.

## 4. Today's `elab` in one process

Not said. I searched ELAB.md, BRIDGE.md and COMMAND_LINE.md on tr-s4-adr, and ELAB.md also on `main` and `time-limits`. ELAB.md line 6 says that the front end "is not trusted; LeanForth's kernel decides", which a reader will take to cover this. Proposed, after that sentence in ELAB.md, and in BRIDGE.md where the trust boundary is described:

> **The file's own code runs in the same process as the kernel.** A Lean file can run code while it is elaborated (`#eval`, macros, `initialize`). Code that sets out to do so can write into this process's memory, LeanForth's kernel included, and then what `elab` prints means nothing. Pinned Lean has the same
> weakness. So `elab` guards against mistakes, in the file, in Lean's code and in ours, not against a file written to deceive it. For a file you do not trust, build it with Lean in a separate account or container, and check the module file it leaves with `bin/leanforth check --olean`, which runs none of the file's code; read the statements and axioms it reports.

`check --olean` is our counterpart of lean4checker. Dumpable 0 in today's `elab` would close the way through `/proc/self/mem` at once, for one call; unsafe memory writes stay.

## Not checked

`prctl` called from Gforth, the behaviour at `ptrace_scope` 0, Gforth's handling of each signal, the comparison by the stage's numbers, the line counts, the hours.
