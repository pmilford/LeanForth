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
