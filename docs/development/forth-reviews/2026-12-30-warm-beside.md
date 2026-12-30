# Review of tr-warm-3: the run alone beside the quick one

Range reviewed: `7a2f08ffa..8c41abfa4`. Findings: 0 high, 1 medium, 4 low (one of them on the design of Amendment 1).
**GO WITH CHANGES**: W1 before the merge, since a right text gets another answer than without `--jobs 2`. No way was found to a wrong `accepted`.
Reviewer: independent reviewer (AI, Opus 5.6), for Forth and for trust. An AI review does not replace the owner's approval.

## Findings

**W1, medium. With `--jobs 2` a right text that prints much is answered `limit`** (`src/cli/warm-attempt.fs`, `alone-begun`, `way-answered`).
While the first waiting process waits for the quick answer, nobody reads what the run beside prints. A pipe holds 64 KB; then that run stands still, and its time by the clock goes on.
Tried: `after` a kept text, 300 KB printed, then 5 s of sleep and a theorem, `"seconds":9`. `--jobs 1`: `accepted` after 11.7 s. `--jobs 2`: `limit`, `judged` `alone`, after 9.1 s; both runs alone take 6 s.
WARM.md says "The answers are the same but for `ms`"; the comment above `alone-begun` knows of the waiting, not of the clock. No verdict is wrong, but Lean's own messages go the same way, so a long text with many of them is enough.
Repair, tried on my copy (the same text is then `accepted` after 6.8 s): `lib/helper.fs` gets a word that is done at each look while it waits, and this process reads the other pipe in it.

    \ helper.fs: field hp-while, `noop` from helper-init, executed first in hp-looked
    : helper-while! ( xt helper -- )  hp-while ! ;
    \ warm-attempt.fs, set in chain-made
    : beside-read ( -- )  wa wa-serves @ if wa wa-copies copies-heard then ;

A look comes every 200 ms at the latest and reads one piece of at most 64 KB, so a real flood still goes slowly; say so, or read until nothing is there. With a test (a text of more than 64 KB that waits) and a fault.

**W2, low. That the run beside has limits of its own is not tested.** Planted: `alone-begun` without `wa wa-seconds @ copy-limits`. `tests/cli/elab.fs` passes.
The existing tests of a limit meet it in the quick run. It holds now: texts that loop, sleep or flood only in the run alone end with `limit` at 4.1 s of 4. Repair: a text that loops only where `left-behind` is off, with `two{`, and the fault.

**W3, low. Nothing ties the answer of the run beside to its text but the order of the questions** (`alone-told`).
Planted: `question-answered` without `alone-stopped`. The tests pass, since the clean process always asks for the copy that it had begun, or the chain is ended. I found no way to break that order.
But this copy's answer can be `accepted`. If a later change lets one stay, `copy-start` finds no room, is dropped in silence, and the old text's answer is told for the new one.
Repair: the clean process gives each question its number (`wm-attempts`), `alone-begun` gives it to `copy-start` as the item, and `alone-told` compares `copy-item` with the number asked for. Or record the line as "unreachable:" with this reason.

**W4, low. A test hangs on the load of the machine** (`tests/cli/elab-warm-runs.fs`, `WAITS` with `1099 2100 within`): two runs of 1.1 s each, checked to take less than 2.1 s in all. It passed here at load 10. Repair: compare with the same text at `--jobs 1`, or give the text a longer wait.

**W5, low, Amendment 1 (design only).** The split is sound: K runs no Lean code, takes names only, and each name selects a constant of the files that P0 read. Four things to settle in the text before the owner is asked:
- K's own kernel refuses a library constant, or meets something unsupported: K drops that and C does it itself, so that the attempt's answer says it as today. Now only "any throw" is named.
- How the names come: C is clean, but its message to P0 has no place for them today. Say that they come from C's session, not from the units handed over.
- What K checks: does it go into the store of kept proofs, and through whom? If so, that is a new writer, and it belongs in the gate's question.
- The tests name a dead K. Add one that is stopped (signal STOP): it neither answers nor ends.
"The answer must say so" with a third count is right and should stay a condition.

## The trust questions

- **Can an attempt's code reach the process that answers?** Not in what I ran. The run beside and the quick one, both alive at once, have only standard input, their output, the message pipe and Gforth's event pipe; no pipe of one is in the other (read from `/proc/self/fdinfo` in both). `/proc/PID/fd` of all waiting processes was refused to me too.
- **The next attempt?** An attempt that wrote 50 forged answers into every descriptor of its own was answered `limit`, was not kept, and the next three texts, one of them false, had their own right answers.
- **What is kept in memory?** The run beside is a copy of the process that ran no attempt's code. The clean process and that one read an attempt's answer as bytes only. What an attempt writes to the disk reaches the run beside, as WARM.md says; now also from the quick run of the same text at the same time, which is said too.
- **Can an answer belong to another attempt?** 101 mixed attempts at `--jobs 2` (right, wrong, over a limit, flooding, exiting, on an axiom; with and without `after`, `keep`, `quick`): each answer had its own `id`, the sum of its own text and its own theorem, and the expected status. Three processes at the end, as at the beginning. See W3.
- **Is `accepted` said only of the text alone?** Yes. `answer-code` still decides, and each `accepted` was `judged` `alone`. A text that looped only in the quick run was `limit` `after`; one that ended itself there only was `accepted` `alone`.
- **Said too strongly?** Only the sentence of W1. That an accepted attempt takes about as long as without `after` holds: 5.6 s against 10.8 s for a text that sleeps 5 s.

## Forth style and reuse
`forth-metrics.py` on warm.fs and warm-attempt.fs: no word longer than five lines, none without a stack comment, no plain VARIABLE; new fields in the records `wm` and `wa` only. The ratchet holds.
`question!` in place of a word with ten arguments is a gain. `way-answered` tells the answer on and says whether it met an error: its comment names the second only.
Reuse: searched `src/lib/{helper,copies}.fs`, `src/cli/`. The run beside is made with `copies.fs` as every attempt; no general word is written again. `check-duplicates.py`: none new or grown. `check-lib-callers.py`, `check-layers.py`: clean.

## Run and not run
- Run on a private clone, Gforth 1.0.2 (gforth-fast, machine code on), one process at a time, imports of `Init` only: six sessions with about 135 attempts, among them endless loops and floods, exits, `spawn` (unsupported), a task that goes on, writes into its own descriptors, 150 theorems.
- `tests/cli/elab.fs`: passes. Seven faults: two of the author's, both caught; five of mine, none caught: W2, W3, and three that change only the way to the same answer (the run is asked for though none was begun; it goes on after the chain was lost, twice).
- All planted faults have their text exactly once.
- A process of the user that sends signals to the run beside was not tried live; `tests/cli/elab-warm-runs.fs` has it (`FELLS`, `STRIKES`).
- Not run: the tier, `make cover-changed`, `tests/elab/elab_warm.py`, imports of Mathlib, Gforth 0.7.3, memory under load.

## Answers (2026-12-30, on the branch, plan 9.4.9zzzb)
- **W1 repaired.** `helper-while!` (`src/lib/helper.fs`): a word that is done at each look while an answer is waited for, and says after how many milliseconds at most it is to be done again. The first waiting process reads the run beside with it every 10 ms, not every 200, so a flood is read at some megabytes a second.
  Tests: `FLOODS` in `tests/cli/elab-warm-runs.fs` (the quick run waits for a file that the run alone makes only after 70,000 letters, more than the 65,536 of a pipe), 300,000 letters under Lean's own code in `tests/elab/elab_warm.py`, part `beside`, and `tests/lib/helper.fs`. Faults `alone-unread`, `helper-while-undone`, `helper-while-seldom`.
- **W2 tested:** `SPINS`, a text that loops only in the run alone, is answered `limit` without the waiting process being lost. Fault `alone-unlimited`, the reviewer's.
- **W3 taken:** each question has the attempt's number, the copy has it as its item, and `alone-told` tells only the answer of the same number; else the text is run alone then. Test: a copy with another number. Fault `alone-of-another`.
- **W4 repaired:** no time is compared any more. `MEETS`: each of the two runs waits for a file that the other makes, and the text passes only when both were there at once. The two neighbours with the same weakness: the time of the attempt after a quick run is now compared without the work itself (`all` less `elaborate` less `check`); and the bound that had been lowered from 1000 to 300 ms is gone: the text first does work of 200 ms of processor time and then loops, and those 200 must be in its answer.
- `alone-answer-lost` was caught by a time before; now by a text that passes only the first time it is run alone (`TWICE`).
- **W5 settled in Amendment 1:** what K does when its kernel says no; that the names come from C's session, by a new part of C's message; that K writes nothing into the store of kept proofs; a K that is stopped and does not end. The third count is a condition. It stays a proposal.
