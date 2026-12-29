# ADR 0033: the same kernel steps, made cheaper

Approval status: accepted 2026-12-28, gate: kernel, [OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md) section "Library facts passed directly, checks on several processors, cheaper checker steps and new spellings (2026-12-28)": the merge of parts A, B and C, once the full tests of the batch are clean. Built on branch `tr-checker`. No part changes an answer, and no part drops a question without an answer elsewhere; each part is a commit of its own, C the last, so that it can be left out.

## For the owner, in plain words

**What was found.** Our checker takes the same way as Lean's kernel: the numbers of terms typed, comparisons and unfoldings are within about 15 % of each other. Each step of ours costs far more. For the own declarations of two files, our work was 16 and 18 times Lean's, counted in processor instructions (`gforth-fast` 1.0.0, 2026-12-28).

**What changes.** Two chores are done in one walk where we needed several:

- **A. Putting a constant's universe levels in** (`List.{u}` becomes `List.{0}`). We walked the term three times: to check it, to list its nodes, and to build the new one, with a sort and a search between. Now one walk does it.
- **B. Putting terms in for bound variables.** The walk stays; the table that remembers what it has done already becomes a plain one.
- **C. A safety question asked very often** ("is every free variable in this term still alive?"). It is still asked every time. Its answer now lies beside the term, where we looked it up in a table before.

**What you can still rely on.** Every rule of the kernel stays. Nothing is accepted that was not accepted before, and nothing new is trusted.

**What you will notice.** Checks are faster, and the *number of steps* reported for a check is smaller, since the walks that are gone are no longer counted.

## Decisions proposed

- **D1 What a step is.** One step is one visit of a node of a term or of a universe level by a walk of the checker. A node that a walk meets again costs its visit, not its parts. This was always the rule; A has fewer walks, so it has fewer visits. B counts exactly as before.
- **D2 The count depends on the input only.** Tables that remember results must be exact: they never lose an entry because two nodes fall on one place. So the count is the same on every host, in every run and for any number of processes, and a term that shares its parts many times cannot make a walk explode. The faster trial had a table that could lose entries, and counted nothing; it was not taken.
- **D3 The step limit stays the same number.** The same checks take 7 % fewer steps in sum over all of `Init`, for a single declaration there between 0.08 and 1.13 times as many as before (Evidence). That is what `Init` showed, not a bound: the kernel review made a declaration by hand that takes 1.153 times (a type of 400 closed parts in a row, used at 39 levels; each closed part now costs its one visit). The limit that gives an average check exactly the work of before would be 930,000,000 in place of 1,000,000,000 in `elab`, and 93,000,000 in place of 100,000,000 in `check`; one that gives every check of `Init` at least the work of before would be 1,130,000,000 and 113,000,000. Neither is worth a new number: the dearest theorem of Mathlib needed 226 million steps, and a smaller limit could only refuse something that passes today. For the same reason `elab` keeps 5 steps for one heartbeat of Lean's `maxHeartbeats` (`src/bridge/add-decl.fs`; 1.82 were needed at most).
- **D3a Saved results.** The number of steps is stored in a snapshot, so A raises the verdict version from 10 to 11: a snapshot of version 9 or 10 is still read, and every declaration in it is checked again; an older one is refused. B and C change no step and do not raise it.
- **D4 Depth.** The walks keep their stack on the heap (`src/kernel/open-walk.fs`), not on Forth's return stack, as the trial did. A deep term is bounded by memory only; a heap that refuses gives *full*, never a fault.
- **D5 Refusals.** All of today's stay: a level outside the context, an unknown parameter, a stale term or reference, a replacement that is not in scope (an unused one too), a full store, a spent serial, no steps left.

## A: what is no longer asked, and where it is answered

| Before | Now |
|---|---|
| The whole term is checked before the walk (`lf-cterm-check`) | The walk checks each node it visits: its shape, that a constant and a `Sort` are not stale, that a level's parameters are in the context |
| Parts of the term without a universe parameter are checked too | They are not visited. They come back unchanged, as in Lean (`instantiate.cpp`, `has_param_univ`). They were checked when the declaration was taken in, and whatever uses the result reads them through the same checks as before |
| Every parameter is checked before the first new node is made | It is checked when it is met. A refusal gives back what was made: the stores hold what they held. Only identities may have been spent, which the contract allowed already. A term with two reasons to be refused, an unknown parameter and a level the checker cannot decide, may now report the second (*unknown*) where it reported the first (*invalid*); neither is an acceptance |
| Each level is checked and rebuilt each time it occurs | Once for each call |
| The replacements are checked at every call | Unchanged |

One more count can go up: a part without a universe parameter now costs its one visit where the walk meets it. That is why a few checks report more steps than before.

## C: the question about dead variables

**What is asked.** While the checker works below a binder (`fun x => ...`) it makes a *free variable* for `x`. When that work is over, the variable is dead, and a term that still names it is garbage. Results are remembered by term. Before a remembered result is used, the checker asks: is every free variable in this term alive? A dead one means: do not use what was remembered; walk the term, which refuses the dead variable.

**What it has caught.** In everything written down since the check was built (ADR 0014, the reviews, the logs of runs) nothing but faults that we planted to test it, such as `s4-fvmemo-children-live`. It guards against a mistake in our own code, not against a wrong file.

**What the trial did, and what is built.** The trial asked this only where a check begins. That gains more, but a dead variable would no longer be met at each use. What is built keeps the question at every use and makes the answer cheap: when a term has once been found alive, its own number is written into a cell beside it. The next question is one comparison. The note counts only for terms made since the tables were last emptied, which happens when a job starts; numbers of terms are never used twice, so a note cannot pass to another term. A term found dead, or an older one, is looked up as before.

**Cost.** One more cell (8 bytes) for each term of the working store. These bytes, as those of the other columns, are not in the memory limit's count; the table entries that are gone were (one small check: 1,744 to 1,616 bytes).

**The second check, before two terms are compared** (`lf-mcompare-audits`), stays as it is. It was 1 % of the heavy file.

## Evidence

All with `gforth-fast` 1.0.0 on one machine, 2026-12-28, against `7276bd1cc`.

**Answers.** (`check --json`, whole reports compared but for the times)

| What was checked | B | A | A and C |
|---|---|---|---|
| 980 export files: every one under `tests/` (the ones pinned from Lean, mutated and wrong proofs) and the arena's good and bad files; 28,130 declarations, 2,548 of them rejected | every report the same, step counts too | every verdict and exit code the same; steps move; in 4 files the place where a failed check ran out, or a term's number in a message | as A, step counts too |
| all of `Init`, 59,349 declarations | not run | not run alone | every one accepted, as before; every field the same but the steps |

**Steps.** `Init`: 627,894,088 before, 586,226,281 now (-6.6 %); 56,250 declarations fewer, 44 more. The dearest change up is `Lean.Grind.Field.IsOrdered.inv_nonpos_iff`, 19,529 to 22,009.

**Time.** All of `Init`, three workers, machine in use (load 8 to 11): 565 s of processor time before, 433 s now.

**Whole runs of `elab`** (one file each, imported proofs believed with `--trust-imports`; `New5`, a file without a `module` header, checks everything it uses). Billions of processor instructions; the reports are the same byte for byte:

| File | Before | B | B and A | all three | gain |
|---|---|---|---|---|---|
| `CategoryTheory/Core` | 135.7 | 133.0 | 127.4 | 125.5 | 7.6 % |
| `New5` (one large theorem over 3,983 imported constants) | 161.9 | 154.4 | | 142.6 | 12.0 % |
| `NumberField/Ideal/KummerDedekind` | 396.4 | 378.5 | 332.9 | 319.5 | 19.4 % |
| `Convex/Radon` | 159.1 | 156.5 | | 149.6 | 6.0 % |
| `BigOperators/Group/List` | 94.8 | 94.3 | | 93.2 | 1.7 % |
| `Discrete/SumsProducts` | 112.7 | 111.1 | | 107.3 | 4.8 % |

In seconds (three runs each in turn, the middle one, other work on the machine): `New5`, everything checked, 20.7 to 17.5; `Core`, imported proofs believed, 17.2 to 16.3.

What `elab` does besides the kernel's checks did not change; that is most of a run, so a whole run gains less than the kernel does.

**The unit tests.** Of the seven that failed on the trial, five pass as they were (`iota`, `mixed-compare`, `env-signature`, `failure-paths`, `generated-recursor`): the refusals and the step counts that the trial left out are there. `mixed-level-substitute` asked for the old numbers of new nodes, which are now made depth first; `mixed-instantiate` looked inside the old table. Six more have a new figure or a new inside, each with the reason beside it: step counts (`mixed-infer`, `mixed-definition-probe`, `mixed-signature-probe`, `walker-interface`), the lists and the sorter that are gone (`mixed-level-substitute-crowded`), a count of bytes (`check-declaration`). One question fell away with its subject: that no identity is spent before a parameter outside the formals is refused (A, third row).

## Not taken

- **The walk on Forth's return stack.** Its gain over the heap's stack is small beside the risk (D4).
- **A direct-mapped table** (D2).
- **Asking about dead variables only at the start of a check** (C, above).
- **An index of names built later, a list of visible constants that grows, scratch terms taken out in one go.** By samples of two files they are 0.5 to 1.5 %, 0.7 to 1.3 % and about 1 % of a run. The index is already made at the first declaration that needs it, and a part of it would not see that two modules name one constant differently (ADR 0025). The list asks of each constant whether the environment still has this very one; leaving that out is a question of trust, not of speed.
