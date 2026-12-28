# ADR 0033: the same kernel steps, made cheaper

Approval status: proposed 2026-12-28. Gate: kernel. Built on branch `tr-checker`, not merged. Parts A and B change no answer; part C drops a repeated question and needs the owner's yes, so it is a commit of its own.

## For the owner, in plain words

**What was found.** Our checker takes the same way as Lean's kernel: the numbers of terms typed, comparisons and unfoldings are within about 15 % of each other. Each step of ours costs far more. For the own declarations of two files, our work was 16 and 18 times Lean's, counted in processor instructions (`gforth-fast` 1.0.0, 2026-12-28).

**What changes.** Two chores are done in one walk where we needed several:

- **A. Putting a constant's universe levels in** (`List.{u}` becomes `List.{0}`). We walked the term three times: to check it, to list its nodes, and to build the new one, with a sort and a search between. Now one walk does it.
- **B. Putting terms in for bound variables.** The walk stays; the table that remembers what it has done already becomes a plain one.
- **C. A repeated safety question** (its own section, its own commit).

**What you can still rely on.** Every rule of the kernel stays. Nothing is accepted that was not accepted before, and nothing new is trusted.

**What you will notice.** Checks are faster, and the *number of steps* reported for a check is smaller, since the walks that are gone are no longer counted.

## Decisions proposed

- **D1 What a step is.** One step is one visit of a node of a term or of a universe level by a walk of the checker. A node that a walk meets again costs its visit, not its parts. This was always the rule; A has fewer walks, so it has fewer visits. B counts exactly as before.
- **D2 The count depends on the input only.** Tables that remember results must be exact: they never lose an entry because two nodes fall on one place. So the count is the same on every host, in every run and for any number of processes, and a term that shares its parts many times cannot make a walk explode. The faster trial had a table that could lose entries, and counted nothing; it was not taken.
- **D3 The step limit.** It is set from the counted old and new steps of the same checks (Evidence), so that a check may do as much work as before.
- **D3a Saved results.** The number of steps is stored with saved results, so A raises the verdict version by one: snapshots and kept results written before it are refused as old and must be written again. B and C do not raise it.
- **D4 Depth.** The walks keep their stack on the heap (`src/kernel/open-walk.fs`), not on Forth's return stack, as the trial did. A deep term is bounded by memory only; a heap that refuses gives *full*, never a fault.
- **D5 Refusals.** All of today's stay: a level outside the context, an unknown parameter, a stale term or reference, a replacement that is not in scope (an unused one too), a full store, a spent serial, no steps left.

## A: what is no longer asked, and where it is answered

| Before | Now |
|---|---|
| The whole term is checked before the walk (`lf-cterm-check`) | The walk checks each node it visits: its shape, that a constant and a `Sort` are not stale, that a level's parameters are in the context |
| Parts of the term without a universe parameter are checked too | They are not visited. They come back unchanged, as in Lean (`instantiate.cpp`, `has_param_univ`). They were checked when the declaration was taken in, and whatever uses the result reads them through the same checks as before |
| Every parameter is checked before the first new node is made | It is checked when it is met. A refusal gives back what was made: the stores hold what they held. Only identities may have been spent, which the contract allowed already |
| Each level is checked and rebuilt each time it occurs | Once for each call |
| The replacements are checked at every call | Unchanged |

## Evidence

Written when the code stands: counts for six files, steps before and after, the comparisons with Lean.

## Not taken

- **The walk on Forth's return stack.** Its gain over the heap's stack is small beside the risk (D4).
- **A direct-mapped table** (D2).
