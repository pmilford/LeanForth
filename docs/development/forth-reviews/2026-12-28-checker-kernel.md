# Kernel review of ADR 0033 (branch tr-checker, 7276bd1cc..dc44f0f53)

2026-12-28, Opus 5.6, high effort. Read-only; own clones, now deleted. Tools and outputs: `kernel-0033-evidence/` beside this file. This is an AI review; the owner's approval of the kernel gate is still needed. The Forth style is the second reviewer's.

Range reviewed: `7276bd1cc..dc44f0f53`. Findings: 0 high, 1 medium, 5 low.

## Verdicts

- **A and B: GO, with M1 added before the merge** (one test and one planted fault; no change to the code).
- **C: GO.**

I found no input for which a verdict differs from pinned Lean's or from the base's.

## Findings

**M1 (medium, a missing test; the code is right). Nothing tests `lf-lmk-sync` in the new `lf-lsubst-more`** (`src/kernel/level-substitute.fs:266`).
The facts `level-make.fs` keeps for each level (its class, "never zero") are kept by the level's place in the store. After a rollback another level can take that place. `lf-lmk-sync` is what drops the old facts. I took the call out: `mixed-level-substitute.fs` and `level-substitute.fs` still pass, and no planted fault names it. Without it a substitution builds a wrong level: `max` where Lean makes `imax`. That could make a false statement pass.
Reproduction: `zz-sync.fs`. With the call it prints `3 -1` (imax, right); without it `2 0` (max).
Repair: put the case of `zz-sync.fs` into `tests/core/mixed-level-substitute.fs`, and a fault `tc-lsubst-no-sync` into `tr-checker.toml`. I ran only those two test files against it; a larger suite may notice, but no fault says so.

**L1 (low, fails closed). The recovery words do not know the new walker.** `lf-mls-builder` is a frames record, so a THROW out of the walk leaves it busy, and every later level substitution in that context answers *invalid*. `lf-mixed-rebuild-reset` (`src/kernel/mixed-beta.fs:112`) resets the four older passes and not this one; the base had no such state here. Reproduction: `zz-busy.fs` prints `0 1 1` (ok, invalid, still invalid after the reset). In a check it does no harm: a context whose check threw is spent (`env-publish.fs`, `lf-env-thrown`). Repair: `lf-mls-builder frame-reset  lf-mls-memo lf-rmemo-empty` in a recovery word, and a row in the test of "records in use".

**L2 (low, text). D3's "at worst 1.13 times" is what `Init` showed, not a bound.** `S.lean`, a constant whose type is a chain of 400 closed domains before one `Sort u`, used at 39 levels, takes 101,955 steps against 88,439: 1.153 times. The cause is the one the ADR names (a closed part now costs its visit). So 1,130,000,000 would not give *every* check the work of before. The recommendation stands: the dearest theorem of Mathlib is reported at 226 million of 1,000 million. Repair: say "measured on Init".

**L3 (low, text). Which refusal comes first can change.** A term with both a parameter outside the formals and a level that rule K6 cannot decide was *invalid* and can now be *unknown* (seen once in 10,500 random calls, `rnd.fs` seed 21). Neither is an acceptance, and a declaration with an undeclared parameter was refused in all my comparisons with Lean. Repair: one sentence in the ADR beside "Every parameter is checked before the first new node is made".

**L4 (low, comment).** `src/kernel/mixed-level-substitute.fs:146-156` still names `lf-mls-image@`, which is gone, and says that the graph audit checked the closed parts before. Since A only the audit of a signature does that.

**L5 (low, test gap).** With `lf-mls-closed?` always false, `mixed-level-substitute.fs` still passes: no row there shows that a part without a parameter comes back for one visit, or that a literal under such a part is not refused. With `lf-open-within?` made strict (`<`), `mixed-instantiate.fs` still passes; there only the count of steps is wrong. One row each.

## The questions

**Memo keys (B).** Complete. Term and offset are in the key. Substitution and mode are fixed within one call, and the call's number is in the key; a scope call carries the innermost free variable's identity. The packed cell cannot run over: 20 bits of offset, larger ones not kept; larger stamps are taken as 0; numbers that run out empty the table. Unstamped entries are by place, which is right, since no node goes while a call runs; stamped ones are by identity and are asked again. A second call inside a running one is refused.

**Levels (A).** As Lean's `instantiate`: a part without a parameter comes back; `succ` raw; `max` and `imax` through `mk_max` and `mk_imax`; unchanged children keep the node, and where Lean's answer would depend on sharing the answer stays *unknown* (K6). Duplicate, missing and unknown parameters are refused; Lean leaves an unknown one in place, but refuses the declaration.

**The parts no longer checked (A).** They come from the environment and were checked when taken in. The bit that says "no parameter" was already trusted for this skip before the change.

**The kept answer (C).** It is the same answer the memo gave, under the same conditions. It needs the node's identity, which is never used twice, and one above the floor, which is set wherever the memo is emptied. A rollback, a place used again, a new job and another context each fail one of the two. In the kernel the local context loses entries only together with their nodes or when a job starts.

**Bound variables and values.** `lf-instantiate` and its kin do not lift what they put in. That is their old contract (closed values) and did not change; `lf-mixed-instantiate` lifts, and was compared.

**Verdict version.** Right: A moves steps. Snapshots of version 9 and 10 are read with 0 results carried and all checked again (6 of 6, 107 of 107); version 8 is refused; 11 is taken.

**The changed unit tests.** The reasons given are true. New nodes are numbered depth first; the old table's insides are gone; the step counts match the walk counted by hand (13 to 6, 467 to 488 left). The question that fell away (no identity spent before an unknown parameter is refused) is covered by the contract, and the row now asks that every store has its count back.

## What I ran

- **Old against new against a model.** `rnd.fs` makes random terms (shared, open, with free variables, variables too far out for a data word, levels of 7 parameters) and runs all four modes, `lf-mixed-instantiate`, the shift and the level substitution. `ref.py` works out Lean's answer from `instantiate.cpp`, `abstract.cpp` and `level.cpp` on its own. 1,800 calls in each of eight settings (plenty; little fuel; refused heap requests; nearly full stores; sharing on and off) and 10,500 more with plenty. Every result given is the model's, in both trees; the one difference in outcome is L3; every refusal gave the stores their counts back. With plenty, the steps of B are the same in every call, and those of A never more.
- **Steps on three hosts**: `gforth-fast`, `gforth`, 0.7.3: six runs of 300 calls, the same output byte for byte.
- **Against pinned Lean 4.35.0**: `K.lean`, 805 declarations given to the kernel through `addDeclCore` (470 taken, 335 refused by Lean): up to 30 parameters, twice the same, one missing, too few levels, `imax` and `max` at random levels, beta and let against a normal form worked out without Lean's `instantiate`, loose and free variables, a term of 2^40 paths. New, base and Lean agree on all 805; the reports of new and base are the same but for the time (90.7 s and 112.0 s, one run each on a busy machine), with 7,233 imported constants checked.
- **C against a full walk**: a copy that walks the term again at every answer taken from beside a node. Seven exports, 895,228 answers; 890,175 walked to the end, 5,053 cut at 3,000 nodes; no dead variable. The walk does find one when the floor is taken out (the case of `check-declaration.fs`).
- **Eleven faults of my own**: eight caught by the test files I ran, three not (M1, and the two of L5).
- `scripts/check-duplicates.py`: nothing new.

## Not run

The tier, the coverage runs, the author's 980 exports and all of `Init` (recorded by the author, not repeated); any Mathlib file; 32-bit hosts; several workers at once; a real THROW inside the walk (L1 sets the state by hand); more than 2^20 stamped entries or 2^20 binders in one term; `forth-metrics.py` and the style questions.

## Answered

By the author, 2026-12-28, in 61ec60001 and the commit after it, which no reviewer has seen. (The reviewer's evidence folder is a private working folder, not in the repository.)

- **M1** taken: the case, in the form of the Forth review, in `tests/core/mixed-level-substitute.fs`; fault `tc-lsubst-no-sync`.
- **L1** taken: `lf-mls-reset` beside the walk's set-up. `lf-mixed-rebuild-reset` names it and does not call it: `mixed-beta.fs` does not load the level substitution. The test throws inside the walk. Fault `tc-mls-reset-busy`.
- **L2**, **L3** taken in ADR 0033 (D3 with the 1.153 of the reviewer's declaration; the third row of A's table). The limits stay.
- **L4** taken.
- **L5** taken: a closed part and a literal in `mixed-level-substitute.fs`, a closed part in `mixed-instantiate.fs`; faults `tc-mls-closed-walked`, `tc-open-closed-walked`.
