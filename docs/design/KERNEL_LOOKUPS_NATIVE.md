# The kernel's table look-ups, now that the checker is machine code

Design of 29 December 2026; steps 1 and 4 are built on branch `tr-lookups` ([below](#what-steps-1-and-4-gave)), 2, 3 and 5 are
not. It takes up [KERNEL_LOOKUPS.md](KERNEL_LOOKUPS.md) of 26 November,
which was measured with threaded code on Init. Every step below leaves each answer, and each count of steps, as it is.

**For the owner.** Look-ups are a fifth of the kernel's work, not the large step. The five changes below would save 4 to 7 % of a
run over Mathlib by estimate, and three of their kind were tried or weighed in November and not kept. I recommend a trial of
steps 1 and 4 only, counted before anything is decided.

## What was measured

A sample every 4 million instructions with the call stack, and a second run that counts calls. The first file's report
equalled the ordinary one both times. G = 10^9 instructions; gforth-fast 1.0.2, machine code.

| | A: two theorems over Mathlib | B: `Data/Nat/Digits/Defs.lean` |
| --- | ---: | ---: |
| the whole run | 151 | 171 |
| the checking of declarations (the kernel) | 49.5 | 85.5 |
| of that, the table words themselves | 10.0 (20 %) | 18.8 (22 %) |
| made of terms with their search (`lf-term-cons`, all below it) | 7.2 | 14.7 |

An earlier rough sample said 27 %. Its run ended with status 5 because of the sampler, not of LeanForth: the sampler ended
with status 0 in place of Gforth's own, and the launcher takes a status outside 100 to 107 for an internal fault.

## Which look-ups, and what Lean does at the same point

| look-up | calls, millions, A / B | G, A / B | Lean 4.35.0 |
| --- | ---: | ---: | --- |
| fields of an imported constant, sort, literal, `let` or projection, by the node's number (`lf-tin-leaf`) | 23 / 39 | 2.1 / 3.1 | reads the object's fields |
| an equal term among our own, before one is made (`lf-term-cons`) | 8.9 / 18.8 | 2.9 / 6.5 | makes the object without a search; equality is asked later (`expr_eq_fn.cpp`) |
| the same among the imported terms, asked first (`lf-tin-given`) | 9.5 / 20.4 | 1.9 / 4.3 | the same: no search |
| a node's result within one substitution (`lf-rmemo@`, `lf-rmemo!`) | 18.6 / 35.1 | 3.0 / 5.7 | a hash table too, but not for nodes that are likely unshared (`replace_fn.cpp` 34) |
| kept results: weak head form, type, equal pairs, free variables alive (`memo.fs`) | 15 / 20, whole run | 2.5 / 4.2 | hash tables by term (`type_checker.h` 26-42) |

We cannot leave the searches out as Lean does. That equal terms are one node ends many comparisons at once, and so decides the
number of steps; and we have no reference counts that would tell a shared node. We can only make each search cheaper.

## The steps

Gains are **estimates**: the counted calls, times today's instructions for a call less those of the new form.

| | step | gain, G, A / B | what November says |
| --- | --- | ---: | --- |
| 1 | **Imported leaves by number**: an array from node number to leaf entry, 4 bytes each. About 85 instructions a read become 20. | 1.7 / 2.3 | tried in a prototype ("P4"): +49 MB on Init, over the owner's limit of 5 % of the peak; left out |
| 2 | **An equal term without the table's hooks**: hash and compare from the stack, the upper half of the hash in the slot. About 330 become 130 to 150. | 1.6 / 3.6 | hashes in the slots ("P2") were built and dropped: 6 s of 637 on Init, peak +13.5 % |
| 3 | **One search when a substituted node is kept**: the entry is made at the first search as "no result yet", its number kept in the frame. | 1.0 / 1.8 | a like step ("S3") was not attempted, because two others by the same reasoning did not show on Init |
| 4 | **`memo.fs` for keys of one or two cells as `duo.fs` does it**: no hooks for hash and compare. The check that a kept value still holds, and the memory limit, stay. | 1.3 / 2.2, and about 1 outside the kernel | new |
| 5 | **Imported applications sought without writing a candidate first** (`lf-tin-probe`). About 1,000 become 200. | 0.4 / 1.5 | new |

Together 7 G of 151 and 12 G of 171. One trial bears on step 2: hash bits in the slots of all tables gave 2.0 G on A, with an
equal report; part of that is step 1's. If all look-ups cost nothing, A would still take 141 G, and its kernel about 39 G, where
Lean's needs 12.7 G for about the same constants.

**What is different from November.** The steps were judged by seconds on Init, where the noise was larger than the gain, and with
threaded code, where a hook cost little beside the rest. Counted instructions show a gain of 1 %. Whether 1 % is worth a change in
the kernel is another question.

**Order.** Step 4 first: a library, no kernel word changes, and it helps outside the kernel too. Then step 1, with its memory
measured: in `elab` the imported part holds only what a file reaches; for `leanforth check` on a large export the array would be left
out above the limit, and today's table used. Steps 2, 3 and 5 only if those two show their estimate.

## What steps 1 and 4 gave

Built on branch `tr-lookups`, 29 December 2026, one commit each. Counted instructions of whole `elab` runs as machine code, G; every
report equal byte for byte to the one before, one run each. The rule set beforehand: a step that gives less than 1 % on every file
is dropped.

| file | before | with step 4 | with steps 4 and 1 | together |
| --- | ---: | ---: | ---: | ---: |
| `import Mathlib` and little else | 80.67 | 80.05 (-0.8 %) | 80.10 (0) | -0.7 % |
| A: two theorems over Mathlib | 150.71 | 148.70 (-1.3 %) | 146.78 (-1.3 %) | -2.6 % |
| the same over a small import | 38.54 | 37.82 (-1.9 %) | 37.64 (-0.5 %) | -2.3 % |
| `CategoryTheory/Core.lean` | 66.73 | 65.72 (-1.5 %) | 65.52 (-0.3 %) | -1.8 % |
| B: `Data/Nat/Digits/Defs.lean` | 170.56 | 167.37 (-1.9 %) | 164.43 (-1.8 %) | -3.6 % |

- **Step 4** (`memo.fs`): `memo-at` and `memo-claim` hash and compare a key of one or two cells where it is. The hash is one product
  a cell, the same for a key given by its address. The checks of a found value and of the memory limit are asked as before.
- **Step 1** (`lf-tview-nodes`) is not the plain array of the table above. Of 983,918 nodes of B only 8,690 have a leaf entry, so
  `lib/sparse.fs` keeps a page of 16 numbers only where there is one: a quarter of a byte a node and at most 64 bytes a leaf (up to
  twice both while a block grows). That needs no limit for large exports, and so the hash table is gone and there is one way.
- **After the reviews** (30 December 2026): the hash is another one (`hash-folded`). A plain fold by 32 or 48 bits brought some
  families of keys together in one long run of slots: a file with 90,000 numerals `i * 2^32` took over 60 s, not 7. Now no
  family that was tried passes more than 4.6 slots a search. A refused sparse array takes no value; a context with a session borrows
  no view. The five files again: 80.11, 146.84, 37.65, 65.56 and 164.74 G, reports equal. Numerals computed from the hash itself
  can still share a slot, as before the branch: slow, never a wrong answer.
- **Memory:** the peak of the `import Mathlib` run is 8.73 GB before and after; on the five files it moved by -0.09 to +0.03 %.
- **`leanforth check` on a large export was not measured.** By size, Init's 12.2 million nodes take 3 MB and its leaves the rest.

## What could go wrong, and the guard

- **Step 1:** a worker that borrows another context's tables, and a session's nodes, must read the right array. A node outside it
  has no entry, which reads as "not valid", as now. Test: every node of a tier, by the array and by the table.
- **Steps 2 and 5:** another equal node found first would change identities and steps. The order of probing and entering stays.
- **Step 3:** a pass that fails or THROWs leaves an entry without a result, which must read as not found; and the number of entries,
  which decides when the table is emptied, must be today's at the start of each call.
- **Step 4:** a value that no longer holds must stay a miss, and a refused entry (memory limit) must stay refused.
- **All:** planted faults for each point above, and the reports with their steps compared over the 980 exports, as machine code and as
  Forth. The rules of 26 November stand: each step is measured alone on Init before it lands, and reverted when it does not pay.

## For the owner to decide: repeated validity checks

Not part of the steps, because it takes a check away or moves it ([KERNEL_VALIDITY_CHECKS.md](KERNEL_VALIDITY_CHECKS.md)).

- **What is checked.** `lf-tin-valid?`: does a number name a term of the imported files? `store-count-valid?`: is our store's own
  record intact (its seal, sizes and count)? Many words that take a node ask one or both again.
- **What it costs.** 4.2 G of the kernel's 49.5 (A), 7.1 G of 85.5 (B): about 8 %. My earlier 18 % was wrong: it counted plain reads
  such as `lf-term-tag@`, which check nothing. Step 1 alone, which takes no check away, lowers it by about 1 G.
- **The question.** May a step that has checked a node read it afterwards without checking again? These checks guard against a mistake
  in our own kernel (a wrong or old number), not against a wrong proof. With fewer of them such a mistake is found later, or not.
- **Recommendation:** no, for now. At most 3 to 6 G are to be won, and the checks are worth more than that.
