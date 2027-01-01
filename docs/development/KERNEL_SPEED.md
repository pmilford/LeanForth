# Where the kernel spends its time (measurement of 2026-11-25)

Plan: the Later list's "Parallel running and speed", item 4 (a), the owner's order of 2026-11-23: measure
first, then change algorithms with identical verdicts, then (measured only) native primitives. Branch
`kernel-speed-measure`. No kernel, core or import word was changed. Each number says where it comes from:
**measured** (run for this document, 2026-11-24 23:50 to 2026-11-25 01:00, on the 10-thread Ryzen 5 7600X,
Gforth 1.0.0 `gforth-fast`, one worker), **recorded** (from a document named beside it) or **estimate**
(arithmetic on those). The machine's load average was 0.7 to 1.8 during the profiled run of Init, and 1 to 7
(other agents' tests) during the counted run and the engine runs. Raw outputs, the counter patch and the
scratch copies stayed in a scratch folder and are not in the repository, as in
[PARALLEL_REVIEW.md](PARALLEL_REVIEW.md). That night's profiled run is **run 1**. **Run 2** is a second profile of
Init made the same way on 2026-11-25 07:59 to 08:18 (57,421 samples; 1,188 s wall while other test runs
used the machine, so its time is not comparable, its sample shares are), kept read-only with its tables in
`.claude/work/init-profile-2026-11-25/` of the main checkout (`check.prof`, `check.syms`, `run.log`). The
summary's shares, section 1, section 2, candidate 1's callers and the projection (section 10) are
recomputed from run 2; sections 3 to 7 and the counts are run 1's (and its counted copy's).

## In short

- LeanForth checks Init (59,349 declarations, 57,919 checks) in 952 s on one worker (measured; 968 s with
  stage and feed, under the profiler; 824 s with the environment stamp (on main since 297c7a56; 779.5 s in a later run on main),
  section 10). Lean's kernel takes 38.4 s for the same declarations and nanoda 44 s
  (recorded, [lean-kernel-profile-2026-11-02](measurements/lean-kernel-profile-2026-11-02/README.md)):
  **24.8 times** Lean.
- The algorithms are Lean's, and their shares match Lean's and nanoda's: instantiation and universe
  substitution own 47% of the time (run 2; Lean 41%, nanoda 51%, recorded), whnf 22% (Lean 13%, nanoda 29%).
- The gap is overhead per primitive. Exclusive shares (where the CPU was; run 2): **reads of terms, stores
  and slabs 40.3%** (reading one field of a node goes through four to six small words), **hashing and hash
  tables 16.3%** (`lib/htab.fs`, `lib/hash32.fs`, `lib/memo.fs`; the one hashing figure used here) and
  **LeanForth's own validity checks 12.5%** (handles, stores and the environment re-checked at every gate;
  Lean's resource checks are 2.3%, recorded). They overlap: 16.7 points of the reads and 4.1 of the hashing
  are made inside a validity word, so the checks with what they call take 35.9% (inclusive); outside them,
  reads are 23.6% and hashing 12.3%.
- Time per declaration is flat: 1.43 µs per fuel unit, from the smallest to the slowest declaration
  (log-log correlation 0.993; no declaration of 20 ms or more is off by a factor of 3). Fuel sees all the
  cost; no hidden cost grows with some declarations.
- Engines, on p1m at one worker under load: Gforth 1.0 `gforth-fast` 166 s CPU, Gforth 1.0 `gforth` 2.5
  times that, Gforth 0.7.3 6.5 to 7 times (measured).
- Answers to the coordinator's questions: (i) universe substitution is skipped wherever Lean skips it (4 of
  3.23 million calls began on a term without universe parameters); instantiation skips every clean node
  but sets up a whole pass first: 42.5% of its 31.8 million passes start on a term Lean returns at once,
  about 2% of the time. (ii) The `whnf_core` cache is keyed as Lean's and read where Lean reads it; it is
  filled almost as Lean fills it (two small differences, below); 3.7% of its 30.6 million lookups hit, a
  lookup costs 755 ns. Lean's own hit rate cannot be counted (no counters); by its code it should be as low.
- Ranked candidates (below; points of the 952 s, each net of the candidates before it): the validity checks
  moved out of the walks (36 under a validity word, 13-17 of them movable: section 10), universe
  substitution as one memoized pass (5-8), node field reads inlined (6-9), hashing and the table probe as
  Forth macros (2.4) or native code (4.7), and three small ones (0.4 to 3.1). The algorithm changes alone
  could reach 17 to 19 times Lean, with the field reads and hashing as Forth macros 14.5 to 17 times
  (**estimate**, section 10); 3 to 5 times needs a leaner term store as well.

## How it was measured

- **Profile**: `make profile-check`'s tools (this branch; [PROFILING.md](PROFILING.md)) on
  `check --jobs 1 --no-manifest --resources --json` of `.claude/work/IM/init.ndjson` (345 MB), 20 ms
  between samples: 47,366 samples, 968 s wall, 960 s CPU, 641 MB peak (measured). The one-worker run of
  2026-11-23 took 969.8 s without the profiler (recorded, PARALLEL_REVIEW.md): at that interval the
  profiler's cost is within the spread between runs.
- **Counts**: a scratch copy of `src/` with counters at the entry of 30 words and timers around the four
  pass entries (lf-open-pass, lf-mixed-instantiate, lf-mixed-level-substitute, lf-mixed-shift), run on the
  same export at one worker (1,199 s wall: the counters and the load slow it). A count is exact; a time
  from this run is used only as a share within it. **Cost per call** = the word's inclusive seconds in the
  profile / its count.
- **Per declaration**: the JSON report's new `measured.declarationMicroseconds` (this branch) from the
  profiled run, listed by `scripts/slowest-declarations.py`.

## 0. The comparison, like with like (2026-11-25)

The owner's rule (2026-11-25): **every speed report compares one thread with one thread and several threads
with the same number of threads**, and gives the thread counts. All figures below are whole runs (wall
time, reading the input included) of the same 59,349 declarations of `Init`, measured on this machine on
2026-11-25 between 16:49 and 20:18, one run each; LeanForth on Gforth 1.0 `gforth-fast`, main 2eafd6c5
(4 workers and 1) and aabc0318 (6 and 10; no kernel change between them). Commands: `leanchecker --fresh
Init` and `leanchecker --from-export init.ndjson` (Lean 4.35.0), `nanoda_bin` 0.4.19 (bundled with the
toolchain) on the same export with `num_threads` N, `bin/leanforth check --jobs N --no-manifest --resources
--json init.ndjson`.

| Threads | Lean's checker | nanoda | LeanForth | LeanForth / Lean | LeanForth / nanoda |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 31.0 s (`--fresh`, from the .olean files); 41.0 s (`--from-export`) | 30.7 s | 670.4 s (check phase 656.5 s) | 21.6 (16.4 against `--from-export`) | 21.8 |
| 4 | no parallel checker | 9.7 s | 199.6 s (check phase 182.1 s) | – | 20.6 |
| 6 | no parallel checker | 7.8 s | 153.5 s (check phase 134.6 s) | – | 19.8 |
| 10 | no parallel checker | 6.5 s | 129.3 s (check phase 107.6 s) | – | 20.0 |

- Lean's own checker (`leanchecker`) replays one environment on one thread; nanoda, an independent checker of
  the same export format, is the several-thread comparison. When Lean's kernel checks in parallel it joins
  the lower rows (PROJECT_PROGRESS.md, Later).
- **The ratio "times Lean" elsewhere in this document divides by 38.4 s**, Lean's kernel time recorded on
  2026-11-02 on a loaded machine (the same day nanoda took 44.3 s on one thread, against 30.7 s today).
  Against today's 31.0 s, LeanForth's one-worker check is about **21 times** Lean, not 17; this morning's
  952.7 s was about 31 times. The speed-ups of the day (952.7 s -> 656.5 s) do not depend on that divisor.
- LeanForth speeds up 3.4 times on 4 workers, 4.4 on 6 and 5.2 on 10 (whole run); nanoda 3.2, 4.0 and 4.7:
  the parallel part is in line, the gap is the one-thread speed.
- Loads: the 4- and 1-worker LeanForth runs at load 1.9 -> 4.0 -> 1.0; the Lean, nanoda and 6- and 10-worker
  runs at 2.1 -> 9.0 (their own threads), nothing else running.

**Measured on main after group 3** (2026-11-26 02:50-03:04, main e86a8df1, one run each, no other heavy
run; whole runs): one thread 639.7 s (check phase 625.8 s; peak 630 MB) against Lean's checker 31.0 s and
nanoda 30.7 s: 20.6 and 20.8 times; four threads 191.4 s (check phase 173.7 s; peak 889 MB) against nanoda
9.7 s: 19.7 times. Before group 3: 670.4 s and 199.6 s. Reports identical outside `measured`, `settings`
and `run`.

**Measured after group 3** (branch `kernel-speed-3`, head a96646ff, plan 9.4.8z8: the replace memo's scratch
memo (P1) and the lean walk of instantiation with closed roots (P3); P2 dropped, P4 left out). Same command,
same export, gforth-fast, one run each on 2026-11-26 (1 thread 01:29-01:40, load 0.5 -> 1.4; 4 threads
01:40-01:44, load 1.4 -> 3.7); both reports identical to main's outside `measured`,
`settings` and `run` (59,349 accepted, fuel 654,719,715; the `export` field spells the same file's path
absolute).

| Threads | Lean's checker | nanoda | LeanForth, main | LeanForth, group 3 | Group 3 / Lean | Group 3 / nanoda |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 31.0 s | 30.7 s | 670.4 s (check phase 656.5 s), peak 645.5 MB | 651.0 s (check phase 637.0 s), peak 645.4 MB | 21.0 | 21.2 |
| 4 | no parallel checker | 9.7 s | 199.6 s (check phase 182.1 s), peak 901.4 MB | 191.3 s (check phase 174.4 s), peak 919.0 MB | – | 19.7 |

- The check phase falls 19.5 s at one thread (3.0%) and 7.7 s at four, with no memory added: the input stage
  holds 179.7 MB as on main, the peak is main's at one thread and 1.95% over it at four (one run each; a peak
  at four threads depends on which declarations overlap).
- Stored hashes (P2: an entry's hash kept in its `lib/htab.fs` slot) were landed, measured on Init and dropped:
  alone (head 488fd7dc, load 1.6 -> 1.3) they took the check phase to 650.9 s, about 6 s, for about 87 MB more
  peak (732.8 MB, +13.5%; 1,019.5 MB at four threads), and the library's own timing showed a find at 10^6
  entries slower (31 -> 67 ns) with the slots doubled. With them the group reached 620.6 s.
- The throwaway prototype reached 575.4 s with P2 and its P4 (a dense array of leaf entries, +49 MB) and a
  closed-root test made before any of the pass's own checks. Here a closed root still passes `lf-open-ready`:
  its refusals (a pass in progress, a negative count, a dead substitution term, the heap refusing the
  substitution's room) are fail-closed checks a closed root would turn into ok, and the scope mode's memo stamp
  is read from the copied substitution. An open root keeps its frame admission (`lf-rebuild-run`): the
  root's frame (`frame-call`, after `frame-admit`'s soundness, fuel and room tests, charging the root's unit)
  is what makes the record busy, which `lf-open-ready` reads against re-entry; `frame-start` sets the binder
  depth the walk changes; the scratch mark is the rollback of a failed walk's nodes.
- One exception is declared ([TERM_STORE.md](../design/TERM_STORE.md) "As landed (group kernel-speed-3)"):
  any heap refusal (the frames' stack, either replace memo, the scratch-mark stack) may land at another step,
  and the outcome and fuel at a refused allocation may differ, including full against ok. Nothing differs when
  the heap grants every request.

**Measured after group 4** (branch `kernel-speed-4`, base main b2ecdbc6, plan 9.4.8z11: item 3 of the owner's
"Do your items 1-4 as proposed" of 2026-11-26, the exact steps of universe substitution's build, each timed on
Init before it lands). Same command and export, gforth-fast, 2026-11-26 08:34-09:27, nothing else heavy
running; every report identical to main's outside `measured`, `settings` and `run` (59,349 accepted, fuel
654,719,715; the decide slice's 1,290 accepted, fuel 2,649,895). **Nothing was kept**: no step paid on Init,
so the branch's code is main's and the final rows below are main's code measured again.

| Step | Decide slice, check phase (3 runs) | Init, check phase, 1 thread (load) | Kept |
| --- | ---: | ---: | --- |
| S0: main b2ecdbc6 | 2.56, 2.59, 2.56 s | 631.2 s (0.35 -> 1.27) | – |
| S1: each child's image found once (two binary searches per changed binary node, not four) | 2.60, 2.61, 3.20 s | 631.7 s (1.70 -> 1.60) | no: +0.5 s |
| S1 and S2: the build's new images entered in the reached set by their place in the sorted list, one probe per child instead of a binary search; the sorted build order kept, so new terms are made in the same order | 2.56, 2.55, 2.59 s | 628.9 s (1.03 -> 1.14), 640.4 s (0.96 -> 1.03) | no: mean 634.6 s |
| S3: the replace memo's insert given the lookup's identity and hash | – | – | not attempted |

| Threads | Lean's checker | nanoda | LeanForth, branch (main's code) | LeanForth / Lean | LeanForth / nanoda |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 31.0 s | 30.7 s | 645.0 s (check phase 631.2 s), peak 645.9 MB | 20.8 | 21.0 |
| 4 | no parallel checker | 9.7 s | 192.7 s (check phase 176.0 s), peak 965.0 MB | – | 19.9 |

- Run-to-run noise is larger than the gains sought: the same code gave 625.8 s (02:50) and 631.2 s, S1 with S2
  628.9 s and 640.4 s. The profile's 12 s of binary search (design review of KERNEL_LOOKUPS.md, finding 3) did
  not show on Init when half of it was removed (S1) or all of it replaced by set probes (S2). The experiment's
  unit test (the old build kept as a test-only reference, generated shared DAGs with level-closed parts,
  hash-consing on and off, a 3,000-node term, every fuel limit from 1 up, a heap-refusal sweep: identical
  outcome, result index, fuel left and store counts) passed; the code was reverted with it.
- S3 was not attempted: carrying the key from `lf-rmemo@` to `lf-rmemo!` needs two more cells per rebuilt node
  on the lean walk's frames (`open-walk.fs`), for a saving of the same kind (a hash of three cells and one
  identity read per insert) that S1 and S2 showed not to carry from the profile to Init.
- Left: one walk for universe substitution (about 35-50 s by the profile; it changes fuel and failure outcomes,
  an owner question with a before/after table) and group (A), the read layers.

## 1. Time by family, beside Lean and nanoda

Shares of Init's samples in run 2, the rows exactly as `python3 scripts/profile-summary.py check.prof
check.syms` prints them (measured). Exclusive: where the CPU was. Inclusive: the family anywhere on the
stack (they overlap). Owner: the nearest family outwards that is not a service (store reads, validity,
term construction, caches, frames, other library, runtime); owners add up to 100%. Lean (`leanchecker
--fresh Init`) and nanoda (`init.ndjson`, one thread) recorded on 2026-11-02 with `perf` (their families
are named by function, so some rows are not exact matches). Run 1's version of this table merged some rows
by hand and counted only `core/terms.fs`, `lib/store.fs` and `lib/slab.fs` as reads (33.1% there; 32.0% of
run 2 by that grouping); the tool's reads row now holds all of `src/core` with the store and slab files.

| Family (the tool's row) | LeanForth excl / incl / owner | Lean excl / incl / owner | nanoda excl / incl / owner |
| --- | --- | --- | --- |
| instantiation and abstraction (replace passes) | 3.31 / 35.13 / 33.63 | 15.2 / 42.9 / 41.3 (with universe substitution and the memo) | 9.2 / 33.7 / 33.7 (with the memo) |
| instantiation memo (replace memo) | 0.72 / 21.11 / – | in the row above | in the row above |
| universe substitution | 2.72 / 19.07 / 13.86 | in the first row (its callers: 12.6 incl.) | 4.7 / 17.3 / 17.3 |
| whnf_core, whnf: rest (head, delta, projection, let) | 2.13 / 58.56 / 20.76 | 3.3 / 46.0 / 13.0 (all of whnf) | 5.9 / 63.4 / 28.7 (all of whnf) |
| whnf_core: recursors, quotients (iota) | 0.41 / 17.25 / 0.93 | in the row above | in the row above |
| whnf: Nat and String literals | 0.17 / 0.71 / 0.61 | in the row above | in the row above |
| definitional equality | 1.17 / 69.05 / 8.76 | 0.8 / 54.9 / 6.3 | 0.6 / 68.5 / 2.4 |
| type inference, declaration checks | 1.52 / 95.99 / 7.10 | 1.7 / 77.3 / 8.6 | 2.2 / 87.7 / 4.2 |
| level operations | 1.53 / 4.57 / 2.91 | 1.3 / 2.4 / 1.9 | – |
| scheduler, environment, publishing | 2.65 / 97.64 / 9.03 | 8.9 / 11.5 / 15.0 (lookup and replay) | – |
| term construction and hashing (lf-term-cons, htab, hash32) | 13.43 / 25.97 / – | 10.0 / 18.4 / 5.5 (nodes, sharecommon) | 50.4 / 51.8 / – (hash-consing, nodes) |
| caches (infer, whnf, defeq, free-variable memo; with `lib/memo.fs`) | 4.78 / 33.38 / – | 24.7 / 30.6 / – (all hash tables) | 10.1 / 11.2 / – |
| **validity checks** (41.28 inclusive with the term audits `lf-cterm-check`, `lf-mls-checks`) | **12.45 / 35.93 / –** | 2.3 / 2.3 / – (resource checks) | – |
| **reads of terms, stores, slabs (src/core, store.fs, slab.fs)** | **40.31 / 58.63 / –** | – (a pointer read) | – |
| walk machinery (frames) | 4.69 / 95.66 / – | – (C++ recursion) | – |
| other library (bounds, outcomes, contexts; inclusive: `timed` and `ok-each` hold every check) | 5.63 / 96.46 / – | – | – |
| import and decoding (reading the export) | 1.27 / 2.27 / 2.27 | 0.4 (olean load) | 6.2 / 9.1 / 9.1 |
| Gforth runtime, C library, command line, other | 1.11 / – / 0.14 | – | – |
| Memory: allocation, freeing, reference counts (not a row of the tool) | small (stores, no freeing per node) | 21.5 / 22.0 / – | 7.6 / 8.0 / – |

The validity family is a list of names (`VALID` in the tool). It counts `between?`, a general bounds word of
`lib/bounds.fs`, wholly: 2.53% exclusive, of which 0.57 is called directly by a validity word and 2.24 lies
under one somewhere on the stack (measured, run 2). Checks named otherwise (`lf-pool-sound?`,
`frame-sound?`, `htab-shape?`, `slab-has?`) are not in it.

By file, where the CPU was (run 2): `core/terms.fs` 22.95%, `lib/store.fs` 11.65%, `lib/htab.fs` 8.52%,
`lib/slab.fs` 5.62%, `lib/bounds.fs` 4.53%, `lib/hash32.fs` 4.44%, `lib/frame.fs` 3.56%, `lib/memo.fs`
3.35%, `kernel/environment.fs` 3.02%; every other kernel file 2.4% or less (measured). Of the hashing
(htab, hash32, memo: 16.31%), 3.69 points serve term construction, 4.23 the replace memo, 3.07 the type
checker's caches and 5.33 the rest (the audit memo, sets).

## 2. The costliest words

Exclusive (measured, run 2, % of Init's samples): htab@ 3.74, lf-term-view 3.01, between? 2.53,
lf-term-base 2.49, store-count-valid? 2.04, lf-tin-code 1.80, hash-shift 1.67, store-identities 1.44,
hash-mul 1.43, lf-tin-at 1.29, cells= 1.24, store-check 1.19, lf-term-input? 1.17, htab-find 1.05, slab-at
0.93, slab-unit 0.91, lf-term-valid? 0.90, store-slot 0.79, frame-loop 0.78, memo-hash 0.76, mark-identity
0.75, lf-terms 0.75, lf-term-identity 0.73, lf-term-tag@ 0.68, hash-fmix 0.66. The 25 together: 34.7%. The
profile is flat: small words of the data layers, none an algorithm.

Inclusive, below the drivers (run 2; lf-check-declaration 95.98, lf-minfer-walk-run 93.85, lf-defeq-on
66.03): lf-open-pass 34.06, lf-open-run 34.04, lf-rebuild-run 29.71, frame-run 28.68, lf-instantiate
26.10, lf-wc-tagged 21.47, lf-wc-app 21.21, lf-wc-head 20.47, lf-wc-beta 20.09, lf-whnf-beta 19.67,
lf-mixed-level-substitute 19.06, lf-mls-pass 19.05, lf-whnf-beta-all 19.00, lf-whnf-put 18.62, lf-mls-run
18.61, lf-env-ours 14.95.

## 3. Calls and cost per call

Init, one worker: calls counted on the scratch copy, seconds from run 1's profile (measured; cost = seconds /
calls). Lean's kernel has no counters; the only count recorded for it on Init is 8.8 million delta and iota
steps (TimedReplay `--diag`, recorded), beside LeanForth's 8.49 million delta unfoldings.

| Primitive (word) | Calls | Inclusive s (share) | Per call |
| --- | ---: | ---: | ---: |
| Term construction (`lf-term-cons`) | 250.1 M | 114.5 (11.8%) | 458 ns |
| Table probe (`htab-find`, every table; 1.21 key compares a probe) | 1,552 M | 91.8 (9.5%) | 59 ns |
| Instantiation passes (`lf-open-pass`, n > 0) | 31.8 M | 332.9 (34.4%) | 10.5 µs |
| - instantiate (beta, function types applied) | 20.0 M | 256.7 | 12.8 µs |
| - instantiate_rev under a scope (closing binders) | 9.48 M | 73.8 | 7.8 µs |
| - instantiate_rev / abstract | 1.93 M / 0.31 M | 7.1 / 5.5 | 3.7 / 17.7 µs |
| Universe substitution (`lf-mixed-level-substitute`) | 3.23 M | 193.4 (20.0%) | 59.9 µs |
| Replace memo lookup / insert (13.3% hits) | 196.1 M / 160.5 M | 35.1 / 47.9 | 179 / 298 ns |
| `whnf_core` beta (`lf-whnf-beta`) | 11.4 M | 192.2 (19.9%) | 16.8 µs |
| delta (`lf-whnf-unfold`) | 8.49 M | 81.8 (8.5%) | 9.6 µs |
| iota, tried (`lf-whnf-iota-step`; recursor reduction `lf-iota-reduce` 108.9 s) | 18.0 M | 49.3 | 2.7 µs |
| projection / let (`lf-whnf-proj-call` / `lf-whnf-zeta`) | 3.06 M / 21 K | 0.2 / 0.6 | – / 29 µs |
| definitional equality steps / lazy delta lookups | 11.6 M / 10.5 M | (recursive) / 17.5 | – / 1.7 µs |
| `lf-env-current` (K1; 6,635 a declaration) | 384.3 M | 147.6 (15.3%) | 384 ns |
| `store-count-valid?` | 3,644 M | 45.8 (4.7%) | 12.6 ns |
| `between?` | 13,126 M | 27.1 (2.8%) | 2.1 ns |
| Term audit at a pass's entry (`lf-cterm-check`; 3.57 M walked) | 20.6 M | 47.9 (5.0%) | 2.3 µs |
| `whnf_core` cache lookup / insert | 30.6 M / 8.08 M | 23.1 / 3.9 | 755 / 483 ns |

The other caches' lookups and hit rates: infer 16.5 M, 33.7%; infer-only 5.01 M, 58.2%; whnf 3.71 M,
61.5%; unfold 5.38 M, 90.7%; success 6.51 M, 9.5%; failure 0.27 M, 0.85% (measured; p1m's rates of
2026-11-18 were the same within 2 points, recorded in PERFORMANCE_SCAN.md K3).

## 4. Question (i): are instantiation and substitution skipped where Lean skips them?

**Universe substitution: yes.** Callers pass a constant without universe arguments through unchanged
(`env-signature.fs` `lf-envsig-bare?`, `whnf.fs` `lf-whnf-value`), as `instantiate_type_lparams` and
`instantiate_value_lparams` do, and inside a pass a subterm whose data word shows no universe parameter is
neither audited nor rebuilt (`lf-mls-closed?`, Lean's `has_param_univ`). On Init 4 of 3.23 million calls
began on a term without universe parameters, 56 µs in all (measured). Its cost is elsewhere: 60 µs a call,
because a call audits the source, collects the reached terms in a set, sorts them and builds each image
with a binary search for its children (`lf-mls-checks` 55.6 s, `lf-mls-build` 132.6 s, of which term
construction 26%), where Lean runs one memoized `replace`.

**Instantiation: per node yes, per call no.** Inside a pass a node whose data word shows no loose bound
variable at or beyond the depth is kept without a visit (`lf-rebuild-clean?`), as Lean's `replace` does.
But `lf-open-pass` sets up the whole pass (copy and check of the substitution, a store mark, the memo, the
frames, the scratch mark) before the root meets that test, where Lean's `instantiate` returns at once when
`get_loose_bvar_range(e) <= s` (and `abstract` when the term has no free variable). On Init 13.5 million of
31.8 million passes (42.5%) began on such a root: 23.8% of instantiate's, 53% of instantiate_rev's and
abstract's, 79.8% of the scope closings'. They took 5.9% of the passes' time in the counted run, about
1.8 µs each: about 2% of the check (20 s, **estimate** from the profile's 333 s for all passes). A test of the
root's data word before the set-up removes them, charging the one unit of fuel the root's visit charges
today so that fuel counts stay identical. The single-binder `lf-mixed-instantiate` (721 calls) and the
lift `lf-mixed-shift` (4,488) are not hot.

## 5. Question (ii): the `whnf_core` cache

**Keyed as Lean's**: by the node, which hash-consing makes Lean's structural `==`; LeanForth also keeps no
result for a key with loose bound variables whose pass read the inference scope (a key Lean never has).
**Read where Lean reads it**: on entry to a node that is not an easy case (Lean's type_checker.cpp 490-493)
and at each step within a visit (Lean's recursive calls). **Filled almost as Lean**: Lean inserts at the
end of a visit in full mode only, never with `cheap_rec` or `cheap_proj` (547-549), which is how
definitional equality calls it (1155-1156, and lazy delta 983-1014), so most lookups come from calls that
cannot fill it. Two differences, read from both sources: Lean does not insert after an iota reduction or
a stuck application (it returns at 533 and 535), and it does insert a stuck projection (`r = e`);
LeanForth inserts every result that is not the node itself.

On Init (measured): 30.6 M lookups, 1.13 M hits (3.7%), 29.5 M misses, 8.08 M inserts: each entry is read
0.14 times on average. A lookup costs 755 ns, an insert 483 ns: 27 s, 2.8% of the check, against the hits'
saving, not measured (a hit saves one `whnf_core` visit). Most of a lookup's cost is not the table: the key
(`lf-node-key`) re-checks the node's facts and the liveness of its free variables (`lf-term-facts` 44.6 s
and `lf-fvars-live?` 31.2 s inclusive over all caches). Lean's own hit rate cannot be counted (its kernel
has no counters and perf placed no probes, recorded). By its code it should be about as low: the same
lookups, mostly on terms the previous unfolding just built, and slightly fewer entries (no iota results).
The cache must stay (it is Lean's); a key that needs no re-check would make it much cheaper (**estimate**:
to a fifth).

## 6. Time per declaration

From `declarationMicroseconds` of the profiled run (measured): the checks add up to 936.9 s of the check
phase's 952.5 s. Median 2.8 ms (Lean 120 µs, recorded), mean 16.2 ms. The slowest 20 take 6.3% of the time,
the slowest 1% 32.3%, the slowest 10% 77.7% (Lean: 32.0% and 75.6%, recorded). The 30 slowest, with their
fuel (`scripts/slowest-declarations.py -n 30`):

| # | Declaration (`_private.Init.Data.` shortened to `…`) | ms | Fuel | ns/fuel |
| ---: | --- | ---: | ---: | ---: |
| 1 | `…Vector.Extract.0.Vector.extract_append._proof_1` (Lean 285 ms) | 6,264 | 4,382,815 | 1,429 |
| 2 | `…Array.Extract.0.Array.extract_append._proof_1_1` (Lean 209 ms) | 6,141 | 4,342,962 | 1,414 |
| 3 | `…Vector.Extract.0.Vector.extract_extract._proof_1` | 4,639 | 3,249,616 | 1,428 |
| 4 | `…Array.Extract.0.Array.extract_append_extract._proof_1_1` | 4,016 | 2,788,611 | 1,440 |
| 5 | `…Vector.Extract.0.Vector.extract_append_extract._proof_1` | 3,921 | 2,814,234 | 1,393 |
| 6 | `…Array.Extract.0.Array.extract_append._proof_1_4` | 3,429 | 2,430,202 | 1,411 |
| 7 | `…BitVec.Lemmas.0.BitVec.getMsbD_extractLsb._proof_1_4` | 2,899 | 1,886,736 | 1,536 |
| 8 | `…Array.Extract.0.Array.extract_append_extract._proof_1_3` | 2,860 | 2,059,550 | 1,389 |
| 9 | `…Array.Extract.0.Array.extract_reverse._proof_1_2` | 2,814 | 1,978,652 | 1,422 |
| 10 | `…Array.Extract.0.Array.extract_extract._proof_1_1` | 2,765 | 1,948,072 | 1,420 |
| 11 | `…Array.Extract.0.Array.extract_add_left._proof_1_2` | 2,631 | 1,917,083 | 1,372 |
| 12 | `…Int.DivMod.Lemmas.0.Int.add_one_tdiv._proof_1_1` | 2,157 | 1,558,019 | 1,384 |
| 13 | `…Vector.Extract.0.Vector.extract_reverse._proof_1_1` | 2,143 | 1,525,321 | 1,405 |
| 14 | `…Vector.Extract.0.Vector.extract_add_left._proof_1` | 2,129 | 1,533,422 | 1,389 |
| 15 | `…Array.Extract.0.Array.extract_append._proof_1_3` | 1,809 | 1,336,089 | 1,354 |
| 16 | `…Vector.Extract.0.Vector.extract_reverse._proof_1` | 1,763 | 1,258,689 | 1,401 |
| 17 | `…List.ToArray.0.List.insertIdx_toArray._proof_1_8` | 1,707 | 1,198,239 | 1,425 |
| 18 | `…BitVec.Lemmas.0.BitVec.getMsbD_extractLsb._proof_1_1` | 1,701 | 1,156,234 | 1,472 |
| 19 | `…Dyadic.Basic.0.Dyadic.toRat_mul._proof_1_8` | 1,682 | 1,300,559 | 1,293 |
| 20 | `Lean.Grind.Ring.OfSemiring.mul_helper` (Lean 66 ms) | 1,589 | 1,085,373 | 1,464 |
| 21 | `…BitVec.Lemmas.0.BitVec.getMsbD_extractLsb._proof_1_3` | 1,547 | 1,052,145 | 1,470 |
| 22 | `ByteArray.utf8DecodeChar?_utf8EncodeChar_append` (Lean 57 ms) | 1,525 | 939,554 | 1,623 |
| 23 | `…Dyadic.Basic.0.Dyadic.toRat_add._proof_1_17` | 1,482 | 1,089,305 | 1,360 |
| 24 | `…Array.Extract.0.Array.reverse_extract._proof_1_3` | 1,370 | 934,797 | 1,465 |
| 25 | `…Array.Extract.0.Array.extract_append_extract._proof_1_2` | 1,349 | 943,024 | 1,431 |
| 26 | `…String.Lemmas.Pattern.String.ForwardSearcher.0.…ForwardSliceSearche…` | 1,341 | 1,364,102 | 983 |
| 27 | `…String.Pattern.String.0.…ForwardSliceSearcher.finitenessRelation._proof_…` | 1,258 | 1,253,104 | 1,004 |
| 28 | `…Nat.Lemmas.0.Nat.sub_max_sub_left._proof_1_1` | 1,227 | 893,472 | 1,373 |
| 29 | `…Dyadic.Basic.0.Dyadic.toRat_add._proof_1_18` | 1,205 | 883,659 | 1,363 |
| 30 | `…Nat.Lemmas.0.Nat.sub_min_sub_left._proof_1_1` | 1,198 | 830,567 | 1,443 |

Time per fuel unit is flat (measured; aggregate ns per fuel unit by fuel used): 2,834 below 100 fuel
(1,777 declarations; a fixed cost of about 170 µs a declaration), 1,738 for 100-1,000, 1,466 for
1,000-10,000, 1,420 for 10⁴-10⁵, 1,424 for 10⁵-10⁶, 1,391 above 10⁶; 1,431 over all. Among the 6,502
declarations of 20 ms or more, none is three times off the median (1,464). So no cost hides from fuel; the
same omega proofs lead here as in Lean, at 22 to 29 times Lean's time each.

## 7. The same check on each engine

`check --jobs 1 --no-manifest --resources` of p1m (the first million lines of the Mathlib export, 9,202
declarations, 51 MB; measured, load average in brackets; CPU seconds are the fairer figure under load):

| Engine | Wall s | CPU s | Check phase, CPU s | CPU against Gforth 1.0 `gforth-fast` | Load |
| --- | ---: | ---: | ---: | ---: | --- |
| Gforth 1.0 `gforth-fast` (what `check` runs) | 172.2 | 166.5 | 164.2 | 1.00 | 4.5-6.7 |
| Gforth 1.0 `gforth` (the checking engine, `--checked`; the tests' engine) | 426.7 | 415.0 | 409.0 | 2.49 | 6.7-10.0 |
| Gforth 0.7.3 `gforth` (the binary `gforth073.sh` runs) | 1,286.4 | 1,178.3 | 1,156.6 | 7.08 | 10.0-4.2 |
| Gforth 0.7.3 `gforth-fast` | 1,108.7 | 1,074.4 | 1,057.9 | 6.45 | 4.2-6.6 |

All four accepted the 9,202 declarations. `gforth073.sh` itself cannot run this check: it stops every run
after 120 s (`timeout -k 5 120`, for the unit tests of `make daily`; removed on 2026-12-08, when the
`unfold` test came to need 223 s on this engine: the caller's limit now applies unless
`GFORTH073_TIMEOUT` is set), so the same binary was run with the
wrapper's settings and no time limit. The load made the runs slower than on an idle machine: the
`gforth-fast` run took 146.0 s wall and 145.8 s CPU at load 0.14 on 2026-11-23 (recorded,
PARALLEL_REVIEW.md), 14% less CPU than today (two threads share a core). The ratios are therefore rough,
but the order is clear: Gforth 1.0's `gforth-fast` is 2.5 times its `gforth` and 6 to 7 times Gforth 0.7.3.

## 8. Front end: `lf-instantiate-mvars` scans every metavariable

Read: each call (`src/front/mvars.fs` 843-848) runs `mv-any-delay` (702), a loop over every metavariable of
the context testing for a ready delayed assignment, and allocates a spine table of two cells for every
term of the whole term store (`mv-spine-block`, 840-842), before its walk. Measured on the longest accepted
text, `tests/front/tactics/decide/sy-vars-init.lf` (344 lines, against Init's snapshot and elaboration
data, a scratch copy timing each call): 8,149 calls; a call took 7 µs with at most one metavariable, 15 µs
with 8 to 127 and 17 to 20 µs with 128 to 511; the scan alone grew linearly, 0.06 µs to 2.9 µs (about 7.6
ns a metavariable). No test text reaches 3,300 metavariables, so yesterday's 430 µs could not be
repeated; the scan alone would be about 25 µs there (**estimate**). The fix, as Lean does it: (1) skip a
term without metavariables (Lean's `if !e.hasMVar then return e`; the data word would need that bit);
(2) no global scan: Lean looks up a delayed assignment only for a metavariable head the walk meets, or a
count kept when a pending metavariable is assigned would answer in O(1); (3) the spine cells in a table of
the walk's own nodes (`memo`) rather than an array over the whole store. Not changed here.

## 9. Ranked candidates

None of these may change what the kernel accepts, nor its fuel counts; each is [kernel] or core code under
the review gate, with the full tier and every pinned-Lean comparison. Shares are of Init's check (952 s).

| # | What | Share it could remove (basis) | Kind | Files | Size (Forth lines) | Trust risk |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | Validity checks out of the walks: the environment and stores validated once per pass and when a store changes (K1), node handles checked once when a pass takes a term (the audit memo already knows them), fields read unchecked inside a pass | up to 36% (run 2: samples under a validity word; 41% with the term audits), of which 13-17 points can move (**estimate**; section 10) | algorithm, identical verdicts | kernel/environment.fs, caches.fs, whnf.fs; core/terms.fs; lib/store.fs | 200-400 | high: moves fail-closed checks; malformed-input tests must still fail closed |
| 2 | Universe substitution as one memoized `replace` pass (as instantiation's), without the reached set, the sort and the binary search | 5-8 points (**estimate**: about half of the 13.1 points of its 19.1% that lie outside validity words; nanoda's is 7.5 s) | algorithm | kernel/mixed-level-substitute.fs | 150-250 | medium: same results and fuel |
| 3 | Node field reads inlined: `lf-term-first@`, `-second@`, `-tag@`, `-data@` as one address computation, not view, base, input test and slab layers. **Written as plain fused colon words, no macros (2026-11-25, plan 9.4.8z3, branch `kernel-reads-1`, [KERNEL_TERM_READS.md](../design/KERNEL_TERM_READS.md)): the view's base and records address with one fetch of the context each, a store record from the term store's block and capacity without a branch, the entry words fetching the base once; `lib/store.fs` and `lib/slab.fs` unchanged, every check kept** | 6-9 points (**estimate**: a third to a half of the 18.0 points of reads outside validity words, substitution and the memo); the review's 7-10 for the slice; measured below | macro or inlining | core/terms.fs, lib/context.fs | 30-50 | low if equal on every input |
| 4 | Hashing and the probe (`hash32` 5.1% and `htab` 8.1% exclusive): one fused hash word and an unrolled probe, or a native primitive. **The fused hash word written (2026-11-25, plan 9.4.8z3: `hash-fmix` one colon definition, the review's about 2 points); the probe untouched** | 2.4 points as Forth macros, 4.7 native (**estimate**: a third or two thirds of the 7.1 points of hashing outside validity words, the replace memo and substitution) | macro, or native (owner's gate) | lib/hash32.fs, lib/htab.fs, lib/memo.fs | 30-80 | none for Forth; native is a new dependency |
| 5 | Instantiation passes whose root is clean skipped before the set-up (charging the root's unit of fuel) | 2% (counted: 13.5 M passes at 1.8 µs), 1.5 points beyond candidate 1 | algorithm | kernel/mixed-open.fs | 5-15 | low |
| 6 | Cache keys without the re-check of facts and liveness at each lookup | 0.4 points beyond candidate 1: of `lf-node-key`'s 2.17% (run 2), 1.79 lies under validity words (`lf-fvars-live?` 1.59) | algorithm | kernel/caches.fs | 20-60 | medium: the liveness rule must hold |
| 7 | Replace memo cheaper per operation (179 ns a lookup, 298 ns an insert), same hits | 3.1 points (**estimate**: half of the 6.2 points of its lookups and inserts, 8.30% in run 2, outside validity words; its hashing included) | algorithm | kernel/replace-memo.fs, lib/memo.fs | 30-80 | low: same results and fuel |
| 8 | `lf-instantiate-mvars` (front end, section 8) | none of the kernel; grows with proofs | algorithm | front/mvars.fs | 20-60 | none (untrusted front end) |

**Candidate 1: where the checks are called** (run 2, samples by the immediate caller on the sampled stack;
counts are run 1's counted copy). `lf-env-current` (14.60% inclusive, 384.3 M calls) is called only by
`lf-env-ours` (14.57), which is called by `lf-whnf-env?` (11.87) and `lf-env-snapshot` (3.08); one level
further out: `lf-caches-on?` 5.91, `lf-audit-on?` 3.92, `lf-env-readable` 1.65, `lf-env-lookup-found` 1.40,
`lf-whnf-delta-of` 0.70, `lf-iota-recursor` 0.56, `lf-quot-rule` 0.56. `store-count-valid?` (4.54%, 3,644
M calls): `mark-this?` 2.12, `lf-pool-sound?` 0.98, `lf-term-count-valid?` 0.42, `store-open?` 0.37,
`store-mark` 0.28, `lf-level-count-valid?` 0.11, `store-valid?` 0.10. `between?` (2.53% exclusive, 13,126 M
calls) is a general bounds word: its callers are `upto?` 0.92, `store-count-valid?` 0.57, `mark-count?`
0.44, `htab-shape?` 0.23, `frame-sound?` 0.16, `lf-env-sane?` 0.09, `slab-has?` 0.06; 0.57 points come
from validity callers and 1.96 from others, of which 1.67 still lie under a validity word further out.

**The invariant candidate 1 needs** (a design assumption, to be verified before the change): a handle
checked once when a pass takes it stays valid for the whole pass if (a) no store is rolled back, cut or
freed while a pass runs (marks, `lf-term-rollback`, `memo-cut` and scratch marks only at a pass's end or
outside it); (b) every handle a pass makes is valid by construction (returned by the store that holds it,
in that store's current generation); (c) a pass reads no other context's handles (each worker its own
stores; the shared environment read only through handles checked at entry). The checks that must remain at
a pass's entry: the environment is the current one and valid (`lf-env-current` once per pass, and again
after anything that can change it), each input term handle and its store count (`lf-term-input?`,
`store-count-valid?`), the substitution's handles, and every bounds check of data read from the export.

## 10. Projection

Every figure is an **estimate**: a share of run 2's samples (measured) times run 1's 952 s for the check
(measured), Lean's 38.4 s (recorded). Shares are added as points of the 952 s, not compounded; each row
removes first what the rows before it already take (the overlap), so the rows can be added.

| Candidate | Basis, points | Overlap removed, points | Points taken | Seconds | Seconds left | Times Lean |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| 1 validity checks | 35.9 under a validity word (41.3 with the audits) | – | 13-17 | 124-162 | 790-828 | 20.6-21.6 |
| 2 universe substitution | 19.1 inclusive | 6.0 under validity words (its audit `lf-mls-checks` 1.7 of them) | 5-8 | 48-76 | 714-780 | 18.6-20.3 |
| 5 clean roots | 2.1 (20 s, run 1's counted copy) | 0.6 (27% of `lf-open-pass` lies under validity words) | 1.5 | 14 | 700-766 | 18.2-19.9 |
| 6 cache keys | 2.17 (`lf-node-key`) | 1.79 under validity words (`lf-fvars-live?` 1.59) | 0.4 | 4 | 696-762 | 18.1-19.8 |
| 7 replace memo | 8.30 (`lf-rmemo@`, `lf-rmemo!`) | 2.1 under validity words; its hashing (3.9) stays here, not in 4 | 3.1 | 30 | 666-732 | 17.3-19.1 |
| 3 field reads inlined (fused words written, 9.4.8z3; with `hash-fmix` 7.5 points measured on wall time, 8.9 on CPU time, above) | 40.3 reads exclusive | 16.7 under validity, 4.6 in substitution, 1.0 in the memo | 6-9 | 57-86 | 580-675 | 15.1-17.6 |
| 4 hashing and probe, Forth macros (`hash-fmix` fused, 9.4.8z3; the probe left) | 16.3 hashing exclusive | 4.1 under validity, 3.9 in the memo, 1.3 in substitution | 2.4 | 23 | 557-652 | 14.5-17.0 |
| 4 the same, native | the same 7.1 | the same | 4.7 | 45 | 535-630 | 13.9-16.4 |

**Candidate 1 is 13-17 points, not the 25-32 of the first version of this table** (corrected 2026-11-25
from [KERNEL_VALIDITY_CHECKS.md](../design/KERNEL_VALIDITY_CHECKS.md), sections 1 and 5, and its review).
Of the 35.9 points under a validity word, the three slices of that design can move `lf-env-ours`'s 14.95
(slice 1, about 14.1-14.6 after the fast path's own cost), part of the memo liveness and the constructor's
header check (slice 2, 0.4-2.0) and the audits' handle checks (slice 3, 0.5-1.0). The 25-32 also counted
work that stays: the per-read range checks and the input-or-store dispatch (`lf-term-valid?`,
`lf-term-input?`, 8.0 points; ADR 0016 C8 keeps a check on every read of data from the export), the
rollback's own work (1.5) and the cache keys' liveness (`lf-fvars-live?`, 3.1, a cache rule: candidate 6).
The rows below candidate 1 keep the overlap deductions of the first version, which assumed that candidate
1 took every validity word: their own points are therefore low (candidate 6 may take up to the 3.1 above,
candidate 3 part of the 8.0), and their seconds left move only by candidate 1's change.

**Measured after slice 1** (2026-11-25, branch `kernel-validity-1` with the source of 0a76195b against main 90667b10;
`check --jobs 1 --no-manifest --resources --json` of `.claude/work/IM/init.ndjson` on Gforth 1.0
`gforth-fast`, one run each, one after the other, on a machine shared with another agent's tests). Main:
967.4 s wall, check phase 952.7 s (load average 0.6 at the start, 2.1 at the end). Branch: 839.7 s wall,
check phase 823.9 s (load 2.2 at the start, 6.2 at the end). The stamp takes 128.9 s, **13.5 points** of
the 952.7 s (measured; the design review's estimate was 14.1-14.6, and the second run had the higher load):
Init's check is now about 21.5 times Lean's 38.4 s (recorded), against 24.8. Both reports are identical
outside `measured`, `settings` and `run`: 59,349 declarations accepted, 1 not proved, fuel 654,719,715,
the same axiom sets. At `--jobs 4` the branch took 352.8 s wall (check phase 332.6 s wall, 1,074 s CPU) at
load 5.9-8.5, with the same report; it is not compared with the 287 s recorded on 2026-11-24 for main,
since the machine was loaded. The decide slice (`tests/front/decide-slice.ndjson`, 1,290 declarations)
went from 3.75 s to 3.10 s of check phase at one worker (load 1.0), with identical reports at 1 and 4
workers.

**Measured again on main** (2026-11-25 13:19-13:37, main 0f3b3edd, the same command, one run each; another
agent was working on the machine). `--jobs 1`: check phase 779.5 s, total 794.0 s (load 5.9 at the start,
1.0 at the end): 173 s, 18.2 points below the 952.7 s above, about 20.3 times Lean. `--jobs 4`: check phase
246.6 s wall (967.3 s CPU), total 264.6 s (load 2.0 at the start, 5.9 at the end), against 287 s total
recorded for main on 2026-11-24. The two one-worker pairs put the stamp's gain between 13 and 18 points
(measured, single runs on a shared machine).

**Measured after the fused reads** (2026-11-25, plan 9.4.8z3, branch `kernel-reads-1` at 2ca4449b against main
0e73e92c, whose source is that of 0f3b3edd above; [KERNEL_TERM_READS.md](../design/KERNEL_TERM_READS.md); the
same command on `gforth-fast`, from scratch copies of the two trees, one run each, one after the other, the
machine shared with another agent's small test runs). Main, 14:51-15:04: check phase 770.3 s wall (770.2 s
CPU), total 784.6 s (load average 0.6 at the start, 1.2 at the end). Branch, 15:09-15:21: check phase 712.4 s
wall (701.4 s CPU), total 726.3 s (load 1.9 at the start, 2.1 at the end, 3.8 over the last minute). The fused
reads and `hash-fmix` take 57.9 s, **7.5 points** of the 770.3 s on wall time, and on CPU time, the fairer
figure here since the branch's run was the more loaded one, 770.2 s -> 701.4 s: 68.8 s, **8.9 points**
(measured, single runs; the review's estimate was 9-12 points): Init's check is now about 18.6 times Lean's 38.4 s (recorded), against 20.1. Both reports are
identical outside `measured`, `settings` and `run`: 59,349 declarations accepted, 1 not proved, fuel
654,719,715, the same axiom sets. The decide slice (`tests/front/decide-slice.ndjson`, 1,290 declarations, load
1.9) went from 3.08 s to 2.52 s of check phase at one worker and from 1.24 s to 1.04 s at four, with reports
identical to main's at both.
The profile of the branch afterwards (`make profile-check` of Init on a scratch copy of 2ca4449b, 2026-11-25
15:22-15:34, load 1.4-1.7, 71,367 samples, 745.5 s wall under the profiler; exclusive shares of that run,
against the design's profile of main 39800cde): the address words are 5.15 points against 11.95
(`lf-term-base` 3.02, `lf-terms` 0.57, `lf-term-at` 0.50, `lf-term-view` 0.36, `store-identities` 0.25,
`store-slot` 0.20, `lf-term-input?` 0.11, `lf-term-id-at` 0.08, `store-records` 0.06; before `lf-term-view`
3.63, `lf-term-base` 2.97, `lf-term-input?` 1.42, `store-identities` 1.10 and the rest; the design aimed
under 4). The input decoding's record words are `lf-tin-record` 2.26 and `lf-tin-at` 1.74 (before
`lf-tin-code` 1.98, `lf-tin-at` 1.58), and `hash-fmix` is 1.93 (it calls nothing now; before 4.42 inclusive with
its two helpers). The largest word is now the hash table's slot load `htab@` (4.77), the hashing group's work.

**Measured again on main** (2026-11-25 16:49-17:04, main 2eafd6c5, the same command, one run each, no other
heavy run on the machine). `--jobs 1`: check phase 656.5 s (CPU 656.4 s), total 670.4 s (load 4.0 at the
start, 1.0 at the end), against 779.5 s on main before the fused reads (13:24 the same day): 123 s, 15.8
points; about 17.1 times Lean. `--jobs 4`: check phase 182.1 s wall (716.1 s CPU), total 199.6 s (load 1.9
at the start, 4.0 at the end), against 246.6 s. The two one-worker pairs put the fused reads' gain between
7.5 and 16 points (measured, single runs at different loads). From the morning's 952.7 s the two steps of
the day take 296 s, 31 points.

So: the algorithm changes (1, 2, 5, 6, 7) take 23-30 points, 666-732 s, **17 to 19 times Lean**; with 3
and 4 as Forth macros 557-652 s, **14.5 to 17 times**; native hashing and probe 535-630 s, 14 to 16.4
times. The first version (14-16, 11-14 and 10-13.5 times) counted 25-32 points for candidate 1. The
version before it (11-14, 10-12 and 9-11 times) added overlapping candidates: candidate
1's family counts `lf-fvars-live?` (most of candidate 6), the audit words inside candidate 2 and the memo's
hashing inside candidate 4. Inside a pass the reads and hashing that candidates 2 and 7 remove are left
out of 3 and 4, so their lower ends are the safer figures. A field read is four to six colon calls
(Gforth's `gforth-fast` costs about 1-3 ns a call and return) where C++ reads a pointer; a new node costs
458 ns (run 1; Lean: an allocation and a hash, tens of ns).

3 to 5 times Lean (115-190 s) is not in reach of local changes: it needs a term store where a node is one
block read directly (no view, base and slab layers), passes that walk once (no audit walk before the
build), and Forth words fused into fewer, larger ones on the hot paths. Even then Gforth's threaded code
stays a few times slower per primitive than compiled C++ (**estimate**). Native code pays for hashing and
the probe (about 2 points beyond the macros) and, after inlining, a node field read (a few points); nothing
else is above 3 points once the validity checks are moved.

## 11. Not measured

- Lean's and nanoda's call counts and cache hit rates: neither exposes counters, and no new run of them was
  made for counts; their shares are the recorded ones of 2026-11-02 (same export, same machine).
- Nodes visited per instantiation or substitution pass, and what a `whnf_core` hit saves.
- Allocation (`ALLOCATE`, `FREE`) on Init; p1m's were 42 a declaration (recorded, PERFORMANCE_SCAN.md).
- A front-end context of 3,300 metavariables (no test text has one).
- Timings on an idle machine for the engine runs (load in the table).

## 12. Steps beside Lean's heartbeats (2026-12-25)

`elab` gives our kernel five steps for each of Lean's heartbeats (`heartbeat-steps`, `src/bridge/add-decl.fs`). A heartbeat is one small memory
allocation of Lean, a step one unit of work of our kernel. How many steps we make for each heartbeat of Lean 4.35.0's kernel, a declaration at a time:

| Mathlib's ten dearest declarations | Our steps, millions | Lean's heartbeats, millions | Steps a heartbeat |
|---|---|---|---|
| `CategoryTheory.instIsIsoIndCoimageImageComparison` | 226.0 | 131.5 | 1.72 |
| `AlgebraicGeometry.Proj.awayι_comp_map` | 212.3 | 123.0 | 1.73 |
| `PresheafOfModules.freeObj._proof_2` | 187.9 | 160.2 | 1.17 |
| `Polynomial.iterate_derivative_derivative_mul_X` | 167.1 | 170.5 | 0.98 |
| `PadicInt.coe_adicCompletionIntegersEquiv_apply` | 141.2 | 104.3 | 1.35 |
| `CategoryTheory.Sheaf.H.longSequence_exact` | 92.1 | 53.4 | 1.73 |
| `...MayerVietorisSquare.biprodAddEquiv_symm_biprodIsoProd_hom_toBiprod_apply` | 88.0 | 49.7 | 1.77 |
| `Algebra.exists_etale_isIdempotentElem_forall_liesOver_eq_aux₂` | 83.1 | 50.6 | 1.64 |
| `...MayerVietorisSquare.sequenceIso._proof_5` | 73.9 | 40.6 | 1.82 |
| `...MayerVietorisSquare.sequenceIso._proof_2` | 73.8 | 40.6 | 1.82 |

On 63,317 declarations of Init it is 1.83 in all. The most is 5.0 among those that need 1,000 steps or more, and 4.4 among those that need 2,000 or more; 111 small ones need
more, up to 8.8, none of them over 660 steps. The smallest limit a file can set (`maxHeartbeats 1`, 1,000 heartbeats) gives 5,000 steps, so with five steps a
heartbeat none of the declarations measured here stops in LeanForth where Lean's kernel, given the same limit, would end its check.

How: our steps for Mathlib are those of the run of all of it on d789e45f (2026-11, fuel 250,000,000), for Init of 2026-12-25; Lean's are the
difference of `IO.getNumHeartbeats` around `Kernel.Environment.addDeclCore` in one run a declaration, without a limit. The kernel has changed since
d789e45f, so the last digits of the table can differ today.

**What the kernel's limit counts (2026-12-31).** The table compares our steps with Lean's *allocations*, but the limit that Lean gives its kernel counts something else: the calls of
`check_system` in its type checker (`runtime/interrupt.cpp`), a count of its own. For one theorem by `decide`: 70,722 allocations, and the smallest limit that passes is 16,711 in Lean
and 23,924 in LeanForth. So in this one case our kernel stops earlier than Lean's, by 1.4 times; that refuses, it never accepts. Measured on one declaration only, each try as
a task of its own: Lean sets this count to 0 for a task and not for a declaration, so in a file it also holds what the kernel checked before in the same task (plan 9.4.9zzzzb).

### Heartbeats of Lean's own code (2026-12-31)

`maxHeartbeats` also stops Lean's tactics and elaborator, by the allocations that `IO.getNumHeartbeats` tells. Until branch `tr-speed-10` our count went back to 0 in the middle of a
declaration, each time a `sync` task ran inside the command (`src/rt/tasks.fs`), so a declaration could use far more than its limit. Repaired: only a task of its own begins at 0.
Counts of one command (`elabCommand`), in the same process, `--no-kept`; "before" is 9816b0ec9:

| Command | Lean, with its kernel | Lean, kernel's check left out | LeanForth before | LeanForth now |
|---|---|---|---|---|
| `rfl` | 39,057 | 38,674 | 646 | 39,072 |
| `simp` | 44,365 | 43,607 | 616 | 44,211 |
| `omega` | 94,522 | 46,953 | 944 | 48,181 |
| `omega`, larger | 265,045 | 173,164 | 1,797 | 175,866 |
| `decide`, larger | 266,641 | 195,992 | 892 | 196,632 |
| `calc` | 35,519 | 34,063 | - | 34,412 |
| `grind` | 73,537 | 70,881 | - | 72,832 |
| `inductive`, deriving | 686,033 | 644,702 | 9,263 | 654,010 |
| recursion by `termination_by` | 99,289 | 90,466 | - | 92,036 |
| `ac_rfl` | 84,793 | 37,409 | - | 38,040 |
| `ring` over Mathlib | 438,568 | 396,997 | 1,304 | 396,600 |
| `linarith` over Mathlib | 267,610 | 220,304 | 1,017 | 205,897 |

What is left between us and the first column is what Lean's kernel allocates; ours is another program and counts steps. Seven kinds of declaration, each under 12 to
29 values of `maxHeartbeats`, stop at the same values in Lean and in LeanForth now, the two with the dearest kernel checks (`omega`, `ac_rfl`) among them:

| The last value that stops it | `simp` | `deriving` | three `omega` | `omega` over `Int` | `termination_by` |
|---|---|---|---|---|---|
| Lean | 60 | 180 | 120 | 160 | 70 |
| LeanForth before | 35 | 60 | 35 | 90 | 15 |
| LeanForth now | 60 | 180 | 120 | 160 | 70 |

But the limit is only close to Lean's: three other files, tried by the done check of batch 9 (2026-12-31), need 1 or 2 more here, so LeanForth stops where Lean still passes:

| The first value that passes | `omega` over `Int` | `simp` | induction with `omega` |
|---|---|---|---|
| Lean | 143 | 122 | 199 |
| LeanForth now | 145 | 123 | 201 |

The checks of imported constants are left out of the count: Lean does not make them, and how many there are depends on what was checked before. Counted in, they add 57,000 to the `ring`
above and 103,000 to the `linarith`, both then over Lean's own figure, so a file could stop here that passes in Lean.

## 13. The most called short words, compiled in place (2026-12-26)

The time of a check is spread over very small words, each a call that costs more than its work (section 2). The 110 most called short words of `src/lib`, `src/core`
and `src/kernel` are therefore defined with `macro:` ([FORTH_LIBRARY.md](FORTH_LIBRARY.md#short-words-compiled-in-place)): on Gforth 1.0 a word that uses one holds
its body. Nothing else changed: the same steps, verdicts, messages and memory limits.

**How they were chosen.** Every call was counted, not sampled: a check with Gforth's block counters on, of 7,498 declarations of Mathlib (14.0 thousand million calls) and of
all of `Init` (272.9 thousand million). Of the words whose body may stand in another word (no `EXIT`, loop, return stack, locals, `EXECUTE`, `THROW`) and has at most 25
words, words in place counted by their own bodies, those with the largest share of all calls in one of the two runs were taken. They make 58 % of the calls in the
first run and 60 % in the second, and both runs rank them nearly alike. The table, the tools and the hot words that stay calls, with the reason of each:
[measurements/words-in-place-2026-12-26](measurements/words-in-place-2026-12-26/README.md).

| `check --jobs 1`, gforth-fast | Steps, each | Instructions before | after | |
|---|---:|---:|---:|---:|
| 7,498 declarations of Mathlib | 33,756,385 | 343.2 G | 248.2 G | -27.7 % |
| 30,180 declarations of Mathlib (`zmod`) | 503,775,208 | 5,100.6 G | 3,691.2 G | -27.6 % |
| all of `Init`, 59,349 declarations | 654,719,715 | 6,536.3 G | 4,690.5 G | -28.2 % |

Every declaration has the same verdict, steps and axioms before and after, in all three; so have the 2,433 right and wrong declarations of five
small inputs (1,786 rejected, 4 stopped by the step limit, 26 relaxed), with their messages. In processor seconds, three runs of each in turn on a machine with a load of 4 to 5: the first row
took 37.0 s before and 25.2 s after, -32 %.

**What it costs.** Loading `src/main.fs` takes about 0.02 s longer (0.25 s) and 0.23 MB of dictionary more (5.20 to 5.43 MB). A call left out is a word that a profile no longer shows: its time is in its users.
On Gforth 0.7.3 and while coverage is counted the words are calls.

**A further word** (the rule of this first round; section 14 has the one in use) is worth it when a run calls it about as often as the last of the table (0.13 % of all calls); measure it with the tools named above, and judge the
gain by instructions, which repeat to 0.02 %. With the 170 words above 0.07 % and bodies of at most 14 words the first row gave 247.4 G, with the first 110 of
those 256.4 G: the few longer bodies (`hash-fmix`, `lf-tin-record`, `lf-term-at`) count for more than many rare words.

## 14. The same for `elab`: 289 more short words (2026-12-27)

Section 13 counted `check`. When `elab` runs a Lean file, the module files are read, Lean's own code runs and the bridge serves it, so other words are hot. Counted in the
same way on three Mathlib files and a small theorem, every word of `src/lib`, `src/core`, `src/kernel`, `src/bridge` and `src/import` that may stand in another word, has at
most 25 words and at least 0.015 % of all calls of one run is now defined with `macro:`, and 29 of `src/rt` that its own code calls or that read a field: 289 words. The
list, the tools, and the words left as calls with the reason of each: [measurements/words-in-place-2026-12-27](measurements/words-in-place-2026-12-27/README.md).

The instructions below count two steps of that day, each a commit of its own: the walks' tables ([FORTH_LIBRARY.md](FORTH_LIBRARY.md), `duo.fs`) and these words.
"After the import" is a run of the file less a run of its import line alone, with every seed's body made beforehand; the last two rows are whole runs as a user has them.

| `elab`, gforth-fast, one process | Before | With `duo.fs` | and the words in place | |
|---|---:|---:|---:|---:|
| `Mathlib/CategoryTheory/Core.lean`, after the import | 82.6 G | 78.2 G | 71.3 G | -13.6 % |
| `Mathlib/Algebra/Order/BigOperators/Group/List.lean`, after the import | 35.6 G | 34.1 G | 31.2 G | -12.2 % |
| `Mathlib/Analysis/Convex/Radon.lean`, after the import | 95.7 G | 92.4 G | 83.8 G | -12.5 % |
| a small theorem over Mathlib, `--trust-imports` | 230.2 G | 226.1 G | 203.0 G | -11.8 % |
| the three files, `--all --compare-all`, one job | 1,376.8 G | 1,349.4 G | 1,213.9 G | -11.8 % |
| the 47 files of `Mathlib/Logic`, the same way | 3,337.0 G | 3,272.1 G | 2,976.3 G | -10.8 % |

The reports of all these runs are equal but for times and memory: every status, verdict, list of axioms and comparison with Mathlib's own module files.

**What it costs.** Loading `src/load/elab.fs` takes 0.18 G instructions more (2.16 to 2.34 G) and 0.25 MB of dictionary more (4.20 to 4.45 MB).

**Where it stops.** With the 106 words above 0.04 % and bodies of at most 13 words `Core.lean` takes 74.2 G after the import, with 129 above 0.04 % and at most 25 words
73.4 G, with these 71.3 G: the many rarer words still pay together. A word is left a call when a test replaces it while it runs, when its body can leave early, and when the
code made of Lean's functions calls it.

## 15. Two small steps: one question for a walk, look-ups without counts (2026-12-28)

(1) `lf-env-steady` runs a word that only reads slots with one full check of the environment and the input before it, in place of one at each read
([KERNEL_VALIDITY_CHECKS.md](../design/KERNEL_VALIDITY_CHECKS.md), slice 1b): the replay of a slot's look-ups and `elab`'s walk to the axioms. (2) `htab-find` (`src/lib/htab.fs`) no
longer counts its finds and comparisons, unless a program defines `htab-counting` before it loads the file.

| Instructions, gforth-fast, one process | Before (4efd02350) | With both | |
|---|---:|---:|---:|
| `Mathlib/CategoryTheory/Core.lean`, after the import | 71.4 G | 69.7 G | -2.4 % |
| `Mathlib/Algebra/Order/BigOperators/Group/List.lean`, after the import | 31.2 G | 30.5 G | -2.4 % |
| `Mathlib/Analysis/Convex/Radon.lean`, after the import | 83.8 G | 82.0 G | -2.1 % |
| a small theorem over Mathlib, `--trust-imports` | 203.1 G | 201.0 G | -1.0 % |
| the 47 files of `Mathlib/Logic`, `--all --compare-all`, one job | 2,976.8 G | 2,908.8 G | -2.3 % |
| 20 other files of Mathlib, the same way | 10,784.0 G | 10,430.0 G | -3.3 % |
| `check` of an export of 7,498 constants of Mathlib | 217.0 G | 213.7 G | -1.5 % |

The reports of the 47 and the 20 files (3,744 declarations, all with status 0) and those of `check --json` for the 539 pinned exports of `tests/` below 8 MB, 208 of them rejected, are equal
but for times and memory, the steps of each check included. Counted before the review's repairs, which add a comparison of a few cells to each replay. Seconds were not compared: the machine was shared.

## 16. Tried and left out: a recorded name copied once in the replay (2026-12-28)

The replay of a slot's look-ups renumbers each recorded name twice, once to ask and once to compare. Keeping the number between the two (commits 70c0e7b55 and d378174ab, taken back)
gained 0.2 to 0.5 % of the instructions (the 47 files of `Mathlib/Logic` 2,909.2 to 2,897.6 G, 20 other files 10,430.3 to 10,378.4 G), all reports equal.
Too little for a change of kernel code, so it was left out; 2 to 2.5 % had been expected from a sample of one file.

## 17. Constants handed to the kernel without text (2026-12-28)

`elab` wrote each constant of Lean's memory as the lines of an export and read them back. Now names, levels and expressions fill the reader's record directly
([ADR 0030](../adr/0030-constants-without-text.md)); a declaration's own record stays a line, and `--final` still writes all of it.

| Instructions, gforth-fast, one process | Before (54e122b47) | Without text | |
|---|---:|---:|---:|
| the 47 files of `Mathlib/Logic`, `--all --compare-all`, one job | 2,907.6 G | 2,737.0 G | -5.9 % |
| 20 other files of Mathlib, the same way | 10,417.1 G | 9,662.1 G | -7.2 % |
| a small theorem over Mathlib, `--trust-imports` | 201.3 G | 185.8 G | -7.7 % |

The reports are equal but for times and memory. Seconds were not compared: the machine was shared.

## 18. The hot words counted again (2026-12-28)

Every call was counted again with constants handed over without text (section 17), for the own part of section 14's three files and for a small theorem over Mathlib, most of
which is the library's part. What is hot now:

- **Short words still called:** those that section 14's rule still allows in place have 2.3 to 2.5 % of all calls in a file's own part and 1.1 % in the library's, together.
  That way of saving is nearly worked out. What was left are words that left with EXIT; the term reads below took ELSE in its place.
- **Words hot by their work** (each block's count times its words, [work.py](measurements/words-in-place-2026-12-27/tools/work.py)): the reader of module files, `src/rt/region.fs`, 30 % of the work of LeanForth's own words for the small theorem and
  51 % for a small file; and the reading of the seeds, 26 to 29 G instructions for a file with nothing in it. Both are once for a process, so they are a large part of one
  theorem and a small one of a long list. In the checker's part the reads of a term (`src/core/terms.fs`) are 29 %, tables 9 %, memos 8 %, the stores' guards 6 %.
- **Functions of Lean:** none has 0.5 % of a run of `Radon.lean`. There is nothing to gain function by function.

| Step | What | One small theorem | `Core`, `List`, `Radon` after the import |
|---|---|---:|---:|
| `read-walk` ([MODULE_FILES.md](MODULE_FILES.md)) | a constructor plainly in order is read without a call; a pointer into an earlier part is not looked for in the file first | 185.8 to 173.7 G | not touched |
| `skim-next` ([SEED.md](SEED.md)) | a seed's bodies are passed over by the letter of each line | 173.7 to 170.9 G | not touched |
| term reads in place, `htab-find` | `lf-tin-at`, `lf-term-valid?`, `lf-term-identity`, `lf-term-data-word`, `lf-term-first@`, `lf-term-second@` | -1.2 % | -1.2, -0.7, -1.2 % |
| `memo-hash`, `cells=` | plain loops | -0.6 % | -0.8 %, not counted, -0.8 % |
| **all** | | **185.8 to 167.5 G, -9.9 %** | |

The output of every run is the same. gforth-fast, one process, `--trust-imports`.

| The same steps over a list, `--all --compare-all`, one job | Section 17 | With these steps | |
|---|---:|---:|---:|
| the 47 files of `Mathlib/Logic` | 2,737.0 G | 2,618.9 G | -4.3 % |
| the 20 other files | 9,662.1 G | 9,272.6 G | -4.0 % |
| **all 67** | **12,399.1 G** | **11,891.5 G** | **-4.1 %** |

Together with section 17 the 67 files take 10.8 % fewer than before (13,324.7 G), the small theorem 16.8 % fewer (201.3 G). Every report is equal but for times and memory.

**Looked at and left out.** `store-count-valid?` is 5 % of the checker's work and stays: it is the kernel's guard against a damaged store (ADR 0016, C8). The axiom report cannot remember its
answer for a slot: each declaration's line also tells how many imported constants it uses, which needs the whole walk; and the walk done twice costs 0.55 % of `Core.lean`'s own part and
0.42 % of `Radon.lean`'s. The paths of imports looked up once would save at most 0.5 % of an average file of a list (all look-ups are 4 % of one import, sampled).

**What one theorem still pays before its own work,** of 167.5 G: the seeds and Lean's initialisers 26.5 G, the import of 231,364 constants about 51 G. An index of the seeds or a saved image
would take most of the first; module files mapped at the address they were saved for, as Lean maps them, much of the second. Each is a design of its own and gives nothing in a long list.

**A warning about samples.** On a loaded machine a sample that is weighted by the time or the instructions since the last one can carry a second's work: `erase` and `string-hash` showed
18 % each that way, in one run of three, and have less than 2 %. Cap the weight of a sample, or count.

## 19. An option of the engine: bodies compiled without looking for ready-made combinations (2026-12-28)

gforth-fast has ready-made machine code for many *combinations* of words ("static superinstructions") and looks for the best of them for each piece of code that it compiles.
`elab` compiles about 94,000 of Lean's functions for one small theorem, so the search costs more than its result saves. With `--ss-number=0` it does not search.

| gforth-fast, instructions | without | with | |
|---|---:|---:|---:|
| an empty file | 26.5 G | 23.1 G | -12.8 % |
| one small theorem over Mathlib (`linarith`) | 167.5 G | 161.9 G | -3.3 % |
| `Core.lean`, `List.lean`, `Radon.lean`, each alone, with its import | 146.6, 104.8, 168.4 G | 135.7, 94.8, 159.1 G | -7.4, -9.5, -5.6 % |
| the 47 files of `Mathlib/Logic`, `--all`, one job | 2,572.1 G | 2,518.8 G | -2.1 % |
| `check` of the exports `decide`, `simp`, `omega` (`tests/front/*-slice.ndjson`) | 20.19, 44.21, 41.76 G | 19.83, 44.20, 41.72 G | -1.8, 0, -0.1 % |

The first three rows with `--trust-imports`. All reports are equal; of the 47 files 2,582 declarations. Cycles went down less than instructions over the 47 files (0.8 %).

- **Where:** `scripts/leanforth-run.sh`, for `run`, `elab` and `convert`. `elab --all` copies the running process or starts `bin/leanforth` again, so both ways have it. `check`, `replay`
  and `print` gain nothing and stay as they were.
- **Only gforth-fast on x86-64,** where it was measured. Plain `gforth` has no such combinations. Gforth 0.7.3's gforth-fast knows the option too.
- **Kept results** ([ADR 0029](../adr/0029-kept-results.md), K12) need nothing new: their key covers the start script, where the option stands, and the engine's program.
- **Others looked at:** `--tpa-noequiv` gives nearly as much in instructions and costs time for its tables; `--ss-states=1` makes the theorem 29 % dearer.

## 20. The names of a context's members, compiled in place (2026-12-28)

After sections 13 and 14 the short words of our own still called were counted again, each callee by itself, over two Mathlib files less their import:
891 million calls for `Core.lean`, 1,075 million for `Radon.lean`, about 15 % of all instructions. A quarter of them went to some 510 words of the same seven cells: the names of the
members of a check's context (`lf-term-view`, `lf-terms`, `lf-caches` ...), which add an offset to `lf-context @`. `context-record:` and its sisters
([context.fs](../../src/lib/context.fs)) now give each such name an optimizer, as `macro:` does, so that a use compiles the four words and no call.

| gforth-fast, instructions | before | after | |
|---|---:|---:|---:|
| `Core`, `List`, `Radon`, `MulAction`, `SumsProducts`, each alone, with its import | 135.7, 94.8, 159.1, 125.5, 112.7 G | 133.2, 94.3, 155.9, 124.1, 111.5 G | -1.8, -0.6, -2.0, -1.1, -1.1 % |
| the same less their import | 73.7, 34.1, 79.9, 58.1, 51.8 G | 71.0, 33.4, 76.6, 56.6, 50.4 G | -3.6, -2.1, -4.1, -2.6, -2.6 % |
| `check` of the exports `decide`, `simp`, `omega` (`tests/front/*-slice.ndjson`) | 21.19, 46.21, 43.89 G | 20.14, 43.30, 41.16 G | -5.0, -6.3, -6.2 % |

The first two rows with `--trust-imports` and `--ss-number=0` on both sides. All reports are equal.

- **Where a use stays a call:** wherever `in-place?` is false (Gforth 0.7.3, gforth-itc, coverage runs).
- **Tests:** `tests/lib/context.fs` (in place, the same address as the word's own, also after the main context has moved); `tests/core/words-in-place.fs` compares the code of each with the word's own, 1,583 words in place now; two planted faults.
- **What is left:** calls to words of 12 cells or less are still about one in six of all calls. Taking them all in would save perhaps 2 to 3 % more (estimate).

## 21. Machine code for our own words but the checker's (2026-12-28)

Slice 1 of [ADR 0034](../adr/0034-machine-code.md): `elab` and `convert` translate LeanForth's finished colon words to x86-64 code when they have loaded
([MACHINE_CODE.md](../design/MACHINE_CODE.md)). The checker's own words, and the library's for the checker, run as Forth.

| gforth-fast, whole runs as a user starts them; without (`--no-machine-code`) and with | G instructions | | seconds |
|---|---:|---:|---:|
| `New5.lean`, one theorem by `linarith` (no `module` header: imports checked) | 155.0, 128.4 | -17 % | 23.2, 20.1 |
| `Core.lean`, `List.lean`, imports checked | 168.4, 137.9; 109.2, 83.4 | -18, -24 % | 23.9, 22.7; 15.2, 14.1 |
| the same two, imports believed (`--trust-imports`) | 133.2, 103.3; 94.3, 68.9 | -22, -27 % | 19.0, 16.6; 15.1, 12.2 |
| the 47 files of `Mathlib/Logic`, `--all`, one job, imports checked | 2408, 2022 | -16 % | 348, 303 |
| a file with nothing in it but `prelude` | 23.2, 22.0 | -5 % | 4.4, 3.7 |

One run each, other work on the machine (load 8 to 11), so the counts decide. All reports are equal byte for byte (of the list but for times and sizes).

- **What it costs:** 0.45 s and 2.7 G at each start, for 9,200 words and 1.3 MB of code. So `run` does without: a small function there takes 0.4 s in all.
- **Not on** plain `gforth`, on another build of Gforth or another processor: as before.
- **What stays Forth outside the checker:** 100 words, nearly all with floating point.
- **After the review** (words of `src/core` and `src/import` that the checker's entry does not load stay threaded too) `New5` takes 129.8 G instead of 128.4 G; the other rows were not measured again.
- **Tests:** `make test-native`, `tests/cli/machine-code.fs`; 45 planted faults (`tests/mutants/faults.d/native.toml`); the unit tests that a change reaches (`make test-hosts`) and the corpus of `make test-elab` run on machine code too.

## 22. Machine code for Lean's functions (2026-12-28)

Slice 2 of [ADR 0034](../adr/0034-machine-code.md): `elab` and `convert` make x86-64 code of each of Lean's functions at its first call, where they made a Forth word of it
([MACHINE_CODE.md](../design/MACHINE_CODE.md), "Lean's functions"). The checker's words still run as Forth.

| gforth-fast, whole runs as a user starts them: `--no-machine-code`, slice 1, slices 1 and 2 | G instructions | against slice 1 | seconds |
|---|---:|---:|---:|
| `New5.lean`, one theorem by `linarith` (imports checked) | 155.0, 129.8, 125.9 | -3 % | 21.2, 19.5, 18.2 |
| `Core.lean`, imports checked | 168.4, 139.0, 127.2 | -9 % | 24.3, 22.1, 17.3 |
| `List.lean`, imports checked | 109.2, 84.6, 78.1 | -8 % | 15.7, 13.7, 11.8 |
| `Core.lean`, imports believed (`--trust-imports`) | 133.2, 104.4, 92.5 | -11 % | 19.3, 18.2, 14.7 |
| `List.lean`, imports believed | 94.3, 70.0, 63.5 | -9 % | 13.6, 11.7, 9.5 |
| the 47 files of `Mathlib/Logic`, `--all`, one job, imports checked | 2408, 2022, 1792 | -11 % | not comparable |

One run each, other work on the machine (load 5 to 7), so the counts decide. All reports are equal byte for byte (of the list but for times and sizes, and
`"machineCode"`, which was added after its first two runs; those are section 21's, before the repairs of the review).

- **Why `New5` gains least:** it calls about 80,000 functions once or a few times each; making their code takes as long as making Forth words of them.
- **Cycles go down more than instructions** (`Core.lean` 102.6 to 78.6 G, -23 %): fewer indirect jumps and fewer reads and writes of the stack.
- **Left out, as they gave less than 1 % each:** arrays, hashes and a closure's call in place.
- **Tests:** random programs of the intermediate language run both ways (`tests/il/native/`), `native.fs`, `random.fs` and `forms.fs` there, 27 planted faults (`tests/mutants/faults.d/native-lean.toml`), the unit tests on the host "machine code", half of the corpus of `make test-elab` (parts 1/4 and 3/4).

## 23. Machine code for the checker's words, and how far native Lean is (2026-12-29)

Slice 3 of [ADR 0034](../adr/0034-machine-code.md): the checker's words get machine code as our other words do. It is switched on since the owner's yes of 2026-12-29, for
`--final` too; the column *all three* is what a user gets. All three columns contain the third batch (ADR 0033 and others), so their
figures are lower than those of section 22.

Whole runs of `bin/leanforth elab FILE` on gforth-fast as a user starts them, one thread, the middle of three rounds taken in turn, load 3.0 to 4.0 on 10 processors; Lean is
4.35.0, `lean -j1`, the same files in the same hour:

| File, imports checked | Forth alone: G, s | slices 1 and 2 | all three | native Lean: G, s |
|---|---:|---:|---:|---:|
| `New5.lean`, one theorem by `linarith` | 137.6, 15.1 | 109.5, 13.0 | 80.7, 9.3 | 3.0, 1.1 |
| `CategoryTheory/Core.lean` | 147.9, 16.9 | 107.9, 12.1 | 85.5, 9.8 | 10.0, 1.9 |
| `Order/BigOperators/Group/List.lean` | 104.7, 12.3 | 74.7, 9.0 | 65.8, 7.9 | 6.1, 1.3 |
| `Analysis/Convex/Radon.lean` | 554.7, 65.5 | 494.8, 57.9 | 279.2, 31.0 | 8.9, 2.1 |
| `Data/Nat/Digits/Defs.lean` | 350.8, 39.8 | 303.9, 33.9 | 182.6, 19.4 | 9.1, 1.9 |
| the 47 files of `Mathlib/Logic`, `--all`, one job (one round) | 2103, 221 | 1497, 139 | 1012, 110 | 187, 44 |

Native Lean believes the theorems of the module files it imports; LeanForth checks those that the file rests on, unless it is told to believe them. So the work that both do is the
file itself, imports believed (`--trust-imports`), less a file with the same imports and nothing else:

| After import: G, s, and times native Lean | Forth alone | slices 1 and 2 | all three | native Lean |
|---|---:|---:|---:|---:|
| `Core.lean` | 61.6, 7.8: 7.7 and 6.6 times | 40.8, 4.4: 5.1 and 3.7 | 30.3, 3.1: 3.8 and 2.6 | 8.0, 1.2 |
| `List.lean` | 32.0, 4.0: 7.6 and 6.0 | 20.3, 2.1: 4.8 and 3.1 | 17.0, 1.8: 4.0 and 2.7 | 4.2, 0.7 |
| `Radon.lean` | 68.1, 9.4: 11.6 and 9.0 | 45.8, 5.4: 7.8 and 5.2 | 32.7, 3.7: 5.6 and 3.5 | 5.9, 1.1 |
| `Digits/Defs.lean` | 61.4, 8.5: 8.9 and 7.7 | 38.7, 4.4: 5.6 and 3.9 | 30.8, 3.4: 4.5 and 3.0 | 6.9, 1.1 |

- **Which slice gives what.** Slices 1 and 2 take 33 to 37 % of the instructions after import away, and all three 47 to 52 %. Slice 3 gives most where many imported proofs are checked: `Radon.lean` 495 to 279 G, 58 to 31 s.
- **`New5.lean` has no factor after import:** Lean needs 0.16 G for the theorem, too little beside its start. LeanForth needs 60 G there (31 with all three): it calls about 80,000 of Lean's functions for the first time, and each is made at its first call.
- **The start** (a file with the same imports and nothing in it) is 5.6 to 6.8 s here, against 0.7 to 1.1 s; no slice changes the reading of module files, only the words that do it.
- **Results:** the reports of the three columns are equal byte for byte but for the last line, which says how the checker ran; the records of the 47 files are equal but for times, sizes and the fields that name the way. Native Lean ran the 47 files one after the other, each with its own start; LeanForth reads their imports once.
