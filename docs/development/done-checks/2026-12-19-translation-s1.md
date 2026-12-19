# Done check, plan 9.4.9 slice S1 (commit b4202452), 2026-12-19
Overall: MIXED. Stage: works end to end for running compiled Lean library functions on arguments, from a seed; not for the broader wording (see "cannot").
Files: seeds SCRATCH/seed/{init,std,lean}.seed; cases cases.tsv, cmp.txt, til.txt, all.out in the same folder.

C1 "A user can run sumTo 10 from the fixture seed and get 55, a bad argument refused." DONE
- bin/leanforth run --seed tests/il/fixtures/run.seed sumTo 10 -> 55, exit 0
- sumTo abc -> "an argument does not fit its type", exit 4; sumTo -3 -> same, exit 4; nosuchfn 1 -> "no declaration", exit 4 (matches RUN.md status 4).

C2 "A user can run functions of Init from a seed made by SEED.md." DONE for the 28 of 36 functions below; SEED.md works as written.
- Dumps per SEED.md step 3 (`lean --run scripts/dump_ir.lean X.seed Init|Std|Lean`, pinned toolchain binary), all exit 0. Init 6.5 s, 2.0 GB; Std ok; Lean 117 s.
  SHA-256 Init 9d7a2db9... and Std be52ba60... equal SEED.md. Lean seed is 45077f46... against SEED.md:81-82 "41cd3c56...": STALE (the S1 init-edge reorder changed it). Fix line 81-82.
  Not run: seed_compare.py steps (2, 4) and a second dump.
- 36 functions of my choice vs `lean` #eval (pinned Lean, my own file Cases.lean): 26 of 31 first batch agree byte for byte (Nat.lcm, Nat.sqrt big, Int.fmod/fdiv/pow/gcd/shiftLeft with 20-30 digit values, String.toUpper "straße_éλ", capitalize, isPrefixOf, quote, intercalate with α β γ, back, pushn "xé" 'ß' 3, List.range, Array.range, Nat.toDigits, Char.toUpper/isAlpha/utf8Size/repr on é ß ✓, UInt64.ofNatClamp, Nat.nextPowerOfTwo, reprFast on 30 digits, toSuperscriptString, Bool.toNat); plus UInt64.pow 7 30 and UInt64.modn agree. All exit 0. (First pushn miss was my wrong argument order.)
- Refused (exit 5, "the declaration did not compile", no output): String.toList, UInt64.add/mul/shiftLeft/toUInt8/log2/neg/complement, i.e. an extern called directly as NAME (E record, e.g. `E UInt64.add ... lean_uint64_add`). The same externs work when reached through compiled code (pow, modn ok). Message does not say why; RUN.md's Limits do not list "an extern cannot be NAME". Also Nat.repr, Option.getD not found / Nat.gcd, List.reverse etc. "no signature run reads" (polymorphic or extern).
- Comparison is mine to Lean; 1 case per function.

C3 `make test-il-init SEED=...` 458 of 458. DONE (with a deviation)
- I ran its recipe directly with --jobs 2 (the Makefile fixes 3; 2-process limit): `python3 tests/il/run-fixtures.py --expected tests/il/fixtures/init-eval.expected --seed-dir <mine> --jobs 2` -> "458 of 458 agree with pinned Lean, 0 need runtime words not written yet, 0 fail", exit 0, 4m49 (doc: 158 s at 3 jobs under load; plausible). The expected file is recorded Lean output, committed; I did not regenerate it. I did not run the make wrapper.

C4 failed initialiser -> status 5, no result. DONE
- run --seed tests/il/fixtures/init-fail.seed useK 5 -> "runtime word not yet written: dbg-sleep" (x2), "the initialisation of k._closed_1 failed", exit 5, nothing printed on stdout.

C5 loading numbers. DONE with small drift
- Init alone: `run --seed init.seed --stats`: 37,742 bodies, initialised 20,069 failed 0, exit 0; 0.83-0.86 s x3 (1.25 s once with cold cache), 117 MB, while a push script loaded the machine (load 4-7). Claim 0.7 s: 0.73 not reproduced under load; counts exact.
- Init+Std: 76,684 bodies, 35,509 initialised, 0 failed, 2.1 s.
- All three: 381,548 bodies, initialised 170,542 failed 2,975, 15.9 s, 2.05 GiB (2,153,032 KB), exit 5; with NAME (Nat.lcm 4 6) stops before NAME: "initialisation of Lean.Level.data._override._closed_0 failed", exit 5. Matches the claim (15 s, 2,975).

C6 timing row re-measured (scripts/il_bench.py --only collatzN,qsortN --repeat 2, exit 0, all results agree):
- Collatz 300,000 UInt64: native 0.022, lean --run 8.66, LeanForth 0.49 (whole 0.55). Table: 0.021 / 7.92 / 0.46 / 0.51.
- qsort 100,000: 0.007 / 0.44 / 0.09 / 0.14. Table: identical except 0.41 for lean --run.
- Like with like, same day, one thread each. LeanForth is ~22x (collatz) and ~13x (qsort) slower than Lean native, faster than lean --run only on those rows; on the strings row lean --run beats LeanForth (table 0.01 vs 0.09, not re-run). Never state "faster than Lean".

What a user CANNOT do (the wording may suggest):
- Cannot elaborate a .lean file, run a tactic, check a proof, or use Mathlib; `run` executes pre-compiled IR of pinned 4.35.0 only. Nothing is checked by the kernel; proves nothing.
- Needs a seed that only Lean can make: a user without Lean has no seed (seeds are not shipped; only the 4 fixtures are committed). "Lean's own library from a seed" is true only after a developer ran Lean's dumper.
- Cannot run the Lean seed's functions at all: 2,975 initialisers fail (expr-mk-data, level-mk-data missing), so any run with lean.seed stops with status 5.
- Cannot call externs directly (above), IO functions, polymorphic functions (no type argument means no signature), values over 120 columns on one line, escapes in Strings or commas in nested Strings.
- Speed: slower than Lean native by 13-100x on the rows.

Wording fixes: SEED.md:81-82 Lean SHA stale; RUN.md Limits (about line 132) add "a function that is an extern (UInt64.add, String.toList) cannot be NAME: exit 5 'did not compile'"; RUN.md:93-95 "0.73 s" is best-case, say 0.7-0.9 s.
