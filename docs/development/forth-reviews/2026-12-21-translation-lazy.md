# Forth review: compile a seed body at its first use (tr-lazy)

Reviewer: independent AI review (Opus 5.6), 2026-12-21. It does not replace the owner's review gates.

Range `35d51b4b..26e102ac` (one commit, branch `tr-lazy`), read from `git archive`. Findings: 1 high, 2 medium, 6 low.
**Verdict: do not merge until A1 and A2 are fixed.** (Part A of the report; part B, of int-small-fixes, is not here.)

## A1 (high, demonstrated): a constant that does not compile is read as 0, and the run reports success

`src/il/emit.fs:302` `const,` with `src/il/load.fs:279` `exported` and `src/il/emit.fs:194` `callee-noted`.
An X record compiles its function while the seed loads (`exported` -> `made`). A constant that the function reads has kind
info-constant and a cell of 0, but its body is not compiled yet, so `const,` compiles a plain `cell @`. When the initialisation
then finds that the constant does not compile, `init-one` skips it without counting a failure. The function reads 0 for ever.

    M P.A 0
    F P.c u64 0            <- its body calls P.none, which nothing declares
    V 1 u64 fap P.none 0
    R 1
    F P.f u64 1 1 0 u64
    V 2 u64 fap P.c 0
    R 2
    Y P.f 1 UInt64 UInt64
    X P.f lean_il_probe_f
    end 1 2 0

`bin/leanforth run --seed c.seed P.f 5`: base: "call of a declaration that did not compile: P.c", THROW -4411, status 5.
Branch: prints `0`, status 0. With a `tobj` constant: THROW -9 (bad memory address) without a name. Without the X record both are right.
None of the constants of Init and Std fails to compile today (`--stats`: 0 failed), so this needs another seed.
Fix, run on a copy (both seeds then stop as on the base; `tests/il/il.fs` passes):

    \ A constant's value, its body compiled first or the THROW of one that does not compile.
    : const-made@ ( info -- v ) made-usable info-cell @ @ ;
    : const, ( info -- ) dup info-lazy @ if literal, postpone lazy@ exit then
      dup info-maker @ if literal, postpone const-made@ exit then
      info-cell @ literal, postpone @ ;

Add this seed to `tests/il/run-cli.fs` and a planted fault that removes the second line.

## A2 (medium, demonstrated): a seed written over during a run gives another body silently

`src/il/load.fs:216` `same-decl?` compares only the name. `load.fs:23` says "never another one", and `docs/user/RUN.md:85`
says such a function "is reported and not run". Neither holds when the record at that place has the same name.
- Command line: `run --seed live.seed --seed init.seed P.f 1`, with `live.seed` copied over (`num 7` -> `num 8`) while Init loaded:
  the branch prints 8 with status 0, the base 7.
- Unit probe: the new record takes 2 parameters instead of 1. `emit-code` overwrites `info-arity`, the callers pass one argument, and
  the body took a cell of its caller from the data stack; no message.
Fix: keep a hash of the F record's lines (`bytes-mix` of lib/bytes.fs, folded in `read-line`) beside `info-at`, and compare it in
`body-read`. If its cost on lean.seed is too high (not measured), at least compare arity and type and correct both texts.

## A3 (medium, demonstrated): a seed can no longer come from a pipe, and the message blames the seed

`src/il/load.fs:346` `seed-files` opens the name twice. `run --seed <(...) P.f 5` printed 3 on the base; the branch says
"a seed file that cannot be read or is malformed, line 1", status 4. Fix: refuse a file that cannot be positioned, with that
reason, before reading (a `reader-seek` that fails already tells), and one sentence in RUN.md.

## Low

- **A4** `src/il/stubs.fs:58` `function-stub` stores `info-xt` before the stub has its action. With about 40 bytes of dictionary left
  the inner `stub-word` THROWs; the callee then keeps an xt whose call prints "deferred word perform is uninitialized" and
  returns its argument as the result. Hardly reachable in a real run (the dictionary is then full). Fix: write the record last:
  `noname defer latestxt over ['] run-function stub-word over defer! over info-xt ! info-function swap info-kind !`
  (run on a copy: il.fs and program.fs pass; the full dictionary not tried again).
- **A5** Tests missing (three of my eight planted faults survived every test file I ran, below):
  E after Q (`emit-decl` clearing `info-maker`; the base failed there, the branch is right: `qe.seed` gives 42);
  `sources-free` closing its files; `image-made` on an image declaration whose body does not compile (`program.fs:217`).
- **A6** `src/rt/heap.fs:25-26` still says that lean-code's words and the info records are read-only after the seal.
- **A7** `src/il/load.fs:28` "a name declared later in the seeds is then known" is not true of an exported function: it is compiled
  at its X record, and a callee declared later without a Q record makes it fail for good.
- **A8** A full dictionary or arena during a run is now reported as "call of a declaration that did not compile: NAME"; the
  reason (`emit-why`) is not printed. Fix: print `why-text` with the name in `body-compile` when `emit-code` fails. By reading.
- **A9** Return-stack overflow while a body compiles: THROW -5, the maker stays and the body compiles at the next call (right).
  At some depths the process spins instead. A control without LeanForth code (a file read under two CATCHes) does the same, so
  it is Gforth's; the branch only adds places where it can happen. No fix asked; a line in BRIDGE.md or RUNTIME.md would do.

## What I attacked and found right

- Second call after a THROW, recursion, a closure from a stub's xt, two callers of one stub, closed terms, Q without F: by reading and
  by the author's tests. A stub's xt goes on to the compiled word (`forward-done`), and `defer!` works on both engines.
- State: a compile leaves the data stack as it was; nothing in src/rt keeps an open structure at HERE; the arena is emptied only by
  records, whose names and signatures are in the dictionary; the reader of the bodies has its own buffer. src/rt starts no process.
- Offsets are doubles, taken before the record's first field is read; a deleted or renamed seed stays readable (open file). Over
  2 GB: by reading only.
- Refusals: Init's seed without its end line is refused by both versions (status 4; 0.9 s against 2.0 s). No damage that was
  *refused* at load is now accepted. A body that is well formed but does not compile (a wrong number of arguments) was never
  refused, only counted; calling it gives status 5 in both versions.
- Init alone, `Nat.toDigits 2 10`: same output, 1.4 s and 68 MB against 2.1 s and 139 MB (one run each, busy machine).

## Reuse

Searched LIBRARY_WORDS.md and `src/` for `reposition-file`, seek, stub, `noname defer`, hash and file words. `check-duplicates.py`: 187
baseline groups, none new or grown. `check-lib-callers.py`: clean. `reader-seek` has a caller; `sec-seek` (lib/sections.fs) seeks a bare
file, not a buffered reader, so it is no copy. The stub words of program.fs were moved, not copied. No blocking finding.

## Forth style and state

`forth-metrics.py` on the 9 files: 688 words, 80% of 1-2 lines, 19% of 3-5, none longer, none without a stack comment, no line over 90.
stubs.fs: 13 words, no global. No new module-level state; what is written after the seal (dictionary, info records) is stated in
stubs.fs and RUNTIME.md with the one-task assumption. No style finding.

## Run and not run

Gforth 1.0.0 (gforth; gforth-fast and 0.7.3 where named). Exit 0: tests/il/il.fs (all three hosts), tests/il/run-cli.fs, tests/lib/bytes.fs.
Eight planted faults against il.fs, run-cli.fs, lib/bytes.fs, bridge/imports.fs, and the survivors against il/program.fs,
il/bridge-calls.fs, il/seed-open.fs: caught trace-not-all, voids-lost, eof-kept, function-xt-not-made; survived self-callee
(harmless: one stub too many), sources-not-closed, image-not-made, extern-maker-kept.
Not run: the seeds of Std and Lean together, the front-end, import and Mathlib cases, any tier, coverage, the author's own faults,
the author's 31.9 s -> 10.9 s and 2.15 GB -> 464 MB, a seed over 2 GB, a stub first called inside a Lean task.

## Fixes (by the author, on int-next, 2026-12-21; not re-reviewed)

- **A1**: a read of a constant whose body is not compiled yet compiles as `constant-value`, which makes it first; the same word
  serves every caller. A constant that a Q record announces and nothing declares THROWs too, where it was read as 0.
- **A2**: a hash of each record's text (`murmur64a` of `src/lib/hash64.fs`, whose unaligned fetch became faster) is kept and
  compared: 0.3 s of 7.8 s for the three seeds (3.7%, four runs each in turn).
- **A3**: a pipe is refused before it is read, with that reason (status 4). **A4**: the record is written last (by reading; a full
  dictionary could not be tested reliably). **A5**: the three tests. **A6**, **A7**: texts. **A8**: the reason is printed on
  standard error, and a full dictionary is "no room". **A9**: a note in RUNTIME.md.

# Re-check (2026-12-21): range `9e1cb968..c85b20bd` (branch int-next, 3 commits, from `git archive`)

Findings: 0 high, 2 medium, 2 low. **Verdict: A1 as reported, A2 and A3 are fixed. Remove R2 (one file) and fix R1 before the merge;
R1 is a rest of A1 that only a malformed seed reaches.**

## R1 (medium, demonstrated): a constant that reads a later one still gives 0 with status 0

`src/il/emit.fs:305` `constant-value`. `F P.a` = `fap P.b`, then `F P.b` = `num 5`, and `P.f` reads P.a: the version before lazy
bodies stops with status 5; this one prints 0, status 0. The same for two constants that read each other. P.b's body compiles, so
`made-usable` is content, but its cell is not written yet. The dumper would announce such a name by a Q record with 0 parameters:
none of the 1,917 Q records of Init, Std and Lean has 0 parameters, so today's seeds do not reach it.
Fix, run on a copy (both seeds stop with status 5; il.fs, program.fs, run-cli.fs, bridge-calls.fs pass; Init and Std initialise). It
works because `init-one` makes a constant before it writes the cell, so one still to be made was never initialised:

    : constant-value ( info -- v )
      dup info-lazy @ if lazy@ exit then
      dup info-maker @ >r made-usable r> if failed-call then info-cell @ @ ;

It needs its own message ("read before it is initialised") instead of `failed-call`'s, a test and a planted fault.

## R2 (medium): a stray file `o` (5,685 lines, a dumped seed of tests/il/fixtures/Run.lean) is committed at the root

Added by d827f689. Remove it by name.

## R3 (low, demonstrated): a body whose second read is interrupted is lost for good, and the seed file is blamed

`src/il/load.fs` `body-read`. (a) A return-stack overflow inside `seed-record` is caught there and becomes `body-lost`: "its text in
the seed file is not the one that was loaded" (seen at one depth of 100); later calls fail too, with room. (b) `field-decode`
decodes in the reader's buffer, so a record with a %XX escape read twice from the buffer has another hash (probe: true, then
false; without an escape true, true). Fix: pass on a THROW that is not the reader's own, and have the seek of a body empty the buffer.

## R4 (low): a constant announced by Q and then declared by an E record

A function compiled between the two reads it through `constant-value`, and the run stops with THROW -9 without a name (before: 0, status 0).
No seed has a Q name declared by E. Fix with R1: refuse a record that has no cell.

## The questions

1. **A1**: closed for an X function, an initialiser, a closure, and a function compiled before the constant's failure (seeds c, cobj, init,
   clo: status 5 with the constant's name and reason). A boxed twin is a function like any other, and an import's constant is a closed
   term of its own (`constant-stub`): by reading, and program.fs passes. Not closed for a cycle or a later constant: R1.
2. **A2**: closed. Load and second read use the same word (`record`), from the record's first line to its last, line feeds left out but
   each length mixed in. An edit elsewhere that keeps the offset leaves the same text, so the same body; one that moves it gives
   another text, refused. The live-seed run that printed 8 now stops with status 5 and the reason. What is left is a 64-bit collision.
3. **hash64**: 6,600 comparisons on each of gforth, gforth-fast and 0.7.3 (lengths 0 to 64 at offsets 0 to 7 with three seeds, long
   texts, random bytes, bytes over 127, all 255): 0 differences. No fetch past either end: texts of 0 to 199 bytes that end at, or start
   at, a page that cannot be read, no fault (gforth 1.0; the guard page was shown to trap). Callers: `string-hash`, `slice-hash`
   (rt/string.fs), `byte-array-hash` (rt/array.fs), and now `line-mix` (il/seed-read.fs), whose values live only during a run. The first
   three must equal Lean's, since Lean's own data holds them. `mix-hash` (front/std-hashmap.fs, rt/externs.fs) is unchanged.
4. **A3** closed (status 4, "a seed must be a file: a pipe cannot be read again"). **A4** closed by reading (the record is written last). **A5**: the
   faults sources-not-closed and image-not-made are now caught, and a function E after Q has its test (a constant: R4). **A6, A7** closed. **A8** closed (name and reason printed; -8 is "no room").
   A Q constant never declared: no correct seed reaches the THROW. All 1,917 Q names of the three seeds are declared later, by an F
   record. An import reads no Q records.

Planted faults, all caught: const-by-cell, hash-not-reset, sources-not-closed, image-not-made.
Exit 0 on gforth 1.0: il.fs, program.fs, run-cli.fs, bridge-calls.fs, lib/hash64.fs, lib/bytes.fs; il.fs on 0.7.3 too.
Reuse: duplicates none new, lib callers clean. Style: 776 words in 13 files, none over 5 lines; no new global but the load-time constant `unaligned?`.
Not run: the Lean seed in a run (its Q records were only read by a script), front-end, import and Mathlib cases, tiers, coverage, speed, ARM64.

**After this re-check (2026-12-21):** R1 fixed, and one step further: the proposed code still gave 0 at the *second* read of
such a constant, so it is now marked as failed (`?written` in src/il/emit.fs; tests in tests/il/il.fs, two planted faults). R2: the
branch was rebuilt without the file (`int-next2`). R3 and R4 are plan row 9.4.9q.
