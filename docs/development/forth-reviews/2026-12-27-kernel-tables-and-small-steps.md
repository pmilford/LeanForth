# Forth review: the kernel's tables as Lean's, and the small speed steps (2026-12-27)

Ranges: `15f0a436b..cb16691a5` (branch tr-kernel, part K), `15f0a436b..d7c520fee` (branch tr-small, part S), and three
commits that the log never named: `11037c550..4780bd9d8`, `3a5441142..32af83251`, `45fe4e761..86bce512a`. Read on the
joined head `96a91f660`. The text reader (`15f0a436b..tr-text`) has a review of its own.

**Findings: 0 high, 2 medium, 6 low. GO WITH CHANGES.** No wrong body, no wrong acceptance and no lost refusal was found.
Reviewer: independent Forth reviewer (Opus 5.6, high effort). This is no substitute for the owner's gate on Amendment 13.

## The three questions about part S

1. **Can a body read late be another one than the body read at the start? No case found.** The skim and the reader agree on
   where a body ends whenever the reader succeeds: `C` opens as many bodies as its last field says and ends one, `J` opens
   one, `R G Z` end one, every other line none, and the reader asks that nothing follows the count (`line-done`). So the hash of
   the skimmed lines is the hash of the lines read late. A late reading counts only with the letter F at its place and the
   same 64-bit hash. The text is in memory by then: only a file changed between the two readings of the load can differ, and
   it meets the same two tests. (The hash guards against accidents, not against somebody who makes a collision; a seed is untrusted.)
2. **A damaged seed that was refused at the start** is refused at the start or at the body's first use, never run. 27,000
   damaged seeds (3,000 of `run.seed`, 24,000 of a small one; 12,000 of these on `gforth-fast`) were read both ways. None that
   the full reading refuses came through the skim and the late reading, and the outcome was the same each time. The one difference is
   the other way round (L2). What is wrong is the *status* in one place (M1).
3. **The relocation refuses what it refused.** 12,000 damaged files (`RegionFixture.olean` and a made file with every
   kind of object) gave the same answer, text for text, on `15f0a436b` and on the batch. The 2,995 that are read gave the same
   hash of the relocated buffer. Every refusal text that one file alone can cause was among them, but for version 3.

## Findings

### M1 (medium, part S). A malformed body that an initialiser needs ends with status 5, not 4

`src/il/load.fs:185` (`init-try`), `src/il/run.fs:260` (`init-stop`). `init-try` catches the reader's THROW as if the
initialiser had failed, so `run` and `elab` stop with 5, a fault of ours. `SEED.md`, `RUN.md` and `ELAB.md` promise 4 (3 for one
nested too deep), and before the change it was 4. Every constant that is not a closed term is initialised so.

Case: a private copy of `init.seed` with line 592 `V 1 tagged num 0` changed to `num 12a` (`instInhabitedNat`). `elab` on
`theorem t : 1 + 1 = 2 := rfl` gives 4 and the line at `15f0a436b`, 5 at the batch. `run` does the same with a seed of one bad constant, and
with a constant that calls a function whose body is bad. A closed term (`L`) and a plain call give 4, as they should.

Repair (tried in a private copy: the cases give 4, `il.fs` and `run-cli.fs` pass):

```forth
\ load.fs, in /loader, after ld-first-failed
  field: ld-first-code       \ and its THROW code
: first-failed ( ld info code -- ld ) 2 pick ld-first-code cell-first!
  over ld-first-failed cell-first! ;
\ init-failed: `2r> drop first-failed` becomes `2r> first-failed`
: load-failed-code ( loader -- code ) ld-first-code @ ;
\ run.fs, body-status moved before these
: init-status ( code -- n ) seed-thrown if body-status else drop 5 then ;
: init-stop ( code info -- ) ." leanforth run: the initialisation of " info-name@ type
  ."  failed" cr init-status stop ;
: init-check ( rn -- ) rn-ld @ dup load-failed-code swap load-failed ?dup
  if init-stop then drop ;
```

Test, in `tests/il/run-cli.fs`: a seed with `F Cli.c tobj 0` / `V 1 tobj num 12a` / `R 1` gives 4, a too deep one 3. Planted
fault: `init-status` always 5.

### M2 (medium, part K). Nothing tests an unknown constant that is applied at a projection's head

`src/kernel/iota.fs`, `lf-iota-proj-known`. Lean takes the head of the application (`get_app_args`, then `env().get`), and so does the
code (`lf-whnf-head`): it is right. But with `lf-whnf-head` left out, `iota.fs`, `check-block.fs` and `lean_tables.py` all
pass. `(hidden a).1` would then be stuck again where Lean stops, the very fault that this change repairs. Test (proved: it passes, and fails
with the fault), in `fields` of `tests/core/iota.fs`:

```forth
  T{ missing-node sort-node lf-term-app cs-must known?
     -> lf-diag-unknown-constant outcome-rejected }T
  T{ missing-node sort-node lf-term-app cs-must proj-of whnf-of -> -1 outcome-rejected }T
```

Planted fault `iota-proj-head-applied`: `  lf-whnf-head dup lf-whnf-const? 0=` to `  dup lf-whnf-const? 0=`.

### L1 (low, part K). `lf-lit-span?` lets a sum past the largest cell through

`src/core/literals.fs:83`. `first + n` wraps to a negative number, which is not `>` the count. `max-n 1 0 lf-lit-check` answers ok (the
cell before the slab is read). `1 max-n 0 lf-lit-check` answered ok at `15f0a436b`; now it is a memory fault, since `lf-lit-enter` hashes that many limbs.
A term's fields are 32 bits wide, so no input reaches it on a 64-bit host. But the word is what "the kernel trusts", its comment promises that the
limbs lie in the slab, and the repair is one letter (tried: all three cases invalid, `literal-places.fs` passes):

```forth
  + lf-lit-limbs slab-count 2dup u> if 2drop false exit then
```

The test beside it, `90 a1 max-n lf-lit-at? -> false`, passes only because the wrong cell holds another number. Add
`T{ max-n 1 0 lf-lit-check  1 max-n 0 lf-lit-check -> outcome-invalid outcome-invalid }T`.

### L2 (low, part S). A space at the end of a `C` line is refused by the skim and taken by the reader

`src/il/seed-read.fs`, `skims-c`: `field-last` gives the empty text after the space, while the reader's `line-done` takes an empty rest. So
`C Bool 1 u8 2 ` loads with `--verbose` (and did before), and is refused without it. No seed has such a line. All 65 differences in the
27,000 seeds have such a line. Better refused by both: `line-done` could ask for an empty line without a space; or a sentence in the header.

### L3 (low). Three words whose loss no test notices

Each test below was run: it passes on the code and fails with the fault.

- `body-skim`'s `line-done` (an `F` line with a field too many is then refused only at the body's first use), `tests/il/il.fs`:
  `T{ 1 sp# +! seed{ s" M Sp.A 0" l+ s" F Sp.x tobj 0 9" l+ s" Z" l+ sp-end sp-load -> outcome-invalid 3 }T`
- the top limb in `lf-lit-span?` (`0<>`; older code, now also the guard of the table), `tests/core/literal-places.fs`:
  `T{ lf-lit-forget units 0 a1 lf-lit-kept 2drop 1 0 lf-lit-check lf-lit-entries -> outcome-invalid 0 }T`
- the teardown of `lf-lit-table`: without it each freed context leaves the table's blocks. In `literal-places.fs`, which has `heap-watch.fs`:

```forth
variable held
: ctx-blocks ( -- n )
  live-blocks @ held !  lf-context @ context-new throw dup context-use
  lf-lit-forget 5 a1 lf-hterm-lit if 2drop then
  swap context-use context-free throw  live-blocks @ held @ - ;
T{ ctx-blocks -> 0 }T
```

### L4 (low, part S). One rule in two words

`body-status` (`src/il/run.fs`) and `bad-seed` (`src/cli/elab.fs`) both turn the reader's outcome into 3 or 4; `elab.fs` loads `run.fs`
already. With M1 there would be a third place. Let `bad-seed` end with `msg-new why! body-status ;`.

### L5 (low, `86bce512a`). `stray?` holds two questions and nested IFs

`src/bridge/session.fs:512`. The answer is right (its two faults and one of mine are caught). As two words:

```forth
\ Whether the library's constant of that name is another one than cinfo.
: another's? ( cinfo name -- flag )
  ks-library-of dup if one-constant? 0= else 2drop false then ;
: stray? ( d -- flag )
  dup ks-library? 0= if drop false exit then
  lf-input-name lean-name {: n :}
  n kenv-finds dup if n another's? else drop true then  n dec ;
```

### L6 (low, part S). Texts

- `tests/lib/fields.fs:40` defines `decoded=` a second time with another stack effect (Gforth warns); call it `decoded-as`.
- `load.fs`, `body-record?`: a file written over between the two readings of the load can also be told as "malformed", when no record begins at the
  place. Right to refuse; `RUN.md` says only "reported and not run".

## The answers to the trust review (`39e4a5527`)

| Finding | There? |
| --- | --- |
| M1, figures without a run | yes: `verdict-version.fs`, entry 10, names `572f87ddb` and `191d3baf9`; the runs of Init and ZMod are in the author's notes with the same figures. I did not repeat them |
| M2, *unknown* for *rejected* | yes: both places of Amendment 13 say *rejected* |
| M3, no literal ever refused | yes: `starve` refuses every allocation, fault `lit-kept-no-room` |
| L1, `--trust-imports` | yes: `ELAB.md`, with the three cases; `modules.txt` holds `trusted 6` for each |
| L2, the group's restart | yes: `left-over`, `member-anew`, faults `mut-restart-lost`, `mut-restart-no-rollback`, `mut-member-keeps-tables`; my own (rollback without the new job) is caught too |

`lf-check-restart` and `lf-cache-admit` are gone from source, tests and scripts.

## The three small commits

`4780bd9d8` (`.not-leans` beside Lean's errors; `mutants.py` reads a process's status with bytes that are no UTF-8, and starts its watch inside
`try`): nothing to say. `32af83251`: in source a comment only. `86bce512a`: L5.

## Tests by class

Pass and fail with each outcome, malformed input, resources (allocations refused, memory limit, depth) and state are there for the new words of both
parts, but for M1, M2 and L3. Interfaces: `run-cli.fs`, `elab.fs`, `modules.txt`. Planted faults: 37 in `lean-tables.toml`, 21 in `tr-small.toml`. Of 28 of my
own, 20 were caught by the focused tests, two change nothing (`$7f` in `utf8-first`; one planted wrongly) and one (`lf-lit-claim` without its charge) is an older fault of `faults.toml`. The
rest: M2, L3 (three), and a thunk's fixed part taken as a header, which reads up to 16 bytes past the end of the file and then refuses it all the same.

## Reuse

Searched: `LIBRARY_WORDS.md`, `FORTH_LIBRARY.md`, and `src/` by name and shape for the last field of a line, the last byte of a kind, digit tests, hashes of
cells, tables with an admit hook, THROW codes as outcomes. `check-duplicates.py` (none new or grown) and `check-lib-callers.py` pass. Good: `before-last-char` under
`dotted-parent`, `bignum.fs`'s own digit test gone, one `lf-meter-admit` for both tables, `memo.fs` for the literals. Left: L4. No library is without a caller.

## Re-entrancy

New state: `lf-lit-table`, a context record with teardown, emptied when a check begins; `seed-skims`, a field of a reader's record, written once
after opening. No new global. The `macro:` words hold none.

## Forth style

`forth-metrics.py --words 10` on 23 changed files: 2,363 words, 99 % of at most five lines, none over ten, none without a stack comment. The longest are older words of `iota.fs` (`lf-iota-expand`, `lf-iota-eta`, `lf-iota`, nine lines). The ratchet holds. `lf-cwc-keeps?`, `skimmed`
and `lf-lit-at?` are short and say Lean's line or the reason. Nothing beyond L4 and L5.

## Run, and not run

Run, on private clones of `15f0a436b` and `96a91f660`: eleven focused test files (tests/core: literal-places, iota, check-mutual, check-declaration; tests/lib: bytes, decimal,
fields, bits; tests/il: il, run-cli; tests/rt/region) on Gforth 1.0; the two comparisons above; 28 faults;
`run` on five small seeds and `elab` on one damaged copy of Init's seed; `lean_tables.py` with M2's fault; `check-duplicates`, `-lib-callers`, `-outcome-steps`, `-portable-forth`,
`-layers`, `-doc-links`, `-adr-status`, `-verdict-version --base 15f0a436b`, `lib-index --check`: all pass.
Not run: the recorded suites, 0.7.3, Init and ZMod, pinned Lean itself (Lean's source was read for M2), `make cover-changed`.
Uncertain: seeds were damaged by line, field and byte, not by a file changed while it loads; that case rests on reading the code and on the tests that move a record's place.

## Answers (2026-12-27, by the author of part S, for both parts, on tr-batch)

- **M1 done** as proposed: the loader keeps the first failure's THROW code (`load-failed-code`), and `init-status` gives a body that cannot be read its own status. Tests in
  `tests/il/run-cli.fs`: the initialiser's own body (4), one nested too deep (3), a function that it calls (4), and `--keep-going` with another failure first (5). Through `elab --all`
  with a damaged copy of the test's seeds: `tests/cli/elab-runs.fs`. Run by hand: the review's case, `elab` with line 592 of a private copy of `init.seed` changed, gives 4 and
  names `instInhabitedNat`; with the seeds unchanged it gives 0. Faults `small-init-body-status`, `small-init-first-code`.
- **M2 done**: the two tests in `tests/core/iota.fs` and the fault `iota-proj-head-applied`. `src/kernel` is not changed.
- **L1 done**: `u>` in `lf-lit-span?` (`src/core/literals.fs`), the test and the fault `lit-span-signed`. It is the one change to the kernel's code.
- **L2 done, refused by both**: any line of a seed that ends in a space is refused at that line, read or passed over. None of the three seeds and none of the tests' has such a line
  (counted). `SEED.md` says it; fault `small-line-ends-in-space`.
- **L3 done**: the three tests, with the faults `small-skim-head-field`, `lit-span-top-limb` and `lit-table-teardown`.
- **L4 done**: `elab` takes `run`'s `body-status`.
- **L5 done**: `another's?` and `stray?`, as proposed.
- **L6 done**: `decoded-as`; `RUN.md` says "as changed or as malformed".
- The thunk's fixed part taken as a header, in "Tests by class", is not planted: as the review says, the file is refused all the same, so no test could tell.

## Second look (2026-12-27)

The reviewer of this page read 7ee1a9745 and 51141ef7c: **GO**, M1, M2 and L1 to L6 closed, nothing new. 15,000 damaged seeds, read with the bodies passed over and read at the start,
gave no difference (30 before the repairs). The trust reviewer of the kernel repairs read L1's comparison: **GO**, it accepts nothing that was refused and reads past no end.
