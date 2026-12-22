# Review of slice K3 (`elab` on files with a `module` header)

**After the review** (same day, on tr-k3; the fixes were reviewed again, [below](#re-check-of-the-repairs-6716c09c8dc64722-2026-12-22)). All eight are fixed, one commit each.
F1: the add path refuses such an Environment by its own header (`parts-hidden?`: `isModule`, or fewer modules read whole
than read), and `elab` reads the file's header with the front end's parser, so P1 is checked in two passes: `u` rejected,
status 1; R4 and R5 end 2. F2: not the fix proposed below, which an example over another imported Environment passes (case
`example-over-other-imports`, status 0 without the repair): pass 1 notes the object its Environment has for each name a declaration
uses, and pass 2 asks that the final Environment has the same; R1 and P3 end 2. F3 to F8 as proposed.

Range `39d841ba..6716c09c` (tr-k3). Findings: 1 HIGH, 1 MEDIUM, 6 LOW. Independent AI review, 2026-12-22; it does not replace the owner's word.
Probes: `/tmp/claude-1000/s/332615979086/scratchpad/k3-review/p/` (NAME.lean; `../env.sh` has the run command `both`).

## For the owner
**Not yet; one small repair is needed first, a second one should go with it.** The design is right and it holds: for an ordinary
`module` file every verdict comes from the second check, over the real proofs. I found no way to get a false theorem printed as proved.
I ran `Mathlib/Order/Basic.lean` again: status 0, all 287 declarations and 142 helpers accepted. The four "wrong as written" first
attempts are refused by Lean's kernel too, so we do not differ from Lean there.

1. The program decides whether a file needs the second check by a quick look at its first lines. That look can be wrong, and code in a
   file can also switch to Lean's shortened view later. Then the *first* check is reported: a declaration that rests on a false theorem
   of an import is printed "accepted; NOT PROVED: depends on bad" and the file ends 0. With a correct look it is "rejected", status 1.
   The words NOT PROVED keep it from being a false claim of proof, but the import was never checked, and we say it was.
   Six lines repair it; I tried them in a copy.
2. A file's own Lean code can slip in a constant X, state a theorem about it, and take X away again. If an import has a hidden X, the
   theorem is checked over that other X and printed "accepted". What is accepted is true, but it is not what the file said.

Ordinary files do neither. Both need deliberate or odd code, but a checker must not depend on that.

## Findings

**F1. HIGH. Pass 1's verdicts can be reported.** `src/cli/elab.fs:164` (`module-header?`), `:216` (`elaborated`), `:221` (`?rechecked`).
`el-module` comes from `Lean.parseImports'`, a second, simpler parser; when it raises an error the answer is "not a module". Lean's
own front end may read the header without trouble. And a file without the header may take an Environment at level `.exported`.
- `P1.lean`: `module`, `import Bad`, `import A`, `import Bang`, then a command `import!` that Bang defines. `parseImports'` reads `import!`
  as a broken import. Lean 0. Ours 0: `u: accepted; NOT PROVED: depends on bad` (`u : 1 = 2`), `t: ... depends on hid, hidT` (Lean: no
  axioms). Without the `import!` line this is case `false-hidden-proof`: rejected, 1.
- `R4.lean` (no header): `setEnv (← importModules #[Init, Bad] {} 0 (level := .exported))`, then `theorem u : False := bad`. Lean 0, ours 0.
- `R5.lean`: the same for one `example`, the Environment given back afterwards. Lean 0, ours 0. So looking at the final one is not enough.
`--strict-axioms` gives 6 for these by the code (not run). The line's "imported constants, all checked in this run" is false.
*Fix, tried in a copy (P1, R4, R5 then end 2, H1 still 0)*, in `add-decl.fs` before `ks-enter`:
```forth
: module-view? ( kenv -- flag )   \ its header's isModule
  dup scalar? if drop false exit then dup ctor-num-objs 6 < if drop false exit then
  5 ctor-get dup ctor-num-objs cells 4 + ctor-get-uint8 0<> ;
: entered ( decl -- r flag )
  kd kd-kenv @ module-view? exported-view @ 0= and if drop view-exc failed exit then ...
```
Better for P1: take `el-module` from the header the front end read, so that such a file is checked, not refused. Tests: P1, R4, R5 as
cases of `modules.txt`, and a planted fault that drops the test.

**F2. MEDIUM. Finding 1 of the design review is not fully answered: a declaration can be accepted over another constant of the same
name.** `src/bridge/recheck.fs:246` (`mine?`) calls a name smuggled only when the *final* Environment has it. Case `smuggled` pins that.
- `R1.lean`: `keepp! X 0 foo theorem foo : X = X ∧ ∃ n : Nat, n = 1 := ⟨rfl, m1⟩` adds X := 0 without the kernel, elaborates foo, goes back
  to the Environment before, and puts foo's object there. Hidden module GB has `X := 1`. Ours: `foo: accepted; axioms: none`, status 0.
- `P3.lean`: the same with an `example`; needs no replacing of objects.
The kernel does check the statement over the real X, so nothing false is accepted; the line speaks of another X than the file did.
*Fix:* in pass 1, refuse what `kenv-finds` returns when the name has no module in the Environment's `const2ModIdx` and the object is not
`ks-inserted?` (the design review's 1(b)), with `smuggled`'s text. Tests: R1, P3; a planted fault.

**F3. LOW, older than K3. An unchecked add's refusal is swallowed as a repeat.** `src/cli/elab.fs:333` (`same-refusal?`) does not compare
`refusal-checked`. `R3.lean` asks for a false `zz` with the check, drops the answer, then asks without it. Lean's second call takes it; ours
refuses, but the line is only "wrong as written", status 0, though add-decl.fs:22 says such a refusal "is never counted as refused by
Lean too". Nothing false is accepted. *Fix:* add `r1 refusal-checked @ r2 refusal-checked @ =`.

**F4. LOW. A sentence of `docs/user/ELAB.md` is false:** "`-D`: a name Lean does not know, or a wrong value, ends with status 4". A wrong
value does (`-D maxRecDepth=abc`: 4, Lean 1); an unknown name ends with 1 (`-D bogus=1`: 1, Lean 1).

**F5. LOW. The rule "exactly the module `const2ModIdx` names" has no test.** With `mp-find-in` in `seen-one` (`recheck.fs:142`) replaced by
`mp-find`, `tests/bridge/recheck.fs`, `tests/cli/elab.fs` and the cases `hidden-theorem` and `realized-twice` all pass. Any harm is small,
as two unequal constants are refused anyway. *Fix:* a unit test with a seen theorem in P and an equal one, with another proof, in Q.

**F6. LOW. Risky conditions pinned only by cases that need the seeds, or not by the two unit tests.** `needs-met` run once and `mark-over` without
`rests-over?` pass both unit tests; only `modules.txt` (`name-of-unseen`, `realized-twice`) catches them, and it is skipped without SEED.
Leaving out `ks-broken? ?leave` (`units-checked`) and the "all" lists of `same-theorem?` also passes both; I did not run
`tests/bridge/module-export.fs` for the last. *Fix:* unit tests and faults for these four.

**F7. LOW. Reuse.** `named-in` (`recheck.fs:229`) is `named-one` (`module-parts.fs:197`) again; use that. It also has the name of a word of
`src/lib/module.fs`. `next-part` (`elab.fs:184`) is `dotted-first` and `dotted-rest` (`src/lib/bytes.fs:193`) with `/` for `.`: give bytes.fs
the pair with a character argument, and let both use it.

**F8. LOW. Two sentences of `docs/development/BRIDGE.md` are too strong until F1 and F2 are repaired:** "`cli/elab.fs` reports its slots
alone" and "a constant that Lean code put into the file's map is refused". ELAB.md's "Only the second check is reported" likewise.

## The questions
1. **Design review:** its findings 2, 3, 5, 6, 7, 8 and 9 are answered in the code, with cases or faults; 4 no longer applies, as pass 1's
   session is closed. 10 is answered (regions paired by order and by object). 11: `_stdin` refused, `-D` there. 1 is open in part: F2, F5.
2. (a) The stand-in axioms live only in `rv-real` and pass 1's session, never in Lean's Environment, so `#print axioms` and imports cannot see
   them; `#print axioms` agreed with Lean in P6. They reach a report only by F1. (b) `reopened` drops the session, closure marks, found
   constants and the hidden list; it keeps the units (not checked yet), the index and the clashes, which is right. `Q2` agrees.
   (c) `program.fs` follows `ir_interpreter.cpp` 879-926: the value kept by name first, then the native symbol, then the attribute. I1 to I3
   (public, private and own `initialize`) gave Lean's messages. builtin_init: by reading only.
4. **Refusals** gave a reason and a status that is not 0, but for F1 and F3. Order/Basic: `lean -D trace.Kernel=true -D Elab.async=false` marks
   exactly `Decidable.eq_iff_ge_not_gt`, `eq_iff_ge_not_gt`, `max_def_lt'`, `min_def_lt'` as failed. Mathlib's `to_dual` expects it
   (`Translate/Core.lean` 265-300) and tries again.

## What I tried
| File | What | Lean | Ours |
|---|---|---|---|
| H1, H3, H4, H5 | header plain, after comments, `/-x-/`, CRLF | 0 | 0 |
| H2 | byte order mark | 1 | 1 |
| P1, R4, R5 | pass 2 avoided | 0 | **0, F1** |
| R1, P3 | X slipped in and taken away | 0 | **0, F2** |
| R3 | unchecked add after a checked one | 1 (async log) | **0, F3** |
| R2 | `hidT : False` put over the import's | 0 | 2, named |
| P3c, P3d | false constant put in; another Environment | 0 | 2 |
| T4 | false theorem, `-D debug.skipKernelTC=true` | 0 | 1, rejected |
| P6 | hidden `sorry`, own axiom; with `--strict-axioms` | 0 | 0, NOT PROVED; 6 |
| Q1 | nested and mutual types, class, well-founded recursion, `native_decide`; also `Elab.async=true` | 0 | 0 |
| Q2 | two X found late, realized twin, inductive | 0 | 2, both modules named |
| sub/So | private name of a hidden import | 0 | 2 |
| sub/D | private name of a visible import | 1 | 1 |
| T1, T2, T8 | `import all`; `public meta import`; imported partial and `implemented_by` | 0 | 0 |
| T3, T3b | left-out module or its private part missing: needed; not needed | 0 | 4; 0 |
| Order/Basic | 8,092 imported constants, 1,539 hidden | 0 | 0 |

17 faults of my own: 11 caught by `tests/bridge/recheck.fs` or `tests/cli/elab.fs`, 2 more by `modules.txt`, 4 not caught by what I ran: F5, the two of
F6, and "`false exported-pass` left out", which changes nothing (`recheck` sets the hooks itself).

## Forth style
`forth-metrics.py`: recheck.fs 114 words, 59 % of 1-2 lines, 40 % of 3-5, none longer; module-parts.fs 81 (64/35); module-export.fs 31 (77/22);
elab.fs 124 (62/37). No word without a stack comment, no line over 90. The 3 globals of recheck.fs are `import:` words, laid down while loading;
its state is one context record. No new module-level mutable state. Names and factoring are good.

## Reuse
Searched: `src/` by name and shape for each new helper, `LIBRARY_WORDS.md` for paths, `check-duplicates.py` (none new), `check-lib-callers.py` (clean).
`slab-each` and `slab-free-each` replace the copies in closure.fs and add-decl.fs. Found: F7. The module name from a path is written by hand, not Lean's
`moduleNameOfFileName`, because that needs `io-realpath`, which the runtime does not support: justified.

## Not checked
Altered `.olean` files of my own (I read the eight variants of `modules.txt`, and did not run them); `.olean.server`; a forged header; memory faults;
Gforth 0.7.3; `bin/leanforth` itself (I started `src/load/elab.fs` as it does, on gforth-fast); any Mathlib file but Order/Basic; no suite, tier or
coverage run. The repair of F1 was tried on P1, R4, R5 and H1 only; F2's was not tried.

## Re-check of the repairs, `6716c09c..8dc64722` (2026-12-22)

New findings: 0 HIGH, 0 MEDIUM, 2 LOW. **May merge** as far as this review goes; the full tests, the done check and the owner's word are still open.

### For the owner
Both ways round the second check are closed. The file that got a declaration over a false import accepted is now rejected or refused, and a
declaration about a constant that the file took away again is refused. Every Mathlib file I tried still gives status 0. Two small points are left.

### New findings
**G1. LOW. A forged header still gets a first-check verdict, marked NOT PROVED.** `src/bridge/add-decl.fs`, `parts-hidden?`, trusts the
Environment's own `isModule` and `importAllModules`. `E3.lean` (no `module` header) uses a command from a module with
`meta import all Lean.Environment` that sets both fields to say nothing is hidden, then adds `_example : False := bad`. Lean 0; ours 0:
`example: accepted; NOT PROVED: depends on bad`. It needs a private constructor, and an `axiom bad : False` in the file gives the same line, so no
trust is lost. But the comment above `entered` ("No slot made over such a view is ever reported") and the same sentence in `BRIDGE.md` are too strong.
*Fix:* say "unless file code forges the header", or compare with the module data. A sentence is enough.

**G2. LOW. That a noted constant is held is not tested.** `src/bridge/recheck.fs`, `met+`: with `c counted` replaced by `c`,
`tests/bridge/recheck.fs` and `tests/cli/elab.fs` pass. The code is right; this is what keeps a freed address from standing for another constant.
*Fix:* a planted fault, with a test that lets the first Environment go before pass 2.

### The questions
1. **F1 closed.** P1 now gets the second check (`u` rejected, `t` accepted without axioms, status 1); R4 and R5 end 2. Every add goes through `entered`, which
   asks the header of the Environment of that call, so it does not matter whether `#eval`, a tactic or a command switched it. I ran a switch in `#eval` and in
   commands; a tactic by reading only. The header is parsed with the front end's parser from the same text, before any import's
   `initialize` runs (by reading). A header with a syntax error (E5): Lean 1, ours 1. A file without the header has `importAllModules` equal to `modules`
   (Environment.lean 159-165), so ordinary ones pass: `NM.lean` over `Mathlib.Order.Nat`, 0.
2. **F2 closed.** R1 and P3 end 2. *Complete:* the note is taken where the closure meets each name of a type and value (`dep+`), literals'
   constants included; blocks give their types and constructors, and their own names are left to the unit. Names met only by unfolding belong to other
   constants, each checked for itself. A name first met after a switch is noted with the object of that moment; two objects leave a mark that equals
   none. *Identity:* the note counts the object, so its address cannot be reused (G2). The file's own names go by the slot pass 1 rested on.
3. **8dc64722 is right.** The case is a name that pass 1's Environment lacked. I looked for an ordinary file that hits it through a literal: a `prelude` file over
   `Init.Prelude` with a string and a number (N1) ends 0.
4. **F3 to F8 closed:** R3 ends 1 with its own line; ELAB.md's `-D` sentence agrees with what I saw; F5 and F6 have faults (read, not run again); `named-in` is gone,
   and `before-char`/`after-char` serve bytes.fs, elab.fs and runner.fs, where `lfa-past` was the same word. F8's sentences are right but for G1. The two more
   globals of elab.fs are `import:` words (three names for the parser instead of one), laid down while loading: justified. `meant` is a context record.

### What I ran, on `8dc64722`, gforth-fast unless said
| File | Lean | Ours |
|---|---|---|
| P1; R4, R5; R1, P3; R3; H1 | 0; 0; 0; 1; 0 | 1; 2; 2; 1; 0 |
| E1 (`#eval` adds X, proves over it, goes back); E3 (forged header) | 0; 0 | 2; **0, G1** |
| E5; N1; Q2; NM | 1; 0; 0; 0 | 1; 0; 2 as before; 0 |
| Mathlib: ULift, Order/Nat, Bool/Set, Nat/Cast/Pi | not run | 0, no refusal |
| Mathlib: Order/Lattice | 0 | 0; its "wrong as written" attempts are ones Lean's kernel refuses too (13 there; I compared the first 12) |
| Mathlib: Algebra/Group/Basic | 0 kernel refusals in its trace | 0; 447 + 85 accepted, 1,632 imported constants (129 hidden) |
| Mathlib: Order/Basic | 0 (first review) | 0; 287 + 142 accepted, 8,092 (1,539), as before |

Also `tests/bridge/recheck.fs`, `tests/cli/elab.fs` and `tests/lib/bytes.fs` on gforth (pass), `check-duplicates.py` and `check-lib-callers.py` (clean), and
two faults of my own: `meant` freed when pass 2 begins (caught) and G2 (not caught). Metrics: no word over five lines, none without a stack comment.

**Reuse:** searched `src/` for `byte-scan` and the shape of `after-char`; no further copy.

**Not checked:** a switch inside a tactic or in an import's `initialize` (by reading); the new cases of `modules.txt` and the new planted faults (read, not run);
`tests/author`; gforth 0.7.3; `bin/leanforth` itself; other Mathlib files; no suite, tier or coverage run.

## After the re-check: the modules' memory was let go before the session (2026-12-22)

Found by the implementer of slice S2, by reading. It was real, on two paths, shown with freed memory that is overwritten:

- `recheck` let go of the modules that pass 1 had read, and only then closed pass 1's session, which counts down its constants as it
  closes: one cell of the freed memory was written. It needs a module that Lean left out and a body the file sees that names a constant of it.
- `recheck-free` did the same with pass 2's session (when a context is freed; `elab` ends its process before that).

The session is now closed first, then the modules go. Two tests in `tests/bridge/recheck.fs` (`heap-spoil`, `tests/support/heap-watch.fs`) fail
on the old order, with a planted fault each. This fix is not reviewed yet.

## Last look, `8dc64722..ca141ea3` without the merge of main (2026-12-22)

New findings: 0 HIGH, 0 MEDIUM, 1 LOW (a sentence missing for the owner). **May merge** as far as this review goes; the full tests, the done check and the
owner's two answers are still open.

**H1. LOW. The gate summary does not tell the owner about the forged header.** `docs/project/OWNER_DECISIONS.md`, "Risk". ADR 0024 has it, the summary does not.
Proposed sentence: "A file whose code reaches into Lean's private parts can still make an imported theorem count as an assumption; what rests on it is
marked NOT PROVED, with its name, and the status is 0 (6 with `--strict-axioms`)." Worth adding there or in the ADR: a file must be named by its path below
its package's folder, else status 4; and in the first check a private theorem shown with its proof counts as an axiom, so a declaration whose check must
unfold that proof could be refused where Lean accepts it (by reading; I know of no file that does).

**406abe2b is right.** What `ks-close` lets go of is its own (slots' owners, the held constants, the closure's names and failures); it calls none of the hooks
that `recheck-free` clears afterwards, and needs nothing of `rv`, `meant` or the index.
- *Measured:* in my copy every freed region was overwritten and kept, and the cells counted after a real run (`Z1.lean`, which reads a left-out module), then
  `recheck-free`, `ks-close` and `recheck-free` again. New order: 0 cells written in 15 regions. Old order put back: 3.
- *Paths, by reading:* `recheck` frees its lists while the regions are alive, closes the session, and only then `mp-start` lets the regions go; `reopened` frees no
  region; `parts-ready` runs once and finds none. A refusal of `index-made` leaves the session closed. A THROW before `ks-close` leaves session and regions
  both alive, for the teardown or the next call. Closing twice is harmless. When a context ends, `recheck-free` comes before the older
  `ks-close` and `mp-free`.
- *Still held?* No. The units hold the file's own constants, `meant` those of Lean's own regions, refusals new texts; the kernel copies names; the writer's
  memos by address are emptied at each start. `module-export.fs` has the right order too, and no command loads it with `recheck.fs`.
- *Not covered:* a THROW inside `ks-close` itself (a FREE that fails).

**e65e9382** is right: the reason alone makes two notes. **G1 closed** (comment, BRIDGE.md and case `forged-header` say what E3 showed). **G2 closed:** the
test asks for the hold itself, and the fault takes it away.

**ADR 0024** agrees with the code in R1 to R8 and says honestly that it came after the code. The gate summary's facts agree with what I ran (Order/Basic, four of the
nine small files, Lattice, Group/Basic, all status 0). The 282 s is not mine: I did not time it.

Run: `tests/bridge/recheck.fs` and `tests/cli/elab.fs` on gforth (pass), the two runs above on gforth-fast. Read, not run: the new case and planted faults.
Reuse: `heap-spoil` extends `heap-watch.fs`; no new general word in `src/`.
