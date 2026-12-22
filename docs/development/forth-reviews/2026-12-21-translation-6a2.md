# Review of slice 6a2, `bin/leanforth elab FILE.lean`

Range: `e84ec3d0..672ea1ae` (main...tr-6a2; src/kernel not reviewed). Findings: 1 high, 4 medium, 6 low.

**Verdict: do not merge yet.** No run made `elab` report "accepted" for a declaration LeanForth's kernel had not
accepted, and every false import a declaration reached was refused or reported NOT PROVED. But status 0 is given to a
file whose `example` rests on `sorry` or an axiom (H1), private declarations are hidden from the report (M1), and the
verdicts of the session's base are never read (M2).

## High

**H1. An `example` inside a namespace is not reported, and one using `sorry` gives status 0.** src/cli/elab.fs:189 `example?`
and :233 `final-one`. Lean names it `Foo._example`; `example?` compares the whole name with `_example`. It is not in the final
environment either, so it is dropped before its axioms are read. Reproduced through `bin/leanforth` itself:

    namespace Foo
    example : 1 = 2 := sorry
    end Foo

gives `accepted: 0 declarations; refused: 0`, **status 0** (`--json`: `"status":0`). Without the namespace: 6. ELAB.md
promises 6. With a declared axiom the example is dropped too; only the axiom's own line gives the 6. (A *refused* one is
reported, as refusals take another path.) Fix, by the last component:

    : example? ( name -- flag )
      dup name-str? if name-last string-text s" _example" compare 0= else drop false then ;

Add to the corpus: a namespaced example with `sorry` (6), with an axiom, and a sound one (listed).

## Medium

**M1. User declarations are hidden and called "made by the elaborator", unproved ones too.** src/cli/elab.fs:229, `accepted-one`.
`Lean.Name.isInternalDetail` is asked of the full name, and is true for every private name (`_private.M.0.foo`) and for
`_x`, `T.eq_1`, `U.match_1`, `p.proof_1`. `private theorem foo : 1 = 1 := rfl` gives no line, only "and 1 more the
elaborator made". `theorem T.eq_1 : 1 = 2 := sorry` alone gives status 6 with no line saying what is not proved. `shown`'s
stripping of the private prefix is thus never used for an accepted declaration. Fix: ask of the user's name, and never
hide an unproved one:

    : made? ( name -- flag )
      dup example? if drop false exit then counted user-name internal-name? 0<> ;
    \ accepted-one: hidden only when made? and proved?

**M2. The base's verdicts are never read.** src/bridge/session.fs:185, `base-checked`. `lf-check-input`'s outcome is that
of the run, not of the declarations, and `kss-ready` asks only that slots are final. `owner@` then calls every base slot a
library slot. With an `.olean` whose four `Quot` constants have the type `(p : Prop) → p` (module OwnQuot), the slots of
Quot, Quot.mk, Quot.lift and Quot.ind are **not accepted** (printed from `lf-slot-accepted?`), yet the report says
`imported constants: 5 reached and checked in this run`, status 0. No false theorem got through: `theorem t : (p : Prop) →
p := Quot.mk` is refused, but by the kernel with "diagnostic 50" (unknown constant) instead of naming the bad import. Fix:
after the run, require each base slot accepted, else the base's outcome is refused:

    : base-accepted? ( -- flag )
      true lf-input-count 0 ?do i lf-env lf-env-slot lf-slot-accepted? and loop ;

**M3. Text output can be forged by the file.** src/cli/elab.fs:215, `t-accepted`, and `t-refused`. Names are printed raw, so
`theorem «Fermat: accepted; axioms: none; uses 5 imported constants, all checked in this run<newline>x» : True := trivial`
prints that first line as a report line of its own, status 0. `#print "Fermat: accepted; ..."` does the same through
Lean's messages, a false summary line included. `--json` escapes names (tried with `"` and `\`). Fix: write control
characters of a name escaped, print a fixed line between Lean's messages and the report, and say in ELAB.md that tools
must read `--json`.

**M4. `process-exit` is new global state changed at run time.** src/rt/io.fs:286, `defer process-exit`; `elab-file` (src/cli/elab.fs:312) does
`['] ended is process-exit`. The re-entrancy rule (plan 9.4.8p) forbids it: it changes `io-exit` for every context and is
never put back. Fix: keep the xt in a context record, or have `io-exit` always THROW a code each command maps.

## Low

- **L1. Refusals are counted by attempt.** Lean retries an add, so one refused theorem is listed two or three times
  (`skipKernelTC`: two names, "refused: 6"; most bad imports: `t` twice). List a name and reason once.
- **L2. A backtracked refusal gives status 1 where Lean gives 0:** `first | exact absurd rfl (by decide +kernel : ¬ 2 = 2)
  | rfl`: `t` is accepted without axioms, status 1. The header of elab.fs says so, ELAB.md does not. A difference from Lean
  by default: the owner's decision, or a documented line.
- **L3. Exit codes against ELAB.md.** 4 is also given for a malformed import (a dependency cycle through two theorems; an
  inductive type whose `ctors` omits a constructor); ELAB.md has only command line, seeds and unreadable file. A key that
  differs from its constant's name gives 2, "not supported yet", though it is malformed (src/bridge/add-decl.fs:187 `need-code`: any `cl-reason` is 2).
- **L4.** An axiom in a base slot (an `Eq` that is an axiom) cannot be named: `slot-name` (src/cli/elab.fs:192) throws in mid-line, status 5.
- **L5.** `native_decide` is refused (2) with a text that blames "a notation or macro". And "LeanForth: LeanForth's kernel
  refused it, diagnostic 50" says the name twice and gives a number for an unknown constant.
- **L6. Two planted faults survive** (below): tests are missing for the base's outcome and for `closure-stopped`
  (src/bridge/add-decl.fs:329).

## What held

- Lean's ways around the kernel: `debug.skipKernelTC` 2; `decide +kernel` of a false fact under `#guard_msgs (drop all)` 1,
  with `bad` NOT PROVED; `Elab.async true` reported as without it; `#exit`, an empty file and a comment 0 with nothing claimed; an open
  comment 1; `native_decide`, `unsafe`, `partial` 2; a library name declared again 1.
- Own `.olean` files, each accepted by pinned Lean unless noted: theorem proved by itself, two proved by each other, opaque
  with a wrong value, theorem whose type is no proposition, recursor with a false K flag, false rule, swapped rules or wrong
  minor count, constructor with a wrong index, type or field count, hidden constructor, negative occurrence, unsafe constant
  (Lean refuses too): none accepted. The unchanged type was accepted. `propext` and `Classical.choice` with false
  statements: NOT PROVED, 6.
- Axioms: equal to `#print axioms` for three theorems; `sorry` and an axiom reached through an import are named, not
  reached they are not. The counts add up, M2 apart.
- Ownership on refusal, by reading only: `give-back`, `thrown`, `no-check` and `elab-add-decl` let go what they own.

## Planted faults (in the scratch copy; tests add-decl.fs, elab.fs, module-export.fs)

| Fault | Result |
|---|---|
| session.fs: `own-name?` not asked | caught (add-decl) |
| session.fs: a step may hold several lines | caught (add-decl) |
| session.fs: outcome of the base's run ignored | **survives** |
| add-decl.fs: the value's constants not checked first | caught (add-decl, elab) |
| add-decl.fs: `closure-stopped` left out after a stack overflow | **survives** |
| closure.fs: the rules' constants skipped | caught (module-export) |
| closure.fs: a partial constant allowed | caught (module-export) |

## Reuse

Searched: `src/lib` and `src/bridge` by name for the list, name and text helpers; `check-lib-callers.py` clean;
`check-duplicates.py` reports a group whose record does not list elab.fs's `.accepted` and `.refused` (the implementer is on
those checks). No re-implemented library word seen; the by-shape search was that script's, not a reading of all of src/.

## Forth style

`forth-metrics.py`, 4 files: 310 words, 65% of 1-2 lines, 32% of 3-5, 8 words of 6-10, none longer, none without a stack
comment. Over five lines: `exc-reason` 9 (a table of texts, as `rules` is, would do), `errors` 7, `failed-how`, `kadd`,
`cl-start` 6. Not pursued, as briefed.

## Run and not run

Run: 27 + 27 + 8 files through `tests/elab/elab-server.fs` (gforth-fast) and through pinned Lean; `bin/leanforth elab` 8
times (six command-line errors, H1's file, a missing file); 7 faults on Gforth 1.0. The first pass of the faults gave
add-decl.fs wrong stack sizes, so its results come from a second pass with the Makefile's command.
Not run: tier, cover-changed, recorded faults, the corpus; running out of memory or fuel; a session broken by a THROW;
`IO.Process.exit`; the JSON against its schema; Mathlib imports; ownership under a leak check; closures against
leanexport (the corpus does that).

## Fixed on the branch (2026-12-21, by the implementer; not yet re-checked by a reviewer)

- H1, M1: an example is known by its name's last part; a private declaration and an unproved helper have their own line.
- M2, L4: a base with a slot not accepted, or a quotient record of another type, is not used; what reaches such an `Eq` or
  quotient is refused by its name. The small base serves the rest.
- M3: a fixed line before the report, names and reasons escaped. M4: `io-exit!`, in a context record.
- L1: a repeated refusal is said once. L2: the coordinator's status rule, four conditions (ELAB.md, "Exit status");
  the third (no other axiom, no `sorry`) decides the status only with `--strict-axioms`, as for `check`.
- L3: a malformed import gives 4; ELAB.md lists the codes. L5: both texts. L6: both faults caught.
- Each has a planted fault in `tests/mutants/faults.d/tr-6a2.toml`; the files of the review are in `tests/elab/corpus.txt`.

## Re-check: `672ea1ae..5a868b78` (the fix round)

Findings: 0 high, 2 medium, 7 low. **Verdict: nothing found that breaks the trust boundary; H1 and M1-M4 are closed.**
R1 should be decided before the merge: it is not unsound, but common proofs do not work and ELAB.md does not say so.

In 103 runs (the 62 files of the first round, 41 new ones) no file ended with 0 while a constant of its final
environment, or an example, was not accepted, and none ended with 0 with something refused and no line naming it.

### The first round's findings

| Finding | State |
|---|---|
| H1 namespaced examples | closed: listed, `sorry` marked NOT PROVED; private and nested ones too |
| M1 hidden declarations | closed: private ones listed, an unproved `T.eq_1` listed. A *proved* user theorem named `T.eq_1` is still counted as "made by the elaborator" |
| M2 base verdicts | closed: a false `Quot` is refused by its name, and is no longer counted as checked |
| M3 forged lines | closed for names; the marker has a gap, R3 |
| M4 global `process-exit` | closed: a context record in rt/io.fs, put back after the run |
| L1 repeats | closed, but see R5 |
| L2 backtracked refusal | closed by the new rule: 0 with a note |
| L3 exit codes | closed: 4 and ELAB.md agree, but see R4 |
| L4 axiom in a base slot | closed: named, NOT PROVED |
| L5 messages | closed |
| L6 two faults | not planted again; the new S1 below is next to the first |

### Medium

**R1. `simp [f]`, `rw [f]` and `split` fail for a definition of the file, and no document says so.**
src/bridge/add-decl.fs, `no-check`. Reproduced (Lean gives 0, `elab` 2):

    def d (n : Nat) : Nat := n + 0
    theorem g : d 5 = 5 := by simp [d]

`'d.eq_1' is not checked: declarations are not added without LeanForth's kernel check`. `rw [d]`, `simp [f]` for a `match`
definition, `split` (`g2.match_1.eq_1`) and `simp [and]` (`Bool.and.eq_1`) fail alike; `unfold` works. Cause: Lean's
`realizeConst` (Environment.lean:2717) sets `debug.skipKernelTC` while it makes an equation lemma, "we'll re-typecheck
anyway". So this is no request of the user's to skip the kernel. Fix: let the two `...-without-checking` words check, as
`elab-add-decl` does with the default fuel: stricter than Lean, and never an unchecked add. This changes the status
rule's case "skipKernelTC", so it is the coordinator's decision. Until then ELAB.md's "Not supported yet" must list it.

**R2. An import whose block differs from what the kernel computed is accepted without a word.** src/bridge/session.fs,
`library-step` against `slot-accepted?`. The base now refuses a slot with warnings (`lf-env-warnings`); a library block
does not ask. With `isRec := true` on a plain enumeration, `theorem t (a : T) : a = a := rfl` gives 0 and "8 imported
constants, all checked". The kernel goes by its own value, so no false theorem follows, but the object in Lean's
environment is not the one checked. Fix: treat it as the base does, or print the warning.

### Low

- **R3.** ELAB.md says the report follows the *last* marker line. A run that stops with `error:` prints no marker, so a
  file that `#print`s the marker and a false report and then uses `native_decide` leaves its own as the last one (status 2).
  Fix: print the marker before the error line too (`fail`, `stopped`).
- **R4.** `def x : Nat := unsafeCast (3 : Nat)` gives 4, "malformed import"; Lean's kernel refuses it by a rule of its own
  ("it uses unsafe declaration") and gives 1. The file is wrong, no import is. Fix: ask it in `const-exc`, before
  `ks-need`.
- **R5.** `same-refusal?` also merges two *different* examples refused for one reason: two false examples give one line and
  "refused: 1". The status is right. Fix: do not merge examples, or count each declaration.
- **R6.** `_leanforth_base` is a name a `prelude` file may use: a sound theorem of that name is refused with "already
  declared". That code counts as Lean's own refusal (`refusal-lean?`), although the audit had just found the name free.
  Fix: take `lf-diag-already-declared` out of `rules`, so that it is LeanForth's own.
- **R7.** The note says "this attempt is not in the file's result", but Lean may add a theorem its kernel refused as an
  axiom of that name; the report then also has `t: accepted; NOT PROVED: depends on t` (seen with a false import). Say
  "wrong as written" instead.
- **R8.** Three planted faults survive the two unit tests: S1, S2 and E4 below.
- **R9.** `minus?` was made public in lib/bigint.fs to recognise an option; lib/bytes.fs is its place. Some comments are
  broken in mid-phrase by the re-wrapping (add-decl.fs "Lean's / own / code", session.fs "an / inserted").

### The closure on demand

Refused, each with the culprit's name: a false constant reached only through a theorem's type, through a value, through
an instance, a constructor's type, a recursor's rule; a projection of the wrong structure and one out of range. A right
projection is accepted. One theorem in two modules, true in one and false in the other: the verdict follows the module
Lean keeps, in both import orders (refused, accepted). A refused import never read "wrong": its reason is LeanForth's own
in every case seen. Not reached by a test: a refusal as unsupported inside the closure (two recursors with one hash).

### Layers

The exception for `bridge/add-decl.fs` is not needed. It uses only `exit-rejected`, `exit-undecided`, `exit-limit`,
`exit-fault` and `outcome>code`. The move is small, about 15 lines: codes 0 to 5, the table `cli-codes` with its load
check, and `outcome>code` go into a new `src/lib/exit-code.fs` that requires `lib/outcome.fs`, where the outcomes already
are. `src/core` would not do, as the bridge may not load it. `cli/tally.fs` requires the new file and keeps
`exit-not-proved`, the severity table, `worse-code` and the counts. Then add-decl.fs's row in `BRIDGE_CHECKER` goes, and
`RUN_CLI` should lose `tally.fs` (check that no other file of the run entry loads it). The rows for session.fs name what
it must load, and stay.

### Reuse and Forth style

`check-duplicates.py`, `check-lib-callers.py` and `check-layers.py` pass. New general words looked at: `jw-escaped`,
`minus?`, `ctor-n`, `u8-field!`, `io-exit!`; no copy of an existing word seen. `forth-metrics.py`, 5 files: 433 words, 66% of
1-2 lines, 33% of 3-5, none longer, none without a stack comment; 19 deep shuffles, 20 return-stack operations. Module
state: context records (`cl`, `ks`, `kd`, `el`, `io-state`) and tables and defers set while loading; no variable written at
run time in the five files.

### Planted faults (own; `tests/bridge/add-decl.fs` and `tests/cli/elab.fs`)

| Fault | Result |
|---|---|
| E1 elab.fs: every refusal only noted | caught |
| E2 elab.fs: an unproved helper hidden | caught |
| E3 elab.fs: names printed raw | caught |
| E4 elab.fs: a refusal for another reason taken as a repeat | **survives** |
| S1 session.fs: the base's warnings ignored (the check M2's fix rests on) | **survives** |
| S2 session.fs: a base out of fuel or memory taken for a wrong one | **survives** |
| A1 add-decl.fs: a failed import counted as Lean's refusal | caught |
| C1 closure.fs: a later failure without its own name | caught |

### Run and not run

Run on a `git archive` of 5a868b78, never in the implementer's worktree: 62 + 33 + 8 files through the elab server and
pinned Lean, 8 faults on Gforth 1.0, the metric and check scripts. Not run: `bin/leanforth` itself this time, tier,
cover-changed, the corpus, recorded faults, memory or fuel running out, a session broken by a THROW, the JSON against
its schema, Mathlib. src/kernel/env-session.fs, src/cli/leanforth.fs and what came with tr-6a1-fix were not reviewed.

### What was done (branch int-elab; these commits not re-reviewed)

- **R1**, decided by the coordinator: the two add words that check nothing in Lean check here like any other, and a
  refusal of theirs is never counted as Lean's. ELAB.md says that `debug.skipKernelTC` is ignored.
- **R2**: a library step with a warning of the kernel is refused, as the base is. **R3**: the first report line stands
  before an `error:` line too. **R4**: `infer_constant`'s two rules on unsafe and partial constants, with Lean's texts.
  **R5**: examples are never merged. **R6**: the small base's name is a number, so `_leanforth_base` is free, and
  "already declared" is no longer among Lean's rules. **R7**: "wrong as written". **R8**: S1, S2 and E4 have tests
  and planted faults (`tests/mutants/faults.d/int-elab.toml`). **R9**: `minus?` is in lib/bytes.fs, where two copies of
  it went too; the broken comments are joined.
- **Layers**: `src/lib/exit-code.fs` as proposed; both exceptions are gone from `scripts/check-layers.py`.
- **Not done**: M1's rest, a *proved* user theorem named `T.eq_1` counted as "made by the elaborator" (the status is
  right; plan 9.4.9r), and an unsupported refusal inside the closure still has no test (two recursors with one hash).
