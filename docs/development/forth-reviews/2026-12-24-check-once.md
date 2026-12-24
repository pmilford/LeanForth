# Review of stage B, "check once" (ADR 0025)

Commit range reviewed: `611fb0d02..110331614` (branch tr-lib-once).
Findings: 0 critical, 0 high, 6 medium (M1 to M6), 6 low (L1 to L6). M1 and M2 block the merge.

## Verdict

**I found no way to get status 0 or 7 for a declaration that rests on a constant which this run's kernel did not check, or on one of
another module than those the file imports.** I read every path of the trust list and tried the attacks below; each was refused.
Not ready to merge as it is: M1 (a throw in the library's plan loses the whole run, against what ELAB.md and the ADR say) and M2 (a
copy of library words, which blocks by the project's rule) come first. M3 to M6 are missing tests and texts that say more than is so.
This is an AI review: the change is one of what a verdict rests on, so the owner's yes is still needed.

## Findings

### M1 (blocks). A throw in the library's plan outside a kernel check ends the run, and no file has a report
`src/bridge/library-plan.fs:81`, `src/cli/elab-all.fs:390` (`item-planned`), `:465` (`?rest-alone`).
Only a throw *inside* a kernel check is caught (`lf-env-step-in`); `library-broken?` knows no other. `?room` and `out-of-memory` in the
closure, the writer, `nmap!` or the view go up through `library-plan` and `in-this-run` to the command's own catch.
Reproduced: `out-of-memory` planted at the fifth `needs-checked`, list of 8 files, `--results F`: exit 5, one line "internal fault; nothing of the file
counts", no line for any file, `F` empty. It fails closed, but over 8,423 files it costs the hours done so far.
ELAB.md:453 ("Should a check of the imports end in a fault, the files left are checked as by `--separate`") and ADR B-i say otherwise.
Repair: catch it, remember it, and let `?rest-alone` do the rest:

    field: lp-fault                         \ in /lp: true, a plan threw
    : library-broken? ( -- flag )
      lp lp-fault @ if true exit then  kss-open? if kss-ready? 0= else lf-env-spent? then ;
    : planned-safely ( md after -- flag )
      ['] library-plan catch if 2drop true lp lp-fault !  false then ;

`lp-fault` must outlive `library-close` in this process, or be read before it. The throw of `copies-served` ("the system refused to make a copy")
comes through the same word and is no fault of the library: keep it apart (note it, throw it again after the plan). Test and planted fault for both.

### M2 (blocks: reuse). `first-item` and `items-with` are `find-index` and `count-index`
`src/cli/elab-all.fs:368` and `:370` write out the two loops of `src/lib/find.fs`. `with-status` (`:470`, older) and `uncompared#` (`:487`, older) are the same count again.
All four tried on five items, same answers as the branch's words:

    : item-asked ( xt k -- xt flag ) item over execute ;
    : first-item ( xt -- k | -1 ) items# ['] item-asked find-index 0= if -1 then ;
    : items-with ( xt -- n ) items# ['] item-asked count-index ;
    : with-status ( n -- u ) items# [: ( n k -- n flag ) item it-status @ over = ;] count-index ;
    : uncompared# ( -- n ) [: it-built @ 0= ;] items-with ;

`scripts/check-duplicates.py` does not see it, as the bodies differ in tokens.

### M3. Nothing tests that the file "checked again" is checked without the library
`src/cli/elab-all.fs:318` (`second-copy`), `tests/elab/elab_all.py:177`.
Planted (P6): the third copy keeps the library's session. `tests/cli/elab-all.fs` and `tests/cli/elab.fs` pass. In a real run (G2.lean, `--strict-axioms`) the
line still says `checkedAgain`, with `importedCheckedBefore` 41 of 42 in place of 0 of 42. `elab_all.py` asks only for the status of such files, so by reading it would pass too (not run).
B-a rests on this path. Repair: in `elab_all.py`, for each file in `again` whose summary has it, `importedCheckedBefore == 0`; and P6 as a planted fault.

### M4. Attacks and planted faults that the ADR lists are not there
ADR line 339 on lists each attack "a case with its right twin". Missing in `tests/bridge/units-library.fs`, `taken.fs` and `faults.d/tr-lib-once.toml`:
- *reached by a lookup alone*, and the fault *dependencies alone*: planted (P1, `steps-under` without `ks-looked`), not caught by five bridge tests nor in a real run
  with a string literal. By reading, rule (iv) of `kss-set` then refuses the set, so it costs time and no soundness;
- *in a block* of a library module: only the base (`taken.fs`) tests that each member is asked;
- *an own `X := 2` beside the library's `X := 1`* where the imports have no `X`;
- *a set not admitted*: `ks-set-ready`'s bad outcome dropped (P9), not caught. By reading, the kernel then refuses each step;
- *a copy made in the middle of a step* and *the library's session left open in the elaborating copy* (P5): the second is not caught by the unit tests, but every file of a real run then fails or is checked again.

The reviewer's file of attacks (`my-attacks.fs`, not kept here) has three of the missing cases (A1 to A3) in the harness's own words, to be turned into `T{ }T`.

### M5. Two ways, two answers on axioms, for a file that imports two proofs of one theorem (older than this branch)
T1: `theorem tw : 1 + 1 = 2 := rfl`. T2: `axiom cheat : 1 + 1 = 2`, `theorem tw : 1 + 1 = 2 := cheat`. A file imports both and uses `tw`:

| Imports | in this run | `--separate` | pinned Lean's `#print axioms g` |
|---|---|---|---|
| T1, T2 | no axioms, status 0 | `cheat`, NOT PROVED (6 with `--strict-axioms`) | none |
| T2, T1 | `cheat`, NOT PROVED (6) | no axioms, status 0 | `cheat` |

The base commit 611fb0d02 gives the same, so stage B did not make it. Cause (`recheck.fs:166`, `seen-one`; Lean's `finalizeImport`): Lean's map keeps the *later* theorem, its module number stays the *first* one's;
the second check goes by the number, `--separate` by the object. Both proofs are among the imports, so nothing false is accepted. But ELAB.md:458 ("They differ in this only") does not list it, ELAB.md:423 and D16 deny it, and 29 names in Mathlib have two proofs.
Repair: decide which one counts (I recommend the object that the environment has, the later one, as that is what the file's proof term means), or list it in ELAB.md; a case in `elab_all.py` either way.

### M6. ELAB.md and the ADR say more than is so
- ELAB.md:451, "After any other, the file is checked once more": not a file whose checking copy passed its limit (`once-more?`, `elab-all.fs:336`); it keeps status 3. The ADR says so, the user's page does not.
- ELAB.md:453: see M1.
- ADR:331, "`importedChecked` counts ... not what a lookup alone added": `library#` counts every slot taken, those reached by `ks-looked` too. In the ten Mathlib files no number differs where both ways count the same thing, so correct the text.

### L1. `--strict-axioms`: each file with an axiom outside the three is checked twice, all its imports included
Status 6 is not in `whole-status?`. Right by B-a, but not said, and dear for a file that reaches 13,000 constants. The test of `may-stand?` (`tests/cli/elab-all.fs:115`) asks 0, 7, 1, 2, 3, 5: add 4 and 6 (status 6 let through, P8, is not caught).

### L2. A checking copy that keeps the library's `ks-after` hook is not caught
P13 (`ks-go-on` without `0 ks ks-after !`): no unit test and no run of mine saw it. Such a copy would make copies itself. Test: after `ks-go-on` a library step runs no hook.

### L3. Three more of my faults pass
P4: `d step-of =` left out of `slot-real?`; I found no case where it matters, so say that in a comment. P11: `plan-finds` does not ask `lp-clashes`; time only, as each file asks again. P12: a copy over its limit checked again.

### L4. `libraryConstants` and `importedCheckedBefore` count the base (7) too
`library-taken#` says so in its comment; the schema and ELAB.md do not.

### L5. The walk over a step's slots is written twice
`taken.fs:45` (`step-each`) and `elab.fs:378-381` (`same-block?`, `reach`). One word in `session.fs`, keyed on `lf-env-first-of`, would serve both; the base as one step stays `taken.fs`'s. Fix it here or give it a plan row.

### L6. Costs that grow with the library
- `taken-listed`, `taking`, `settle-by`, `mark-over` and `marks-new` still pass over or clear a cell for *every* slot (B-g names two of the loops). By size about 6 MB cleared a table at 800,000 slots; `marks-new` does it for each declaration. Not measured at that size.
- `copies-served` after each library step: 0.24 ms (gforth-fast) with 8,423 files listed and nothing to begin, about 3 minutes over 800,000 steps. No matter.
- No leak found by reading: the view, `lp-clashes`, units and texts are let go for each file; reports and printed texts stay by design, and failure records stay with the session. No long run was made.

## The six questions

1. **Another constant of the name.** `slot-real?` compares by *address* with what `handed-real` gives this file: so type, value, universe parameters, safety, hints, blocks, recursors and quotient are those of the very object. Only two *theorems* may be two objects, and then
   `one-constant?` asks universe parameters, type, proof and the `all` list (binder names and infos apart). A twin's dependencies are asked by the same rule. Definitions, `opaque`, axioms and unsafe constants are never taken for an equal one.
2. **Refused, stopped, part of a block, axioms.** Only a unit whose every slot was accepted without a warning is noted (`made-known!`); not noted means not taken, and the file checks it itself. "Not in the library" never reads as checked. Axioms come from the slots and were right (G1, G2), but see M5.
3. **The hand-over.** The elaborating copy closes the library first and has its own memory; the checking copy is made from the library process. A cut or foreign message is "died". Addresses in a message are only compared. The library's own death: M1.
4. **The walk.** It starts from the names in the units' lines and takes whole steps with dependencies and lookups. One that is too short meets rule (iv) or "unknown constant". An own name that only the library has: refused or accepted rightly (A2, A3).
5. **The fall-back.** Every whole report but 0 and 7, and a checking copy that died, lead to a third copy that closes the library, and that report is the one given. Exception: over a limit (M6). Untested: M3.
6. **Size.** See L6. I did not repeat the writer's memory figures.

## What was tried

Private copies of 110331614 and of the base, own copy of the seeds, pinned Lean 4.35.0, `gforth-fast` for real runs, `gforth` for unit tests.
- Real runs of `elab --all`, both orders of the list, and `--separate`: two modules with `n := 2` / `n := 1`, `X := n`, and an inductive type `N` with other constructors; T1/T2 above; a file with its own `n` and `X`; chains of 1,500 and 12,000 theorems; a string literal; a `module` file; `--strict-axioms`.
  Over the 8 files of the first list all lines agree with `--separate` but for G12 and G21 (M5); the 7 files run in the reverse order gave the same lines.
- Lying units in the harness (the library's way alone, no fall-back): a proof right over the library's `n` and wrong over the file's, through a shared object `XX`: refused, code 1, `XX` not taken, as without a library. The same over an own `n2`: refused. A name that only the library has: refused.
- 13 planted faults. Caught by unit tests: P2 (one member of the step asked), P3 (replaced imports), P7 (the library's last set kept), P10 (an import missing from the index). Not caught: P1, P4, P5, P6, P8, P9, P11, P12, P13.
- `module-view.fs`, `taken.fs`, `units-library.fs`, `session.fs`, `closure.fs`, `tests/cli/elab-all.fs`, `tests/cli/elab.fs` pass unchanged.
- Not run: `elab_all.py`, `elab_modules.py`, any suite, Gforth 0.7.3, Mathlib files, a file whose code attacks the pipes or `/proc` (stage A's review did). A file over two `decide` theorems took 125 s in this run and 137 s with `--separate`: same verdicts, axioms and 3,496 constants.

## Forth style

`forth-metrics.py`, 16 files: 1,361 words; 60 % of 1 to 2 lines, 39 % of 3 to 5, none longer; none without a stack comment; no new `VARIABLE` or `VALUE`. The ratchet holds. The one line over 90 characters is older text (`own-base`).
Re-entrancy: new state is in context records only: `lp`, `vw`, `tk`, and new fields of `ks`, `cl`, `mp`, `/item`. Written by the library process while planning, or by one copy for itself; no worker reads them.
The words are short and the comments say what is trusted. Style findings: M2, L5.

## Reuse

Searched: `LIBRARY_WORDS.md` (find, count, index, slab, first, any), `src/lib/find.fs`, `slab.fs`; `grep` over `src/` for `cells-zeroed`, `named-in?`, `number-put!`, `number-in`, `list-each`, `count-index`, `lf-env-first-of`, `step-each`; `check-duplicates.py` (none new or grown), `check-lib-callers.py` (all used).
Found: M2, L5. Good: `cells-zeroed`, `named-in?`, `number-put!` and `agrees?` were moved to shared files, not copied. `uc-homes` beside `vw-numbers` is no copy: the third copy has no index of all modules.

## Answers (2026-12-24)

By the writer of the branch; the lines of the trust boundary that they change are to be read again. Tests named here were run.

- **M1**: `library-plan` catches every throw of a plan; `library-broken?` is then true and the files left are checked by processes of their own. What the caller's word throws between two steps is told apart (`after-step`) and thrown on. Tests:
  memory refused at each request that a plan makes, from the first to the last (`units-library.fs`); a whole run in which it runs out, with a line for every file in the results (`elab-runs.fs`). Faults `libonce-plan-throws`, `libonce-fault-forgotten`, `libonce-caller-throw-kept`.
- **M2**: `find-index` and `count-index` in the four words.
- **M3**: a run on the doubles in which the first check ends itself when the library's session is open and the second must find it closed; in `elab_all.py` no file checked again has anything counted as checked before, with two files that have a count (status 6). Fault `libonce-again-over-library`.
- **M4**: cases for a lookup alone (`Char.ofNat`, for a literal's characters), a block of which one member is another object, an own constant beside the library's of that name, a name that only the library has, one object over two modules' constants, a set not admitted, a copy
  asked for while a step is written, and the session closed where a file's code runs. Faults for P1, P5 and P9.
- **M5**: decided: the axioms of the proof that Lean's environment has, in every way of checking (ADR 0025, B-k). `real-module` and `holder` in `recheck.fs`; `units-check.fs` looks an object up by the same word, so also in a module that is neither the first nor the last with the name. The
  review's table takes Lean's `#print axioms` and Lean's environment as one, in effect: they are not, as pinned Lean shows for both orders (ELAB.md, "Two proofs of one theorem"; BI-32). Both orders, with and without a `module` header, in all three ways, are in `elab_all.py`. Faults `libonce-first-proof`, `libonce-holder-named-only`, `libonce-holder-unseen`.
- **M6**: the three texts corrected.
- **L1**: said in ELAB.md and the ADR; `may-stand?` is asked for 4 and 6 (fault for P8). **L2**: a case, and a fault for P13.
- **L3**: P4 cannot matter, as a name has one slot in the library's session: a comment says so. P11 and P12 have a case and a fault each. **L4**: said in ELAB.md and the schemas.
- **L5**: `ks-block-each` in `session.fs`, used by `taken.fs` and `elab.fs`. **L6**: listed in the ADR, to be measured on a large run.
