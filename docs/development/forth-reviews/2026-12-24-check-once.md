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
- **M5**: decided: the axioms of the proof that Lean's environment has, in every way of checking (ADR 0025, B-k). `real-module` and `holder` in `recheck.fs`; `units-check.fs` looks an object up by the same word, so also in a module that is neither the first nor the last with the name. As the
  table of M5 shows, Lean's own `#print axioms` goes the other way in both orders; run again on pinned Lean and written down (ELAB.md, "Two proofs of one theorem"; BI-32). Both orders, with and without a `module` header, in all three ways, are in `elab_all.py`. Faults `libonce-first-proof`, `libonce-holder-named-only`, `libonce-holder-unseen`.
- **M6**: the three texts corrected.
- **L1**: said in ELAB.md and the ADR; `may-stand?` is asked for 4 and 6 (fault for P8). **L2**: a case, and a fault for P13.
- **L3**: P4 cannot matter, as a name has one slot in the library's session: a comment says so. P11 and P12 have a case and a fault each. **L4**: said in ELAB.md and the schemas.
- **L5**: `ks-block-each` in `session.fs`, used by `taken.fs` and `elab.fs`. **L6**: listed in the ADR, to be measured on a large run.

## Re-check: `110331614..ade221ed0`

**Verdict: no way to a false acceptance found. Mergeable after R2 and R3 (a few lines), and R1 either repaired, or its three texts corrected and a plan row made.**
Findings: 0 critical, 0 high, 1 medium (R1), 2 low (R2, blocking by the reuse rule; R3). M1 to M4, M6 and L1 to L6 are closed; M5 is closed but for R1.

### Findings

#### R1 (medium; what is left of M5). A `module` file that reaches a second proof only through a private import: the ways still differ, and `--strict-axioms` can give 0 in the run and 6 alone
`units-check.fs:184` (`exported-row`: `mp-home`), `:215` (`handed-real`, by `real`); `module-view.fs:91-118`.
Modules: `MA` (`tw` by the axiom `cheatA`), `MB` (`tw` by `rfl`), `MX` (`import MA`, `import MB`, `public theorem tx := tw`), all with the word `module`. The files have `theorem g : 1 + 1 = 2 := tx` and do not name `tw`:

| File (`module`) | Lean reads for it | `elab --all` | `--all --separate` |
|---|---|---|---|
| `Y1`: `import MA`, `import MX` | MA, MX | no axioms, status 0 | `cheatA`, 6 |
| `YB`: `import MB`, `import MX` | MB, MX | `cheatA`, 6 | no axioms, 0 |
| `Z1`: `import V1`, below | V1, V2 | no axioms, 0 | `cheatA`, 6 |

(Statuses with `--strict-axioms`. `V1`: `import MA`, `public import V2`, `tv := tw`; `V2`: `import MB`, `ty := tw`; `Z1` uses both.) 110331614 gives the same for `Y1` and `YB`. `YB` has the same axioms when it is checked without the library (0 of 43 constants from it), so the library's slots are not the cause.

Cause: for a `module` file Lean leaves out what is imported only privately further down (`Environment.lean:2181`). Its environment then has the `tw` of `MA` (`Y1`). A unit that names `tw` hands that object over, and all is right (`Y2`, tried). When only an import names it, the checking copy asks the view, and that ranks *every* module that the imports reach, so the one left out wins if it comes later.
In `Z1` neither `tw` is in the file's environment; the two ways then read the modules left out in different orders (`mp-rest`; the view's walk).

Nothing false is accepted: the axioms reported are those of the proof that this run's kernel checked. But these say more than is so: ELAB.md "Two proofs of one theorem" ("the same for `elab FILE.lean`, `--all` and `--all --separate`, with or without a `module` header, and with the same status under `--strict-axioms`"), ADR 0025 B-k and D16. It also depends on luck: after a library fault `Z1` is checked alone and gets the other answer (seen).

Repair (proposed, not tried): for a `module` file rank in two walks, so that a module that Lean reads is above every one that it leaves out, and those left out keep `mp-rest`'s order. The first walk goes from the file's imports only through an import with `isExported`, or any import of a module reached by `import all`; the second goes over the modules of the first in their order and ranks the rest, below.
`mp-view` needs the flag (`module?` of the md for the library's plan, the file's header for a copy). Cases `Y1`, `YB`, `Z1` in `two_proofs` of `elab_all.py`. If not now: the three texts with this exception, and a plan row. By the writer's count 29 theorems of Mathlib have two proofs; I did not look which of them a file reaches so.

#### R2 (low; blocking by the reuse rule). `holder-among` writes `find-index` again
`recheck.fs:178`, the finding M2 once more; `find.fs` is already required there. Tried in my copy, `recheck.fs`, `units.fs` and `units-library.fs` pass:
```forth
: held-by? ( x name number -- x name flag ) >r 2dup r> held-in? ;
: holder-among ( x name -- number | -1 )
  mp-modules ['] held-by? find-index 0= if -1 then nip ;
```

#### R3 (low). Ctrl-C while the library plans no longer ends the run
`library-plan.fs:91` (`plan-threw`). Gforth turns SIGINT into throw -28. The plan now catches it as a fault of the library: seen, with a plan that I held in a loop and one `kill -INT` to the process: the run went on, checked all four files with processes of their own, and ended with `libraryFault: true`, status 0. At 110331614 a throw in the plan ended the run (seen with a planted one, not with Ctrl-C). Pass it on, with a case and a fault:
```forth
-28 constant user-interrupt   \ Forth-2012's throw code
: not-ours? ( code -- flag ) user-interrupt =  lp lp-thrown @ 0<> or ;
: plan-threw ( code -- false ) dup not-ours? if throw then  drop  true lp lp-fault !  false ;
```
(Not run.)

### The four questions

1. **M1: closed.** A throw at the fifth constant of a plan, and one in the middle of the closure's walk (30th `plan-finds`): no file stood on the library; all four of the list were checked by processes of their own with the same answers as `--separate`, four lines in `--results`, `libraryFault: true`. A half-made session cannot be gone on from: the flag is set before anything else runs, `next-begun` then makes no copy, `?rest-alone` takes what is not done, and copies made earlier were made at rest.
   A throw of the caller's word between two steps (the third copy refused): the run ends with **status 3** and `"stopped":"the system refused to make a copy of the process"`. Ending there is right: the process can make no copy, and that is no fault of the library. As before, that last report names no file; those done are in `--results` only.
2. **M5.** *Fewer axioms than the checked proof uses*: no; they are read from the slots that the kernel checked, whichever object `real-module` picks, also when it falls back to the module named. *The proof that Lean's environment has*: yes in 19 of 20 files, the twentieth being `YB` of R1 (three modules in all six orders, without and with `module`; a twin whose axiom is not public; a theorem over a twin with the other twin before or after it), with the list in both orders so that the library served either twin first, and with `--strict-axioms`.
   Truth was read from pinned Lean by walking the proofs of `importModules … (level := .private)`. For a `module` file whose twin is left out that is not the environment that Lean makes; there the ways differ: R1.
   `env-main` reads `header-datas` at an index checked against `header-modules`; `paired` has read all of them so before, so nothing new.
3. **The nine faults.** Caught now by unit tests: P1, P5, P6, P8, P9, P11, P12, P13. P4 passes and is rightly explained (`units-check.fs:242`): one name has one slot in the library's session. Seven new ones of mine: caught Q1 (`env-main` always `mp-main`), Q2 (always the last module), Q4 (`it-alone` not set), Q5 (compared said without a comparison), Q6 (`ks-block-each` cut short), Q7 (the base's step not as one). Not caught, and harmless: Q3 (`ks-after` left set after a plan; each plan sets it, and nothing steps after the last).
4. **New or repeated:** R1, R2, R3. The hand merge is right: `record-head` has `checkedAgain` and no `declarations`, which now follow the report (`record-of`); `uncompared#` goes by `it-compared` over `items-with`; `j-all` has the empty line and the library's counts; `handed-way` goes by `it-compared`.

### Style and reuse

`forth-metrics.py`, 7 files: 842 words, 58 % of 1 to 2 lines, 41 % of 3 to 5, none longer, none without a stack comment, no new `VARIABLE` or `VALUE`. New state (`lp-after`, `lp-thrown`, `lp-fault`, `it-compared`) is in context records, written by the library process alone.
Searched: `find.fs`, `grep` for `unloop exit then loop` and `mp-home` in `src/bridge`; `check-duplicates.py` (none new), `check-lib-callers.py`, `check-forth-quality.py` (warns of d96eff85a and 4704d5d61 until the row below is in). Found: R2. `ks-block-each` serves both places (L5).

### Run

Private copies of ade221ed0 and 110331614, own seeds. `recheck.fs`, `units.fs`, `taken.fs`, `units-library.fs`, `session.fs`, `closure.fs`, `module-view.fs`, `tests/cli/elab-all.fs`, `tests/cli/elab.fs` on Gforth 1.0: pass. Real runs with gforth-fast: the 20 files four ways, three more on both heads, the hidden-order file two ways, four planted plans.
Not run: `elab_all.py`, `elab_modules.py`, any suite, Gforth 0.7.3, Mathlib files; no plan that ran out of real memory (the throw was planted).

## Answers to the re-check (2026-12-24)

- **R1**: repaired, by the coordinator's choice not with a second ranking but by asking no view where it cannot know: a file that reaches two proofs of one theorem over different axioms is checked by a process of its own (ADR 0025, B-k; `mp-proofs-compared`, `mp-two-proofs?` in `module-view.fs`, `set-apart` in `elab-all.fs`). The table's three files are in `elab_all.py` (`Y21`, `Y12`, `Z`), and one whose two proofs rest on the same axioms, which stays in the run.
- **R2**: `find-index`, as proposed (without the return stack).
- **R3**: as proposed, and one case more: most of a plan's time is in checks of the kernel, which catch every throw; there the code that the kernel noted is asked for after the plan. Tests send the signal to the process of the run, in a plan and between two files; the case in a check throws the code. A Ctrl-C there whose unit had noted a failure before it is still taken for a fault of the library.

## Second re-check, 2026-12-24: the answers to R1 to R3, `ade221ed0..a6e63307f`

**Verdict: no way to a false acceptance found. Mergeable after R4 (two small words, tried below) with its two cases.** R2 and R3 are closed. R1 is closed for the files of its table, but the comparison misses a pair when the run holds a *third* constant of a name.
Findings: 0 critical, 0 high, 1 medium (R4), 0 low.

### R4 (medium). Another constant of the name, brought in by another file of the list, hides two unlike proofs
`module-view.fs:88` (`?odd`), `:123` (`ends-walk?`). All modules below have the word `module`; `OA`: `foo : 1 + 1 = 2 ∧ True`; `OB`: `axiom cheatB : 1 + 1 = 2`, `foo : 1 + 1 = 2 := cheatB`; `OC`: `foo : 1 + 1 = 2 := rfl`. `K0` imports `OA` and stands first in the list. With `--strict-axioms`:

| File | `--all`, `K0` before it | `--all`, without `K0` | `--separate` |
|---|---|---|---|
| `K2`: `import OB`, `import OY`; `g := ty` (`OY`: `import OB`, `import OC`, `ty := foo`) | **no axioms, 0** | `cheatB`, 6 | `cheatB`, 6 |
| `K1`: `import OP`, `import OX`; `g := tx` (`OP`: `import OB`, `tw := foo`; `OX`: `import OP`, `import MB`, `tx := tw`) | **no axioms, 0** | `cheatB`, 6 | `cheatB`, 6 |

- `K2`: `?odd` compares each further place with the *first* of the name only. `OB`'s and `OC`'s `foo` are both "odd" beside `OA`'s and are never compared with each other, so `foo` is not in `vw-proofs`. The view of `K2` has just those two, which are one theorem, so there is no clash either.
- `K1`: the walk below `OP`'s `tw` asks `mp-find` without a view, gets the first `foo`, `OA`'s, and finds no axiom, where `OP`'s own `foo` rests on `cheatB`. A name of several unlike constants must end the walk as one of two proofs does: which is meant is not known.

As in R1, the axioms told are those of the proof that the kernel checked; but a file's status depends on what else is in the list, and ELAB.md says such a file is always set apart.

Repair, tried in a private copy: both files are then set apart and get `cheatB`, 6; `module-view.fs`, `units-library.fs`, `recheck.fs` pass.
```forth
: beside ( name place earlier -- name place ) {: n p q :}
  p placed q placed  2dup same-theorem? 0= if 2drop n vw vw-odd noted-in n p exit then
  one-constant? 0= if n vw vw-proofs noted-in then  n p ;
: ?odd ( name place -- )   \ beside each one of the name that was met before
  over places-so-far dup >r ['] beside list-each r> dec 2drop ;
: odd? ( name -- flag ) vw vw-odd @ named-in? ;
: ends-walk? ( cinfo -- flag ) info-name dup odd? swap vw vw-proofs @ named-in? or ;
```
and `axioms-differ?` begins with `dup odd? if drop true exit then` (one of its places may be no theorem). Cases for `module-view.fs`: `t` of another type in a module known before `P` and `Q`; `P`'s proof by a name that an earlier module has otherwise. A fault for each.

### The questions

1. **R1.** `Y1`, `YB`, `Z1`: same axioms and status by `--all`, by `--separate` and alone (`cheatA` 6; none 0; `cheatA` 6); `checkedAgain` says why. Four more files over three proofs, and `Y2`: same as `--separate`.
   *A twin reached only through another library theorem*: seen; it is asked of the view, not of what the file names (`Y1`, `Z1`), and in a walk a theorem of two proofs counts as an axiom. *Axioms not known*: a proof that is refused, or names what nobody has, or uses an unsafe constant, counts as different, whichever of the two it is (`axioms-below` 0; the test has both orders).
   A module whose constants were refused can be in no view, so its files are not answered over one. What is missed is R4 alone, as far as I found.
   The empty message that sets a file apart comes from the checking copy only, which runs none of the file's code; an empty message of the first copy is still "did not say all". A file set apart is begun once, by `with-file`, also when the library broke.
2. **R3.** A real `kill -INT` to the process of a run while its kernel was at a slow `decide` of a library module: status 5, "internal fault; nothing of the file counts", no process left. In a plan outside a check, and between two files: the writer's tests send the signal; read, not repeated.
   *What is left*: the diagnostic keeps the first note (`diagnostics.fs:178`), so a Ctrl-C after another note of the same unit reads as a library fault. **Status 0 is possible there, and is honest**: the library is broken, every file not done is checked from nothing by a process of its own, and `libraryFault` is true. So the user has to press Ctrl-C again; no answer is wrong. By reading, not run. No matter for the merge.
3. **Cost at 800,000 constants, by reading.** Nothing passes over all constants. Once a run: for each further place of a name one comparison of two constants (with the repair, one with each earlier place), and for each name with two unlike proofs a walk over what each proof rests on, a new mark table each time, with a linear look through `vw-proofs` (and `vw-odd`) for each constant met.
   So it is (proofs) x (constants reached) x (such names). With Mathlib's 18 names, 36 walks: 36 x reached x 18 name comparisons; even at 10,000 reached (my guess) 6.5 million, seconds. Each file: one look at the names of `vw-unlike`. It would hurt only with hundreds of such names, or a proof that reaches most of the library; then `vw-proofs` and `vw-odd` want a map. How many "odd" names Mathlib has is not known to me; count them before the full run.

### Style, reuse, run

`module-view.fs`, `library-plan.fs`, `recheck.fs`, `elab-all.fs`: 352 words, none over five lines, none without a stack comment, no new global; new fields are in `vw` and `al`, written while the index is made or by one copy for itself. `check-duplicates.py`: none new. `noted-in` replaces `odd+`; `holder-among` uses `find-index`; the walk is `closure.fs`'s. `each-in?` is an "all of an Array" loop; `array-first` with the test turned round would serve, no matter.
Private copy of a6e63307f, own seeds: `module-view.fs`, `units-library.fs`, `recheck.fs`, `tests/cli/elab-all.fs` pass on Gforth 1.0; ten files by `--all` and `--separate`, three alone, both attacks without and with the repair, one interrupt, gforth-fast.
Not run: `elab_all.py`, `tests/cli/elab.fs`, any suite, the new planted faults, Gforth 0.7.3, Mathlib.

## Answer to the second re-check (2026-12-24)

- **R4**: the reviewer's repair, with one name changed (`place-compared`; `beside` is a word of `module-parts.fs`). A case and a fault for each of the two words (`libonce-beside-first-only`, `libonce-odd-below-followed`); `K0`, `K1`, `K2` in both orders of the list and both ways in `elab_all.py`.
- Counted by `mp-index-all` over all of Mathlib (10,976 modules): 0 names in `vw-odd`, 18 in `vw-proofs`, 0 in `vw-unlike`; `mp-proofs-compared` took 5 s. No map is needed.
