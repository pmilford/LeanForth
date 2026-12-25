# Trust review of tr-mark: the repair of the lost mark

Range: `ac0de0b2c..dbd63d4c8` (873762c4f and its repairs dbd63d4c8). Line numbers are of dbd63d4c8.
Findings: 0 critical, 1 high (H1, older than the branch), 1 medium (M1), 4 low (L1 to L4).

## Verdict: FIX FIRST, for H1 alone

What the branch itself changes is right: D1 and D2 of review.md are closed, and in my runs nothing reaches status 0 or "accepted on trust"
that did not before. H1 is older, but it is the answer to the coordinator's question, it lets the lost mark through by another door (R9),
and its repair is one word in the line that this branch changes. It changes what is accepted, so the owner's yes is needed.

## Findings

### H1 (high, trust, older than the branch). With a second constant of the name in a left-out module, status 0 for the wrong constant
`src/bridge/recheck.fs:216-217` (`real-new`), `:199` (`hidden-one`). Against ADR 0024 R7 ("any other two are refused").
Module P shows `v := A` and privately imports a module that Lean leaves out for P's importers; that A is the one v means. If the file
also imports another module with an `A`, the second check takes that one and never reads the left-out module.
Each module here passed Lean's kernel as built, except Pu (R9), which was made with `debug.skipKernelTC`. P shows its body by
`addDecl (forceExpose := true)`.

| file (review/e2e/m4) | world | alone, also `--separate` | `--all` | should be |
|---|---|---|---|---|
| R1, Ma | P's A is 1 and P proves `pv : v = 1`; the file imports Qexp, A is 2; `t : v = 2 := rfl` | **0**, axioms none | 2 | 2 |
| R4, R5 | the same, the other A hidden (R5: `import all`) | **0** | R4: 2 | 2 |
| R7 | P's A is an axiom, the other a definition | **0, "axioms: none"** | 2 | 2 |
| R9 | P's A is *unsafe* (without the other import, R9a: 4); the other is safe and hidden | **0, "axioms: none"** | 2 | 2 |
| R3, R3h | `u : v = 1 := pv`, right | **1, "pv ... kernel rejected"** | R3: 2 | 2 |
| R0 | without the other A | 0 | 0 | 0 |

- On the head I ran R0, R1, R3, R4, R7, R9 (alone) and R0, R1, R9 (lists); the rest of the table, Ma, Mb, R2 and X1 on 873762c4f. R1, R7 and R9 are 0 on ac0de0b2c too.
- **Is anything false accepted? Yes, about the import; `False` itself was not.** `v = 2` is false of the v that P defines and proves to be 1.
  Ma (`v = 2`) and Mb (`v = 1`) both get 0, and `elab --all --separate` over Ma, Mb, R1, R7 ends with 0 (run on 873762c4f; on the head R0, R1, R9 do).
  `False` from both (R2, X1) is refused, 1, since everything in one run is checked over one A. So one run stays consistent; two runs do not agree.
- **Pinned Lean is worse:** it accepts `False` with "does not depend on any axioms" (R2a, X1). BEYOND_LEAN BI-28 says only that the clash
  "shows when a third file imports both". Add this case there.
- `--trust-imports`: R1, R4, R7, R9 give 6, "axioms seen: none".
- **Repair, tried in review/fix2:** read the left-out modules before any import's constant is taken.

      : real-new ( name -- cinfo | 0 )
        rest-read dup found-real sure-marked over clash? if drop clashing exit then
        dup if tuck counted swap rv rv-real nmap! else nip then ;

  R1, R3, R4, R7, R9: 2, "two constants named 'A', in ... and ..."; R0: 0. (R3h, R5, X1: 2, by the same line on 873762c4f.) units and units-library pass.
  Price, one run each on a busy machine: Data/Finset/Defs 70 -> 66 s; Data/Sum/Basic 37 -> 43 s (on 873762c4f). Both stay 0 with the same counts.
- **What it costs in answers:** a file that itself uses A, where v is not needed, then gets 2 too. `--all` and units.fs do that today.
  `recheck-cases.fs:392-394` expects 0 for that world and fails under the repair (its note says that units.fs refuses it): change it. The file stops there, so later cases, such as
  "With a safe A in Q nothing more is read" (:549), were not seen and will need it too. A left-out module that cannot be read then also
  stops a right file. I checked three Mathlib files with the line, not all of them: look in the survey's `--all` results for "two constants named".
- Tests to add: R1, R3, R7, R9 in `tests/elab/modules.txt`, and a fault that drops `rest-read`. The first check has the same gap for a
  safe hidden constant; only `--trust-imports` reports from it, so say it in ADR 0026 or read there too.

### M1 (medium, text). The guide does not say that the modes differ here
`docs/user/ELAB.md:157` speaks only of "in this file and in M", and `:511` says that `--all` finds two constants "also when nothing needs them".
In R1 the file does need them, and alone it gets 0. Goes away with H1's repair; until then say it.

### L1. File code can still get a right import blamed
A6: code of the file puts an unsafe axiom named `_private.Lax.0.three` into its Environment past the kernel. Then a right import is
"unsafe or partial", status 4 (2 before the branch). `cl-withheld?` (`src/bridge/closure.fs:211`) looks the name up in that Environment.
It fails closed and only a file that forges does it. Repair or one sentence in ELAB.md.

### L2. No test in add-decl.fs sees `mode 1 <>` go
`src/bridge/add-decl.fs:335`. My fault g4 (the condition removed) passes `tests/bridge/add-decl.fs`; I did not try the other tests. A test, or a reason that it cannot matter.

### L3. The first check now reads all left-out modules for an *own* unsafe declaration over an imported unsafe constant
`shown-seen` (`src/bridge/recheck.fs:291`). The answer stays 2 (U1, U2, Quot.lean). Only time; by reading, not measured apart.

### L4. The log says that dbd63d4c8 "is not reviewed again"
`docs/development/forth-reviews/LOG.md`, last row. This review covers it; add it.

## The four questions
1. **Closed.** D1: with both its faults planted (closure's bar and the mark in the axiom's line), F1, F2, F4, F6 with trust now say NOT PROVED
   and name h, hx, hp._unsafe_rec, hv (873762c4f; `believed.fs` is the same on the head). D2: the reason and 4 in both checks.
2. **`cl-withheld?` for a right import:** a namesake in a left-out module gave 4 on 873762c4f (C2); on the head 2, "two constants named 'x', in Mu and Mx".
   Own unsafe declarations over marked imports, with and without the header (U1 to U3): 2, "not supported yet". Own safe or unsafe constant of the hidden name: 2 (C1, A4, A5; the last two on 873762c4f).
   An earlier refusal leaves nothing behind: `fine` after refusals is accepted (A1, Q1). Without a header `told?` is not asked. File code can make it true (L1); I found no way to hide a refusal with it.
3. **Attacks**, on the head unless said:

| | default | `--all` | `--separate` | `--trust-imports` |
|---|---|---|---|---|
| F1 to F6 | 4 | 4 | 4 | 4 (2 before) |
| F7 | 4 | 4 | 4 | 6, axioms seen: none (ADR 0026 T4, as before) |
| F8 | 4 | 4 (873762c4f) | 4 (873762c4f) | 6, NOT PROVED: depends on ax8 |
| F9 | 4 | 4 | 4 | 4 (6 before) |
| G0, honest | 0 | 0 | 0 | 6 |

   **Run now, only read before:**
   - Kernel questions (Q1: check, whnf, isDefEq over six names): an error for the five over marked constants (before, three were answered), run status 2.
     `lax_thm`, whose proof is hidden, is answered as in Lean.
   - `addDeclCore` by file code (A1): refused for lax_h, lax_hx, lax_seen, seen; lax_thm is taken in the first check and refused in the second; 4.
     Trust: `bad.lax_thm` is "accepted on trust" (T4), the run is 4.
   - Kernel check skipped by the file, a refusal caught (A2, A3; 873762c4f, A3 also `--all` on the head): 4.
   - Twins, equal theorems of which one rests on an unsafe constant: T1 and T3 4; T2, where Lean keeps the good proof, 0. Trust (873762c4f): 6, axioms seen: none (T4).

   **Only read:** a private theorem shown with its proof (`backward.privateInPublic`); a left-out module that cannot be read (the author's unit tests have it).
4. **Mathlib/Data/Quot.lean** meets `lcProof`: 2 before, on 873762c4f and on the head, same text; with trust 2 before and on 873762c4f.
   Data/Part.lean: 2 before and on 873762c4f. Data/Finset/Defs.lean: 0 on both commits. I know no Mathlib file with status 0 over a hidden unsafe constant:
   the author's count has no safe body over a marked one.

## Tests, faults, style, reuse
- On the head recheck, closure, maps, add-decl, units-library, units and session pass (gforth, `-r 1M`).
- My faults: g1 (`sure-marked` out of `real-new`), g2 (`parts-ready` out of `shown-seen`), g3 (`cl-known?` out of `import-marked?`) are caught by recheck.fs; g4 is not (L2).
- Style: `forth-metrics.py --words`, the 8 changed files: 735 words, none longer than 5 lines, none without a stack comment. No new global; state is in `rv` and `cl`. No finding.
- Reuse: `check-duplicates.py` is clean on the head (on 873762c4f `clash?` was a new group); looked for `nmap@ dup if nip` and other lookups of the culprit in `src/`:
  `nmap-has?` and the merged `culprit-left-out?` replace the copies. No finding.

## Not run
The tier, coverage, the author's module cases and planted faults, Gforth 0.7.3. One run over 13 files with `--separate` hit my own time limit and gives no result; shorter lists replaced it.
Everything is in `.claude/work/unsafe/review/` (files e2e/m3 and e2e/m4, results log/, scripts bg*.sh, copies mark2 and fix2). An AI review does not replace the owner's yes.

## Answers (branch tr-mark, 2026-12-24, 0b2d00cf4)

- **H1 repaired**, in both checks. `sole?` in `src/bridge/recheck.fs` is the one rule: the modules that Lean left out are read before an import's constant is taken; two modules with the name, or one that
  cannot be read, refuse it, status 2. `real-new` asks it of every name, so the second round of the second check (`reopened`, `needs-met`) is gone, and `sure`, `sure-marked` and `nowhere` with it.
  R0, R1, R2, R3, R7, R9a and R9 are the cases `left-out-*` of `tests/elab/modules.txt`. Changed expectations of `recheck-cases.fs`, each looked at: a name of two modules that nothing else needs, 0 -> 2 (R7);
  a module that cannot be read, 4 -> 2, with its reason; modules that do not pair with their files, 2 as before, now with that reason.
- **The first check** asks the same of every name when no second one follows (`--trust-imports`): 1 % to 5 % more time, so it is closed there too; ADR 0026 T3 and ELAB.md say so. R1, R3, R7 and R9 give 2 with the switch.
  A constant of the *file* that a hidden one shares its name with stays outside (T3, case `name-of-unseen`).
- **M1:** ELAB.md says what holds now, the same in all modes. **L1:** a sentence there. **L2:** the condition `mode 1 <>` is removed: a safe declaration that names an unsafe or partial constant
  never gets past `bar-exc`, so nothing needed it. **L3:** plan row 9.4.9zza. **L4:** the log.
- BEYOND_LEAN BI-28 has the proof of `False`.
- Found on the way: with `--trust-imports` a constant that the finished file lost, and that only an import's body names, was "not in the finished file" (2) or accepted on trust (6) by whether the modules had
  been indexed. Now they always are, and it is 6, as the full check gives 0: the module holds it as it was shown.

## Re-check of the repair of H1: `dbd63d4c8..7677e3267`

Line numbers are of 7677e3267. Findings: 0 critical, 0 high, 0 medium, 2 low (texts, P1 and P2).

### Verdict for `ac0de0b2c..7677e3267`: CLEAN for trust

H1 is closed in all four modes. P1 and P2 are sentences and need not hold the branch. The owner's yes is still needed: more files get status 2 than before.

### 1. The runs, on 7677e3267

| file | alone | `--all` | `--separate` | `--trust-imports` |
|---|---|---|---|---|
| R0 (right, no second A) | 0 | 0 | 0 | 6 |
| R1, R3, R3h, R4, R5, R7, R9, X1 | 2 | 2 | 2 | 2 |

- Each 2 says "two constants named 'A', in ... and ..." (read alone and with trust). Ma (`v = 2`): 2, Mb (`v = 1`): 0, alone. R9a (the wrong import without a namesake): 4.
- `check --olean` over the same module files: R1, R9, K2f 2, "the constant 'A' is in two modules". (R0: 4, since the helper module Lax holds deliberately wrong constants.)
- The first check was rewritten, so again: F1 to F6 and F9 are 4, F7 and F8 are 4, with trust 6 as before; C1, C2, U1: 2; U4, T3, A1: 4; T2: 0.
- Mathlib: Data/Quot 2, with trust 2; Data/Sum/Basic 0, with trust 6; Data/Finset/Defs 0. Same counts as before.

### 2. Other doors of this kind
By reading every caller of `mp-find`, `mp-find-in`, `environment-find` and `home` in `src/bridge` and `src/cli`, and running where it says so:

| place | state |
|---|---|
| second check, every name (`real-new`, recheck.fs:216, so `seen-one` and `hidden-one` too) | closed: `sole?` (:208) is asked before either looks |
| first check with trust (`shown-hidden` :292, `shown-seen` :299) | closed: `barred?` asks for every name (elab.fs:338 sets it) |
| first check when a second follows | takes a safe constant without asking, on purpose; no answer of it is reported, the second check refuses (R1, R4). Answers to the file's own kernel questions come from it, as in Lean |
| `believed.fs` (`private-one`, `data-one`) | closed by the above: they judge only names that already passed `sole?` |
| `units.fs`, the library, `check --olean` | read every module first (`handed-units`, units-check.fs:175); run: `--all` and `--olean` above |
| the axioms' report | goes by the checked slots, so by the same constants |
| `--compare` (compare.fs) | compares terms by the names in them; it says nothing of what an import's name means. Not a verdict; no change needed |

**Named, still open or exempt:**
- **Equal theorems** are exempt by R7: K1 imports TwOk (`tw` by `rfl`) and PTw, whose `pt` was built over a left-out `tw` by an axiom. LeanForth: 0, "axioms: none"; Lean's `#print axioms`: `[ax]`.
  Without TwOk (K1a) it is NOT PROVED: depends on ax. Not false: the statement is proved without the axiom. ELAB.md, "Two proofs of one theorem", states the rule.
- **A constant that the *file* declares, with trust:** K4, `public def A` beside the A that P means: 6 with trust, 2 without (ADR 0026 T3, `name-of-unseen`).
  Where v is used over it (K2, K2f) trust gives 2 as well, so I got nothing false accepted on trust through it.
- **A name behind a hidden proof or body, with trust:** not reached (ADR 0026 T3, T4). By reading.

### 3. The texts
- ADR 0024 R7 and ADR 0026 T3: true against the runs above. The times in T3 are the author's, not repeated.
- BI-28: true. Every Lean claim in it was run: X1 and R2a (`False`, no axioms), Ma, Mb; and that `@[expose]` in a file's text cannot name a privately imported A
  (Pt, run now: "Unknown identifier `A`").
- **P1 (low).** ELAB.md, "two constants named 'x', in this file and in M": "status 2 ... also when nothing does" does not hold with `--trust-imports`, 6 (K4). Add "(not seen with `--trust-imports`)".
- **P2 (low).** BI-28 calls `addDecl (forceExpose := true)` "the condition". ADR 0024, R9, records honest modules whose public constants name one that importers do not get (helpers such as `match_1`). Say "for a name of one's own choice".

### 4. The earlier findings
- H1 closed. M1 closed: the modes now agree and ELAB.md says so.
- L1 closed by the sentence in ELAB.md. L2 closed: the condition is gone, and `bar-exc` stands before it (by reading; add-decl.fs passes).
- L3 is plan row 9.4.9zza. L4 closed in LOG.md.

### Tests and style
recheck, units, units-library, add-decl, closure, session pass (gforth, `-r 1M`). Four faults of mine in recheck.fs are all caught by recheck.fs: `shown-hidden` without `barred?`;
`barred?` without `parts-ready`; `rule-asked?` false for a name not found; true for a known one. `check-duplicates.py` is clean; no word is longer than 5 lines; the new state is a field of `rv`, no global.
No finding on style or reuse: `reopened`, `needs-met`, `sure`, `sure-marked` and `nowhere` are gone, and one word holds the rule.

### The head has moved
During this re-check the branch got new commits. `0b2d00cf4` replaces 7677e3267 (one line of recheck.fs differs) and `7c057b212` changes `rest-read` and `parts-ready`: they now read
under `cl-quietly`, so an earlier refusal is no longer kept as the modules' own reason. I read that source diff and ran a short check on `df3e4306a`: R0 0; R1, R3, R7, R9 2; R9a 4; R1 and R9 with trust 2;
`--all` over R0, R1, R9: 0, 2, 2; recheck.fs and units.fs pass. No finding. The rest of the table was not repeated there.

### Not run
The tier, coverage, the author's module cases and planted faults, Gforth 0.7.3; all of Mathlib for "two constants named": three files only. Files: review/e2e/m4, results review/log/{p,q,r,v}-*, scripts bgp1.sh to bgp6.sh, bgq.sh.

### Answers to the re-check
- **P1, P2 repaired:** ELAB.md says that `--trust-imports` does not look for a name of the file's own; BI-28 names Lean's helpers such as `match_1` beside `addDecl (forceExpose := true)`.
