# Forth and trust review: `elab --trust-imports` (tr-trust-imports, ADR 0026)

Range: `c8b0fee3..8e97c43c` (5f7ce645, 21cec7a2, d0fedfa2, f92a344f, 8aaf9189, f48f4a17, 8e97c43c).
Findings: **0 blocking, 1 high, 1 medium, 7 low**.

Status 0 did not come out with the switch on any path tried, no line said `accepted` without `on trust`, and only the command line gives
the switch. The high finding is about what the pages promise: the file's own Lean code can bring in a false "hidden proof" itself.

Probes: `/tmp/claude-1000/s/685752176226/scratchpad/rt/` (`m/` the files, `driver.py` runs them on the tree's own test server, `out1/` whole outputs,
`eq.py` the comparison of the two trees, `plant.py` my planted faults). Trees: `../review-trust` = 8e97c43c, `../review-trust-base` = c8b0fee3.

## High

### H1. The file's own code can supply the hidden proof that is then believed; the ADR and ELAB.md say that only an import can
`src/bridge/believed.fs:60-78` (`private-one`, `hides?`), ADR 0026 T2 and T4, `docs/user/ELAB.md` "Trusting the imports".

What is believed is asked of the finished environment's own header. Code of the file can change that, in two ways, both run:

- `X1.lean`: the text imports `A` and a command. The command calls `importModules` with one module more, `Bad`, and `setEnv`
  (no private API). Then `theorem no : False := bad`.
- `X2.lean`: no module file at all. `invent! A made_up` puts a theorem `made_up : False` (proof `True.intro`) into the header's data of `A` in memory
  (private API). Then `theorem no : False := made_up`.

| | with the switch | without |
|---|---|---|
| X1 | `no: accepted on trust; axioms seen: none; uses 3 imported constants, 1 of them believed`, refused 0, status 6 | `no: rejected: it uses the imported 'bad'`, status 1 |
| X2 | the same, status 6 | `no: rejected: it uses the imported 'made_up'`, status 1 |

T2 says "still checked: every declaration of the file", T4 and the risk paragraph speak of a wrong proof *in an import*. Here the imports
that the user reads in the file are honest. The full check finds both, as it checks whatever the header names; so this is not only the known gap
9.4.9zc (forged header), it is worse with the switch: `False` itself is taken. It never gives status 0 or a bare `accepted`, hence not blocking.

To do before the merge: say it in ELAB.md's risk paragraph and in T4 ("Lean code that the file runs can also add such a proof itself: do not use
the switch to judge a file you do not trust"), and tell the owner with the question, since his yes rests on that paragraph; name the switch in plan row 9.4.9zc.
Worth having as well, small: `module-header?` (`src/cli/elab.fs`) has parsed the text's header already; compare its imports with
the final header's `imports` and stop with status 2 when they differ. That stops X1, not X2; X2 needs 9.4.9zc (the header's arrays held from before the first command).

## Medium

### M1. A hidden `partial` constant shown as a safe axiom is believed; an `unsafe` one is not
`src/bridge/believed.fs:67-68`: `proof-like?` asks `cinfo-unsafe?`, which is false for a definition of safety `partial`. Such a constant proves nothing
either (`partial def bad : False := bad` passes the relaxed check), and the rest of the bridge treats the two alike (`left-out?`, `hidden-as?`; Lean's
AddDecl.lean:121 shows both as an unsafe axiom).

`LP.lean` (Faces.lean's `faced`: `pbad : False := pbad`, `partial`, shown as a safe axiom), `X8.lean`: `import LP`, `theorem no : False := pbad`:
`no: accepted on trust; axioms seen: none; ... 1 of them believed`. The same with `unsafe` (`LU`, `X9`): `NOT PROVED: depends on pbad`, as T3 (built) says.
Only a module whose parts disagree does it: an honest one is refused by Lean's own rule (`PU.lean`, `rejected: ... unsafe declaration 'pbad'`, status 1).

    \ An unsafe or partial constant proves nothing: shown as an axiom, it stays one.
    : proof-like? ( cinfo -- flag ) dup axiom? swap left-out? or 0= ;

(`tests/cli/elab.fs` and `tests/bridge/recheck.fs` pass with it.) Add `hides-partial` beside `hides-unsafe`, and "partial" to T3 and BRIDGE.md.

## Low

- **L1. Modules that do not pair, found by the first check, end as an internal fault.** `believed.fs:54-57` (`parts-known`): once `rv-header` is set it returns ok when
  the arrays are the same, also when that very pairing had failed (`index-filled` refuses, but `header-kept` ran first). `private-one` then
  reads module `n` of an index that stops before it: `error: internal fault`, status 5, where the header comment and the full check say invalid,
  status 4 (probe on the double, `rt/probe/probe.fs`, to be run as `tests/cli/probe.fs` of a tree; the full run gives 4). Fails closed. Fix: `header-kept` only
  after the loop of `paired` succeeded, so that `parts-known` pairs again and gets the answer.
- **L2. `"importsTrusted":false` is given when nothing was checked.** `--trust-imports --json nofile.lean`: `false`, status 4, while the schema's text says "false: the
  file has no module header and was checked in full". Say "or the run stopped before the header was read".
- **L3. `--trust-imports changes nothing: ... all it uses is checked`** stands also above a report of a plain file with Lean errors or one cut short, where not
  all was checked. "is checked as without it" is always true.
- **L4. Raw field numbers.** `same-reads?` asks fields 2, 3 and 6 of a header, which `recheck.fs:169-171` names already. In `recheck.fs`:

      : header-regions ( header -- a ) 2 ctor-get ;   : header-modules ( header -- a ) 3 ctor-get ;
      : header-datas ( header -- a ) 6 ctor-get ;
      : regions ( -- a ) header header-regions ;      \ modules, module-datas alike
  and in `believed.fs`, with `2each` (lib/outcome.fs), one line a field: `2dup ['] header-regions 2each = >r ...`.
- **L5. Planted faults not caught** by the two unit files (`plant.py`): `header-kept` without `counted` (the header is then freed under `rv-header`: the
  one that matters), `rv-header` or `rv-believed` not let go; `same-reads?` without its `modules` or its `data` field (only `regions` is tested); `parts-known` without its
  test for no header; `data-shows?` without `same-theorem?` (the module cases may reach that one: not run). Nine others were caught.
- **L6. No row in OWNER_DECISIONS.md** for the yes to building of 2026-12-22 that the ADR's status line cites (the writer says so too).
- **L7. Cheap and not done: the statement of a believed constant is not compared with the private one.** `hides?` has both constants in hand and asks the
  kind alone, so an import that shows `axiom claim_holds : False` over a private `theorem claim_holds : True` gives `no: accepted on trust; axioms seen: none`
  (case `restated-imported`). T3 leaves R6 out in words, so this is as approved. But `shown-as?` there costs a pointer comparison in the usual case
  (`same-statement?`) and turns that into NOT PROVED (`two-faced-imported`, a visible body, it cannot find). With M1 and L1 in one trial
  tree (`rt/mut`) both unit files pass and the probe of L1 gives 4:

      : hides? ( name cinfo -- flag )
        tuck axiom? 0= if 2drop false exit then
        private-one tuck shown-as? if proof-like? else drop false then ;
  Recommended, with T3 changed to match; the owner decides.

## What was asked

**1. Without the switch.** Read word by word: `trusting?` is false, and each new branch then takes the old text or value (`accepted-text`, `.proved`, `.how-checked`, `j-totals`,
`j-counts` with `believed#` 0, `line?`, `.stop`); `believed?` is false for every slot, as `rv-believed` is empty. `settle` with `imports-whole` is `own-asked` for every slot
(`imports?` true before), with `imports-real` the old `shadowed?` test for an import and `own-asked` for the rest (false before). `md-find` is the body of `search-in`. `check --olean` and
`--compare` use only `md-find` of what changed. The one new effect: the paired header is held (`header-kept`) until the check is freed. The help and usage texts have the
option. Run (`eq.py`, `eq1.log`, `eq.log`): 138 runs without the switch on each tree, status and whole
output equal byte by byte in all 138: every case of `modules.txt` (a few also with `--json` and `--strict-axioms`; through the test server, also those meant for the command itself),
my own files, and 19 of the 89 corpus files. Stopped there: the corpus was not run whole. `--compare` and `check --olean` were read, not run.

**2. With the switch.** `report` sets 6 before the first line and `cli-code!` only raises; every other way out has a status of its own. Run, no 0 and no bare `accepted`: a file with only
`module`; `prelude` without and with declarations; one `example`; `unsafe` and `partial`; `IO.Process.exit 0` (2); a refused operation and Lean errors (2); an error under
`#guard_msgs` (6, NOT PROVED); `import all`; a theorem that a hidden import has too; a bad header (1); a missing file (4); `--json`, `--strict-axioms`, `--times` together; the switch after the file's name.
`--compare` is refused before the seeds are loaded, in both orders, also for a file without the header. The flag is set by `flag-option` alone; the launcher passes arguments only and reads no variable for it.
A file without the header is checked in full and may end with 0, as T1 says.

**3.** `settle` runs on the first check's slots: R9 (`misshown`), dropped, changed and foreign constants are refused as before; W9 (header flag changed) and
its `v_statement` alone give 2 with and without the switch; `meant` is asked of the very object.
An import the first check refuses stays refused. Visible `sorry` and axioms are NOT PROVED. The count: slots that are axioms with a non-axiom behind them, hidden bodies and constants
that only a visible body names included; an axiom, `unsafe` or missing one is named, not counted. Wrong only for M1.

**4.** The schema refuses `importsTrusted: true` with status 0, `accepted` or `acceptedAuxiliary` not 0, and a declaration's line of that kind cannot say `proved: true`. `mathlib-survey.py` is the one
reader of these reports that stores or resumes (searched: `elab-report`, `importedChecked`, `"accepted"` in `scripts/`, `tests/`); it gives `trusted`, in no share, and runs the file again with `--resume`.
`elab` writes no record or snapshot. AI_TOOLS.md says never to count one.

**5.** The risk is said first and plainly in ELAB.md and T4 (a statement `False` passes; `axioms seen: none` says nothing of hidden proofs), but for H1.

## Reuse

Searched: LIBRARY_WORDS.md; `grep -rn` in `src/` for `ctor-get -rot`, `ks-library-of ?dup`, `slot-lean-name {:`, `nmap@ if swap seen`, `same-field`, `: private-one`, `: data-one`;
`check-duplicates.py`: "184 baseline groups, each with a reason, none new or grown"; `check-lib-callers.py`: every library file used. No copy of a walk, map or search; `md-find` is taken out of `search-in`
and shared; the verdict path is the one `settle`. `met-otherwise?` is close to recheck.fs's `as-met?`, but the two differ for a name never met: both are needed. Only L4.

## Forth style

`forth-metrics.py --words 10`: `believed.fs` 19 words, 11 of 1-2 lines, 8 of 3-5, none longer, every one with a stack comment, 0 globals, 2 locals. `elab.fs` 245 words, `recheck.fs` 118,
`settled.fs` 35, `module-parts.fs` 99: none over 5 lines. `leanforth.fs` has its 16 long words from before (`cli-elab-usage.` was split). No new module-level state: `rv-header`, `rv-believed`, `st-rule`,
`el-trust` are fields of context records, freed or erased with them. `check-portable-forth.py`, `check-layers.py`, `check-outcome-steps.py`, `check-adr-status.py`: nothing. `slot-lean-name` is released on each way
out of `believed-mark` and `imports-shown`. The module comment of `believed.fs` is right but for M1 and L1.

## Not looked at

Mathlib files and the times (the writer's figures are not repeated), Gforth 0.7.3, `make tier`, coverage, Lean's part of the module cases beyond my own files, memory growth.

## What was done (the builder's answer, 2026-12-23, on branch tr-trust-imports)

- **H1, fixed.** Lean's `importModules` runs under the profiler's category `import`, and the first such run is that of the file's text; it ends before the file's first command.
  `after-import` (`profile.fs`) runs a word on its result once, not on one nested in it; `imports-noted` (`believed.fs`) holds the header. With the switch the finished file's
  header must have the very same four arrays (imports, modules, data, regions), else status 2 and nothing accepted. So X1 and X2 end with 2: cases
  `false-proof-imported-by-code` and `false-proof-made-by-code`. The proposed comparison with the text's imports was not needed, as this stops both. What remains (code
  that writes into memory, an import's own `initialize`, a module file changed on disk) is in ADR 0026 T4 and, for the file's own code, in ELAB.md's risk paragraph. Plan row 9.4.9zc
  says that the same words would serve the full check; that is the owner's to decide and is not done.
- **M1, fixed**, together with L7: `shown-as?` refuses a safe axiom before an `unsafe` or `partial` constant (`hidden-as?` asks `left-out?`), so `proof-like?` went away.
  Unit tests `hides-unsafe` and `hides-partial`, case `partial-shown-as-safe-imported`, planted faults for each. An `unsafe` constant that its module honestly shows as an unsafe axiom
  now counts as believed; only `relaxed` declarations can use it.
- **L1, fixed**: `header-kept` runs when the pairing is made; status 4 (`unpaired-early`).
- **L2, fixed** in the schema's text. **L3, fixed**: "is checked as without it".
- **L4, fixed**: `header-imports`, `header-regions`, `header-modules`, `header-datas` in `recheck.fs`, used with `2each`.
- **L5, fixed**: a test and a planted fault for each of the nine. `trust-holds` counts the heap's blocks and the headers' users, so a header not held, or not let go, is
  caught; `other-text`, `other-regions`, `other-modules` and `other-datas` give one array another each; `seen-whole` is the twin theorem. The test for no header is part of the comparison with the first header.
- **L6, fixed**: OWNER_DECISIONS.md, "`elab --trust-imports`: building approved, the merge is asked again".
- **L7, done**: `hides?` asks `shown-as?`. `retyped`, `other-parameters` and `restated-imported` are now NOT PROVED. `two-faced-imported` stays on trust, as the review says.
- Found while answering: a module number that Lean code forges was used as an index without asking whether there is such a module (`private-one`); `shown-in?` asks.
