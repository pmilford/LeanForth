# Forth review: the joins of batch 4 (tr-batch-4)

Range `5b14c87ef..6b73ea734`. Read here: the merges' own content (`git show --cc` of all ten), `fdca18821`, `f3fc75685`,
`692be89e5..a98cc6824` (tr-warm-2), `f0e8fd55d..2f69767b6` (tr-sections), `a7cb30e77..b3e68b8cf` (tr-native-3, no log row until now).
Findings: **0 high, 1 medium, 2 low**. Verdict: **GO WITH CHANGES**. The batch as it stands, with `checker-translated?` false, has no
open fault that changes an answer; M1 must be in before that word becomes true.

Independent reviewer (Opus 5.6, the one of slices 1 to 3), 2026-12-29, read-only, in two clones of its own. The checker's words switched
on, and `--final` with machine code, are another review's.

## Findings

**M1 (medium). With the checker's words switched on, `check --record R EXPORT` of 2 MB or more is refused, though nobody asked for
machine code.** `48e6a8f98` lets `src/cli/leanforth.fs` refuse `--record` in a process that runs machine code; the launcher's
`lf_long_check` (`scripts/leanforth-run.sh:236-246`) keeps `--save-snapshot` away from that entry, but not `--record`.
- Run, in a clone with `: checker-translated? ( -- flag ) true ;`: `check --no-manifest --record r.rec tests/front/patterns-slice.ndjson`
  (3.6 MB) ends with status 4, "--record runs without machine code"; with `--no-machine-code` it is read as before (that export needs a rule `--record` lacks: status 2, "unsupported"); `--save-snapshot` in its place gives 0.
- With the word false, as in this batch, no machine code is made for `check`, and nothing is wrong.
- Repair (tried, it works): `--no-machine-code | --save-snapshot | --record | --env | *.lf) return 1 ;;`, and the comment above it ("nor when a snapshot
  is written, or a record"). Test: `test_large_export` in class `MachineCode` with `--record`; a planted fault that takes the word out.
  (The tests that exist record a small export only, which never takes that entry by itself.)

**L1 (low). `header-imports` is now two words**: `( header -- a )` in `src/bridge/add-decl.fs:805` (used by `text-imports.fs`) and
`( -- imports )` in `src/cli/elab.fs:394` (tr-sections). What is loaded after `elab.fs` and means the first gets the second, with
another stack effect. Nothing does today. Rename the new one, `own-imports` or `imports-of-header`.

**L2 (low). No memory for the next waiting process is told as an internal fault.** `chain-made` (`src/cli/warm-attempt.fs`, `7833626cb`)
THROWs what ALLOCATE gives; before, it was `outcome-full`, which `warm-copies` tells as "no memory", status 3. Now `status-of-throw`
makes it `fault`, status 5. By reading only. `helper-init` THROWs in the same way for its slabs. Repair, in one place for both:
`: chain-made ... /helper allocate if drop outcome-full exit then ...` again, with a test that puts another ALLOCATE in place, or map
-59 to `exit-limit` in `status-of-throw`.

## The questions asked

1. **Machine code and `command-hook`: it is called.** `function-replaced` changes the function's entry before its callers are made. A
   chain of seven attempts (examples, one within `#guard_msgs in`, kept, `quick`, run alone, a wrong theorem, a new start) gave the same
   verdicts, `judged`, `kept` and declarations with machine code and without: an example of an earlier text never shows again, which it
   would if the hook were not called.
2. **The count of refused functions through a chain is right.** With `room-left?` changed so that nearly all is refused: a run from the
   start file always 6956 (also after the chain), kept texts 7007, 7030, 7030, then quick ones 7758 and 8304: header, kept texts and its
   own, as WARM.md says.
3. **A copy that goes on keeps its own code.** The region is an `extra-section`: private memory of the process, so what a copy adds
   reaches nobody else.
4. **Imports read only to be compared: right.** `Broken.lean` (`import` and a line break) with `--no-kept`, `--kept`, `--final`, `--all`, `--separate`,
   with and without `--compare`: Lean's error, "not compared", never a PANIC, also on standard error. The same imports in another order or one
   twice: the remark, `same` true, status 0; other imports: status 7. The same for lists with `--compare-all --jobs 2`, each of
   `--no-kept`, `--kept`, `--separate`, `--final`, with machine code and without: eight runs, one answer.
5. **Schemas:** every line of those eight runs and of its reports fits `elab-all-0.1` or `elab-report-0.1`. `machineCode` of
   `check-report-0.5` stands in `measured` now, where it belongs.
6. **tr-warm-2's small rewrites**: `heard-parts ap ap-kept @ and`, `handed-down` without its two early ends (an ask that failed makes
   `helper-answer` false at once, no wait), `wm-goable` set false where the process is lost, `commands-known` by the memo: right, but for L2.
7. **tr-native-3 `a7cb30e77..b3e68b8cf`**: my five findings of slice 3 are answered. `replaced?` keeps a replaced word threaded; `small-made`
   asks that each small word has code; `m COUNT` is read with a bound.

**Planted faults.** Mine, in clones: `module-text?` never, no header read in the second half, `handed-down` with no answer, chain not cut
when the process is lost, `ap-kept` not looked at: all seen. Not seen, and rightly, as they change no answer: `cp-relisted` not cleared
(the record is erased before each comparison), `m 0` written, the commands walked each time, `imports dec` left out (one list kept until the
process ends). Of the authors' new ones I ran twelve: all caught.

## Reuse, style, state

- `check-duplicates.py`: 193 groups, none new. `check-lib-callers.py`, `check-layers.py`: clean. All words new in this range with a name
  that `src/` has elsewhere were listed: in one word list they are L1 alone; no helper came twice from two branches.
- `scripts/forth-metrics.py`, 9 files (warm*, elab, elab-all, compare, units-compare, helper): 1052 words, 53 % of 1 or 2 lines, 47 % of 3 to 5, one of 6 (`planning-ended`,
  not of this range); no word without a stack comment, no line over 90 characters.
- New state: `cp-relisted`, `el-header`, `al-refused`, `un-bodies`, fields of context records. No new global.

## Not run

`make tier`, `pre-tier.sh`, `cover-changed`; the whole of `elab_warm.py`; Mathlib files (the integrator's e7c.py has one); `convert`;
`test_memory_both_ways.py` (read); warm on plain gforth; L2 with a real lack of memory.
