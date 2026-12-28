# Calls of each word while a Lean file is elaborated, and the words compiled in place (2026-12-27)

The measurement behind [KERNEL_SPEED.md, section 14](../../KERNEL_SPEED.md). Source: 0b212fbbe, before the change;
Gforth 1.0.0 `gforth-fast`, one process. Calls are counted, not timed, so the load of the machine does not matter.

- `tools/calls-elab.sh TREE DIR FILE.lean` runs `elab` on a file with every basic block of the source counted, as
  [the first round](../words-in-place-2026-12-26/README.md)'s `calls.sh` does for `check`. The files: `Core.lean`
  (`Mathlib/CategoryTheory`), `List.lean` (`Mathlib/Algebra/Order/BigOperators/Group`) and `Radon.lean`
  (`Mathlib/Analysis/Convex`) with `--trust-imports`, and a small theorem over Mathlib without it. The code made of
  Lean's own functions has no source of ours and is not counted.
- The first round's `tools/hot-words.py`, with `--limit 25 --least 0.015 --layers lib,core,kernel,bridge,rt,import`,
  gives every word that may stand in another, has at most 25 words and at least 0.015 % of all calls in one file.
- `words.txt` is its output, in three parts: put in place, not put in place though they qualify, and the hot words
  that cannot stand in place or are too long, with the reason.

- `tools/work.py TREE RUN[-MINUS]...` (added 2026-12-28 for [section 18](../../KERNEL_SPEED.md)) ranks the words of the same
  counts by the work in them: each word's body, times how often each block of it ran. With `-MINUS` the import's run is
  taken off.

**Not put in place, though they qualify:**

- 45 words of `src/rt`: nearly all are called from the code made of Lean's functions, which a word in place makes
  longer, and slower to make at a function's first use. A trial of 2026-12-27 with the count up and down (`inc`,
  `dec`) in place there took 0.4 % more instructions on these files; these 45 were not tried one by one.
- 22 words of `json.fs` and `json-write.fs`: they had their round the same day (branch tr-small).
- `?room` (`src/bridge/words.fs`): two tests replace it while they run (`tests/support/short-room.fs`).
- `lf-log?`: the derivation log names only the words of its allow-list (`tests/core/check_log_isolation.py`), and
  `macro:` is none of them.
- `reader-take`, `lf-audit-held?`, `store-new`, `lf-lscope-passed?`: 25 words or just over with others in place.

**Put in place though longer:** `settle` and `object-span` (`src/rt/region.fs`), each used once, for every object of
a module file.

**Put in place though rarer:** `held` (`src/rt/closure.fs`), three words, at 0.01 %.

```sh
GFORTH=.../gforth-fast SEEDS=... LEAN_PATH=... calls-elab.sh TREE counts/core Core.lean --trust-imports
hot-words.py TREE counts/core counts/list counts/radon counts/new5 --limit 25 --least 0.015 \
  --layers lib,core,kernel,bridge,rt,import
```
