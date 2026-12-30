# Forth review: the last commits of batch 4 (tr-batch-4)

Ranges `f767bfa32..041fceae4`, `ebcaae0af..5581d3132`, `15dffda07..d0d8cc25a`, the merge `d0e73558c` (by `--remerge-diff`) and
`d0e73558c..088f28f43`. Findings: **0 high, 0 medium, 2 low**, both in a test script. Verdict: **GO**.

Independent reviewer (Opus 5.6, the one of the joins), 2026-12-29, read-only, in a clone of its own at `088f28f43`. The other commits
between `6b73ea734` and `088f28f43` have rows of other reviews and were not read. This does not replace the owner's approval.

## Findings

**L1 (low). In the parts `closed` and `ends` nothing looks any more for an uncaught exception that ends with status 0**
(`tests/elab/elab_warm.py:577-584`, `:597`). `scripts/gforth-strict.sh` made such an end a failure, by Gforth's standard error; these two
parts now run Gforth without it, and never look at `Warm.said()`, where that text is. The change itself is right: a user has no such shell
(for `warm` the launcher gives its place to Gforth by `exec`), and the shell held the asker's pipe open, which WARM.md now says of a
user's own script. Repair, at the end of `Warm.shut` or once in each part:
`expect("no exception was told", not re.search("^Backtrace:|uncaught exception", warm.said(), re.M))`.

**L2 (low). Without `--part` the script still runs `closed` and `ends` through the wrapper** (`:597`: `options.part in ("closed", "ends")`),
though its help says "without it all"; there they meet the shell that `engine` is there to avoid. The Makefile always names a part, so no
suite is touched. By reading only. Repair: choose the engine in the loop over the parts, for each part by its name.

## The three questions

**1. The commits.**
- `041fceae4`: my L1 (`imports-of-header`) and L2 (`chain-made` by `block-zeroed` of `src/lib/blocks.fs`, a limit, status 3) are answered; the
  library word is the better repair. M1 (`--record` of a large export) is answered in `6b9acc950`, in `lf_long_check`, with a test and a fault.
- `ba1358a32`, `5581d3132`: machine code is made only where both the version (1.0.0 or 1.0.2) and the engine's sum are known; 1.0.1, "1.0.20"
  and another sum are refused. The folder of Gforth's own files follows the version that runs. `rules.fs`, `machine-code.fs` and
  `catch-room.fs` pass on gforth-fast 1.0.2. (The second changes one comment in Forth.)
- `d0d8cc25a`: right. `text-once` stands before the first use of the text and before any code of the file. A pipe (`<( COMMAND )`) with
  `--json`, `--compare` (also `--final`), `--times`, `--package`, `--trust-imports`, `-o`, `--kept --no-machine-code`: one theorem accepted each time. A named pipe in a
  list, with `--no-kept`, `--kept`, `--separate`, `--final`: accepted. `/dev/fd/7` written *in* a list: status 4, no file, nothing accepted. `warm` with its
  start file by a pipe: ready. Where a process of its own would have to read a pipe again: status 2, no verdict (`?read-out`, `plain-instead`).

**2. The merge `d0e73558c`.** `imports-begun` has both sides: `text-once`, then `header-read!` (which sets `el-module`), then `begin-pass`. `no-plain-file?`
is the old condition by De Morgan (there, and no plain file), `read-out?` and `?read-out` do what they did, with a local each. The test replaces
`header-read!` in place of `module-header?`; both faults follow the new text and are caught.

**3. The tests after it.** Weaker in L1 alone.
- `elab_corpus.py`: **stronger**. Both servers go through one wrapper, so what goes to standard error is held back alike; a machine-code server that
  ran as Forth is now a failure (`as_forth` hid that before); the difference is printed.
- `elab_area_end.py`: stronger, it wants machine code in one run and Forth in the other. `elab_modules.py` leaves `machineCode` out of the JSON line it
  compares; `test_checker_launcher.py` asks for that member.
- `elab.fs`, `elab-warm-runs.fs`, `copies.fs`: named words in place of quotations, three branches more, nothing taken away.
- `gforth-native.sh`: `-m 256M` first, so a test's `-e` comes after it, and a test's own `-m` now counts; tested, and the planted fault follows.
- `check_log_isolation.py`: the row allows `execute-parsing` in `src/lib/native/asm.fs` alone, where it names one section by a fixed text while the
  file loads; the new test refuses the same text in the kernel. Right.
- `test_native.py`: the smallest region is left out, as too few words fit in it. `native.toml`: `machine-code-checker-unasked` turned round and
  `machine-code-kernels-late-file` marked equivalent, both because `checker-translated?` is true now. Right.

## Reuse, style, state

`check-duplicates.py` 193 groups, none new; `check-lib-callers.py`, `check-layers.py`, `check_log_isolation.py` clean. Searched for a word that reads a
text once or tells a plain file: `plain-file?` and `absent?` are used. No word over five lines in the six files changed. No new state.
All 5851 faults of `faults.d` still find their text once.

## Run and not run

Run: the above; `rules.fs`, `machine-code.fs`, `copies.fs`, `elab.fs`, `elab-all.fs`, `test_check_log_isolation.py`, `test_test_hosts.py MachineCode`; seven of the authors'
faults, all caught: `text-read-again`, `text-read-out-any`, `text-read-out-kept`, `warm-no-memory-not-told`, `machine-code-record-large`, `native-any-version`,
`test-hosts-native-as-fast` (`text-read-out-any` by a crash of the test, status 139). Not run: suites, `elab_warm.py`, `elab_corpus.py` and the other
scripts of `tests/elab` (read), plain gforth and 0.7.3, faults of my own.

## Row for LOG.md

| 2026-12-29 | `f767bfa32..041fceae4`, `ebcaae0af..5581d3132`, `15dffda07..d0d8cc25a`, `d0e73558c..088f28f43` and the hand-written part of the merge d0e73558c (branch tr-batch-4) | the last commits of batch 4: the answers to the review of the joins, Gforth 1.0.2 beside 1.0.0 for machine code, a file's text read once (`text-once`), the tests after it: src/cli/{elab,elab-all,elab-kept,warm-attempt,machine-code}.fs, src/lib/native/{known-engine,asm}.fs, tests/cli, tests/lib/copies.fs, tests/support/gforth-native.sh, tests/elab | the same independent Forth reviewer (Opus 5.6): pipes in eight ways of `elab`, in lists and as warm's start file, three test files on Gforth 1.0.2, 7 of the authors' planted faults | [2026-12-29-batch-4-forth-last.md](2026-12-29-batch-4-forth-last.md) | **GO**: 0 high, 0 medium, 2 low (elab_warm.py: two parts no longer look for an uncaught exception; without `--part` they still run through the wrapper) | 2, open |

## Answered (2026-12-29)

- L1: at its end tests/elab/elab_warm.py looks in what every `warm` of the run said for `Backtrace:` and `uncaught exception`, whatever engine it ran on.
- L2: the engine is chosen for each part, so a run without `--part` gives `closed` and `ends` the engine itself too.
