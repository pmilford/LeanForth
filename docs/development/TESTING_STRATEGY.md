# Testing strategy

LeanForth aims for deliberately extensive tests across units, interfaces,
functional behavior and regressions. Coverage percentages are useful for
finding gaps, but cannot exceed 100% and do not establish correctness. Review
test quality, requirements coverage and adversarial cases as well as metrics.

## Forth test harness

Gforth 1.0 ships `test/ttester.fs`, derived from the established Forth test
suite. Its `T{ code -> expected }T` form checks both stack depth and contents;
it also supports floating-point cases. Investigate using it as the common
unit-test vocabulary instead of inventing a new framework. The installed Gforth
1.0 has a copy, but availability on other hosts and license terms must be
checked before depending on or distributing it. The bundled file requires its
copyright notice to remain if redistributed.

Printing an error alone is insufficient for CI. The test adapter assigns the
tester's `ERROR-XT` to print the assertion and throw, so the process fails on
the first error. `make test-harness` checks a passing test and two deliberate
failures. This adapter and the core tests pass locally with Gforth 1.0.2 and
the Ubuntu 24.04 Gforth 0.7.3 package extracted into a temporary directory.
CI runs `make test` on Ubuntu's Gforth package and `make check`, which adds
every pinned-Lean comparison, on pinned Gforth 1.0.2 and Lean 4.35.0. Both are
the same x86-64 Linux platform; test other hosts before claiming support.

## Layers

- Unit: each word's stack effect, expected behavior, edge cases and failure
  paths, including malformed data and resource limits.
- Interface: API and serialization schemas, stack contracts, error codes,
  deterministic behavior and supported/unsupported version boundaries.
- Functional: real end-to-end theorem and executable-program workflows once
  implemented, with correct proof artifacts and explicit runtime assumptions.
- Regression: preserve every fixed bug and previously observed discrepancy as
  a reproducible test; distinguish unsupported behavior from rejection.
- Differential and adversarial: compare supported terms with pinned Lean,
  test both false acceptance and false rejection, fuzz malformed inputs, and
  plant faults (`make mutants`, below) to check that the tests catch them.
- Portability: run portable tests on supported Forth hosts; record exact host
  versions and separate host assumptions from tested LeanForth behavior.

CI must fail closed on missing prerequisites, crashes, timeouts, malformed
inputs and failed assertions. Coverage tooling, additional packages and test
fixtures must be assessed for portability and license compatibility before
adoption. No test suite replaces human review of kernel rules or proof of
compiler and runtime correctness.

## Fail-closed safeguards (added 2026-11-02)

- **No proof by `sorry`.** Every Lean invocation in the test scripts passes
  `-DwarningAsError=true`, so `sorry` and other warnings fail the run.
  `tests/reference/sorry-must-fail.lean` is a false theorem proved with
  `sorry`; `make reference` requires Lean to reject it.
- **Static Lean guard.** `make check-lean-sources` (part of `make test`, no
  Lean needed) fails if a Lean test file uses `sorry`, `admit`,
  `native_decide`, a `warningAsError` override or an `axiom` outside the
  allowlist in `scripts/check-lean-sources.py`, or if a script runs Lean on a
  file without the strict flag.
- **Timeouts.** Every Make recipe runs its command under
  `timeout $(TEST_TIMEOUT)` (default 1,800 s; 600 s until 2026-11-10, when loaded machines hit it), and each CI job has a
  `timeout-minutes` limit, so a looping test fails instead of hanging.
- **Size guards.** Differential scripts check both tables' line counts and
  exit on mismatch before comparing them.
- **Documentation links.** `make check-docs` fails on broken links.
- **Gforth that could not start** (2026-11-18, after one unexplained exit
  5 under coverage). Under `ulimit -u 1200` the limit counts every thread
  of the user, other agents' job pools included; bash retries a refused
  fork for about 15 seconds, then ends with status 254, which a caller
  read as a Gforth failure. `scripts/gforth-strict.sh` and `bin/leanforth`
  now say "could not start Gforth: resource limit" (254; "exec failed"
  for 126 and 127) with the user's thread count and process limit, read
  from `/proc` without starting a process (`scripts/start-limit.sh`);
  `bin/leanforth` still exits 5, an internal fault, and
  `scripts/coverage-gforth.sh` starts no process before it becomes the
  strict wrapper. `tests/scripts/test_start_limit.py` (in
  `make test-harness`) runs `bin/leanforth` on a wrapper whose own limit
  is 1 (`ulimit -u 1` in that process only).
- **No crash dumps** (2026-12-22). On WSL a crash of Lean or Gforth left its memory, up to 7 GB, on the
  Windows disk. `make`, `scripts/pre-tier.sh`, `scripts/tested-tree.py`, `scripts/mutants.py` and
  `scripts/mathlib-survey.py` set a core limit of 1 byte for all they start (`scripts/core_limit.py`; 0
  does not stop a dump that goes to a program). For a test started by hand: `prlimit --core=1:1 COMMAND`;
  for a dump that you want: `ulimit -c unlimited` and the program itself, without these runners.
- **Gforth exit status.** Gforth 1.0 exits 0 after an uncaught error when
  its error report itself fails: with `BASE` 0 the report divides by `BASE`
  and ends in "Division by zero" (Gforth 0.7.3 exits 1). A test that
  crashed after `0 base !` therefore passed silently, and a planted fault
  survived. The Makefile now overrides `GFORTH` with
  `scripts/gforth-strict.sh`, which runs the real Gforth (kept in
  `LEANFORTH_GFORTH`; `GFORTH=...` on the make command line still names
  it) and exits 1 when Gforth exited 0 but its stderr holds a `Backtrace:`
  line or "uncaught exception". `scripts/mutants.py` wraps Gforth the same
  way, and the fault `base-zero-crash` in `tests/mutants/faults.toml`
  checks it. Stderr is replayed when the run ends, not live. Probes:
  `.claude/work/TS/p1.fs` to `p3.fs` (local, gitignored). Limit: it
  recognises Gforth's error report text; a run that ends early without
  an error report (for example a stray `bye`) is not caught.
  `scripts/gforth-fast` beside it runs the real `gforth-fast` through the
  same check, for scripts that look for `gforth-fast` beside `$GFORTH`
  (`tests/core/compact-init.sh`). Without it that test fell back to plain
  Gforth and timed out on CI once (run 41794140859, 600 s limit,
  2026-11-04).
  Both wrappers refuse to treat a wrapper of `scripts/` as the real Gforth
  and refuse to nest more than three deep, and the Makefile replaces a
  `GFORTH` that names a wrapper with the real Gforth: on 2026-11-04 a
  `GFORTH` naming the wrapper was passed on as `LEANFORTH_GFORTH`, the
  wrapper called itself, and about a thousand copies exhausted the
  machine's memory (39 GB and 16 GB swap) and crashed it.

The 2026-11-02 coverage review and its open items are recorded in
[the test coverage review](TEST_COVERAGE_REVIEW.md).

## Running the suites: parallel jobs and the Lean cache

Added 2026-11-03, when `make test` had grown to 36 s and `make check` to
345 s run one target at a time, and agents ran them several times per task.

**Parallel jobs.** The Makefile runs `JOBS` targets at a time (default 8,
unless `-j` is given; `JOBS=1` or `-j1` runs one at a time) and prints each
target's output in one piece (`--output-sync=target`, GNU make 4.0 or
later). Every target writes only into temporary folders of its own
(`mktemp -d`, Python's `tempfile`), never into a fixed path or the tree: a
`make -j8 check` of the unchanged suite (commit `8148f3f`) passed and left
no file of the tree changed. A Forth test that writes files names them with
`scratch-file` (`tests/support/scratch.fs`): in the folder `LF_TEST_SCRATCH`
names, which the Makefile makes for each such command and removes after it
(`scripts/with-scratch.sh`), and `scripts/mutants.py` for its run, else in
`/tmp`; before 2026-11-12 four tests wrote fixed `/tmp` names, and two
worktrees running `tests/lib/sections.fs` at once failed a push on Gforth
0.7.3. The exceptions to "its own folders" are the shared results
`build/inductive-expected.out` and `build/program-clamp/` (below), each
made once per make run by a target the others wait for.
`tests/core/compact-verify.sh` runs its two
independent Gforth runs side by side. A failing target stops make from
starting others; make waits for the running ones, prints
`make: *** [Makefile:LINE: TARGET] Error N` naming the target, and exits
with status 2. CI runs both suites with the default 8 jobs.

**Parallel runners** (2026-11-19). Inside one target, the slow Python runners
(`tests/front/check_s2.py`, `check_tactics.py`, `check_showcase.py` and the
tactic runners `tests/front/tactics/*/check.py` through `tactic_check.py`) used
to start one `bin/leanforth` or Gforth process for each `.lf` file, wrong proof
or case, one after another. They now build the list of their independent
commands and run them through `tests/support/parallel_runs.py` (`run_all`):
at most `LEANFORTH_TEST_JOBS` at once (default `min(4, cores)`, because each case
may start several processes and CI runs under `ulimit -u 1200`), the results read
back in the order of the list, so every message, golden comparison and failure
report is the serial run's, and the first failure in order is the one
reported. `LEANFORTH_TEST_JOBS=1` runs the cases one at a time in a plain loop,
as before; `make test LEANFORTH_TEST_JOBS=1` passes it on. This is separate
from make's `JOBS`, which counts targets: with `JOBS=8` a runner may run four
processes per target. A case that shares a temporary file, or reads what an
earlier case wrote, stays out of one `run_all` (the runners' comments say
which); `tests/scripts/test_parallel_runs.py` (`make test-parallel-runs`) tests
the helper.

**A change's unit tests on every Gforth** (owner, 2026-12-21: a full run was lost to a word Gforth 0.7.3
lacks). `make test-hosts [BASE=main] [JOBS=4]` (`scripts/test-hosts.py`) runs the Forth unit test files the branch
reaches, before any full test: every unit test file whose `require` closure holds a `.fs` file that differs from
the merge base of `BASE` and the working tree, changed test files among them. The finder is `make cover-changed`'s
(`scripts/coverage.py`'s `UnitTests`), and each file runs as its own line of the Makefile's recipes, so with the
stack options and variables `make test` gives it. The hosts run in order, gforth, gforth-fast, "machine code"
(gforth-fast, the words of `src/` that the test loads translated first: `tests/support/gforth-native.sh`, which fails when none was,
[MACHINE_CODE.md](../design/MACHINE_CODE.md)), Gforth 0.7.3 (`LF_GFORTH073=`, by default the main checkout's `.claude/work/A/gforth073.sh`), four files at once, each file
stopped after 600 seconds. The first host with a failure ends the run and every failing file of it is listed; a
line that could not be started counts as a failure. When the change reaches more than 60 files, the changed test
files and one file of each folder of `tests/` run first, on all hosts, and the rest afterwards, so a word a host
lacks shows early. A file a host cannot run is a row `FILE HOST REASON` of `tests/ratchets/hosts-excluded.ratchet` (host
`gforth`, `fast`, `native` or `073`): each run says it with its reason, and a row that names no unit test file is refused.
A missing host is said and left out (exit 0). `--list` prints the files and runs nothing. A changed source that no
unit test loads is said; `make cover-changed` is what fails on it. The end-to-end tests are not run. Tests:
`tests/scripts/test_test_hosts.py` (`make test-coverage`).

**The Lean cache.** Pinned Lean's verdicts are deterministic, and most of
`make check`'s time was Lean re-checking unchanged files. Unless `LEAN_CACHE=0`, the
recipes get `LEAN` set to `scripts/lean-cache.py` and `LEANEXPORT` to
`scripts/leanexport-cache.py`, stand-ins that replay a stored run when
every input of it is unchanged and run the real tool otherwise:

- What is cached: a Lean call `lean [-D…]… [-o OUT.olean] [--run] FILE.lean`
  with nothing after the file (its output, exit status and `.olean`), and
  any `leanexport` call (its output and status). Only Lean's or the
  exporter's own run is skipped: the Forth side of every comparison, and
  every script that reads Lean's output, always runs.
- The key is the SHA-256 of everything such a call reads: the toolchain
  (SHA-256 of the `lean` binary and its shared libraries, `lean --githash`,
  the name and size of every file of its library folder; recomputed when
  the binary, a shared library or the library folder changes on disk, so a
  file edited in place deep inside the library is not noticed: reinstall a
  toolchain, never edit it), the options in order, the source text, the
  main module's name (Lean 4.35 derives it from the source's path relative
  to the working folder, and it changes the `.olean`), the SHA-256 of every
  file of each `LEAN_PATH` folder outside the toolchain, every
  other `LEAN_*` variable, the exporter's arguments, and whether stdout and
  stderr are one file. The paths Lean echoes (the source as given, the `-o`
  path, `LEAN_PATH`) are stored as placeholders and restored on replay, so a
  file checked from a new temporary folder still hits.
- Never cached, so always run: `--version`, `--githash`, `--print-prefix`,
  `--run` with program arguments (`tests/reference/program-ir-run.lean`
  reads its cases from files), any other argument, a source whose text
  names an IO input (files, stdin, the environment, processes, clocks,
  random numbers; `universe-scope-terms.lean` reads the clock), `-o` for a
  file with a `module` header (Lean writes five files), any call
  that imports an `.olean` the cache did not see compiled by a cacheable
  call (so an IO input cannot hide in an imported module), exit statuses
  other than 0 and 1, and output that reports exhausted memory or stack.
- `LEAN_CACHE=0` runs every Lean and exporter call and stores nothing; it
  is the default when the `CI` variable is set, and `.github/workflows/ci.yml`
  passes it explicitly, so CI never replays a cached run. `LEAN_CACHE=verify`
  runs every call and fails (status 125) where a stored entry's status or
  output differs from the new run. On 2026-11-03 `make check
  LEAN_CACHE=verify` over a full cache reran the 294 cached calls: 292 gave
  the same status and output as stored, none differed, and two missed:
  they import the `.olean` of `tests/reference/stack-clamp.lean`, which Lean
  4.35 writes with other bytes on every compile (four compiles, four
  files; same messages and status). So a replayed `.olean` is one Lean
  wrote for the same inputs, not always the bytes a new run would write;
  every call that imports it is keyed by the bytes replayed, and verify
  mode only logs a differing `.olean`. The other `.olean` files measured
  (`program-contracts`, `composition`, `checked-add`) were identical.
- The cache is shared by every worktree of a clone: the main checkout's
  `.claude/work/lean-cache/` (git ignores it; set `LEAN_CACHE_DIR` for
  another place). Entries are written to a temporary folder and renamed
  into place, so parallel jobs and worktrees can share it; the scripts
  delete nothing but their own temporary folders. After one `make check` it
  held 223 entries in 361 MB (344 MiB), nearly all of it the export of
  Lean's `Init` (346 MB on its own, written once per toolchain). Entries of changed inputs
  stay until the folder is deleted (by name) to empty it. `LEANFORTH_LEAN_CACHE_LOG=FILE` logs every call as hit, miss
  or run, with the reason.
- Trust: the cache is local data, trusted like the working tree. A local
  pass with the cache replays Lean's earlier verdicts on identical inputs;
  CI's run without the cache is the record. Time reports inside a replayed
  run (the SHA-256 specification's "proved in N s") show the replay's time.
- Tests: `make test-lean-cache` (in `make test`) runs the stand-ins on a
  fake toolchain: a repeated call is replayed without running the tool,
  with the same output, status and `.olean`, and a change to each input
  misses (source text, module name, option, imported `.olean`, toolchain
  binary and library, `LEAN_*` variable, exporter arguments); it checks
  what is never cached, `LEAN_CACHE=0`, verify mode (a changed output
  fails, a changed `.olean` is logged, the Makefile's own `LEAN_CACHE` and
  `LEAN_CACHE_DIR` do not change the key), restored paths, one stream's
  order, and that the Makefile uses the cache only without `LEAN_CACHE=0`
  and `CI`. Nine planted faults (`lc-*` in `tests/mutants/faults.toml`)
  are each caught by it.

**Timings.** Each target of `make check` run on its own, one after another,
on Gforth 1.0 and Lean 4.35.0 (10 cores, other work on the machine; load
average 1–8). *Before*: commit `8148f3f`, before these changes. *No cache*:
`LEAN_CACHE=0`, as CI runs. *Cached*: every Lean and exporter run replayed.

| Target | Suite | Before (s) | No cache (s) | Cached (s) |
| --- | --- | ---: | ---: | ---: |
| `check-docs` | test | 0.1 | 0.1 | 0.1 |
| `check-lean-sources` | test | 0.1 | 0.1 | 0.1 |
| `check-portable-forth` | test | 0.7 | 0.8 | 0.8 |
| `smoke` | test | 1.5 | 1.6 | 1.8 |
| `test-harness` | test | 0.0 | 0.0 | 0.0 |
| `test-lib` | test | 0.8 | 0.8 | 0.9 |
| `test-core` | test | 5.9 | 6.2 | 6.7 |
| `test-composition-fixture` | test | 4.4 | 4.7 | 5.3 |
| `test-program` | test | 0.0 | 0.0 | 0.0 |
| `test-present` | test | 0.3 | 0.3 | 0.3 (6 since plan task 6.2.0: `print-deep.fs` prints terms 10,000 deep) |
| `check-doc-examples` | test | 1.5 | 1.6 | 1.8 |
| `test-program-ir` | test | 0.4 | 0.4 | 0.5 |
| `test-program-ir-run` | test | 0.4 | 0.4 | 0.4 |
| `test-environment` | test | 3.2 | 3.4 | 3.6 |
| `test-run-records` | test | 3.1 | 3.4 | 3.7 |
| `test-bignum` | test | 4.5 | 4.7 | 5.1 |
| `test-sha256` | test | 1.5 | 1.6 | 1.8 |
| `test-manifest` | test | 0.2 | 0.2 | 0.2 |
| `test-author` | test | 1.0 | 1.0 | 1.1 |
| `test-front` | test | — | — | 0.6 (new 2026-11-12, plan FE1a-b; not yet timed in the three runs) |
| `test-mutants` | test | 3.2 | 3.2 | 3.2 |
| `test-reexport` | test | 1.0 | 1.0 | 1.2 |
| `test-compact` | test | 0.9 | 0.9 | 0.9 |
| `test-stage` | test | 1.0 | 0.9 | 0.9 |
| `test-doc-examples-lean` | check | 8.4 | 9.0 | 2.7 |
| `reference` | check | 39.4 | 46.3 | 1.6 |
| `reference-export` | check | 2.8 | 3.1 | 0.5 |
| `reference-first-checker` | check | 1.9 | 2.3 | 0.3 |
| `reference-binder-domains` | check | 0.9 | 1.0 | 0.1 |
| `test-name-differential` | check | 0.7 | 0.9 | 0.1 |
| `test-level-differential` | check | 0.8 | 0.9 | 0.2 |
| `test-level-assignment-differential` | check | 0.7 | 0.8 | 0.2 |
| `test-level-compare-differential` | check | 2.4 | 2.8 | 0.3 |
| `test-level-substitute-differential` | check | 0.8 | 1.0 | 0.2 |
| `test-mixed-shift-differential` | check | 0.8 | 1.0 | 0.2 |
| `test-mixed-instantiate-differential` | check | 0.8 | 0.9 | 0.1 |
| `test-mixed-beta-differential` | check | 0.8 | 1.0 | 0.1 |
| `test-mixed-convert-differential` | check | 0.8 | 1.0 | 0.2 |
| `test-mixed-level-substitute-differential` | check | 0.9 | 0.9 | 0.2 |
| `test-mixed-signature-differential` | check | 0.8 | 1.0 | 0.2 |
| `test-mixed-infer-differential` | check | 0.9 | 0.9 | 0.2 |
| `test-constant-term-scope-differential` | check | 0.9 | 0.9 | 0.2 |
| `test-mixed-shift-plain-differential` | check | 0.9 | 0.9 | 0.2 |
| `test-mixed-instantiate-plain-differential` | check | 0.8 | 1.0 | 0.2 |
| `test-mixed-beta-plain-differential` | check | 0.9 | 1.0 | 0.2 |
| `test-mixed-convert-plain-differential` | check | 0.9 | 1.0 | 0.2 |
| `test-mixed-infer-plain-differential` | check | 3.8 | 4.1 | 0.3 |
| `test-mixed-definition-differential` | check | 0.9 | 1.0 | 0.2 |
| `test-mixed-level-substitute-plain-differential` | check | 0.9 | 1.0 | 0.2 |
| `test-mixed-infer-constant-differential` | check | 0.8 | 1.0 | 0.2 |
| `test-export-signature-differential` | check | 1.2 | 1.3 | 0.4 |
| `test-export-specialization-differential` | check | 1.4 | 1.6 | 0.6 |
| `test-first-checker-differential` | check | 1.9 | 2.3 | 0.3 |
| `test-binder-domains-differential` | check | 3.5 | 4.0 | 0.3 |
| `test-universe-scope-differential` | check | 2.6 | 3.0 | 1.2 |
| `test-depth-differential`, `test-depth-fed-differential` (plan task 6.2.0, 2026-11-04; listed first in `check`) | check | — | about 40 each | about 40 each |
| `test-depth-deep-differential` (in `check` since 2026-11-11) | — | — | about 9 (770 until the depth work) | about 9 |
| `test-program-differential` | check | 0.8 | 0.9 | 0.1 |
| `test-program-stack-differential` | check | 1.2 | 1.5 | 0.2 |
| `test-program-values-differential` | check | 0.9 | 1.1 | 0.2 |
| `test-program-depth-differential` | check | 0.8 | 0.9 | 0.2 |
| `test-example-reference-differential` | check | 1.6 | 1.9 | 0.2 |
| `test-add-reference-differential` | check | 1.7 | 2.0 | 0.2 |
| `test-abs-reference-differential` | check | 1.4 | 1.9 | 0.2 |
| `test-factorial-reference-differential` | check | 1.5 | 2.0 | 0.2 |
| `test-gcd-reference-differential` | check | 1.5 | 1.8 | 0.2 |
| `test-range-64-differential` | check | 1.5 | 1.9 | 0.2 |
| `test-memory-reference-differential` | check | 1.2 | 1.5 | 0.2 |
| `test-memory-frame-differential` | check | 2.3 | 2.8 | 0.3 |
| `test-printer-differential` | check | 2.6 | 3.2 | 0.4 |
| `reference-program-ir` | check | 5.2 | 6.3 | 0.1 |
| `reference-program-ir-run` | check | 29.9 | 29.4 | 9.9 |
| `reference-bignum` | check | 10.9 | 9.9 | 3.4 |
| `reference-manifest` | check | 1.1 | 0.8 | 0.3 |
| `reference-author` | check | 69.4 | 60.6 | 13.2 |
| `reference-reexport` | check | 2.0 | 1.8 | 0.5 |
| `reference-compact-init` | check | 78.5 | 57.3 | 40.7 |
| `reference-constructions` | check | — | — | about 90 (new 2026-11-12, plan FE6; one run, `nice -n 10`, other agents running) |
| `mutants-check` | check | 0.1 | 0.0 | 0.0 |
| `test-compact-faults` | check | 7.5 | 6.9 | 6.1 |
| `test-lean-cache` | test | — | 2.6 | 2.6 |
| sum, every target of make test | | 36 | 40 | 43 |
| sum, every target of make check | | 345 | 335 | 132 |

Since plan task 5.5.1 (2026-11-12) three targets run LeanForth's checker on
an export of Lean's program proofs with `--jobs 2`, so they are listed
first in `check`: `reference-program-ir-run` now also records the clamp
receipt's evidence (Lean exports the clamp proofs' 4,277 declarations and
LeanForth checks them; 154 s), `reference-program-mutants`
checks the program, contract and proof mutants in one export of 4,284
declarations (122 s), and `reference-program-sha-export` the
SHA-256 helper words' 2,890 declarations twice (86 s); measured
with `JOBS=2 LEAN_CACHE=0` on a loaded machine (load 6-8 on 10 cores), 2026-11-12: 154 s, 122 s and 86 s.

**The same checks, done once (2026-11-12, evening).** Each of these
targets checked the same input twice. Now `program-clamp-record` records
the clamp evidence once per make run, its LeanForth check also writing a
snapshot (`check --save-snapshot`), into `build/program-clamp/`;
`reference-program-ir-run` compares that evidence with the committed one,
and `reference-program-mutants` checks its export with the seven changed
copies against the snapshot (`check --snapshot`): the 4,277 originals are
taken from it unchanged and only the copies are checked. The test requires
both that every declaration of the export alone was accepted (exit 0) and
that exactly the originals came from the snapshot (`snapshot.import`, each
declaration's `provenance`). `reference-program-sha-export` does the same
within its own run.
`reference-demos` starts all fifteen LeanForth runs of its five demos (check,
wrong twin, print) side by side, the costliest first, four at a time as
before, instead of each demo's three one after another. In `tests/cli`,
`MemoryPerCheck.test_snapshot_pair` and `Jobs.test_same_output` run their
independent cases two at a time. Every assertion is kept. Measured with
`JOBS=2`, the Lean cache on, old and new run back to back on a machine
other agents loaded (load 6-16 on 10 cores; wall seconds):

| Target or test | Before | After |
| --- | ---: | ---: |
| `program-clamp-record` (new; the clamp check, once) | — | 110.8 |
| `reference-program-ir-run` (own commands after the record) | 137.5 | 11.5 |
| `reference-program-mutants` (after the record) | 127.9 | 13.9 |
| `reference-program-sha-export` | 63.9 | 42.2 |
| the three together (`make ... JOBS=2`), CPU | 192 wall, 597 CPU | 125 wall, 308 CPU |
| `reference-demos` (two runs each) | 98.7, 84.2 | 69.7, 68.2 |
| `MemoryPerCheck.test_snapshot_pair` (two runs each) | 39.9, 30.8 | 20.4, 17.9 |
| `Jobs.test_same_output` (two runs each) | 24.1, 21.0 | 12.0, 11.4 |

The demos and the two command-line tests use the same CPU as before (about
200 s, 34 s and 22 s); only their waiting is gone.

**leanforth verify (plans 8.4.1b-d, 2026-11-13).** Five targets,
[PROGRAM_VERIFY.md](../programming/PROGRAM_VERIFY.md); seconds of the last
`make check JOBS=2` with the Lean cache on 242d056a (other agents running):

| Target | Suite | Seconds |
| --- | --- | ---: |
| `test-program-verify-driver` (stand-in tools: outcomes, Lean, limits) | test | 11.3 |
| `test-program-verify-driver-input` (stand-in tools: verdicts, malformed input, workflow) | test | 19.2 |
| `test-program-verify-command` (`bin/leanforth verify`, `--json`, `--write-ir`, replay) | test | 9.9 |
| `reference-program-verify-clamp` (`lf-clamp` end to end, LeanForth `--jobs 2`) | check | 112.9 |
| `reference-program-verify-refuted` (`wrong-clamp-swapped` end to end) | check | 116.6 |
| `reference-program-verify-all` (all thirteen contracts, by hand) | — | 737 (once) |

Lean's compile and export in the two `check` targets go through the Lean
cache like every pinned-Lean run (the driver honours `LEAN` and
`LEANEXPORT` under the Makefile's test switch `LEANFORTH_VERIFY_TEST_TOOLS=1`),
so a cached run replays them and `LEAN_CACHE=0` runs them; what remains,
about 90 s each, is LeanForth's final check of the IR semantics' closure
(4,277 and 4,295 declarations), which no cache may replace.
`program-clamp-record` (5.5.1) checks a different export (the committed
nine-contract obligations file, whose module name its private names
carry), so it cannot stand for `reference-program-verify-clamp`; one check
for both would mean re-basing the 5.5.1 receipt on the driver (review M7).
`make check JOBS=2` with the cache took 789 s on 242d056a (exit 0; the sum
of every command's time 1,433 s) against about 8 minutes for main's run
recorded at 39357876 (sum 847 s); the two end-to-end runs add about 230 s
of command time.

`reference-compact-init` fell from 78.5 s to 57.3 s by running
`compact-verify.sh`'s two Gforth runs side by side, and to 40.7 s with
the export of `Init` replayed; staging it into the compact store and
writing its manifest always run. What remains of `reference-program-ir-run`
(9.9 s) is mostly `program-ir-run.lean`, which reads its cases from files
and is never cached; of `reference-author` (13.2 s), the authoring words
and planted faults. The suites as a whole (wall time; `make test` has no
Lean runs, so the cache does not change it):

| Command (wall time, 2026-11-03) | Before | After |
| --- | ---: | ---: |
| `make test`, one target at a time (`JOBS=1`) | 36.2 s | 40.5 s |
| `make test` (8 jobs, the default) | — | 7.9–8.5 s |
| `make check`, one target at a time, without the cache (sum of the table) | 345 s | 335 s |
| `make -j8 check` | 97.0 s | — |
| `make check LEAN_CACHE=0` (8 jobs; what CI runs) | — | 75.3 s |
| `make check`, empty cache (every run stored) | — | 68.7 s |
| `make check`, cache filled (every run replayed) | — | 43.4 s |

`make check` starts its slowest targets first (they are listed first in
the Makefile); before that change the same runs took 89.5 s without the
cache, 93.7 s with an empty one and 55.6 s with a full one. Each run
passed. The longest target, `reference-compact-init`, now bounds `make
check`.

**Measured again, 2026-11-11** (agents TT and TT2; per-target tables in
`.claude/work/TT/times.tsv` and `.claude/work/TT2/{nocache,warm}.tsv`, one
target at a time with `JOBS=1`; CPU is user plus system time of the target
and its children, which stays comparable when other agents load the machine).
The 99 targets and the 430 inductive cases are the same before and after.

- Cause of the slowdown. `tests/reference/inductive-expected.lean` printed
  its 430 rows and 430 cases (11 MB) inside one `run_cmd`, that is as one
  Lean message, and Lean's handling of a message takes time quadratic in its
  size: 366 s for the run, of which the checking of all cases takes 3 s and
  the writing of the exports 16 s. Both `reference-inductive` and
  `test-inductive-table` ran that file, each 650-700 s CPU. Printing each row
  and each case as its own message (`logInfo`) gives the same output text in
  27 s; no file was split, as the cases were never the cost. The text of
  the file is part of the hygienic names in Lean's exports (module name
  hash and macro-scope counter), so the 27 check-block fixtures that hold
  such names were rewritten from Lean's own output (`inductive-table.py`
  checks all 353 fixtures against it). The file may not contain `IO.FS`,
  which the Lean cache treats as an input (hence `isolated`).
- Under `LEAN_CACHE=0` (CI), `make` now runs that Lean once: the target
  `inductive-expected-output` writes `build/inductive-expected.out` (ignored
  by git), which `reference-inductive` and `test-inductive-table` read
  through `INDUCTIVE_EXPECTED_OUT`; run alone, the two scripts still run
  Lean themselves.
- `make check` lists its slowest targets first (new order in the Makefile)
  and now includes `test-depth-deep-differential`, which takes 9 s since
  the depth work (it took about 770 s before); its 6 rows are 10,000-deep
  terms.
- Results. All targets one at a time without the cache: 3,940 s wall and
  3,187 s CPU (11-10, loaded machine) before, 670 s and 710 s after. With
  a filled cache: 441 s wall (about 385 s with the two inductive targets
  replayed: 1 s and 16 s) after. `make check LEAN_CACHE=0` (8 jobs): 171 s
  wall, 965 s CPU; `make check` with the cache filled: 93-114 s wall, 540 s
  CPU (a loaded machine; the time left is the Forth side). Largest
  targets now (no cache, seconds wall): `reference-author` 67,
  `reference` 61, `test-cli` 56, `reference-compact-init` 53,
  `reference-program-ir-run` 33, `reference-inductive` 29 (shares the Lean
  run with `test-inductive-table`, which takes 43 alone).
- Not changed: `reference-program-ir` (55 s CPU before) and
  `reference-program-ir-run` run many small Lean files whose text is
  hashed by receipts (`tests/program/ir_run_differential.py`); they stay
  whole. No checker change was found to have slowed a test.

**Testing while you work.** The inner loop is the focused test of what you
change; at the end of a branch, once, on the head you hand over, the
suites of its change tier (`make tier`, below; owner, 2026-11-13). Text for
agent briefs:

> Testing: while you work, run only the focused tests of the files you
> change: the test file itself (`.tools/gforth-1.0.2/bin/gforth tests/core/names.fs
> </dev/null`), its module's target from the table in
> docs/development/TESTING_STRATEGY.md ("Testing while you work"),
> `make test-changed` (every target of `make test` that uses a file changed
> since main) and the faults of the words you change
> (`make mutants FAULTS=id,...`). At the end, once: rebase on main, commit,
> and run `make tier JOBS=2` (`DRY_RUN=1` first shows the tier and its
> suites); report the head, the tier and its exit status. It reuses any pass
> already recorded for the same tree and records each new one. Do not run
> several make commands at once.

`make test-changed` and `make check-changed` (`scripts/changed-tests.py`;
`BASE=REF` for another base than `main`, `--why` lists each target's
reasons) run the targets that use a file changed since the merge base,
uncommitted and new files included. A target uses the files its recipe
names and, transitively, what those programs use: Forth `require` and
`include`, Python imports, and repository paths named in the code of
Forth, Python and shell files (not in comments or docstrings); Lean files
and data are used but not followed. A changed Forth source also selects
`smoke` and `check-portable-forth`, a changed Markdown file `check-docs`, a
changed Makefile everything. Most tests loaded `src/main.fs` until the
layer entries of 2026-11-19 (below), so a change to
a checker module still selected 25–40 of the 77 targets; a changed test, Lean
file, script or document selects a few (`tests/reference/clamp.lean`: 6,
`src/author/runner.fs`: 4, `tests/core/names.fs`: 1). It is a heuristic,
not a proof that the other targets are unaffected (a path built at run
time, as `scripts/export.sh` builds `export_manifest.py`'s, is not seen).

| You change | Focused targets |
| --- | --- |
| `src/lib/` | `test-lib`; `test-compact` (slab, htab, hash32, cons, pools), `test-bignum`, `test-sha256`, `test-environment` (store marks) |
| `src/lib/native/`, `src/il/native/` | `test-native`, and `test-native-fast` on gforth-fast: only there the machine code runs; `make_asm_bytes.py` when an instruction form is added; for `src/lib/native/` also `tests/cli/words-both-ways.fs` on gforth-fast (`-m 1G`): every call of the checker's words as Forth and as machine code, with exports as arguments for more; and `tests/cli/test_memory_both_ways.py`: all memory after a check, the same way |
| `src/core/` | `test-core`; `test-compact`, `test-stage` (compact store) |
| `src/kernel/` | `test-core`, `test-environment`, `test-check-block` (inductive blocks); the matching `test-*-differential`, `test-first-checker-differential` and `test-inductive-table` |
| `src/import/` | `test-core` (NDJSON reader, load), `test-manifest`, `test-stage`, `test-reexport`, `test-run-records`, `test-compact` |
| `src/program/` | `test-program`, `test-program-ir`, `test-program-ir-run` |
| `src/present/` | `test-present`; `test-printer-differential` |
| `src/author/` | `test-author`, `test-author-e2e`; `reference-author` |
| `src/front/`, `src/core/mvar-leaves.fs` | `test-front`, `test-front-e2e` (`.lf` files through `bin/leanforth check`); `test-author` (the export writer's refusal, the marker); `reference-front` (pinned Lean's macro expansion); `reference-constructions` (`casesOn`, `recOn` and `ctorIdx` built for every type of Init and compared with Lean's export, and their binder names and information with pinned Lean's environment; plan FE6); `test-instances` and `reference-synth` (the instance keys and table and instance search, plans FE1e2-FE1e3 and FE1e5: every Init instance recomputed, getInstances and 30 searches against pinned Lean) |
| `tests/reference/*.lean` | the target that runs the file (`make check-changed` finds it) |
| `scripts/lean-cache.py`, the Makefile | `test-lean-cache`, then the full tier (`make tier`) |
| `docs/` | `check-docs`, `check-doc-examples` |

### Change tiers and tested-tree records (plan 9.4.6)

Added 2026-11-13 for the owner's decisions "Less repeated testing"
([OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md); the count behind them
is [TEST_WORKFLOW_REVIEW.md](TEST_WORKFLOW_REVIEW.md)): a branch, and a
push, run the suites of what the change reaches, once per tree.

**Tiers.** `scripts/test-tier.py` classifies the files that differ from the
merge base with `BASE` (default `main`; uncommitted and new files included)
and gives the range its largest file tier (`python3 scripts/test-tier.py
[--base REF] [--files FILE...] [--json]` prints it with each file's reason):

| Tier | Files | Suites |
| --- | --- | --- |
| docs | Markdown anywhere, `docs/`, `.claude/`, `.codex/`, `prompts/`, `LICENSE`, `.gitignore` | `check-docs`, the targets that read the file (a page whose examples run, a catalogue a test compares), the progress check |
| tests | any other file under `tests/` (a `tests/mutants/faults.d/*.toml` is part of the fault list) | the targets that use it, their unit tests also on gforth-fast; its planted faults |
| library | a Forth file of `src/lib/` that `src/main.fs` does not load | the branch coverage check, the targets that use it (their unit tests on gforth-fast), its faults |
| front | a Forth file of `src/front/` that `src/main.fs` does not load | the same, and `test-front`, `test-front-e2e`, `reference-front` |
| tactic | only a branch `scripts/check-tactic-plugins.py` finds confined (below) | the branch coverage check, the front end's unit tests (on gforth-fast too), every end-to-end run of `.lf` files, `reference-front` (the S1/S2 pinned-Lean comparisons), the source rules, its faults |
| full | any Forth file `src/main.fs` loads (at HEAD or at the base, so a library that becomes loaded is full), `src/main.fs`, `src/kernel`, `core`, `import`, `cli` and every other folder of `src/`, the Makefile, `scripts/`, `bin/`, `schemas/`, `lean-toolchain`, `.github/`, anything else | the branch coverage check of the changed source files (`make cover-changed`), `make test`, `make test-unit` on gforth-fast, `make check-rest`, `make test-both-ways` on machine code, each target reused while its inputs are unchanged |

Since 2026-11-17 (owner) no tier runs Gforth 0.7.3 or `make coverage-check` of
every file, and since 2026-11-19 (owner) none runs `make coverage-focus`:
`make daily` runs the whole-suite ratchet and Gforth 0.7.3, and `make
tag-check` requires them. Every tier whose range adds or modifies a Forth file
of `src/` (the front tier too) runs the branch coverage check first
(`cover-changed`, below).

- Unit and end-to-end tests (owner, 2026-11-14): see "Unit and end-to-end
  tests" below. In a smaller tier the reached unit targets whose recipe runs
  Gforth run on gforth-fast (`targetsfast`); an end-to-end target never
  does, but both run on machine code (`targetscode`, "Both ways" below). `scripts/test-tier.py` refuses a plan (exit 2) that would leave such
  a unit target off gforth-fast, a target that runs both ways off machine code, put an end-to-end target on gforth-fast, or
  run Gforth 0.7.3 at all.
- Gforth 0.7.3 (owner, 2026-11-17, replacing the push rule of 2026-11-14):
  only `make daily` and `make tag-check`; `tested-tree.py tier --with-073` is
  accepted and ignored with a note, and `scripts/push.sh` no longer passes
  it. A portability slip is caught by the next nightly run, and before any
  tag.
- The branch coverage check runs first in its tier: it takes seconds to a
  minute and fails a branch before its longer suites run. It runs Forth unit
  test files under coverage on their own, so its record stands only for
  itself, and `make test` runs plain. `make daily`'s `make coverage-check`
  runs `make test` instrumented and its record stands for `make test`'s
  targets but `test-cli-engines`, which runs in both `make test` and `make
  check-rest` on purpose (COVERAGE_ENGINE_DIFFERS: it compares `gforth-fast`
  with the checking engine, and coverage replaces `gforth-fast` by the
  counting Gforth).
- The tactic tier (owner, 2026-11-17; the tactic plug-in design's decision 2
  and slice (a1), `TACTIC_PLUGINS.md` of its branch
  `tactic-plugin-design`): `scripts/check-tactic-plugins.py` finds a branch
  confined when it adds `src/front/tactics/NAME.fs` and changes nothing but
  `src/front/tactics/`, `tests/front/tactics/NAME/`,
  `tests/mutants/faults.d/NAME.toml`, a batch's `tests/front/tactics/batch-*/`
  and `tests/mutants/faults.d/batch-*.toml`, goal operations of
  `src/front/meta-tactic/` that are new or only gain colon definitions
  (every definition of the merge base token for token the same and in
  order, comments aside; a word put inside a definition, a moved one, a new
  constant or `:noname` refuses) and whose new words are defined nowhere
  else in `src/`, not twice, and used by no Forth file of `src/` or `tests/`
  at the merge base (Gforth's host words, such as `bounds`, among them; the
  defining words are Forth's, Gforth's and the project's own, such as
  `context-slab:` and `lf-tactic:`; plan row TB2 and its review of
  2026-11-21: what loaded before them means what it meant), and
  documentation, and its tactic files and goal operations
  write no hook (`is`, `defer!`), no data word (variable, value, create,
  buffer:) another file defines, and call `lf-tactic-...!` only for a kind
  they define (comments and strings left out). Only then is the tier
  "tactic"; otherwise (exit 3) the files' own tier applies, which for a file
  `src/main.fs` loads is full, and a broken rule (exit 1) also fails `make
  tier`. The kernel and import suites are left to the daily run: a confined
  file cannot reach them.
- "Loads" is the `require`/`include`/`needs` graph from `src/main.fs`,
  comments included (more is loaded, never less). Since FE1g-1 it holds 180
  of the 192 Forth files: every front-end file but `cases-several.fs`,
  `constructions.fs`, `ctor-idx.fs` and `expr-remap.fs`, every library but
  `bigint.fs` and `sort.fs`. So a change to a front-end file that
  `src/main.fs` loads is full: `bin/leanforth` loads it. Since the layer
  entries (2026-11-19, below) the full tier's per-target reuse re-runs only
  the targets whose tests load the changed file's layer.
- "The targets that use a file" are `make test-changed`'s
  (`scripts/changed-tests.py`): the files a target's recipe names, followed
  through Forth loads, Python imports and repository paths named in code.
  Every changed Forth source also selects `smoke`, `check-portable-forth` and
  `check-forth-quality`; a target of `make test` whose recipe runs Gforth also
  runs on 0.7.3. A test file no target names selects the targets of its
  folder; a folder no target uses makes the range full.
- Faults: those whose `file` or `test` command names a changed file, and,
  when `tests/mutants/faults.toml` or a `faults.d` file changed, the entries new or changed since
  the base (`make mutants FAULTS=id,...`). An edit of the list selects only the entries added or
  changed, plus the few faults whose test reads the list as data. The tier's text (`make tier
  DRY_RUN=1`) prints `faults: N selected` and, below it, how many each changed file and the
  changed entries selected, so a surprise shows before the run. A path that a Forth program only
  prints (`." ... "`, `.( ... )`) is not a file it reads. The fault run goes side by side, at most
  four at once (below). The full tier (plan 9.4.8j, after
  the s1-synth review's B1) runs the entries new or changed since the base
  and the faults whose old text lies on or next to a line the change touched
  in its file (`git diff -U0`); a fault of a changed file whose text was left
  alone still applies as before (the stale check confirms its old text) and
  is left to the daily full `make mutants`.
- Coverage in every tier (owner, 2026-11-19, `docs/project/OWNER_DECISIONS.md`
  "Coverage in the branch in seconds, the whole-suite ratchet at night"):
  the suite `cover-changed`, `make cover-changed BASE=<the range's merge
  base>` (`scripts/coverage.py --changed`, "The branch coverage check" under
  "Paying coverage debt" below), whenever the range adds or modifies a Forth
  file of `src/`: those files' unit tests run under coverage, and the check
  fails on a never-run block of a line the branch added or changed, or on a
  touched file no unit test loads. A range that touches no source file (a
  test, the baseline, a script) runs no coverage in its tier. It replaced
  the focused ratchet (`make coverage-focus COVERAGE_FILES=...
  COVERAGE_TARGETS=...`, owner 2026-11-17, rule of 2026-11-18), which ran
  every target of `make test` that loads a touched file instrumented and
  compared the file's never-run blocks with the baseline: 712-1,064 s of a
  20-25 minute tier on 2026-11-19, and up to the whole `make test` for a
  file `src/main.fs` loads. `make coverage-focus` stays a command one can
  run by hand (name the targets), and `scripts/coverage.py --per-target
  FILE` still writes each target's compiled and run blocks of each file.
- Left to the daily full run (`make coverage-check`, the whole-suite ratchet
  of every file over all of `make test`, unit and end-to-end): (1) a change
  in file A that stops running part of file B, and a test change that stops
  running a line; (2) a block only end-to-end tests run (the branch check
  counts unit tests only, so such a changed block fails it until a unit test
  runs it); (3) Gforth 0.7.3.

**Toolchains** (2026-11-18). Every target takes Gforth and Lean the same
way: `GFORTH=` and `LEAN=` given to make win; else the pinned copies in
the checkout's `.tools/`; else those under the folder `LEANFORTH_TOOLS`
names, laid out as `.tools` is; else the PATH's. The Makefile exports both
as absolute paths (`LEANFORTH_GFORTH`, `LEANFORTH_LEAN`), and
`GFORTH_FAST` is the gforth-fast beside that Gforth (`reference-cli` runs
it); test scripts take them from the environment
(`tests/support/toolchain.py`). `make tier` and `make daily` hand the
toolchain to `scripts/tested-tree.py` (`--gforth`, `--lean`), which names
it in every suite's command, so an inner make never falls back to a bare
name (the Lean cache resolves one on PATH, or refuses it by name). An
agent's worktree has no `.tools` and must never link one: it runs `make
tier GFORTH=/abs/gforth LEAN=/abs/lean` or sets
`LEANFORTH_TOOLS=/path/to/main/checkout/.tools`.

**Tested-tree records.** `scripts/tested-tree.py` writes one JSON record per
passing scripted run, in the main checkout's `.claude/work/ci/tested/`
(shared by every worktree like the Lean cache; machine-local, never
committed). Its key is the tree (`git rev-parse HEAD^{tree}`), the
Gforth and Lean versions (`--version`) and the `LEAN_CACHE` mode; it keeps the
commit, branch, date, command and seconds, and what the run stands for:
every target make built for its goals, each fault it ran, for `make
coverage-check` the ratchet and `make test`'s targets but those of
`COVERAGE_ENGINE_DIFFERS` (below), and for `make cover-changed BASE=...` the
branch coverage check from the merge base of `BASE` and HEAD (one item per
merge base; a record of `BASE=main` and one of `BASE=<that commit>` stand for
each other).

- Only a run that exited 0 writes a record. A worktree with uncommitted
  changes to tracked files, or new files under `src/`, `tests/`, `scripts/`,
  `bin/`, `schemas/` or `docs/`, is refused before anything runs, and a run
  during which the tree changed records nothing.
- A record stands for a later command on the same tree when the Gforth and
  Lean versions are the same and its cache mode is at least as strong
  (`LEAN_CACHE=0` or `verify` stands for the cache on; for `make test`'s own
  targets, which run no Lean, any mode). Several records add up: `make
  check` stands for `make test-lib`, `check-rest` and the rest of its targets.
  Make options other than `-s` (`-n`, `-k`, `-i`) are refused, and a goal
  given another variable (`EXPORT=...`) stands only for that exact command.
- A record of an earlier commit of HEAD's history stands for what the
  change since that commit cannot reach: the change gets its own tier, and
  the record loses that tier's targets and faults (and all coverage items
  unless the change is documentation only); a full-tier change leaves it nothing, a commit of
  another branch is never used. So a review log or progress commit after a
  tested merge needs only `check-docs` and the targets that read its pages,
  and a review fix to a test needs only that test's targets, faults and
  coverage. Without this, every push after a merge's documentation commit
  would have re-run the whole suite.
- **Data outside git** (2026-12-22). The targets that run Lean's own code
  (`test-elab-1` to `-5`, `test-elab-modules-1` to `-4`, `test-elab-compare`, `test-elab-assumed`, `test-elab-index`, `test-elab-seeds`, `test-elab-make-seeds`, `test-elab-ways`,
  `test-elab-all`, `test-elab-listed-1` to `-3`, `test-elab-text-1` to `-4`,
  `test-two-ways`, `test-elab-final-verdicts`, `-number`, `-lists`, `test-elab-kept-same`,
  `-default`, `-modules`, `-store`, `-closed`, `-list`, `-twins`, `-output`, `test-elab-parallel-right`,
  `-refused`, `-lost`, `-kept`, `test-elab-warm-same`, `-asks`, `-closed`, `-stated`, `-after`, `-learned`, `-beside`, `-texts`, `-ends`, `test-elab-fast-words`, `-command`, `test-il-init`, `-lean`,
  `-frontend`, `-import`, `-mathlib`, `test-kernel-calls`) need the seeds
  (`SEED=DIR`), and `test-il-mathlib` a built Mathlib too (`MATHLIB=DIR`); both
  default to the main checkout's folders. Without them a user's run says
  "SKIPPED, NOT RUN" and exits 0; a recorded run fails. Until that day these
  targets were skipped in every tier and push and recorded as passed; their
  runs were made by hand. Together they take about 45 minutes of one core.
  They run on plain gforth, which checks more; users get gforth-fast. `test-elab-fast-words`
  and `-command` (2026-12-28) run a few files of each kind and the command itself on
  gforth-fast and want the same statuses and lines there; `-command` also asks `warm` each text twice with
  machine code and twice without, and wants one answer but for the times (2026-12-29).
- **Per-target reuse** (owner, 2026-11-17). A record also keeps, for each
  target, fault and coverage item it stands for, a digest of what that item
  read (`scripts/test-tier.py`'s `Inputs`): the recipe as `make -n` prints it
  (its prerequisites' recipes included; the checkout's path and the toolchain
  paths left out, the Gforth and Lean versions and the cache mode being the
  record's key), the variables make exports to every recipe and its special
  lines (`SHELL`, `MAKEFLAGS`, `include` ...), and the git blob of every file
  `scripts/changed-tests.py`'s `input_files` finds: the files the recipe
  names, followed through Forth loads, Python imports, named paths (also
  behind `$root/`, `{ROOT}/`), and literal names beside a program; as data,
  every file of a test program's own folder, every file of a basename a
  program names, of a folder whose name it quotes as a path, of an extension
  it globs, under the folder a path template starts in. A quoted word without
  a path separator names a folder only when it may be used as a path
  (2026-11-18; `changed-tests.py`'s `used_as_path`): joined with `/`, an
  argument of a call not known to take text, a plain assignment, a loop's
  tuple, any shell use but a comparison or a `case` pattern. It is a value —
  not an input — as a subscript (`d["ir"]`), a dict key, a dict value or
  keyword argument whose name says nothing of a path (`mode="development"`),
  an operand of `==`, `!=` or `in`, or an argument of a call that takes text
  (`assertEqual`, `get`, `startswith` ...). Before, the mode `"development"`
  in two CLI tests made `test-cli-*` and `test-run-records` read all of
  `docs/development`, so every "Record the local CI" commit re-ran them;
  `docs/development/ci-results.log` is now read only by `check-docs` and by
  targets never reused anyway (`test-tiers`, `check-lean-sources`,
  `check-test-classes`). A file name with an extension stays an input
  wherever it appears (`"README.md"`, which the CLI tests pass as a file). A record of an earlier commit
  of HEAD's history stands for each item whose digest is unchanged, whatever
  the tier: a Makefile change invalidates only the targets whose recipe or
  exported variables it changes, a script change only the targets that run
  or load it. An item's digest is none, so it is never reused across
  commits, when what it reads cannot be known: a program or recipe reads
  git's index or history (`git ls-files`, `log`, `diff`; not `rev-parse` or
  `diff --quiet`), files outside the checkout (`.tools/` beyond the
  toolchains, the home folder), an export the environment names, lists a
  folder the finder cannot name, or the recipe names no file (12 of 137
  targets on 2026-11-17: the git-reading checks, `test-tiers`,
  `test-mutants`, and three whose tests contain `${HOME}` text). A fault's
  digest covers its entry, its file and what its test command reads; a
  coverage item's, the digests of the targets it ran over, the file's
  baseline entry and the coverage tool. The branch coverage check has no
  digest: its record stands on its own tree, and on a later commit only
  across documentation.
- **Layer entries** (2026-11-19, branch `layered-loads`; [src/README.md](../../src/README.md#layer-entries)).
  A target reads the closure of what its tests load, so a test that loads
  `src/main.fs` reads every module and re-runs for any change. The tests now
  load the smallest entry of `src/load/` that serves them: the kernel's unit
  tests and pinned-Lean tables `src/load/kernel.fs` (the fed driver adds
  `import.fs`), the snapshot tests `checker.fs` and `cli/check-run.fs`, the
  import pass's `cli-checker.fs`, the front end's Meta tests `front.fs`, its
  tests that open a library `checker.fs`, `front.fs` and `cli/check-lf.fs`,
  and those that check a text through the command line `checker.fs`,
  `present.fs`, `front.fs` and `cli.fs`; only `tests/smoke/smoke.fs` and
  `tests/core/contexts-main.fs`, which test the whole load, load
  `src/main.fs` (`scripts/check-layers.py`'s list). `test-core-whole` holds
  the two data-model tests that look at every layer (`tag-sets.fs`,
  `contexts-main.fs`), so `test-core` loads the kernel at most.
  **The checker's command line.** `src/cli/leanforth.fs` is the command line
  of exports and snapshots; the words of a LeanForth text's check, which use
  the front end, are `src/cli/leanforth-text.fs`'s, which `src/main.fs`
  loads (through `src/load/cli.fs`). `bin/leanforth-checker` runs
  `src/load/cli-checker.fs` and prints what `bin/leanforth` prints for every
  command of an export or a snapshot, `leanforth verify` included, byte for
  byte (the two share `scripts/leanforth-run.sh`; a text it refuses, exit
  4); `make test-cli-checker` compares them on every such command and, as it
  runs `bin/leanforth`, re-runs on any change. The export-only tests and
  comparisons run `bin/leanforth-checker`: the receipts
  (`scripts/program_receipt.py`, so `program-clamp-record` and the program
  references), `leanforth verify`'s references and driver tests, the clamp's
  mutants, the SHA export, the demos, the run records, the start-limit
  report and the parallel stress test. The CLI's own tests (`test-cli-*`,
  `reference-cli`) keep `bin/leanforth`, the users' command.
  **What the finder no longer takes for an input.** A listing of `/proc`,
  `/sys` or `/dev` (`scripts/start-limit.sh` counts the user's threads in
  `/proc`, which from 2026-11-18 left 31 targets without a digest) and a
  Python import line; a program reached only through a tooling test that
  declares `# inputs: fixtures only` (its git, home folder and exports are
  those of repositories it makes; `test_check_layers.py`, so `check-layers`
  has a digest); and a path a program declares `# inputs: named only: PATH
  ...` (named in a message, a docstring or as a wrong argument: neither run
  nor read from there). Targets of `make check` without a digest: 42 → 11.
  What re-runs for a change (the full tier: the branch coverage check, `make
  test`, `make test-unit` on gforth-fast, `make check-rest`, each target
  reused while its inputs are unchanged), counted with
  `scripts/test-tier.py`'s own `Inputs` on main (7117d1dc) and on this
  branch:

  | A change to | `make test` | `make test-unit` (gforth-fast) | `make check-rest` |
  | --- | --- | --- | --- |
  | a front-end module (`src/front/whnf.fs`) | 49 → 37 | 36 → 25 | 47 → 11 |
  | a tactic (`src/front/tactics/rfl.fs`) | 48 → 36 | 35 → 24 | 45 → 9 |
  | a kernel module (`src/kernel/whnf.fs`) | 54 → 56 | 41 → 42 | 48 → 48 |
  | a library the kernel uses (`src/lib/sort.fs`) | 65 → 61 | 52 → 47 | 86 → 55 |

  A front-end change no longer re-runs the kernel's pinned-Lean comparisons
  (`tests/core/lean-differential.py`'s tables and the first-checker
  driver's), `test-core`, `test-kernel-reduction`, `test-stage`,
  `test-composition-fixture`, `test-environment`, the program references
  (`program-clamp-record`, `reference-program-*`), the demos or the program
  verify driver's tests; a kernel change re-runs what loads the kernel, the
  front end's tests among them, which hand their declarations to it (the
  added targets are `check-layers`, `test-core-whole` and
  `test-cli-checker`). The library row also fell because the Lean cache's
  scripts spelled `os.path.join(prefix, "lib", "lean")`, which the finder
  reads as the repository's `lib` folders: every target read all of
  `src/lib` and `tests/lib`; they spell `"lib/lean"` now
  (`tests/scripts/test_check_layers.py` pins it). What still re-runs for a
  front-end change: the front end's own targets, the CLI's (`bin/leanforth`
  loads everything), the author's end-to-end runs, the checks that read all
  of `src/` (`smoke`, `check-portable-forth`, `check-layers`, a planted
  fault's copy of the tree, tests that name `whnf.fs`) and the 11 without a
  digest. `make check-layers` (in `make test`) keeps the entries to their
  layers and fails when a new test requires `src/main.fs`.
- `make once GOALS="check"` runs `make check` unless records stand for it
  (or only the targets they do not stand for), and records the pass; `make tier` (`BASE=main`, `JOBS=2`, `DRY_RUN=1` to
  only print) runs every suite of the branch's tier so, then the progress
  check. `python3 scripts/tested-tree.py list [--all]` prints the
  records; `lookup -- make GOALS` says whether they stand for a command.

**Pushes.** `scripts/push.sh` keeps the progress check, the strict Forth
review and style check, the verdict-version check and the refusal on any failure. Its suites are the
tier of `origin/main..HEAD`. Since 2027-01-01 [the test runner](#the-test-runner-owner-2026-12-31) runs them: each
target without a pass on the same inputs, one by one, with a memory limit, in worktrees of its own (`push-slot-N`, so
beside another run too). So the passes of the branch's full run count, also those made in a worktree, and one failed
target costs the passes of no other. Until then a suite was one `make` command: the push of batch 9 ran 3 h 25 min and
lost 2 h 33 min of it to one failed test. Nothing is pushed when a target failed, hung or passed only the second time, when
the run was stopped, or when HEAD or a file of the checkout changed meanwhile. (The next push at the same HEAD takes a pass of the
second try, as it takes any pass; the line in the log tells both tries.) The checks of the whole repository
(`make pre-tier-cheap`) are the branch's, not the push's. Its logs and times are in `.claude/work/ci/<hash>-run/`. A push runs only its own tier
(owner, 2026-11-17): a documentation push the documentation and progress
checks (minutes), a code push its tier once, with the Lean cache and
per-target reuse; until then the first push of a day ran the whole full tier
without the cache (about 35 minutes even for a documentation change). Gforth
0.7.3 runs at no push (owner, 2026-11-17). `JOBS` (owner, 2026-11-17): `JOBS=N`
in the environment wins; else 2 when `.claude/work/CPU_MODE` says `day`; else
5 when at most two heavy processes (Gforth, Lean, leanexport) of other runs
are going, 2 when more; always under `ulimit -u 1200`. It is the number of targets side by side. A dry run names each
target that would run with the time of its last run, their sum, and a lower bound of the wall time.
`--full` forces the full tier, `--no-cache` sets `LEAN_CACHE=0`, `--dry-run`
prints the tier and what would run or be reused and stops (also on a branch,
against `origin/main`). The push then reports how old the last daily run is
(`tested-tree.py daily-status`) and warns, without refusing or running it,
when none is recorded or it is older than 36 hours. The line it appends to
`docs/development/ci-results.log` names each target that ran (state, seconds), the records that each suite
rests on (commit, date and command), the
full tier's suites the tier did not need and the daily run's age. It refuses
to push from a branch other than `main`, with uncommitted changes, and when
there is nothing to push.

**The daily run** (owner, 2026-11-17) is its own command, `make daily`
(`tested-tree.py daily`; `DRY_RUN=1` prints what would run), meant to run once
a night by itself and before a tag: the full tier's four suites on HEAD with
`LEAN_CACHE=0` — `make coverage-check`, `make test-unit` on gforth-fast, `make
check-rest` and `make test-unit` on Gforth 0.7.3 — then `make parallel-init`,
`make reference-decide-init`, `make reference-simp-init`, `make
reference-eqn-moves` and `make reference-hand-init` (below), each recorded for HEAD's exact tree
(records of other trees are not reused; a tree whose daily run is complete
runs nothing). A daily run is complete when one tree has all nine records, none narrowed by `FAULTS=` or
another variable (`make check` with `LEAN_CACHE=0` stands for `make
check-rest`). **Tags:** `make tag-check`
exits 0 only when the tree to be tagged has a complete daily run, so a tag
still requires a daily run of that exact tree. The daily run does not run the
whole of `make mutants` (as before: that stays a separate run).

**One instrumented run of `make test`.** `make check` is now `make test` plus
`make check-rest`: every target of `make check` outside `make test`, and the
targets of `make test` whose Gforth changes under coverage. That is
`COVERAGE_ENGINE_DIFFERS`, since 2026-11-17 `test-cli-engines` (until then
all of `test-cli`): the Engines class's `--fast` runs use
`gforth-fast`, which `make coverage` replaces with the counting Gforth 1.0, so
its engine comparisons compare the checking engine with itself there. No
other test of `make test` compares `gforth-fast` with another engine or reads the coverage
variables. The full tier runs `make coverage-check` (all of `make test`,
instrumented, and the ratchet) and `make check-rest`, so `make test` runs
once instead of twice. `tests/scripts/test_test_tier.py` checks that `make
check`'s targets are exactly those of `make test` and `make check-rest`, and
that `check-rest` repeats no target of `make test` but `test-cli-engines`.

Measured 2026-11-13 with `JOBS=2` and `nice -n 10` while other agents
loaded the machine (load 4-6 on 10 cores); "target time" is the sum of
each target's seconds (`LF_TIMING_LOG`):

| Run | Wall | Target time |
| --- | ---: | ---: |
| `make coverage-check` (all of `make test` instrumented) | 408 s; 429 s | 1,115 s; 1,176 s |
| `make check-rest` | 480 s | 846 s (the four parts of `test-cli` 271 s, `program-clamp-record` 153 s) |
| `make check` (commit `3c5dbc0c`) | 632 s | 1,116 s |
| that morning's pushes `39357876` and `2b265cb1` (log times): `make check`, `make coverage-check`, `make test` on 0.7.3 | 7.9-8.4, 4.7-5.4, 6.1-6.7 min | |

Every target of `make test` passed instrumented as it does plain (the one
exception found was this work's own `test-tiers`, whose throw-away
repositories took the counting Gforth from the environment; fixed). At
`JOBS=2` the wall time of the full tier barely changes: `make check`'s
wall time was set by its slowest chain (`program-clamp-record`, then the
program targets, and `test-cli`), and `make test`'s other targets only
filled free job slots; what one instrumented run saves is the target time
of `make test` outside `test-cli`, about 270 of `make check`'s 1,116 s. The
large savings come from the tiers and the records: a documentation push,
14.6 minutes of suites on 2026-11-13, now runs `check-docs` and the
targets that read its pages after the day's full run, and a push whose
tree, or whose earlier commit, passed on a branch reuses that pass.

**Tests.** `make test-tiers` (in `make test`) runs
`tests/scripts/test_test_tier.py` and `tests/scripts/test_tested_tree.py` on
throw-away repositories with stub toolchains and a temporary records folder
(`LF_TESTED_DIR`): every tier, mixed ranges, a library that becomes loaded,
deleted and renamed files, the Makefile and scripts; a pass recorded and
reused, a failed run, a dirty worktree and a tree changed mid-run recording
nothing, another Gforth, Lean or weaker cache mode missing; a record of an
earlier commit standing for what a documentation or library change cannot
reach, and nothing after a full-tier change or on another branch; the tier
runner reusing, narrowing and running; the daily run (`daily` runs the four
suites without the cache and records them, a narrowed or cached run is no
daily run, `tag-check` passes only for the exact tree of a complete daily
run, `daily-status` reports its age and warns past 36 hours); and `scripts/push.sh` on a
copy with a bare repository as origin: its dry run, its refusals, a push, a
failed suite not pushed, and the record of what ran and what was reused; a
documentation push planning nothing beyond the docs tier, a code push never
adding `LEAN_CACHE=0`, and the stale daily run's warning; a branch's full run in a worktree taken over, a source changed after
it, another Gforth, a stopped run, and a commit or a change that comes to `main` during the run. Since 2026-11-17 they also check the engines: a reached unit test on
gforth-fast and 0.7.3, an end-to-end test on neither, an unclassified target
on both, a plan that drops a unit test from an engine or puts an end-to-end
test on 0.7.3 refused, gforth-fast's records kept apart from Gforth 1.0's.
Since the per-target reuse (2026-11-17) `test_tested_tree.py`'s `PerTarget`
checks that a target is reused when an unrelated file (a script, a Forth file
it does not load) changes, and not when a file it loads through two requires,
a data or golden file it reads (named, or only beside its program), its
Makefile rule, an exported variable or the Gforth or Lean version changed,
that an item whose inputs cannot be known is never reused, a fault reused
while what its test reads is unchanged, and no record of another branch used;
`test_test_tier.py` that the full tier measures only the touched files, no
tier runs 0.7.3, and the fault list's `faults.d` files; `Push` that no push
plans a 0.7.3 suite and how `JOBS` follows the load;
`tests/scripts/test_check_tactic_plugins.py` each rule of the tactic check
and the tactic tier given to a confined branch and refused to one that edits
the runner, another tactic's tests, the Makefile, `faults.toml` or breaks a
rule. `tests/scripts/test_test_classes.py` checks the pattern rows and that
the real Makefile finds a tactic's targets from `tests/front/tactics/NAME/`.
`make check-test-classes` (in `make test`) runs `tests/scripts/test_test_classes.py`
(the table's rows; a target, a test file in neither class, a stale or
malformed row and a missing table fail on a throw-away repository) and then
`scripts/test-classes.py` on the real tree. Since 2026-12-05 (re-check N8 of
simp family slice 3) it also fails on a Forth test file that a recipe runs
directly (the last argument of a Gforth command) and that does not end with
`bye`, itself or through the file its last line includes: Gforth would
otherwise wait for input while stdin stays open, until the target's timeout.

### What a pass read (owner, 2026-12-31)

Why: one changed test file voided the passes of 164 of 340 targets, because the digest above names every file that a
target *might* read. So a recorded run is watched (`scripts/reads.py`, Linux's inotify, no cost to the run), and its
record says under `opened` which tracked files it opened, which folders it listed and its recipe. For a watched run of one
target this alone decides, not the digest and not the tier of the change: its pass of an earlier commit of HEAD's history
counts when **all** of this holds (`Make.stale`):

- no changed file was opened, or is named or loaded by the programs that the target runs (a page, `*.md`, counts only
  when it was opened);
- no file was deleted (a page: none that an opened program names); no new file lies in a folder that was listed, or is
  one that the target might look for by the digest's wide list; and nothing is new at all (pages apart) when an opened
  program of `tests/` or the recipe asks for files that may not be there (`ASKS`: `exists`, a caught `OSError`, `[ -e`,
  `open-file`, ...), because the name asked for shows nowhere; and no new file (pages apart) has nearly the name of an opened one:
  beside it with something added or with another ending, or the same name in another folder (3.5 % of the pairs of a new file and a
  target, by the review's count);
- nothing became a link, was one, or changed its mode;
- the recipe and the variables that make exports are the same;
- no opened program and no recipe asks git, reads outside the checkout or takes an export from the environment, and the
  recipe names a file. The recipe may name the folder of the built Mathlib when no file or folder in it (git's own apart)
  has changed since a day before the run, by the time of change that no program can set (`newest_change`, 3 s for 150,000 files;
  2027-01-01: `test-elab-text-*`, 3.7 hours, ran again at every push);
- the Makefile changed only elsewhere, and neither the recipe nor an opened program reads it or runs `make`.

Where the opened files are not surely known the record says why (`unknown`) and the target runs again: events lost, a
file there before that git does not track, a watched folder moved, a watch that does not answer at the end. A watched run
of several targets goes by the older rules, but not when a file that it opened changed and none of the targets names it.
A variable given the Makefile's own value (`SEED=` the default folder) counts as not given, so a focused run counts for
the full one.

**In a worktree and in the main checkout.** A pass of one counts in the other. The seeds and programs beside the tree lie inside the
main checkout's folder; their paths stand in a recipe's digest whole, in both (until 2027-01-01 they were cut to
`.claude/work/...` in the main checkout, so that no pass of a test on the seeds counted at a push: 61 of 65). What this costs: a
test that behaves otherwise because it lies in the main checkout is seen there only by the daily run, when that runs there.
`test-elab-make-seeds` was one, and it failed without a fault of the product. A test must not show or walk the whole
checkout: `.tools`, `.claude/work` and `.claude/worktrees` may lie in it.

A pass of `make cover-changed` counts for another `BASE` whose `src/` is the same (`with_same_base`): the check reads nothing
else of the base, so pages that came to `main` since do not ask for it again.

**A package after the full run** puts its planted faults into a file of `tests/mutants/faults.d/` that exists. A new file there
voids nearly all passes, by the rule on new files above; a line in an existing one only those of the targets that read it.

**Outside the tree.** Every record also says on what the run rested beside the tree (`Make.world`): under `outside` size
and time of change of the seeds, of the exports that recipes name (`EXPORTS`: `HAND_*`, `OMEGA_*`, `INIT_*`), of the programs and
images of Gforth, of Lean and its libraries, of `Mathlib.olean`, and place, size and time of Python, the shells, make, git, node, bwrap, gcc, pdflatex, sha256sum
(`PROGRAMS`); under `environment` a digest of the variables that can change a test, `LF_*`
and its like and every other that a program of the tree reads by its name (`PLACES`: those that only place a tool, a log or a
limit, and what every shell has). Both must be equal in each way of reuse, **on the same tree too**, and a record
that does not say them counts for nothing: all passes from before 2026-12-31 are void once. Data that change during a run
leave no pass. A copy with a new time voids passes although its content is the same: `cp -p` keeps them.

Not seen, and accepted: a program that asks for the size or time of a tracked file, or whether an untracked one exists, and
opens neither; a new file that a program of `src/` or `scripts/` asks for under a name that no text shows (nearly all of them ask,
for tools, caches and paths they are given: counting them, any new file voided 341 of 342 targets); the name of an existing
file given a second name (hard link) and read under that; a file outside the tree that is not in the list above (the stores of
kept results and of Lean's answers, which check their own keys); `PATH` beyond the programs above, `SHELL`. No case
of these is known in the tree (searched by text, not by watching all).

`python3 scripts/tested-tree.py why -- make GOALS` prints for each target without a pass what stands against its
newest one; `python3 scripts/reads.py -- COMMAND` what a command opens (alone in its worktree, else more is listed).

`scripts/gforth-options` and `scripts/start-limit.sh` are read at each start of Gforth through a path that the finder
does not follow; until 2026-12-31 no digest had them. A change of either voids every earlier pass (`EVERY_START`).

`make test-hosts`, the last part of the pre-tier, keeps passes too: a line that passed on a host does not run there
again, in any worktree, while its text, the host's version, what lies outside the tree, the environment and every file that
it might read are the same (`.claude/work/ci/hosts/`; only in a worktree without changes). Which line opened a file nobody
knows: so every line keeps all files opened during the run that are not in its own list, and the folders listed; these have to be
the same too. A line that asks for files that may not be there runs again when any file is new or gone. The summary says
`N of M lines passed before`.

### The test runner (owner, 2026-12-31)

```
python3 scripts/test-run.py run OUT --base main          the full tests of the branch at HEAD
python3 scripts/test-run.py run OUT --list               only the plan
python3 scripts/test-run.py run OUT --only 'test-rt@'    some of its jobs
python3 scripts/test-run.py limit 8000 -- COMMAND        one trial with a memory limit
```

Batch 9 made its full run with it, and `scripts/push.sh` runs the tests of a push with it (`--name push-slot`, its own slots;
`--lean-cache 0` for `--no-cache`).

It runs what `make tier` would, asks for the passes once instead of once a target (that cost 64 to 69 s a target in
batches 6 and 7), and ends with `make tier`, which finds a pass for everything. The order: the cheap checks
(`make pre-tier-cheap`, the pre-tier without its unit tests; asked for at every start until they have passed on this tree,
and with `--no-gates` the last line says that they were not run) and `make cover-changed` beside the unit tests; the long
targets and the planted faults only when these have passed (`--go-on`: all the same); a failed job once more at the
end. A job that then passes is told as **unsteady** and the run is not clean.

- **Worktrees.** Each slot has its own, `.claude/worktrees/test-slot-N` of the main checkout, made when missing and
  used again. One that another runner holds, or in which any process still works, is left out. What a job leaves there is moved to `OUT/left`. The branch's own worktree is free once the run has begun.
- **Memory.** A job starts when its need (the largest of its last five peaks and a quarter; 2 GB for an unmeasured unit
  test, 6 GB for another) is free beside `--spare` (3,000 MB). Over twice its need, at least 8 GB, it is ended and tried
  once more with twice the limit, then it has failed. When less than half of `--spare` is free, the youngest job is
  ended and goes back into the queue. So does one of which Linux ended a process, also when it says that it passed. The use is the
  memory of all processes the job started, looked at every two seconds, closer together at first: `ulimit -v` does not fit
  (`tests/rt/waits.fs` maps 529 GB). `tests/support/bounded_run.py` does it, as for the Mathlib survey; the runner only says
  which processes are a job's. No need counts as less than 500 MB. Before `make tier` at the end the plan is made again, and
  the run ends as not clean when something would still have to run, because `make tier` has no limit of memory.
- **Outside the tree.** The run says at the start which seeds and programs it rests on, and is not clean when they are others at the
  end.
- **Late.** SIGTERM can hang a Gforth that is just forking (2026-12-31: 7 of 25 tries), and `timeout` without `-k`
  then waits for ever. So each `timeout` of the Makefile has `-k 20` (no digest shows it, no pass is lost by it), and the
  runner ends a job in which a `timeout` is a minute over its time, or that takes over 8 times what it took last (at least
  1,800 s; 5 h when unknown, and for faults). All its processes get SIGKILL, those of its session without the run's mark
  too, until none is left. One kind stays: a child that has both an emptied environment and a session of its own bears neither sign
  (no test starts one, 2026-12-31); while it works in the slot's worktree, the next run leaves that slot out. The job's state is `late`, never passed; it is tried once more at the end like a failed one.
- **Stop and go on.** `touch OUT/STOP`, Ctrl-C, SIGTERM, a closed terminal or `--hours` starts nothing more and waits for what
  runs; a second signal ends it. The same command goes on with what has no pass (and takes `OUT/STOP` away). A runner that is killed takes its jobs with it: a small process beside it
  (`Guard`) sees its end and kills them; should that be gone too, the next runner does it, by the mark in the slot's lock file. `limit`
  ends its command with it in the same way. Peaks and seconds are kept in `.claude/work/ci/test-usage.json`.
- **What it says.** `OUT/status.json` (format `leanforth-test-run` 0.1: each job's state (waits, runs, passed, failed, late, unsteady), reason, seconds, tries, need and
  peak in MB, log and command), `OUT/results.tsv` a line for each try, `OUT/logs/`. Exit 0 all passed, 1 failed or
  unsteady, 75 stopped, 3 refused.

`tests/scripts/test_reads.py` and `tests/scripts/test_test_run.py` (in `make test-tiers`) test both, a job over its
limit, one ended from outside, short memory, a stop, each signal, a worktree in use, other seeds, and each kind of change that has to make a target run again;
`tests/mutants/faults.d/test-run.toml` has the planted faults.

### Both ways: as Forth and as machine code (owner, 2026-12-29)

LeanForth's words run as Forth, or as machine code made from them at the start ([MACHINE_CODE.md](../design/MACHINE_CODE.md)). The owner: "It is improtant to
keep both versions fully tested, I could easily see a mac/arm64 version being used and will need a good port so both versions require full testing."

**The rule.** Every target of `make check` that runs LeanForth runs both ways in the full tier and each night, all of it and not a sample, unless its row in
`tests/ratchets/test-classes.ratchet` has a note that begins `once:` with the reason. A new target needs nothing for it. `make check-test-classes` fails when
a target that runs no Forth lacks the note, or a note its reason.

**One mechanism:** the variable `GFORTH`. `make test` and `make check-rest` run on plain `gforth`: Forth. `make test-machine-code [JOBS=4]` runs the same
targets with `GFORTH=tests/support/gforth-native.sh`, which runs each Gforth command of a test on machine code and fails when none was made. In the tiers it is
the suite `testcode` (`make test-both-ways` with that `GFORTH`), the targets side by side as in the other suites; a smaller tier runs the reached targets so
(`targetscode`). Its records say "(machine code)": a pass one way never stands for the other, and a change of the generator or of the script voids them all.

| Test group | Targets | As Forth | As machine code |
|---|---|---|---|
| Unit tests of the kernel, the core, the import, the libraries, the runtime, the front end, tactics | `test-core`, `test-kernel-*`, `test-lib`, `test-olean`, `test-rt`, `test-front`, `test-tactic-*` and the like | plain gforth; gforth-fast as well (`testfast`) | `testcode`; the files with a `native` row in `hosts-excluded.ratchet` as Forth (they put another word in place of one of ours, or compare compiled cells) |
| The command line; hostile and damaged proofs; limits; several workers | `test-cli-1` to `-4`, `test-cli-checker`, `test-parallel-stress`, `test-relaxed`, `test-run-records`, `test-depth-*` | plain gforth | `testcode` |
| Comparisons with pinned Lean | `test-*-differential`, `reference-inductive`, `reference-compact-init`, `reference-front` and the like | plain gforth | `testcode`; those that run Lean alone once |
| Files elaborated and checked | `test-elab-modules-*`, `-listed-*`, `-all`, `-text-*`, `-output*`, `-compare`, `-assumed`, `test-two-ways`, `test-il-*` | plain gforth | `testcode` |
| `--final`, `--jobs`, kept results | `test-elab-final-*`, `test-elab-parallel-*`, `test-elab-kept-*` | plain gforth | `testcode` |
| The corpus and its wrong twins | `test-elab-1` to `-5` | in the target itself | in the target itself, and both reports compared: once in the tier |
| Programs and their proofs | `test-program*`, `reference-program-*`, `program-clamp-record` | plain gforth | `testcode` |
| The generator's own tests; the comparison of the engines; the command as users have it | `test-native`, `test-native-fast`, `test-cli-engines`, `test-elab-fast-*` | once, as their rows say | in the test itself |
| What runs no Forth: documents, scripts, Lean alone | `check-docs`, `test-tiers`, `reference`, ... | once | |

**What the run on machine code still leaves as Forth:** the listed files; a run with `--no-machine-code`; a module that is only loaded; a script that a test
writes and that loads `src/` while it runs, or not at all; what the product itself does as Forth (`check --record`, `--save-snapshot`, `--checked`), when a test calls
the launcher with its own way of choosing. `LF_WAY_LOG=FILE` writes a line for each command of a run: its way, its file, and why it was Forth.

**What it costs.** Estimated on 2026-12-29, not yet measured as a whole. Three targets were run both ways (`test-elab-final-lists`, `-verdicts`,
`-number`): 1,311 seconds as Forth in the batch's run, 614 as machine code on another day, both on a busy machine. The 113 targets of `testcode` whose time as Forth
was logged took 7.6 hours one after the other; at that rate 3.6 hours as machine code, and with the 168 short ones, not logged, about 4 to 5: 1 to 1.5 hours by the
clock at four jobs. The full tier before it was 11.3 hours of targets and 3 by the clock; with it, about 15 to 16 and 4 to 4.5. These are hours that
targets took, on a shared machine; the processor time of the three was 0.8 of theirs. If that is too much for each batch, the longest ones as machine code (`test-elab-modules-*`,
`-listed-*`, `-all`, `-text`: 4.4 of the 7.6 hours as Forth) could run in `make daily` alone; that is not built.

**Measured** in the full run of batch 4 (2026-12-29, 6 jobs, a shared machine): on Gforth 1.0.2 `testcode` took 5.1 hours of targets, the tests as Forth 13.6,
the planted faults 2.1. Every target that runs both ways has passed both ways there.

### Gforth versions (2026-12-31)

The tests run on Gforth 1.0.2: as Forth, as machine code, planted faults and coverage. Gforth 0.7.3 stays as the host that shows that the
sources are portable (`make test-hosts`, `make daily`). Gforth 1.0.0 is not tested any more, as the owner dropped it on 2026-12-30
([decision](../project/OWNER_DECISIONS.md)): `bin/leanforth` refuses it and says how to install 1.0.2
(`tests/scripts/test_gforth_pin.py`, faults `gforth-pin-*`), and no script takes one from `.tools/gforth`.

### Unit and end-to-end tests (owner, 2026-11-14)

The owner found the same code tested too many times and decided: **unit
tests** (a Forth test file that loads a module and runs its cases; Python
tests of scripts) run on both Gforth engines, `gforth` (the checking engine,
also the one `make coverage` counts with) and `gforth-fast` (`bin/leanforth`'s
default); **end-to-end tests** (anything that runs `bin/leanforth` on an
export, a snapshot or `.lf` files; the pinned-Lean comparisons; runs of
all of `Init`; faults planted in a copy of the tree) run once as Forth, on one engine
(since 2026-12-29 a second time as machine code: above),
and not again outside `make coverage-check` when it already runs them;
**Gforth 0.7.3** runs the unit tests only, in the daily run (`make daily`;
since 2026-11-17 no longer at code pushes).

- **The lists of the checks** (ratchets, allowed exceptions, test classes) stand in `tests/ratchets/` with the ending `.ratchet`, so that a changed
  line repeats only the tests that read the list. Directly in `tests/`, or as `.json` or `.txt`, a list counts as read by nearly every test.
- **One table.** [`tests/ratchets/test-classes.ratchet`](../../tests/ratchets/test-classes.ratchet)
  gives every leaf target of `make check` its class (46 unit, 91 end to
  end on 2026-11-17), and names the test programs no target runs by a path
  it can see (`manual`: benchmarks, measurements by hand) or that a target runs
  through a path built at run time; the class `daily` names a test target
  that only `make daily` runs (`parallel-init`, `reference-decide-init`,
  `reference-simp-init`, `reference-eqn-moves`, `reference-hand-init`),
  checked against `scripts/test-tier.py`'s `DAILY_SUITES`. The Makefile reads it for `make
  test-unit` and `make test-e2e`; `scripts/test-tier.py` for the suites of a
  tier; `scripts/test-classes.py` (`make check-test-classes`, part of `make
  test`) fails when a leaf target of `make check` or a tracked test program
  under `tests/` is in neither class, or a row names nothing.
- **Mixed targets split.** `test-cli`'s four parts are end to end, its
  Forth side (`test-cli-forth`) unit, and the Engines class is its own part
  `test-cli-engines`; `test-front-e2e` (`check_tactics.py`, `check_elab.py`,
  `check_s2.py`), `test-author-e2e` (`check_author.py`) and
  `test-elab-data-e2e` (`test_elab_data.py`) took the `bin/leanforth` runs of
  `test-front`, `test-author` and `test-elab-data`, which keep their unit
  tests. `make test` and `make check` run the same commands as before.
- **Where each runs.** `make coverage-check` runs all of `make test` once,
  instrumented on Gforth 1.0: every unit test on the checking engine and every
  end-to-end test of `make test`, which run nowhere else. `make test-unit
  GFORTH=.tools/gforth-1.0.2/bin/gforth-fast` runs the unit tests on gforth-fast
  (in every branch's tier). `make check-rest` runs the end-to-end tests outside
  `make test` once, and `test-cli-engines` (about 10 s) a second time, plain, for
  its gforth-fast comparison. `make test-unit GFORTH=<0.7.3>` runs in `make daily`.
- **Engine-dependent observations.** Three host observations differ on
  gforth-fast, which checks no stack depth and reports a division overflow
  as THROW -10: the underflow checks of `tests/program/clamp.fs` and
  `examples.fs` run only where `host-checks-depth?` (`tests/support/tester.fs`,
  from the engine's program name) holds, and `tests/program/ir_reader_files.py`
  accepts -10 or -11 for the smallest number divided by -1. Every other unit
  test passed unchanged on gforth-fast (2026-11-17, 96 s at `JOBS=2`).
- **Records.** gforth-fast prints Gforth 1.0's version, so
  `scripts/tested-tree.py` adds "(gforth-fast)" to its records' Gforth: a
  pass on one engine never stands for the other.

Measured with `JOBS=2` and the Lean cache. Before: the records of the
2026-11-14 pushes (`cdb9140f`, `c740069c`, `94b5bae4`; `d2f9baaf` without
the cache). After: `make tier` on `ef6a6ee7`, 2026-11-17, while another
agent's coverage run loaded the machine (load 1.2-2.4 on 10 cores). Wall
seconds; "command time" is the sum of the timed commands of the suite
(`LF_TIMING_LOG`; targets with their own `RUN := timeout` are not timed).

| Suite | Before | After |
| --- | ---: | ---: |
| `make coverage-check` | 461, 467 | 494 |
| `make test-unit` on gforth-fast (new) | — | 106 (96 in a first run) |
| `make check-rest` | 989-1,106 (command time 1,127, of it `test-cli` 320) | 949 (command time about 710) |
| Gforth 0.7.3: `make test` → `make test-unit` (push only) | 560, 566 (command time 1,035, of it end to end 490) | not run on the branch; about 300 by command time |
| a branch's full tier | about 1,450-1,570 | 1,549 |
| a code push's full tier | about 2,010-2,130 | about 1,850 (estimate) |
| the first push of a day, documentation only | 2,430 (`d2f9baaf`: the full tier without the cache) | the docs tier, about a minute (`make daily` runs the full tier by itself) |

A branch's full tier takes about as long as before: the new gforth-fast run
costs what `check-rest` saved, whose wall time at `JOBS=2` is set by its
long chain (`program-clamp-record`, the two `leanforth verify` runs, the
`Init` runs). The push saves the end-to-end tests on 0.7.3 (about 4
minutes), and the largest saving is that no push runs the cache-off full tier.

What now runs fewer times, and why that is safe: the end-to-end tests of
`make test` (`test-cli-1`…`4`, `test-front-e2e`, `test-author-e2e`,
`test-elab-data-e2e`, `test-program-verify-command`) no longer run on
Gforth 0.7.3, and `test-cli`'s four parts no longer run a second time in
`make check-rest`; they still run once per full tier on Gforth 1.0 (with
coverage), and their Forth code is reached on 0.7.3 and gforth-fast by the
unit tests of the same modules. `test-cli-engines` keeps the real
gforth-fast comparison in `make check-rest`, `reference-cli` runs
`bin/leanforth --fast` on its exports, and `make engine-gate` compares the two
engines on all of `Init`. Every test of `make check` still runs at least once
per full tier, and every unit test now runs on one more engine than before.

## Reuse checks (plan 9.4.8f, owner 2026-11-13)

Four scripts keep the reuse rule of AGENTS.md ("Reuse first") from failing silently. `make test` runs them (the
first three in `check-forth-quality`, the index in `check-docs`); each has unit tests on throw-away source trees in
`tests/scripts/`. A fifth script in `check-forth-quality`, the last below, checks the steps of the outcome chains.

- `scripts/check-lib-callers.py`: builds the require/include/needs graph of `src/**/*.fs` (paths relative to the
  requiring file) and fails for a `src/lib/` file that no file outside `lib/` reaches, unless
  `tests/ratchets/lib-callers-allowlist.ratchet` lists it with a plan row id and a reason. An entry for a file that is used
  now fails too (stale), so the list only shrinks: delete the entry in the branch that adds the first caller.
  Files used by tests only are reported, not failed.
- `scripts/check-duplicates.py`: finds colon definitions with identical bodies of at least 6 tokens (8
  until reuse-out-2, 2026-11-13), after comments are dropped and words are lower-cased, in two normal forms. The
  shape form replaces every word defined in the same file (not in `lib/`; by `:`, `constant`, `variable`,
  `create`, `+field`, `begin-structure` or any defining word ending in `:`, such as `field:` or
  `context-slab:`) by a placeholder numbered by first appearance, so `in-x` and `ib-x` copies match, and so
  do parallel words that differ only in which local helper or field they use (a family). The copy form
  replaces every call of a colon word outside `lib/` by that word's role, the hash of its own copy form
  (numeric constants by their value), so that a copy calling the original file's helpers matches the
  original. Both forms are also taken loosely (2026-12-31; bodies of 10 tokens and more): the names of locals are numbered, and the
  text of strings and what a list says after `|` and `--` is dropped, so that a copy with renamed locals or another message matches. The check fails too when a folder of `src/` is missing in
  its table of layers (`MAY_REQUIRE`). It is a ratchet on `tests/ratchets/duplicates-baseline.ratchet`: a new group or a group with more copies
  fails and prints each copy as `file:line`, and so does a baseline group without a `reason` (`false
  positive: ...`, `family, table-driven later: ...`, `accepted: ...` or `planned: <plan row> ...`).
  `--report` prints every group with its reason, `--counts` the groups by folder. Update the baseline
  (`--update-baseline`, which keeps each reason whose key or member list is unchanged) only in a reviewed
  commit, as for `tests/ratchets/forth-quality-baseline.ratchet`; merging copies shrinks it. Limits: equal normal forms of
  unrelated words are possible (hence the reasons), and copies shorter than six tokens are not compared.
- `scripts/check-forth-quality.py` counts for each file, beside the older signals, the words of more than 25 tokens, their tokens beyond 25, the words with
  locals, and those without a comment `\ locals: REASON`; none may grow. The forms of locals that
  [the style guide](FORTH_STYLE.md) rules out (section 4) fail in every word that the baseline does not name under `ruled out`.
  A baseline that grew since the merge base with `--base` fails too, until a review page that the branch adds or extends says
  `Ratchet, accepted:` with the file and the words ([FORTH_REVIEWER.md](FORTH_REVIEWER.md)). Without a merge base it fails; where it has
  nothing to compare with (a merge base older than this rule, or HEAD itself) it says `NOT COMPARED, because ...`, and the pre-tier shows it. The
  message names the words that are new or changed since the merge base with `--base`, their tokens, and what the guide proposes.
  Both checks run in the cheap part of `make pre-tier`.
- `scripts/check-forth-quality.py` also fails for a row of `forth-reviews/LOG.md` dated 2026-11-13 or later whose
  Findings or Open text proposes a new `lib/` file or library word without a plan row id (`9.4.8a`, `FE1i-4`, `S2`).
- `scripts/lib-index.py` writes [LIBRARY_WORDS.md](LIBRARY_WORDS.md), the index of the public words of `src/lib/` and `src/lib/native/`;
  `make check-docs` fails when it is stale: run `python3 scripts/lib-index.py --write` and commit it.
- `scripts/check-outcome-steps.py` (review of cleanup-families-3, H1, 2026-11-19; in `check-forth-quality`): for
  every `['] X ok-apply`, `ok-apply2` or `ok-apply3` in `src/`, outside comments and strings, X's stack comment
  (its `:` definition or `defer`) must take exactly the 1, 2 or 3 cells the chain passes and leave `result
  outcome` in each alternative (the second cell `outcome` or `status`); otherwise a failure before the step
  leaves a different stack from a success. A step with no definition in `src/`, a comment it cannot count
  (`...`, `|` before `--`) or several disagreeing definitions is printed as "not checked" and does not fail;
  a step whose xt is not named at the call is not seen.

### Removing a duplicate group (owner, 2026-11-19)

A group is **exact** when its copies are the same tokens and each word in them names the same definition from
every copy's file; only then can the script itself replace the copies by one word, identical by construction
(the owner's standing rule for kernel, core and import files: [OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md),
"Clean-up: the stack approved"). Every other group is a **shape** group (the same code over different words),
merged by hand as before. `tests/scripts/test_duplicates_extract.py` tests the commands on throw-away trees.

1. `python3 scripts/check-duplicates.py --plan`: the groups that are no false positive, largest first (copies
   x tokens), each exact or shape, its files and folders, the lowest folder every copy may load
   (`src/README.md`'s layering), a file every copy loads that sees the phrase's words (the suggested home) and an
   existing word: a copy the others can already call.
2. `python3 scripts/check-duplicates.py --explain KEY` (a key or a unique prefix): the phrase, exact or shape and
   why, and each copy's place, stack comment, folder, wordlist (`module-open`, `set-current`) and lines.
3. `python3 scripts/check-duplicates.py --extract KEY --word NAME --stack "( a -- b )" --home FILE
   [--after WORD] [--comment TEXT] --dry-run` shows the diff; without `--dry-run` it writes. It refuses a shape
   group, a NAME defined with another body, a home that cannot see a word of the phrase, and a copy's file that
   does not load the home (it names the `require`; `--add-require` adds it); a copy named NAME or one in the home
   is used as the word. It works on a scratch copy of `src/` first: no other group may appear or grow; the
   baseline loses the group. Many at once: `--extract-table FILE`, one `KEY NAME "( stack )" HOME [AFTER|-]
   ["comment"]` per line, all or none.
4. Re-target any planted fault it reports as moved, run `python3 scripts/forth-metrics.py` on the changed files
   and their unit tests (`make test-changed`), and paste its "EXACT EXTRACTION BY SCRIPT" list (the copies
   rewritten in `src/kernel`, `src/core`, `src/import`) into the report to the owner. The Forth review and the
   tier still run.

A **family of one phrase** -- the same tokens inside many longer words, which no group shows because the
words differ around it -- goes through one command (clean-up round 3, 2026-11-19): `python3
scripts/check-duplicates.py --rewrite --from "TOKENS" --to "TOKENS" [--paths src/front ...] [--add-require
[FILE]] [--dry-run]`. It matches tokens, not text (line breaks and case do not matter; comments and strings are
never matched), with `$X`-style wildcards for one word name each (for example `--from "ok-then? if $X else
no-result then" --to "['] $X ok-apply"`); it lists each site as `file:line word`, leaves (and lists) a match
with a comment inside it or inside the definition of a word the new phrase calls, refuses a file that cannot
see a new word unless `--add-require` may add the require, carries every planted fault whose quoted text held
the phrase over to the new text (printing the ids: name each in the commit message, as the history rule below
requires of a fault whose file, old or new text changes; a fault whose mutation lies inside the phrase keeps its `new` text, the old
phrase mutated, in place of the rewritten line) and names those it cannot carry, refuses a rewrite that would make or grow
a duplicate group, and drops the groups it removes from the baseline. Its "REWRITE BY SCRIPT" list gives the
sites in `src/kernel`, `src/core` and `src/import` for the owner's report. A behaviour-preserving rewrite onto a
shared word needs no new planted fault per site: the shared word has its own tests and faults, the carried
faults keep guarding the callers, and their existing tests must still pass; add a fault for a caller only where
no existing test would notice that caller going wrong.

## Re-running one root: the export slicer (`scripts/export-slice.py`)

A failing declaration of a library run is re-run in seconds, not hours, by
cutting the part of the export it needs (2026-11-11, untrusted tool):

```sh
python3 -I scripts/export-slice.py EXPORT NAME... > SLICE
bin/leanforth check --no-manifest SLICE
.claude/work/arena/official-435/.lake/build/bin/kernel SLICE   # Lean's checker
```

`SLICE` holds the named declarations and everything they need, in the
original order with the original header: every declaration whose constant
occurs, transitively, in a type or value; the whole inductive block of any
inductive type, constructor or recursor named; the names, levels and
expressions those use; and the declarations LeanForth looks up by name
itself (`lf-sch-builtins`: Nat, Bool, Char, List, String, Eq, Quot,
propext, Classical.choice, Quot.sound), when the export has them. Indices
are kept, so a slice has gaps, which both readers allow. Three sequential
passes, Python standard library only; about 13 bytes per expression and 12
per name in memory (Init: 22 s, 100 MB). It has no manifest. A NAME the
export does not declare is exit 2 with nothing written. `tests/cli/
test_leanforth.py` (class `Slice`) slices the small fixtures and checks the
slices. Measured 2026-11-11 on Init (five assorted theorems, 360 of 57,919
declarations): accepted by LeanForth and by Lean's official checker. A slice's
verdicts are those of its declarations only, with the same rules.

### Test exports cut from Init

The front end's tests run on two slices of the pinned Init export
(lean4export 3.1.0, Lean 4.35.0 `eb6cafb7`; machine-local, in the main
checkout's `.claude/work/IM/init.ndjson`), each cut from a roots file in the
repository: `tests/front/decide-slice` (from `decide-slice.roots`, grown
for plan slice ops-c1) and `tests/front/patterns-slice` (from
`patterns-slice.roots`: decide's roots and the declarations the case
pattern slices need, TACTIC_PATTERNS.md section 5, and since small tactics 2 the Trans
instances calc needs: Trans.trans, instTransEq_1, Nat.instTransLe, -Lt, -LeLt, -LtLe; 1,078
declarations).
Each is made by four commands, from the repository root (shown for the
patterns slice; the decide slice is the same with its own names):

```sh
python3 -I scripts/export-slice.py .claude/work/IM/init.ndjson \
  $(cat tests/front/patterns-slice.roots) > tests/front/patterns-slice.ndjson
scripts/ndjson-reexport.sh tests/front/patterns-slice.ndjson COPY   # a fixed point: "identical"
python3 scripts/export_manifest.py tests/front/patterns-slice.ndjson
scripts/export-elab.sh tests/front/patterns-slice.elab.ndjson \
  tests/front/patterns-slice.ndjson Init                            # pinned Lean
```

The simp slice (`tests/front/simp-slice`, from `simp-slice.roots`) is made
the same way with `ELAB_FORMAT=4.1` for its data; its cut of 2026-11-26 had
gaps in its numbering, so the slice is the re-export's copy, which then
re-exports "identical" (a fixed point). The slicer keeps the export's order and header; the re-export must print
"identical" (the review of slice E2b reproduced the committed file byte for
byte, sha256 `ade176ae…`); the manifest is written beside the export
(`.ndjson.manifest.json`), and `export-elab.sh` writes the elaboration data
and records its SHA-256 in that manifest (`elab_records_sha256`).
`bin/leanforth check` verifies the manifest by default, and batch-h2's
`test.fs` fails when a declaration the design lists is missing. The two
slices are nearly equal (plan row 9.4.8v: one is to be retired).

The prover-b slice (`tests/front/prover-b-slice`, prover batch B; 543
declarations, from `prover-b-slice.roots`: the equation slice's roots and
what ext, rw's side goals, cases on an `Iff` and split's lemmas need) is cut
from the main checkout's `.claude/work/simp-e/init-eqns.ndjson` (Init with
its equation layer) the same way, its data written with `ELAB_FORMAT=4.2`
(the first with `ext` records); like the simp slice it is the re-export's
copy, a fixed point. Its fixture `tests/front/tactics/prover-b/ext-prio.elab.ndjson`
is that data without the simp, instance and congr records, with ext records
changed for the priority, guard and depth tests (funext for functions;
Prod.ext, Eq.symm and Eq.refl for any type, keys `["star"]`, priorities 100,
50 and 2000, ranks 0 to 2; the Prod-keyed Prod.ext record left out, since a
declaration has one record), its header's counts and `records_sha256`
written again.

The indexed families' slice (`tests/front/vec-slice`, prover batch A) is no
cut of Init: it is the export of `tests/reference/prover-vec.lean` (`Vec`, an
indexed family of types, and `Tri`, whose index's type depends on another
index, whose constructors' `noConfusion` take an Eq and an HEq index
equation and their equation as an HEq; an eliminator shape for
`addImplicitTargets`) and what its named declarations need from Init, made
by pinned Lean as `tests/front/unfold-slice` is (the module compiled in a
scratch folder `W`, then exported from there):

```sh
lean -DwarningAsError=true -o W/ProverVec.olean tests/reference/prover-vec.lean
LEAN_PATH=W scripts/export.sh tests/front/vec-slice.ndjson ProverVec -- \
  Vec.cons_head_aux Tri.mk_aux Vec.elimFree Vec.ctorIdx Tri.ctorIdx \
  noConfusion_of_Nat Nat.Internal.elimOffset True.intro Nat.div.inductionOn Eq.ndrec
LEAN_PATH=W scripts/export-elab.sh tests/front/vec-slice.elab.ndjson \
  tests/front/vec-slice.ndjson ProverVec
```

Its tests are `tests/front/tactics/prover-vec/` (cases on `Vec.cons` and
`Tri.mk` equations, compared node for node with pinned Lean; elim.fs's
eliminator shapes).

The coercion slice (`tests/front/coe-slice`, from `coe-slice.roots`, batch 13;
`tests/front/coe.fs`) needs format 4.4's data, whose merged-binder list is
walked over the names given after `--`, so both steps take the roots by name
(the slicer's closure is larger and its digest would differ):

```sh
scripts/export.sh tests/front/coe-slice.ndjson Init -- $(cat tests/front/coe-slice.roots)
ELAB_FORMAT=4.4 scripts/export-elab.sh tests/front/coe-slice.elab.ndjson \
  tests/front/coe-slice.ndjson Init -- $(cat tests/front/coe-slice.roots)
```

### Engine gate

`bin/leanforth` runs `check`, `replay` and `print` on `gforth-fast` by default
(owner, 2026-11-11); `make test` and `make check` keep using the checking
engine (`scripts/gforth-strict.sh` around `gforth`), and the tests set `GFORTH`,
so no test switches engines. `make engine-gate` is the evidence that the two
engines agree: it runs `check --no-manifest` on all of Lean's `Init` (with
`--jobs 8`) and on every Lean Kernel Arena test of the 435-test bundle, once
with the default engine and once with `--checked`, and compares the verdict
lines and exit codes (not times or memory). Exit 0 only if identical, 1 on a
difference. It takes about 15 minutes and is not part of `make check`. The
Init export and the arena tests are machine-local (not in the repository):
`ENGINE_GATE_INIT=FILE ENGINE_GATE_ARENA=DIR make engine-gate`
names them; the defaults are `.claude/work/IM/init.ndjson` and
`.claude/work/arena/tests435` of the main checkout. Output files are kept in
`.claude/work/engine-gate/` (git-ignored). Run it after a change that could
make the engines differ (memory-access width, stack depth, Gforth upgrades).

### Parallel checking (plan 9.4.8p)

Parallel checking is a routine, tested property (owner, 2026-11-18:
"re-entrancy is important as is speed from multiple internal threads").
What `check --jobs N` guarantees is in `docs/user/COMMAND_LINE.md`; three
kinds of test hold it:

- **The tiers' small runs.** `test-cli-*` (`Jobs`, `Progress`, `Snapshots`:
  every export of the JSON tests and larger ones, text and JSON, at
  `--jobs 2` to `4`) and `test-cli-forth` (`tests/cli/leanforth.fs`: every
  kept fact of the serial run, planted scheduler faults, a check that
  throws, the driving context's borrowed input hashed before and after a run
  of eight workers five times; each of the ten parts the workers read, its
  block and its count, found changed; a move of that input planted during a
  run, mid-run, at the last tick and inside the decision on readiness, which
  must stop the run as an internal fault, cut at the slots final at the last
  comparison that found no change, the report saying it stopped and no
  snapshot written; `ck-final` and the tick's cut on their own).
- **`make test-parallel-stress`** (end to end, in `make test`, about 15
  seconds): an export of 5,000 tiny declarations generated by the test
  (`tests/cli/test_parallel_stress.py`) checked 5 times (`STRESS_REPEATS`;
  20 times in `make parallel-init`) with twice as many workers as cores, each
  run's text and exit status the serial run's. Workers above the cores need
  the test-only word `task-cores-test`, which `src/lib/task.fs` reads only
  when a program defines it before the file loads; the test starts Gforth on
  `src/main.fs` itself, as `bin/leanforth` does, with that word defined.
  `bin/leanforth` never defines it, has no option or environment variable for
  it and runs Gforth with its start-up file off (`GFORTH_ENV=off`: Gforth 1.0
  otherwise loads the file `GFORTH_ENV` names, or `~/.config/gforthrc0`,
  before `src/main.fs`, and such a file could define the word; Gforth 0.7.3
  reads none); a test sets `GFORTH_ENV` to such a file and finds `--jobs`
  still cut to the cores.
- **`make reference-decide-init`** (`make daily` only, after `make
  parallel-init`; review of ops-symbols B3, 2026-11-20): it checks the
  `by-decide` files and the symbol words on Int variables, numeral powers and
  `∣` against the Init snapshot that `make parallel-init` wrote, each theorem's
  terms node for node pinned Lean's (`tests/front/tactics/decide/check.py
  --init`, about 80 s; `INIT_SNAPSHOT=` and `INIT_ELAB=` name other files).
  Without that snapshot a user's run prints "SKIPPED, NOT RUN" and exits 0,
  but a recorded run (`scripts/tested-tree.py` sets `REQUIRE_INIT_SNAPSHOT=1`)
  fails, and so does a run whose snapshot is not of this build's verdict
  version. Its row in `tests/ratchets/test-classes.ratchet` has the class `daily`, which
  `make check-test-classes` checks against the daily list.
- **`make reference-hand-init`** (`make daily` only; batch 10, item 5): the
  hand-translated proofs of `tests/front/hand/` on Init with its equation
  layer (`HAND_SNAPSHOT=`, `HAND_ELAB=`), each accepted with pinned Lean's
  type, term and helper theorems node for node and each wrong twin refused
  by both (`tests/front/check_hand_init.py`, about 3 minutes; Lean's side
  `tests/front/hand-terms.lean` after the shared printer
  `tests/front/sx-print.lean`). Without its inputs a user's run says
  "SKIPPED, NOT RUN" and exits 0; a recorded run fails.
- **`make reference-convert-init`** (`make daily` only; converter slice 1b): the
  converter on Init's 9,089 theorems proved by a tactic block of two or more
  steps (`tests/convert/check_convert_init.py`, inputs as `reference-hand-init`,
  `N=300`, `JOBS` at most 6, about 30 minutes). The first N, shortest first, are
  each converted in their own source file, renamed `hand_cK`, checked and put
  in one class (X convert stopped, U check not supported, K term equal to
  pinned Lean's node for node, D different, R rejected, E crash), the X and U
  causes ranked; then a census converts every module and ranks its X causes
  (the ranking for choosing the next converter work; `REPORT=FILE` writes the
  tables). A D, R or E fails the run. Its classifier has unit tests
  (`make test-convert-init`); Lean's side is `tests/convert/init-terms.lean`
  after `tests/front/sx-print.lean` and `lean-trees.lean list`.
- **`make reference-eqn-moves`** (`make daily` only; simp family slice 3b,
  from review simp-family-2's second re-check L4): Init with its equation
  layer and format-4.2 data (`tests/front/init-data.sh`, which `make
  reference-simp-init` shares), then `tests/front/check_eqn_moves.py`, which
  compares `src/front/eqns.fs`'s helper counter, as its model computes it,
  with pinned Lean's on every Init definition and crossing pair and fails on
  any unmarked difference (about 4 minutes; `INIT_EXPORT=` an export of
  SHA-256 `cd2dc76a...` skips the export;
  `docs/programming/ELABORATION_DATA.md`, "The moves"). `make test-elab-data`
  ties that model to the Forth (`tests/front/test_eqn_data.py`, part 3).
- **`make parallel-init`** (`scripts/parallel-init.py`; `make daily` only,
  never `make check` or a tier): all of Lean's `Init` checked with gforth-fast
  at `--jobs 8` and at `--jobs 1`, each twice (text with `--resources` and
  `--save-snapshot`, then `--json`). It requires the same exit codes, the same
  verdict text up to the resource report, the same JSON report but for
  `"measured"`, the same snapshot but for its information section (kind 17:
  version, commit, host, engine; compared section by section from the
  sectioned file's table), and in the parallel run's resource report not
  ready, forced and workers replaced all 0. It prints both wall times and the
  speed-up and records them with the result in
  `.claude/work/ci/parallel-init/DATE-COMMIT.json` of the main checkout. The
  Init export is machine-local, found as `make engine-gate` finds it
  (`PARALLEL_INIT=FILE` names another); without it the target says so and
  exits 4 (skipped, never a pass), so the daily run on such a machine is not
  complete. A floor for the speed-up is not set yet (plan 9.4.8p (1)). First run
  (2026-11-18, branch `parallel-1`, 10 cores shared with other agents, load
  11-16): `--jobs 8` 320 s, `--jobs 1` 1,159 s (text runs; JSON 292 s and
  1,185 s), a speed-up of 3.6; 57,919 checks handed out, none run again, not
  ready, forced or replaced; everything identical (the run itself failed on
  a bug of the script, the information section taken as kind 16; with 17, the
  comparison of the saved outputs found no difference). About 50 minutes
  in all.

## The survey of Mathlib's source files (`scripts/mathlib-survey.py`)

A developer's measurement, not a test: a fixed sample of Mathlib's files (`tests/elab/mathlib-sample.txt`, 100 by size
and 300 by folder) through `bin/leanforth elab`, beside pinned Lean and Mathlib's built module files, and a report of
what stops the files that are not equal to Lean's, most frequent first. It takes hours. With `--library DIR` it surveys
another built library that imports Mathlib in the same way: Physlib, whose sample is
`tests/elab/physlib-sample.txt` (100 by size, 100 by folder, over its roots `Physlib`, `PhyslibAlpha` and
`QuantumInfo`). The command, what is read from a library's `lakefile.toml`, the verdicts, what a stored result depends
on, `--resume` and the exit statuses are in the script's own text. A run that ended with status 2 and refused
nothing, because an operation of Lean's may answer other than Lean does, is stopped by `may differ: OPERATION`, and the
kernel's own limit of steps is `limit: kernel fuel` in the first check and in the second. Its unit target is `test-mathlib-survey-unit` and
its planted faults are `tests/mutants/faults.d/tr-s1-survey.toml`, `tr-survey-library.toml` and `tr-all.toml`; both run
without Lean, Gforth, Mathlib or Physlib.

With `--one-run` the files go through one run of `elab --all`, which checks each imported constant once for all of them
(ADR 0025), in place of an `elab` for each: `scripts/survey_one_run.py`, whose text says what is stored and measured.
With `--write-modules` `elab` also writes each accepted file's module file (below `OUT`), and the report counts those whose every byte is that of the
library's own build and names the first difference of the others (`scripts/survey_modules.py`, `scripts/olean-diff.py`); no verdict rests on it.

**The circle** ([OWN_CIRCLE.md](../design/OWN_CIRCLE.md), section 2): `scripts/own-circle.py OUT --seeds DIR --lean LEAN --gforth GFORTH --leans DIR` builds Init, Std and Lean, makes the seeds from the result, and does both again from these, each step shut in by `bwrap`.
It compares with Lean's shipped files, names what is not as wanted, and goes on where it was stopped (`OUT/steps.jsonl`). E 5 hours, 12 GB; run by hand, from a detached checkout, not by `make`. `scripts/seed_compare.py DIR1 DIR2` names the modules and declarations in which two sets of seeds differ. Their own tests: `tests/scripts/test_own_circle.py`.
Verdicts, `--resume` and the report are the same, with the seconds of the library and of the files at its end. A run that
is cut loses only the files under way, but the next one checks the library again.

With `--every` it takes every source file in place of the sample, in the order of their imports, a library's root file
(`Mathlib.lean`, `Physlib.lean`) among them, which gets its library's options, as Lake builds it.

A file whose accepted constants differ from the published module file may differ from the published build only. So
pinned Lean writes that file's module file anew below `OUT/VERSION/fresh` and LeanForth runs the file again, alone,
with `--compare` on it (with `--one-run` too, so that file's imports are checked once more). Equal to it, the file is
`published-differs`, a class counted apart and never as equal; else it stays `differs`, or is `lean-differs` when only
the messages differ. The report names each such file.

## Mathlib by sections (`scripts/mathlib-sections.py`)

Also a measurement, for whole folders of Mathlib ([LEANFORTH_TEXT.md](../design/LEANFORTH_TEXT.md), section 9). Each file goes three ways: as the Lean file, as the LeanForth
text that `elab` writes of it, and with its module file written by `-o`; each is compared with Mathlib's own module file. In `elab --all` all of it takes two runs:

```
elab --kept --all LIST --compare-all -o OUT/texts.lf -o OUT/modules     (the Lean files; a folder that ends in .lf takes the texts)
elab --kept --all LIST --compare-all                                    (the texts, from the folder OUT/texts.lf)
```

The script works in blocks of about ten minutes, writes a line for each file into `OUT/lines.ndjson` and goes on from there when it is started again. `--again TEXT` runs those files once more
whose line holds the text, after a repair say. `OUT/summary.txt` has the counts and the differences by cause.
A file whose check ended before it had a result (its run died, or its own process passed a limit or was ended, by the system for want of memory, say) is run once more, alone; if it has none then either, the summary counts it as `without a result`, never as done, and names it with the reason, and the exit status is 1.
`--later FILE` leaves out the files that FILE names (the dear ones, say). Several sections can share one OUT and its store: the summary is that of the folders named.
`--quiet FILE` makes it wait while that file exists, `--day FILE` makes it use fewer
processes while the file says `day`. The proofs of imports are kept from block to block in a store of its own, so a status 0 there is that of `--kept`. Pinned Lean is not started, and Lean's messages
are not compared: that is the survey's part. Its tests are in the same target, `test-mathlib-survey-unit`, and its planted faults in `tests/mutants/faults.d/tr-sections.toml`.

## Failure paths and allocation-failure injection (plan tasks 2.2.4, 1.4.6)

Added 2026-11-03. The first checker must fail closed wherever it runs out
of fuel or room, or a word throws: nothing that fails may be stored,
published, given a handle or printed as accepted.

**The hook.** `src/lib/store.fs` has one test-only hook. A program that
defines the word `store-fault-hooks` before the store library loads gets
`store-refuse? ( store -- flag )`, a `DEFER` that `store-open?` asks about
every allocation that would otherwise go ahead, in every store: the term,
level, name, reference and input stores of each context and the checked
environment's dependency pool (`store-new`, and the name table's
`store-open?` then `store-claim`). True refuses the allocation as if the
store were full, changing nothing; the word may also `THROW`. Without
`store-fault-hooks`, `store-open?` is compiled exactly as before: no
`DEFER`, no extra call, no cost. LeanForth never interprets its input as
Forth and `src/main.fs` never defines that word, so no input can turn the
hook on or reach it. `tests/support/alloc-fail.fs`, loaded before anything
else, defines it and makes the k-th allocation after `af-arm` (or
`af-arm-throw`) fail, counted across every store; only that one fails.

**The suite.** `tests/core/failure-paths.fs` (in `make test`, under a
second on either Gforth) runs check-declaration through the publisher on
the five pinned fixtures and on 18 cases in the first-checker driver's
text, most of them rows of `tests/core/check-declaration.fs`, that end
rejected, unknown, unsupported, invalid or full at each step. For
each case it records a baseline, then refuses allocation k for every k,
sweeps the fuel from 0 until the baseline returns, and throws at
allocation k for every k (each run in a new context, with a maker that
loads the same input into another one, so that the run goes on; and twice
with no maker, so that it stops). After every step it checks that only
that declaration's slot changed, that the dependency pool grew only by an
accepted declaration's dependencies (a failed publication takes its
entries back) and that every input store is back at its mark with the
input's fingerprint unchanged; after every run, that a slot is accepted
only where its baseline is and every slot it depended on is accepted now,
that the slot an injected failure reached is full (refused), invalid
(thrown) or, when the publisher failed, open and cleared with the run
stopped, that later slots keep their baseline outcome or become unknown
(K5) when an earlier one changed, that handles and printed verdicts agree
with each slot's outcome (an axiom bit planted in an accepted slot must
print), and that a refusal or fuel never spends a context while a `THROW`
in a check does. It also checks that the publisher's re-check publishes a
passed check with a false claim as invalid. About 4,500 injected runs.

It prints the outcomes reached per check step and fails unless they are
exactly these (2026-11-03):

| Step | Outcomes reached |
| --- | --- |
| 0 before a snapshot | invalid |
| 1 audit | invalid, exhausted, unsupported |
| 2 name (N2) | unknown, rejected, unsupported |
| 3 parameters (L3) | rejected |
| 4 declared type's type | invalid, exhausted, unknown, rejected, unsupported, full |
| 5 a Sort (S1) | unknown, rejected |
| 6 a proposition (S3) | exhausted, rejected |
| 7 value's type | invalid, exhausted, unknown, rejected, unsupported, full |
| 8 comparison (D1–D5) | invalid, exhausted, unknown, rejected |
| 9 every step done | ok, invalid (a failed publication) |

No run of these cases reaches the empty cells: steps 2, 3, 5 and 6
allocate nothing and steps 2 and 3 use no fuel; step 5 runs out of fuel
only in its search for a rejection, which then leaves it *unknown* (ADR
0011); a `THROW` can be injected only at an allocation; and step 8
allocates only in its search for a rejection, where a refused allocation
leaves the step *unknown* as well, not *full*: weaker than Lean's
rejection and than ADR 0008's *full*, never accepted.

**Planted faults.** `tests/core/failure_path_faults.py` (also in `make
test`, about 2 s) runs the suite in a temporary copy of the tree with one
fault planted at a time, and requires it to fail on each of nine: the
publisher marking a slot final before writing its record, a check accepted
before its comparison, a step's *full* turned into ok, the level store's
rollback and the pool's rollback after a failed publication forgotten, a
check that ends full finished ok, "axioms: none" printed without reading
the slot, the hook switched off, and a `THROW` in a check that no longer
spends its context. All nine are caught.

## Planted faults (`make mutants`)

A planted fault (a *mutant*) is a small deliberate bug: if no test fails
with it in place, the tests do not check what that code does. Reviews used
to plant faults in throwaway scripts that were then lost; `make mutants`
(plan task 1.4.2) keeps them as a checked-in list,
`tests/mutants/faults.toml`, run by `scripts/mutants.py`. Every
`tests/mutants/faults.d/*.toml` is read with it as one list, in name order
(tactic plug-in design, slice (a1): a tactic's faults in a file of its own);
an id given twice, in one file or two, or a file that does not parse refuses
the whole list, and the history rule below follows a fault across the files.
No fault has moved there yet. Each entry names:

- `file`, the file it changes, and `old`, an exact text that must occur
  there exactly once, with `new`, its replacement;
- `test`, the shell command that must catch it (`$GFORTH` names the Gforth
  of the run), and `reason`, one line on what it breaks;
- optionally `equivalent`, why no test can tell it from the original, or
  `gap`, the missing test that would catch it; both are expected to survive;
- optionally `quick = true`, for the sample `make mutants-quick` runs.

The runner first checks every entry's `old` text: one that no longer
occurs exactly once is *stale* (the code changed under it), which fails
the run; re-target such a fault at the new code rather than deleting it.
Then it copies the tree's files (git's tracked and new files) into a new
temporary directory outside the tree, runs every distinct test once on the
unchanged copy (each must pass), and plants each fault in turn: it writes
the change, checks that the changed file still loads (a Forth module on its
own and silently, as `make smoke` requires; a Python file must parse; a
change that does not load would prove nothing and fails the run), runs the
test and restores the file. It reports each fault as caught or survived and
exits nonzero when a fault expected to be caught survives, a fault listed
as equivalent or as a gap is caught (correct the entry), or an entry is
stale. It never writes the working tree: it hashes every file of the tree
before and after the run and fails if anything changed, and
`make test-mutants` (part of `make test`) checks every verdict and exit
status on a small tree, and that the tree is untouched after each run.

Each process of a test has `--timeout` seconds of processor time (120 by default), and one that uses more than 8 GB of memory is
ended (`MEMORY` in `scripts/mutants.py`; watched twice a second, swapped memory counted): a fault can take away what ends a loop,
and one such test took 20.6 GB, whereupon the system ended 30 processes of other runs (2026-12-26). `ulimit -v` cannot do it:
`tests/rt/waits.fs` maps 529 GB of address space and uses little of it, and pinned Lean fails in some tests with 16 GB. A test
ended by either limit has failed: the fault counts as caught, a control as a failure. Better is a test that fails by its own
answer: put a case that ends before one that a fault would let run for ever.

Nor may a test leave its copy changed for the next one (2026-11-20: the test of
`cli-check-direct-unguarded`, with the refusal gone, wrote a run record over
`tests/reference/composition.ndjson` of the copy, and the 681 faults after it ran against
that). The root is first copied to a pristine copy that nothing
runs in, and every copy a test runs in is made from it. After every test, a control's or a
fault's, the runner empties the copy's scratch (`LF_TEST_SCRATCH`) and temporary (`TMPDIR`)
folders and compares the copy with the pristine one, every file's content and mode, folder and
link; a copy that differs is rebuilt from it. A file of the copy that the test changed or
removed is an error of that test: the fault is reported `CHANGED THE COPY` whatever its verdict
(and a control that does so fails the controls), so the test is fixed to write to its scratch
folder; new files it left are named in a note and removed.

`--jobs N` runs N faults at once, each in a copy of the tree of its own (the pristine copy is
copied N times, each with its own `LF_TEST_SCRATCH` and `TMPDIR` folders). The controls run once, on the first copy,
and the results are printed in the listed order, so the output and the exit status are those of a
serial run. The default is `$LEANFORTH_TEST_JOBS`, else the smaller of 4 and the cores, as
`tests/support/parallel_runs.py`; `make mutants` passes `JOBS` capped at 4 (`MUTANT_JOBS=N`
overrides), because of `ulimit -u 1200`. A fault's test must not write a fixed file outside its
copy, or two runs at once could meet. Measured on 2026-11-20, 40 faults of mixed kinds (every
79th of the list), `--jobs 1`: 254 s; `--jobs 4`: 202 s, the same verdicts (about 80 s of both is the copy and the controls, and one fault that times out takes 120 s on its own; the other 39 took 54 s in all).

A fault's test must not name a relative `.tools/` path: it exists only in the main checkout, so
the control fails in a linked checkout (a tier of 2026-11-19 failed so). Use `$GFORTH` and
`$LEAN`; `scripts/mutants.py --check` (and so the pre-tier check) fails for such a test.

**Do the changed files still load?** `--check` says whether a fault's text still applies, not whether the file it
gives still loads; a fault that does not is found only by the run that plants it. `scripts/mutants.py --load` plants
each chosen fault in a copy, loads the changed file as above, runs no test, and names each fault that does not load
(exit 1; exit 2 when the file does not load without the fault either). `--only` limits it, and `--base REF` to the
faults the branch touched (new ones, and those whose file, `old` or `new` text changed since the merge base). The
pre-tier check runs it so. Measured on 2026-12-25 on a busy machine, `--jobs 1`: 30 faults of Forth files in 9 s, the
570 that a long branch touched since `main` in 170 s.

| Target | What it runs |
| --- | --- |
| `make mutants` | every fault (about 25 s on Gforth 1.0; not part of `make test` or `make check`) |
| `make mutants-quick` | the faults marked `quick`, one or two per module |
| `make mutants-check` | only the stale-entry check and the history rule, without running anything (part of `make check`, so the list cannot go stale unnoticed) |
| `make test-mutants` | the runner's own tests and the history rule (`scripts/mutants.py --history`; in `make test`) |

The history rule (plan 9.4.8j): a commit may change the replacement text
(`new`) of a fault that existed before it only when its message names the
fault's id. `scripts/mutants.py --check` and `--history` read every commit of
`main..HEAD` (`--base REF`) that changed `tests/mutants/faults.toml` and fail
for each such change whose commit does not name the fault (a merge counts
only for a text that differs from every parent's), so that an overwritten
fault, whose file may no longer load and whose guard is then silently off
(the s1-synth review's B1: 13 faults), cannot pass unnoticed. Changing a
fault's reason or its test is free; since the re-target rule (review
reuse-out-2 L2) its file and `old` text are named too. A commit that did not
name a fault it changed is named afterwards by a later commit of the branch
whose message holds the earlier commit's first 12 hex digits and the fault's
id (2026-12-19, slice S1's fix round: pushed or reviewed history is never
rewritten); run the faults it names first (`scripts/mutants.py --only`).

Run it with `GFORTH=...` for another host. On 2026-11-03 (Gforth 1.0) the
list held 135 faults over `check-declaration.fs`, the checked environment
(`environment.fs`, `env-publish.fs`, `env-signature.fs`), the rejection
rules (`mixed-infer.fs`, `mixed-head.fs`, `level-value.fs`), comparison and
conversion, the NDJSON reader, the program reader, `lib/context.fs`,
`lib/json-write.fs` and the runner itself. They re-create the faults that
earlier reviews planted by hand in scratch scripts since lost (those of
check-declaration and the rejection rules, all 9 of the checked
environment's fourth review, some of the JSON writer's), and add new ones.
132 were caught; 2 survive as known gaps and 1 as equivalent, each with
its reason in the list. The gaps are tests that do not exist yet: a
binder whose two domains infer differently (`rej-d4-left-domain`) and two
Sorts whose levels differ only in a parameter (`cmp-level-params-equal`).
Eight earlier gaps now have tests: names that differ only in a numeric
component; metadata that differs from the pinned versions only in the
format or the Lean version; an upper-case `Z` in program source; an
environment record whose identity is 0; and, in check-declaration, a case
that needs the room step 7 gives back (`value-room`), one whose rejection
holds only while inference run aside records no dependency
(`aside-deps`), and the axiom label, which no phase-2 input can show
(axioms are unsupported) and the failure-path suite tests by planting a
bit in each accepted slot. Later the same day 26 more faults joined for
SHA-256 (`lib/sha256.fs`) and the export manifests (`import/manifest.fs`,
the reader's tap and tally), all caught.

Some test suites plant faults of their own and must keep doing so: the
big-number differential (`tests/lib/bignum_differential.py`, 20 faults, in
`make test`), the IR interpreter's differential
(`tests/program/ir_run_differential.py`, 2 faults in its primitive table),
the receipt validator's test (`tests/program/test_receipts.py`), the
verification-condition check (`tests/program/vc_check.py`, faults Lean must
reject, in `make check`) and the authoring words' round trips
(`tests/author/check_author.py --faults`, 7 faults, in `make check`). The
JSON writer's and the packed-field module's reviews planted their faults by
hand (`FORTH_LIBRARY.md`); the list above re-creates some of them.

## The trial digest (behaviour kept across a refactor)

A change meant to keep the checker's behaviour -- a new store, explicit
stacks, a speed fix -- is checked against 2,000 random checker trials of
300 steps (`tests/support/checker-trial.fs`: random terms, levels, names and
references through inference, conversion, comparison, beta, shift,
instantiation, the level passes, universe substitution, the signature index
and the definition probe). Each step folds every outcome, result, fuel
left, count and diagnostic into a digest; `tests/support/trial-digest.fs`
prints one line per trial and the mix of outcomes, and
`bash scripts/trial-digest.sh` prints the first 12 hex digits of that
output's MD5 digest, the *trial digest* reports quote (`175cba45dbdc` for
main `cae8075`, about 15 s with gforth-fast). The same output in two trees
means the same behaviour on every trial; a changed digest needs an
explanation (`diff` the two outputs to find the trial). It is not part of
`make test`: run it before and after the change.

## Block coverage (`make coverage`)

`make coverage` (plan task 1.4.1) reports which Forth code `make test`
runs. `scripts/coverage.py` runs `make test` with `GFORTH` set to
`scripts/coverage-gforth.sh`, which starts Gforth 1.0 (through the strict
wrapper) with `scripts/coverage-prelude.fs` before the test's own arguments.
The Makefile keeps that `GFORTH` instead of replacing it with
`scripts/gforth-strict.sh`; `bin/leanforth --fast` finds `scripts/gforth-fast`
beside it, which hands over to the wrapper under coverage (gforth-fast cannot
load `coverage.fs`); the Python tests' Gforth runs use `$GFORTH`. The prelude
loads Gforth 1.0's `coverage.fs`, which puts a counter on every basic block
compiled after it (at each colon definition's start, each control-flow word
and each source line inside a definition), and writes the counts when Gforth
ends, also after an error (`BYE`, `(BYE)`, an uncaught `THROW` out of a
command-line argument, `DOERROR`). The script then joins the counts of all
runs and prints, for each folder of `src/`, the blocks compiled in any run and
how many ran at least once; `make test`'s smoke check loads every module on
its own, so modules that no test runs count too. Options: `--files` prints
every file, `--uncovered OUTPUT` writes each block that never ran as
`file:line:column` to a new output file (it refuses a path under `src/`,
`tests/`, `scripts/` or `docs/` and any file git tracks: it once overwrote a
source file), `--keep DIR` keeps the raw counts (about 3.5 GB for a
full run), `--check`, `--update-baseline`, `--baseline FILE`, and
`--save-full`, with which `make coverage` and `make coverage-check` keep each
file's never-run blocks in the main checkout's untracked
`.claude/work/coverage/last-full-run.json` for `make cover`.

The tool cannot stop counting silently any more (it did, unnoticed, between
2026-11-03 and 2026-11-12: the Makefile began to force the strict wrapper,
which refused the coverage wrapper, so no run was counted and the report said
"no counts were collected" with exit status 0). It now exits 1 when no run
left counts, when more than 10% of the runs left none, or when fewer runs left
counts than 90% of the baseline's `runs`; `tests/support/test_coverage.py`
(`make test-coverage`, part of `make test`) runs it on a command that starts
no Gforth, one that bypasses `$GFORTH`, and one that runs it.

**The ratchet.** `tests/ratchets/coverage-baseline.ratchet` lists, for each `src/` file, its
blocks and the blocks that never ran, with a `reason` where some did not, and
the number of runs counted. `make coverage-check` (`scripts/coverage.py
--check`) runs `make test` under coverage and fails when a file's never-run
blocks grow, or when a file the baseline lacks has any never-run block. It is
part of `make check` (not of `make test`), needs Gforth 1.0 and, at `JOBS=2`
with nice, takes about 6 minutes (5 min 18 s for the measurement, plus about
20 s to join the counts; with 8 jobs, expect about 2 minutes). After tests
are added or code is removed, lower the numbers with `python3
scripts/coverage.py --update-baseline`; a new file with never-run blocks needs
`--reason TEXT`. Never raise a number to make the check pass: add tests.
Runs on copies of the tree outside it (the big-number planted faults) are not
counted. On 2026-11-12 (commit 3ac0558 plus this fix; the earlier measurement
of 2026-11-03 was 12,093 blocks, 96.6%; the code has grown since, `src/cli`
is new) it reported over 1,580 Gforth runs
(22 more left no counts), with the list of the 2,743 never-run blocks in
`.claude/work/coverage/uncovered-3ac0558.txt`:

| Folder | Blocks | Ran | Coverage |
| --- | --- | --- | --- |
| `src/author` | 1,337 | 1,277 | 95.5% |
| `src/cli` | 3,007 | 2,781 | 92.5% |
| `src/core` | 5,048 | 4,749 | 94.1% |
| `src/import` | 5,487 | 5,116 | 93.2% |
| `src/kernel` | 15,013 | 13,780 | 91.8% |
| `src/lib` | 4,230 | 4,127 | 97.6% |
| `src/present` | 5,050 | 4,642 | 91.9% |
| `src/program` | 2,192 | 2,149 | 98.0% |
| total | 41,364 | 38,621 | 93.4% |

A block that ran is not a tested block: coverage finds code no test
reaches and says nothing about whether the tests check what the code does,
which is what `make mutants` asks. The 2026-11-02 review's figure (90.7% of
5,532 blocks) measured `make test-core` alone, over the code of that day.

### Before a tier: the pre-tier check

`scripts/pre-tier.sh` (2026-11-19) runs every cheap whole-repository check in one keep-going pass of about two
minutes, then the branch's unit tests, and prints one line for each check: a clean tree, the test classes, duplicates, new small copies, the style ratchet and review
log, what the branch does to saved results (below), library callers, the steps of the outcome chains, the progress check, the agents' definitions, the planted-fault table (stale entries, unnamed replacements, and a fault test naming `.tools/`), that the changed file of each fault the branch touched still loads (`mutants.py --load`, "Planted faults"), the layer entries (`scripts/check-layers.py`), the error catalogue
(`docs/programming/LEANFORTH_WORDS.md` against the messages of `src/author/errors.fs`), the tactic and word
registry's golden dump (`tests/front/check_registry.py`), documentation links
and examples, portable Forth, the Lean source citations, the export list, the standalone libraries, no runner
falling back to an unpinned `lean`, and a scan of the Python scripts for undefined, shadowed or twice-defined
names; and every other Python or shell check of the sources that `make test` has and that takes under two
seconds (2026-12-21): `.tools` not tracked, the facts the pages restate, the demos page, the emitter's compiled
words, the front end's imports, omega's tables, the elaboration data's fixtures, the program IR's copied blocks,
the verification conditions, the program receipts and the two catalogues (diagnostics, derivation log). Last it
runs `make test-hosts` ("Running the suites") against `BASE` (default `main`): the unit tests the branch
reaches, on gforth, gforth-fast (as machine code too) and Gforth 0.7.3; that takes seconds to minutes by what the branch touches. An
implementing agent runs it before handing a branch back, and it is run before every `make tier`: a
tier is then never the first place such a failure shows. In a worktree without `.tools`, give `GFORTH=` and
`LEAN=` as absolute paths. The branch coverage check (`make cover-changed`) is not part of it: it took 29-73 s
on the three branches measured on 2026-11-19 (below), so the tier runs it; run it while working to see the
untested lines early.

The verdict-version line (2026-12-22) is `python3 scripts/check-verdict-version.py --base "$BASE"`: a saved result is
loaded by the number in `src/kernel/verdict-version.fs` alone (ADR 0020 D3), so each commit that changes code of a
file the checker loads needs that number raised above the base's, or a line in its own message or a later commit's:
`Verdict version kept: REASON` or `Verdict version kept for COMMIT: REASON`. The reason begins with `cannot change a
verdict, `, `compared, ` or `older files refused, `; whether it is true is the Forth review's to judge. `push.sh` runs
it against `origin/main`.

The new-small-copies line is `python3 scripts/check-duplicates.py --new-words --base "$BASE"` (default `main`). The duplicate
ratchet ignores bodies of fewer than six tokens, because over the whole tree they match by accident; this
check looks only at the colon words the branch adds or whose body it changes and reports each of two to five
tokens that another definition of `src/` equals (the same calls and the same data words), such as a new
`lf-nat-node` that is `lf-made-term`. Use the old word, or excuse the new one with a line
`file:word  reason` in `tests/ratchets/small-copies-allowed.ratchet`; the reason of a new line names the Forth review that
accepts it (`2026-12-31-NAME.md`), and the branch adds to that page the line `Ratchet, accepted:` with the file and the word.

## Paying coverage debt (owner, 2026-11-19)

**No new debt** (owner, 2026-11-19, evening; `docs/project/OWNER_DECISIONS.md` "Coverage debt ended"): a branch
tests every never-run branch of its new or changed words before it merges; what follows is for finding those
gaps while working and for paying debt recorded earlier. Refusal paths are reached with the sweep harness
`tests/support/meta-sweeps.fs` (`heap-sweep`, `room-sweep`, `swept?`): one line per scenario refuses each
request in turn and compares the answer with the normal run.

Finding a file's never-run blocks used to need the 6-minute run of all of
`make test`. Now, in order (`tests/scripts/test_coverage_debt.py` tests the
commands on a tiny Forth file with a known never-run branch):

1. `make cover-debt`: the baseline's entries with never-run blocks, largest
   first, with their reasons (the to-do list).
2. `make cover FILE=src/x/y.fs [TESTS="tests/a.fs tests/b.fs"]` (`python3
   scripts/coverage.py --file ... [--tests ...]`): runs only Forth unit test
   files under coverage, in seconds, and prints the file's blocks, its
   never-run blocks now, the baseline's count and reason, and each never-run
   block: `file:line:column`, the word it is in, its source text, whether the
   baseline's reason names its line, and, when a full run was kept
   (`--save-full`), whether that run left it never run too. Its tests are the
   rule below ("Which unit tests"); `TESTS=` names others (no widening),
   `--all-tests` runs all that load the file at once. Exit 0 when the count is
   not above the baseline's. It counts unit tests only: end-to-end targets run
   code too, so it can list more blocks than the ratchet; a block the last
   full run also left never run is real debt. On 2026-11-19 `make cover
   FILE=src/front/tactic-induction.fs` (a file plan 9.4.8l I deleted the same
   day) took 14 s (5 of 29 test files, 3.5 s of runs) and listed 168 blocks,
   the baseline 83; `make cover FILE=src/front/tactics/case.fs` ran only the
   three test files that name one of its words and listed all 48 blocks never
   run, though `tests/front/tactic-lib.fs` runs the `case` tactic from `.lf`
   text: with the rule below it runs 12 of the 31 files that load it, in
   15 s, and lists none.
3. Write the tests, re-run step 2 until the block is gone.
4. Lower the entry without a full run: `python3 scripts/coverage.py
   --set-baseline src/x/y.fs --blocks N` (it prints the old and new entry;
   raising needs `--reason`, and a file with no never-run block before needs a
   reason naming each new block by its line; `--total M` for a new entry;
   `--drop-baseline FILE` removes one). `make daily`'s `make coverage-check`
   then checks the count over all of `make test`; a tier checks the branch's
   own changed lines (`make cover-changed`, below).

**Copies of a process** (2026-12-22). A copy made by `src/lib/process.fs` ends by the system's call, so Gforth's
BYE never writes its counts. A test whose copies do the work includes `tests/support/copy-coverage.fs` after
`process.fs`: under coverage each copy then writes its counts as a run of its own; without coverage it does nothing.
A copy ended by a signal has no counts.

**Which unit tests** (`make cover` and `make cover-changed`; 2026-11-19). The
unit test files that load a source file are the Forth files under `tests/`
that the recipes of `make test`'s unit targets name (`make -n`;
`tests/ratchets/test-classes.ratchet` classes the targets), whose `require` closure holds
the file, directly or through `src/main.fs` or any other chain
(`scripts/coverage.py`'s `UnitTests`, about a second for the 150 files of
2026-11-19). When more than 8 load it, a narrowed set runs first: those that
name a word the file defines, and those of its module's test folders —
`tests/TOP/`'s files for `src/TOP/...` (`tests/front/` for
`src/front/whnf.fs` and for `src/front/tactics/case.fs`) and all of
`tests/DIR/STEM/` for `src/DIR/STEM.fs` (a plug-in's own tests,
`tests/front/tactics/case/`). When a block asked about is left never run
(any block for `make cover`, a block on a changed line for `make
cover-changed`), every other unit test file that loads the file runs too
before the report, so a test that reaches the file only through text (a
`.lf` file, a name built at run time) still counts, and the check never fails
for lack of looking. Each test file runs on its own under the counting
wrapper, `JOBS` at a time (three processes each).

### The branch coverage check (owner, 2026-11-19)

`make cover-changed [BASE=main] [JOBS=4]` (`python3 scripts/coverage.py
--changed [BASE]`; owner, 2026-11-19, `docs/project/OWNER_DECISIONS.md`
"Coverage in the branch in seconds, the whole-suite ratchet at night") is
the rule "no new debt" checked directly, and the coverage step of every tier
and push (the suite `cover-changed`, run with the range's merge base and
recorded per tree like any suite). For the merge base of `BASE` and HEAD it
takes the Forth files of `src/` added or modified since (committed,
uncommitted and new; a deleted file is skipped, a renamed one is all new),
and in each the lines the branch added or changed: the lines of each hunk of
`git diff -U0` whose code differs, comment and blank lines left out (a hunk
that only edits comments or white space, a stack comment or an indentation,
changes no code). A file that defines no word (`src/main.fs`, a load list) or
whose changes are all comments needs no run. The others' unit tests run (the
rule above; each test file once for all the files), and every block on a
changed line that never ran is printed as `file:line: word: source text`.
It exits 1 when there is one, when a touched file has no unit test that
loads it (an end-to-end test does not count), or when a test fails; else 0.
The output is in a fixed order; the time goes to standard error.

The one exception: a block no input can reach passes when the file's entry
of `tests/ratchets/coverage-baseline.ratchet` has a reason that starts with
`unreachable:` and names the block's line (it is printed as accepted). Any
other reason, or one that does not name the line, does not excuse it.

It is not part of `scripts/pre-tier.sh`: on three branches of 2026-11-18/19
(each checked out at its head in a scratch worktree, JOBS=4, the machine
shared with other runs) it took

| Branch (range) | Touched source files | Unit test files run | Wall time | Result |
| --- | --- | --- | --- | --- |
| s2-debt (`11fa22e9..5a48eee4`) | 1 (`whnf.fs`, 2 changed code lines) | 21 of the 40 that load it | 29 s | passes |
| tactic move C4 (`5ccafff0..2b7665df`) | 15 (11 measured) | all that load them (widened) | 73 s | fails: 54 blocks |
| tactic-fidelity (`11fa22e9..b80169d3`) | 11 (10 measured) | all that load them (widened) | 58 s | fails: 2 blocks |

against 712-1,064 s for the tier's earlier `make coverage-focus`. All three
had passed the whole-suite ratchet; what fails are changed lines no unit
test runs: in C4 all 48 blocks of `src/front/tactics/case.fs` (only `.lf`
end-to-end runs reached the `case` tactic then; `tests/front/tactic-lib.fs`
runs it since), five of `src/front/meta-tactic/rename.fs` (55, 56, 58, 60,
68) and `src/cli/leanforth.fs:809` (`cli-again#`); in tactic-fidelity
`src/front/elab-pending.fs:292` (`ep-none`'s metavariable without a type)
and `src/front/whnf.fs:854` (`wc-unfold-run`'s `no-result exit`). Run it while
working, and before handing a branch back. `tests/scripts/test_cover_changed.py`
(in `make test-coverage`) tests it on a tiny Forth library in a throw-away
repository: an untested new branch fails naming its line until its test is
added, a changed line that runs passes and an old gap on an unchanged line is
not reported, comment-only edits need no run, a file only an end-to-end test
loads fails, a failing test fails, only an `unreachable:` reason naming the
line excuses it, and a test that reaches the file only through included text
counts after the widening.

## Self-verification

LeanForth's program correctness system should eventually verify selected
LeanForth components against explicit specifications, including checker and
runtime operations where practical. First validate the verifier with independent
tests and Lean comparisons, then apply it to narrowly specified components and
retain independent regression and adversarial tests. A verifier checking itself
does not independently establish its own soundness; record the trusted kernel,
host, compiler and runtime assumptions separately.

## Source and test filenames

Matching filenames under `src/` and `tests/` intentionally pair an
implementation module with its tests; the directory is part of the path.
For example, `src/kernel/mixed-infer.fs` defines experimental words,
while `tests/core/mixed-infer.fs` includes that module and exercises it.
Likewise `src/program/clamp.fs` is a Forth word and `tests/program/clamp.fs`
is its test suite. The two `check.sh` files run different harness and Lean
reference checks. Same names do not mean the files are copies; use full paths
in documentation, commands and review comments to avoid ambiguity.

## Retired tests of superseded code

Until 2026-11-02 the superseded plain and `tagged-*` modules had their own
tests beside them, run by `make test-legacy` and, for 18 pinned-Lean
comparisons, by `make check`. The [owner approved](../project/OWNER_DECISIONS.md)
deleting that code once the current code had at least the same test
coverage. Every coverage gap was first closed with tests of current code;
then the superseded modules and their tests (119 files) were deleted
together with their Make targets ([decisions record](../project/DECISIONS.md),
"Legacy retired — 2026-11-02"). The tests that had exercised current modules
through a superseded helper were rebuilt on current code in `tests/core/`:
the NDJSON preview suite (`tests/core/test_ndjson_preview.py`) checks the
`src/import/load.fs` staging round trip without a checker,
`tests/core/test_export_definitions.py` runs the current definition probe on
the pinned exports, and `tests/core/tagged-sort-boundary.fs`,
`declaration-chain-test.py` and `context-constant-fixture-test.py` were
rebuilt on current modules only.

### Ports of the legacy pinned-Lean comparisons

`tests/core/lean-differential.py NAME` compares a Forth table of current code
with a Lean 4.35.0 table in `tests/reference/`; each `NAME` has a Make target
in `DIFFERENTIAL_TARGETS`, so `make check` runs them all. They port the
legacy comparisons onto the current passes, with every Sort symbolic (a
concrete universe n is the level succ^n zero):

| Make target | NAME | Forth side | Lean side | Cases |
| --- | --- | --- | --- | --- |
| `test-constant-term-scope-differential` | `scope` | `constant-term-scope-table.fs` | `scope-table.lean` | 64 |
| `test-mixed-shift-plain-differential` | `shift` | `mixed-shift-plain-table.fs` | `shift-table.lean` | 80 |
| `test-mixed-instantiate-plain-differential` | `instantiate` | `mixed-instantiate-plain-table.fs` | `instantiate-table.lean` | 25 |
| `test-mixed-beta-plain-differential` | `beta` | `mixed-beta-plain-table.fs` | `beta-table.lean` | 15 |
| `test-mixed-convert-plain-differential` | `convert` | `mixed-convert-plain-table.fs` | `convert-table.lean` | 15 |
| `test-mixed-infer-plain-differential` | `infer` | `mixed-infer-plain-table.fs` | five tables | 52 |
| `test-mixed-definition-differential` | `definition` | `mixed-definition-table.fs` | `definition-table.lean` | 9 |
| `test-mixed-level-substitute-plain-differential` | `level-substitute` | `mixed-level-substitute-plain-table.fs` | `term-level-substitute-table.lean` | 48 |
| `test-mixed-infer-constant-differential` | `constant` | `mixed-infer-constant-table.fs` | `term-level-substitute-table.lean` | 96 |
| `test-export-signature-differential` | `signature-fixture` | `export-signature-stream.fs` | `signature-fixture.lean` | 4 |
| `test-export-specialization-differential` | `poly-specialization` | `export-definition-stream.fs` | `poly-specialization-table.lean` | 8 |

Rows must agree exactly, except that an ill-typed term may be invalid or
unknown and that `KNOWN_UNKNOWN` in the driver lists the two cases where the
current code is knowingly more conservative than Lean (it answers unknown
where Lean accepts): `max u v` against `max v u`, and a binder domain whose
type is an unreduced redex. Any other difference fails.
