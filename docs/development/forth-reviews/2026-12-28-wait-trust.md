# Trust review: a shorter wait (file code begins beside the preparations)

2026-12-28. Branch `tr-wait`, range `bf77fb04f..18b876645`. Independent reviewer, Opus, high effort; an AI review alone does not satisfy the gates of `AGENTS.md`.
Read-only study of the diff, ADR 0029 "A shorter wait", ADR 0025 table D9, ELAB.md. Attacks on a private copy of `18b876645` (`git archive` into `.claude/work/speed/review-wait/`, run from Gforth source, no build), a private module `M.olean` and private stores. One process at a time, `nice -n 10`, `ulimit -u 1200 -v 24000000`, a timeout on each; the shared seeds and `.tools` were never written; no worktree of an author touched; no signal sent to any process; the machine's other test run left alone. All my runs ended.

## The change, as I read it

`planning-ended` (in the parent/clean process) still does, **before any file's code runs**: read all files' texts, `mp-read` every module file of the run and its import closure into memory (`modules-kept` -> `module-kept` -> `mp-read`), and `kept-fetch` the store — which opens it, reads its sections into slabs, and records its form, owner digest and rights (all in memory). Only then `library-made` runs: `copies-filled` starts the first copies (file code begins) and, **beside them**, `modules-indexed` (`mp-closure`/`mp-index-all`/`mp-proofs-compared`) and `rows-ready` (`kept-keys` + `kept-taken`). I checked that the "beside" steps touch no disk: `mp-find` is `place@` (a lookup), `module-viewed` uses `md@`, and `kept-taken`/`rows-joined` work on `st-why`'s already-fetched bytes (`held-sound` = `whole-rows?` in memory; `module-joined` over in-memory `stored` rows; `st-left` only closes). So **K8 holds word for word: nothing a file does to the store or a module file on disk is re-read after its code starts.** The store fd stays open in the parent across the gap, but file code runs only in copies, where `others-shut` has closed it.

## What I ran

- **Keep then believe (reuse correct):** run 1 `--kept` keeps 1 proof; run 2 believes it, `good: accepted`, right dates. No regression.
- **Forged/garbage store:** store overwritten with random bytes, `--kept` by name -> `there is another file`, status 4, never believed (fails closed). A format-valid forgery still needs this LeanForth's owner digest (sha256 of its own source) = the K9 limit, unchanged.
- **Inherited caller fd (`/proc/self/fd/3`, the old hole):** with fd 3 open to a caller file and the Lean file writing to `/proc/self/fd/3`:
  - `--kept`, `--final`: write fails `no such file or directory (error code: 2)` — the copy closed it (`apart`->`others-shut`), caller file untouched. **Fixed** (these were vulnerable before, per the task).
  - `--all`: clean run status 0, store written, no leak.
  - `--no-kept` single file: write **succeeds**, caller file gets `LEAK-via-fd3`. This path runs file code in the main process with inherited fds — old behaviour, and ELAB.md's amended sentence scopes the fd promise to "with `--all`, `--kept` and `--final`", so it is documented, not a regression.
- **stdout spoof:** a file's `#eval` can print lines that imitate the plain-text report header and "accepted" lines (old; file prints share stdout). **In `--json` the file's text is escaped into a Lean message object's `data` field** (`severity:information`), never a top-level verdict — the machine interface is not corrupt. Not introduced here.
- **Process spawn** is refused to file code (`io-process-spawn` in the runtime's unsupported list), so a child that outlives the run and writes the store later needs a program started outside LeanForth (editor, `lake`) = K9, unchanged.

## Findings, by what a hostile file can reach

- **Verdict integrity: nothing new.** Store and module bytes are captured before file code; keys and rows are built from memory; a forge during the run is not seen; a garbage store fails closed. The `kept.fs` `summed?`/`sums-named?` change is conservative: a module whose file was read after the hashes closed gets no key, hence no believed row, hence a re-check — it cannot make a wrong-row match. No path accepts, or reports accepted, anything the base tree refused.
- **Sandboxing improved (copy paths):** `--all`/`--kept`/`--final` copies now empty stdin (`/dev/null`) and close every inherited descriptor but 0-2, the message pipe and Gforth's event pipe (`fds-open`/`others-shut`; `set-up`/`message-way-shut` add `hasher-shut`). This closes the old pipe/fd leak the task named.
- **New observable, not a verdict change (LOW):** because file code starts earlier, if the index cannot be made (no memory, an internal fault) the run still ends with the same fault words, but the file's side effects (prints, writes to files other than the store) may by then have partly run, where before they had not begun. ADR 0029 point 3 states this. No false accept; the copy is ended by the system when its maker is gone.
- **Residual, old and documented (LOW):** `--no-kept` on a single file runs file code in the main process, so the caller's inherited fds stay open (confirmed). Not covered by the fd promise; scoped correctly in ELAB.md. Recommend (non-blocking) making the "not for `--no-kept` single file" limit explicit where a user reads about `/proc/self/fd`, and steering machine consumers to `--json` (the spoof-safe interface).

## Not checked

The failure branch under true OOM mid-index (I did not force it; commit `18b876645` and `tr-wait.toml` add its planted faults); the hash-socket races at scale; `-o`/`--compare`/`--trust-imports` combinations beyond a smoke run; Gforth 0.7.3; the author's own suites (a full run is in progress). Pinned Lean not re-run here (the verdict path is unchanged by this branch).

## Verdict

**GO.** This is a reordering plus descriptor hardening: K8 holds, no new false-accept path, and it closes the old inherited-fd/pipe hole for `--all`/`--kept`/`--final`. The two LOW items (earlier side effects on an index failure; the documented `--no-kept` main-process fd residual) are not regressions and need no change before merge. Satisfies the independent-review gate for ADR 0029's "A shorter wait"; the owner's yes is still required.

## Answered

By the author, on the branch; no reviewer has seen it.

- **The descriptors of the caller in a run without copies** (`--no-kept` with one file): closed at the start by `caller-shut`, the launcher's first word, with the word that a copy uses (`fds-shut-but`). One that the command line names stays, `/dev/fd/N`, as the shell gives for `<( COMMAND )`; a file's code can use that one, and ELAB.md says so. Tests: `tests/elab/elab_final.py` (`handed`), `tests/lib/process.fs`, `tests/cli/elab.fs`. Faults `wait-caller-left-open`, `wait-named-descriptor-shut`.
- **How a program reads the result:** ELAB.md, where the report is described, with an example that was run.
- **What a run that ends early may have done:** ELAB.md, where it says what a file whose code ends the process does.
