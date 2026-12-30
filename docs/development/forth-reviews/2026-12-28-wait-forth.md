# Forth review: a shorter wait (branch tr-wait), 2026-12-28

Range `bf77fb04f..18b876645`: one hash socket for a run, the file's code beginning before the index is made, and copies of the process that hold nothing open but their own. Independent Forth reviewer (Opus 5.6), read only, probes in a private clone; trust is another reviewer's.

**GO WITH CHANGES.** 0 high, 1 medium, 5 low. W1 is a small repair in the source; W2 to W5 are mostly tests.

## Findings

**W1 (medium). A file can lose its time to the run's own index.** `src/cli/elab-all.fs`, `library-made`. While `modules-indexed`, `rows-ready` and `builts-found` run, nobody reads the pipes of the copies. (The author measured about 2 s for a file over Linarith and 6 s for `import Mathlib`.) A file whose code prints more than the pipe holds (64 KB) stands still until then, and its clock (`--max-seconds`) goes on. Before this branch no file's code ran in that time.

Shown with the double of `elab-runs.fs`: a file that prints 91 KB, `--max-seconds 2`. With an index of 5 s: status 3, "passed its limit of time or memory". With the quick one: status 0. Without a limit the file only waits. There is no deadlock.

Repair: a word in `src/lib/copies.fs` that reads what has come and takes no ended copy, so it can stand anywhere (no fork, no report):

    : copies-heard ( copies -- ) 0 swap looked ;

called after each module in the loop of `mp-index-all` and after each pair in `mp-proofs-compared`, through an xt that the caller gives, as `library-plan` has one. Tried in the clone, with the word called every 50 ms of the 5 s: status 0. A test: the case above.

**W2 (low). `hasher-shut` in a copy is held by no test, and ADR 0029 says that it is.** I took it out of `set-up` and out of `message-way-shut`: `tests/cli/elab.fs` passes both times. The ADR's list of planted faults names "the socket kept ... in a copy"; `tr-wait.toml` has none. It matters: `others-shut` closes the descriptor, the record keeps its number, and a hash in that copy then closes whatever has the number by now. Shown on `copies.fs` with a maker that had hashed and no set-up word: a file opened in the copy got the number, one hash later it was closed. Both callers of today are right.
Repair: a test that a file's code finds `hsh hsh-kept @` 0, in a first copy and in a helper's, and the two faults. Or make it safe for every caller: keep the process number beside the socket, and forget a socket of another process without closing it.

**W3 (low). The new words of process.fs are tested only through the copy that cleans up after them.** `src/lib/process.fs`. Three faults pass `tests/lib/copies.fs`: `input-none` leaving its second descriptor open, `fds-open` leaving its folder open, and numbers above 9 read as 9. (For the last, `elab_final.py` uses descriptor 60; not run by me.) Repair, in `tests/lib/process.fs`, in a copy of the process: the lowest free number is the same before and after each word, and `fds-open` names a descriptor moved to 60.

**W4 (low). The refusal in `rows-ready` is not run by a test and leaves the store in memory.** `src/cli/kept-run.fs`. With the answer of `kept-keys` ignored, `tests/cli/elab.fs` passes: `moved-module` replaces `sums-end` only. When it is false, `kept-taken` is not called, so the bytes that `kept-fetch` read (up to 64 MB) stay until the end, in every later copy too. Repair: a word `kept-dropped` in kept-store.fs that does `st-left`, called there, and a test with `kept-keys` replaced by one that gives false.

**W5 (low). Whether a file's module is read twice is not asked.** `imported-here?` answering false always passes `tests/cli/elab.fs`: the module is then read a second time from the disk, and the plan is told the same number of names. Repair: in the test that says "the very one that another file imports", also compare `mp-files#`.

**W6 (low). `al-file` in a copy names a closed descriptor.** `set-up` closed it before; now `others-shut` does, and the record still holds the handle. Nothing uses it in a copy today. `copies.fs` itself says that a record that names a descriptor has to be told: `0 al al-file !` in `set-up`.

## Questions of the task

| Question | Answer |
|---|---|
| THROW while a file's code runs | the run ends, and the copy with it (parent-death signal); the branch tests that |
| Ctrl-C, `kill -9` | 15 real runs, five moments (1 to 7 s): Ctrl-C to the group, the first Gforth killed, the newest killed. No process left, the store's bytes the same. A killed copy of the file: status 5, with its signal |
| A child that dies at once, during a long index | reported after the index, status 5 with the signal |
| Fork refused | `copy-made` asks ten times and ends the run, as before; by reading |
| Socket refused, or a hash that does not come | the hash is made in Forth, the socket given up, asked again next time; no descriptor lost; tested by the branch |
| Order, zombies, full pipe | the run waits for its copies alone and takes each; the one gap is W1 |
| No hash socket, Gforth 0.7.3 | same sums from sha256.fs; copies are not made there |
| State | one context record with a teardown; no global |
| K8, by reading | `kept-fetch` takes the three sections into memory with their hashes; `kept-taken` opens nothing |

## Forth style

Eight files, 750 words; 99 % of five lines or fewer, one of six (`planning-ended`, older). Stack comments everywhere, no new global. The splits `file-held` / `held-sound` and `hasher` / `message-open` are good. The style ratchet holds.

## Reuse

Searched for `/proc/self/fd`, `/dev/null`, `nr-dup2`, `AF_ALG` and lists of descriptors in `src/`: `fds-open`, `input-none`, `events-fd?` and `hasher-shut` repeat nothing. Copies are made by `copies.fs` alone. `check-duplicates.py` (194 recorded groups, none new), `check-lib-callers.py`, portability, layers, links: clean.

## What was run

- Ten test files on Gforth 1.0 (span-sha256, copies, process, file-sums, kept, kept-store, elab-kept, elab with elab-runs, region, ahead): all pass. On 0.7.3 span-sha256, copies, process and kept pass; kept-store is excluded there, with its reason.
- Sixteen faults of mine: nine caught, seven not (W2: two, W3: three, W4, W5).
- Real runs on gforth-fast with `--kept`, first and later, on small files over `Init`, and the fifteen stopped ones.
- **Not run by me:** any tier, the Python tests of `elab`, coverage, the branch's own planted faults, and its seconds.

## Answered

By the author, on the branch, in the commit after this report's; no reviewer has seen it. Faults are in `tests/mutants/faults.d/tr-wait.toml`.

- **W1** taken as proposed: `copies-heard` in `copies.fs`, called after each module of `mp-index-all` and each name of `mp-proofs-compared`, through `mp-meanwhile!`. Tests: the double with an index of 5 s, a file that prints 91 KB and a limit of 2 s; the count of calls in `tests/bridge/module-view.fs`. Faults `wait-pipes-unread`, `wait-index-looks-away`, `wait-proofs-look-away`, `wait-look-forgotten`. A real run by hand (gforth-fast 1.0.0; a list of a file that prints 300 KB and one that imports Mathlib, `--max-seconds 4`): the first is stopped at its limit before the repair, accepted after it. It is no test of the suite, as its answer depends on how busy the machine is.
- **W2** taken: a file's code asks for the record of the socket, and the words of a helper are run and asked. Faults `wait-socket-in-copy`, `wait-socket-in-helper`.
- **W3** taken: the three questions in `tests/lib/process.fs`. Faults `wait-input-descriptor-left`, `wait-list-folder-left`, `wait-list-one-digit`.
- **W4** taken: `kept-dropped`, and a run in which `kept-keys` refuses and whose check looks whether the store is still held. Fault `wait-store-held`.
- **W5** taken: the test counts the module files read. Fault `wait-module-read-twice`.
- **W6** taken: `0 al al-file !` in `set-up`, asked by the same file as W2. Fault `wait-results-in-copy`.
