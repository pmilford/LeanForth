# How Lean code reaches files and the process

A file's own code (a macro, an `#eval`, an initializer) can act on the disk, and can learn from it. `bin/leanforth build` takes a module over from an
earlier run only when what its code learned is still so ([ADR 0025](../adr/0025-library-checked-once.md), W9). A way that is missing there makes a module
"accepted" that a build from nothing refuses. Four reviews each found one more such way (2026-12-31); so this table does not come from memory:

    python3 scripts/check-file-words.py

follows the calls from each public word of the runtime (word list `lf-rt`: Lean's C name without `lean_`, `-` for `_`) down to the host's words for files,
processes, the clock and the environment. It fails when such a word has no row here, when a row's word is none any more, and when a test file or a planted fault
that a row names is not there. It is part of `make check-forth-quality` and of `scripts/pre-tier.sh`. `--list` prints the words. A word that Lean has and the runtime
does not is no way: code that calls it does not run.

**The rules** (`noted-here`, `asked-here` in `src/cli/build.fs`, `question-held` in `src/cli/build-record.fs`):

1. **A reading** is recorded with the file's SHA-256, **a question** with its answer. Both are asked again.
2. **An act** that changes the disk is told before it is done (`io-acted`) and recorded as `gone`: no later run believes it, whether it succeeded or failed. The module is made again
   each time, and the act done again, as in a build from nothing. How an act ends hangs on more than its name: on the folder, the rights, the room.
3. **Below `DIR`** a file's code has its imports and nothing else (`dir-answer`), and nothing is recorded: the answer follows from the imports, which are in the record. A handle to any file there is refused.
4. **A refusal of the runtime** (an operation that it does not have; an act on, or a handle to, a file that is closed to the code) gives the module status 2, whatever its code does with the error: no record.
5. Also `gone`: a name that leads through `/proc`, the empty name, a relative name without a list of packages, what is no plain file (a device), and a file that was not there or changed since.

**Known limits**, also in [BUILD.md](../user/BUILD.md#going-on): the environment, the clock, random numbers, the process's number, a file's times and number of links. And one of rule 3: code in which the whole
name of `DIR` is written, or which asks for it, when `DIR` is then moved or copied to another place.

| Words | What code gets | Recorded when it succeeds | Recorded when it fails | Tests | Planted faults |
|---|---|---|---|---|---|
| `io-prim-handle-mk` | a handle; or why there is none | to read: the name and the SHA-256 (`bytes-wanted!`). To write, in any of the four modes: act, `gone` | to read: the name, `gone`. To write: act, `gone` | `tests/rt/io.fs`, `tests/cli/build.fs`, `tests/elab/elab_build.py` (`My`, `rel.txt`) | `final-opened-not-told`, `io-answers-not-asked`, `opened-below-dir`, `opened-changed-unseen`, `io-open-act-untold` |
| `io-prim-handle-read` `io-prim-handle-get-line` `io-prim-handle-is-eof` `io-prim-handle-rewind` | the bytes of a file that is open | nothing more: the sum was taken at the opening, and is `gone` when the file changed before the record was written. Standard input is empty | the same | `tests/rt/io.fs`, `tests/cli/build.fs` (`reads-late`) | `opened-changed-unseen` |
| `io-prim-handle-put-str` `io-prim-handle-write` `io-prim-handle-flush` `io-prim-handle-truncate` | a file written that is open | nothing more: a file opened to be written is an act, told at the opening. Standard output is the module's text | the same | `tests/rt/io.fs`, `tests/elab/elab_build.py` (`Write`) | `io-open-act-untold` |
| `compacted-region-read` | a module file read by its path | nothing: only an import below `DIR` is read, and that follows from the imports (rule 3) | nothing: every other name is refused, wherever it lies and whatever is there | `tests/rt/region.fs`, `tests/cli/build.fs` (`ways-shut?`), `tests/elab/elab_build.py` (`ReadA`, `NotA`, `ReadMid`) | `region-read-unasked`, `region-read-refused-too`, `dir-other-modules-seen` |
| `compacted-region-save` | a module file written by its path | act: `gone`. The module's own parts are held back and are no act of the code's | act: `gone` | `tests/rt/region-write.fs`, `tests/elab/elab_build.py` (`Save`) | `region-save-untold`, `module-save-over-closed` |
| `io-metadata` `io-symlink-metadata` | whether a name is there; file, folder, link; length, times, links | the answer: `folder`, `link`, `other`, `file-N` with the length | the answer: `none`, `error-N` | `tests/rt/io.fs`, `tests/cli/build.fs`, `tests/elab/elab_build.py` (`There`, `Not`) | `io-metadata-untold`, `asks-unnoted`, `asked-not-again`, `asked-link-followed`, `asked-size-unsaid` |
| `io-remove-file` | a file removed | act: `gone` | act: `gone` | `tests/rt/io.fs`, `tests/cli/build.fs` (`gone-says`) | `io-remove-untold`, `asks-act-believed` |
| `io-rename` | a file moved | act: `gone`, both names | act: `gone`, both names | `tests/rt/io.fs`, `tests/elab/elab_build.py` (`Move`) | `io-rename-one-told`, `asks-act-believed` |
| `chmod` | a file's rights changed | act: `gone` | act: `gone` | `tests/rt/io.fs` | `io-rights-untold`, `asks-act-believed` |
| `io-app-path` `io-create-dir` `io-create-tempdir` `io-create-tempfile` `io-current-dir` `io-hard-link` `io-process-child-kill` `io-process-child-take-stdin` `io-process-child-try-wait` `io-process-child-wait` `io-process-get-current-dir` `io-process-set-current-dir` `io-process-spawn` `io-read-dir` `io-realpath` `io-remove-dir` | Lean's error "unsupported operation" | never | no record: status 2 (rule 4) | `tests/rt/io.fs`, `tests/elab/elab_build.py` (`List`) | `gaps-refusal-not-noted`, `gaps-one-bit-for-all` |
| `io-getenv` | a variable of the environment | nothing: known limit | nothing: known limit | `tests/rt/io.fs` | none: nothing is recorded, and BUILD.md says so |
| `get-current-time` `io-mono-ms-now` `io-mono-nanos-now` `profileit` | the clock (`profileit`: a time in a message) | nothing: known limit | cannot fail | `tests/rt/io.fs` | `rt-clock-backwards`, `trkg-mono-by-the-wall-clock` |
| `io-get-random-bytes` `io-process-get-pid` `io-get-tid` | random bytes; the process's number | nothing: known limit | nothing: known limit | `tests/rt/io.fs` | none: nothing is recorded, and BUILD.md says so |
| `io-exit` `io-force-exit` `option-get-or-block` | the process ends | the file's status, which is in the record | the same | `tests/rt/exit.fs`, `tests/rt/io.fs` (`io-force-exit`), `tests/rt/sync.fs` (`option-get-or-block`) | `tr6a2-exit-hook-kept` |
| `io-basemutex-lock` `io-basemutex-unlock` `io-baserecmutex-lock` `io-baserecmutex-unlock` `dbg-sleep` `io-basesharedmutex-read` `io-basesharedmutex-write` `io-condvar-wait` `io-get-task-state` `io-wait` `io-wait-any` `io-map-task` `io-bind-task` `task-get` `task-get-own` `task-map` `task-bind` | a wait for another task; the clock only says how long to sleep | nothing: no file and no other process is asked | nothing | `tests/rt/tasks.fs`, `tests/rt/sync.fs`, `tests/rt/io.fs` (`dbg-sleep`) | none: the rule has nothing to say here |
| `add-decl` `add-decl-without-checking` `elab-add-decl` `elab-add-decl-without-checking` `kernel-check` `kernel-is-def-eq` `kernel-whnf` | an answer of the kernel | nothing: what the kernel's session reads (kept proofs, what the system says of this process) is under names that the code cannot give | the same | `tests/bridge/add-decl.fs`, `tests/bridge/ask.fs` (the three of `kernel-`) | none: no name of the code's |
| `ahead-left` `ahead-read` `ahead-ready` `ahead-refused` `region-from` `io-flush-all` `io-error` `decode-io-error` `finalize-task-manager` `tasks-done` | nothing: not Lean's; the program itself calls them (`system` is the text of an error's number) | nothing | nothing | `tests/bridge/load-ahead.fs`, `tests/rt/io.fs` | none: no code of a file reaches them |

The locks of a handle (`io-prim-handle-lock`, `io-prim-handle-try-lock`) always succeed and ask nobody, so they tell nothing of another process.
