# bin/leanforth warm: one attempt after the other, the imports loaded once

`warm` is for trying a proof again and again, by hand or by an AI tool. It loads LeanForth and the imports of one
Lean file, the *start file*, and then waits. Each attempt is a Lean file, or its text, with the same imports. It is elaborated by
Lean's own code from the point where the imports are loaded, checked by LeanForth's kernel, and answered with one line of JSON.

**The answer is that of [`elab --kept`](ELAB.md#kept-proofs):** the same verdicts, axioms and status codes. It is not a final run: proofs
of the *imports* that were checked earlier are believed. When a proof is ready, run [`bin/leanforth elab --final FILE`](ELAB.md#the-final-run) on it once.

`warm` runs on Linux and WSL (x86-64), and needs what `elab` needs: the seeds and Lean's module files.

## Example in the shell

`LEAN_PATHS` names the folders with Lean's module files, Lean's own (`$(lean --print-prefix)/lib/lean`) and those of Mathlib and each of its packages, with `:` between them;
`LEANFORTH_SEEDS` in the environment, or `--seeds DIR`, names the seeds. `Start.lean` has the imports, and nothing else of it is used. `Try.lean` begins with the same imports.

```sh
printf 'import Mathlib.Tactic.Linarith\n' > Start.lean
printf 'import Mathlib.Tactic.Linarith\n\ntheorem t (a b : Nat) (h : a < b) : a < b + 1 := by linarith\n' > Try.lean
printf 'Try.lean\n' | bin/leanforth warm --lean-path "$LEAN_PATHS" Start.lean
```

It writes two lines, the second when `Try.lean` is judged (shortened here; each is one line):

```text
{"format":"leanforth-warm","version":"0.1","status":"ready","start":"Start.lean","attempts":0,...}
{"format":"leanforth-warm","version":"0.1","status":"accepted","code":0,"file":"Try.lean","textSha256":"...",
 "restsOn":{...},"report":[{"declaration":"t","verdict":"accepted","proved":true,"axioms":[...]},...],"messages":[],"ms":{...}}
```

By hand, start it without the `printf` and type a file's name whenever you have changed it. Ctrl-D ends it, and so does Ctrl-C at any time.

## Example in Python, as an AI tool would use it

```python
import json, secrets, socket, subprocess

ours, theirs = socket.socketpair()     # not a pipe: see "Is this line really the answer?"
warm = subprocess.Popen(["bin/leanforth", "warm", "--lean-path", LEAN_PATHS, "Start.lean"], stdin=theirs, stdout=theirs)
theirs.close()
way = ours.makefile("rw", encoding="utf-8")

def answer(number=None):
    line = way.readline()
    if not line:
        raise RuntimeError(f"warm has ended, status {warm.wait()}")
    got = json.loads(line)
    if got.get("id") != number:
        raise RuntimeError("this line is no answer to the request")
    return got

def attempt(proof):
    number = secrets.token_hex(16)     # no attempt can guess it
    text = "import Mathlib.Tactic.Linarith\n\n" + proof
    way.write(json.dumps({"id": number, "text": text, "seconds": 30}) + "\n")
    way.flush()
    return answer(number)              # before the next request is sent

def judged(got, name):                 # what the kernel judged under that name
    return next((line["checked"] for line in got.get("report", []) if line.get("declaration") == name), {})

assert answer()["status"] == "ready"
# The statement that is wanted, asked for once with no proof: this text is yours, not an attempt's.
wanted = judged(attempt("theorem t (a b : Nat) (h : a < b) : a < b + 1 := by sorry"), "t")
assert wanted["ofThisFile"] == []
for proof in proofs:
    got = attempt(proof)
    if got["status"] == "accepted" and judged(got, "t").get("statementSha256") == wanted["statementSha256"]:
        break
    # What Lean says, with line and column; the next proof can be made from it.
    print(got["status"], judged(got, "t").get("statement"), got.get("reason", ""))
    print([(m["line"], m["text"]) for m in got.get("messages", []) if m["severity"] == "error"])
ours.shutdown(socket.SHUT_WR)          # the end of the input
warm.wait()
```

**Before you believe an `accepted`, compare the statement, not only the name.** Code in an attempt can change what its own text means: three lines
of `elab_rules` make `theorem t : <anything>` declare `t : True`, which is then rightly accepted. `checked` shows what the kernel judged:

| In `checked` | Meaning |
|---|---|
| `statementSha256` | compare this. It is the same for the same statement and another one for every other statement; names of variables and whether they are implicit do not count |
| `statement` | the statement for you to read, as Lean prints a term without notations, with each variable named `x`, `x_1` ... Do not compare it: two different statements can look the same (`"a"` and `"a\x00b"` do). Left out when it is very long |
| `ofThisFile` | constants in the statement that the attempt declares itself. What they mean is the attempt's word, so with yours the list should be empty: put definitions that a statement needs into a module that the start file imports |
| `valueSha256` | the same as `statementSha256`, for the value of a definition |

It is written by the process that checked, from the kernel's own memory, and costs some milliseconds for each declaration. Then run `elab --final`.

## Usage

`bin/leanforth warm [--lean-path DIR]... [--seeds DIR] [-D NAME=VALUE]... [--strict-axioms] [--package NAME] [--max-seconds N] [--max-memory MB] [--jobs N] [--no-machine-code] START.lean`

- `--max-seconds N` (60 when not given) and `--max-memory MB` (4096): the most that one attempt may take. A request can ask for less. The
  time is that by the clock and that of the processor, whichever ends first; the check gets what the elaboration left, a second at least. The memory is what a
  process of the attempt takes beside what it shares with the waiting one.
- `--jobs N`: the check of an attempt on N processors ([ELAB.md](ELAB.md#on-several-processors)).
- `--no-machine-code`: everything runs as Forth, as with [`elab`](ELAB.md#usage): slower, the same answers. Without it `report` says `"machineCode":true`, on `gforth-fast` and x86-64.
- The others are [`elab`'s](ELAB.md#usage). `--final`, `--trust-imports`, `--no-kept`, `--compare`, `-o`, `--times` and the options of a list are refused.

## Requests

A request is one line of at most 4 MiB. A line that begins with `{` is a JSON object; any other line is the name of a Lean file.

| Member | Meaning |
|---|---|
| `text` | the whole text of the attempt, header included; messages and names are made as for the start file |
| `file` | or the name of a plain file, read once when the request comes. Its name is not looked at otherwise: `elab` and Lean refuse a file `nul.lean`, `warm` does not |
| `id` | a text of 1 to 200 bytes that the answer repeats; one that was used before is refused |
| `seconds`, `memoryMB` | limits for this attempt, at most those of the command line |
| `op` | `try` (when not given), `status` (answered by a line `ready`) or `end` |

Requests are answered one after the other, in their order. `after`, to go on from an earlier attempt, is refused for now.

## Answers

Every answer is one line; the [schema](../../schemas/warm-0.1.schema.json) describes them all.

| `status` | `code` | Meaning |
|---|---|---|
| `ready` | | the first line, when attempts can begin; also the answer to `status` |
| `accepted` | 0 | Lean reported no error, and every declaration is accepted and proved |
| `not-proved` | 0, or 6 with `--strict-axioms` | accepted, but something rests on `sorry` or on an axiom that is not one of Lean's three |
| `rejected` | 1 | Lean reported an error, or the kernel refused a declaration |
| `undecided` | 2 | something that LeanForth does not support; try `elab`, and [see what is missing](ELAB.md) |
| `limit` | 3 | a limit of time, or of memory where the system ended the process |
| `malformed`, `fault` | 4, 5 | as for `elab`; no verdict. `fault` too when Lean's code found no memory within `memoryMB`: `printed` has `INTERNAL PANIC: out of memory` then |
| `other-imports` | 4 | the header is not the start file's, the same words at the same places: nothing was tried |
| `line-refused` | 4 | the request cannot be read, for the `reason` given: nothing was tried |
| `imports-changed` | 3 | a module file on the disk is no longer the one that was read: start `warm` again. The command ends |
| `start-failed` | as `elab`'s | the start file's own report, when its header or an import is wrong. The command ends |
| `stopped` | as `elab`'s | the command ends, for the `reason` given |
| `ending` | | the answer to `end` |

**Read `status`, and take only `accepted` for a success.** `code` is what `elab --kept FILE` ends with, and 0 also for a proof with `sorry` in it.

An answer to an attempt has, beside these, `file`, `textSha256` (of the text that was tried), `report` (the lines of [`elab --json`](ELAB.md)),
`messages` (Lean's, with `severity`, `line` from 1, `column` from 0, `text`), `printed` (what else the attempt printed) and `ms` (milliseconds: by the clock for the
elaboration, the check and all; `cpu` is processor time).

The command's own exit status is 0 when its input ended or `end` was asked for, 130 after Ctrl-C, and else why it ended, by `elab`'s
numbers; the verdict on an attempt is in its answer only.

## What the answer rests on

`restsOn` says it in each answer:

- `declarations`: what the attempt declares was checked by a process that ran none of the attempt's code. So a file cannot talk its way to an `accepted`.
- `listOfDeclarations`: *which* declarations those are is the word of the process that ran the attempt. Code in the attempt can leave one out or
  declare another statement under the name you expect. `report` names each one with its axioms, and its `checked` has the statement that the kernel judged:
  [compare that](#example-in-python-as-an-ai-tool-would-use-it).
- `importedChecked` and `importedKept`: the constants of the imports that were checked for this attempt, and the theorems whose proof was
  checked earlier (`keptFrom` and `keptTo` are the oldest and the newest day). `importedTrusted` is always 0.
- `messages` and `printed` are the attempt's own word. Its code can write there what it likes; the verdict does not depend on them.

An attempt that crashes, loops or writes over its own memory costs only its own answer. One that writes over a *module file* on the disk ends the command: that and earlier answers are right, since the files were
read before any attempt, but the next request finds the file changed (`imports-changed`). And a later run of `elab` or Lean reads the changed file. If you run attempts that you do not trust, use module
files that your user cannot write, or a copy of them.

### Is this line really the answer?

An attempt gets none of the ways between you and `warm`: only the clean process holds them, and the attempt is not told the request's `id`. But its code **runs as you**,
with your files and rights, as with Lean itself. `warm`'s own processes are closed to it: `/proc/PID/fd`, `/proc/PID/mem` and `/proc/PID/environ` of each are refused to other
processes of yours, on every Linux, whatever `ptrace_scope` says. (A run that cannot be closed so ends with status 2 before the first attempt.) Yours is not. If your side of the way is a pipe, code of the attempt can open that pipe again through *your* process
(`/proc/PID/fd` on Linux) and write a line that looks like an answer, or a request in your name. This was tried, and it works. No program that writes into a pipe can prevent that. So:

- give every request an `id` that cannot be guessed, take only a line with that `id`, and send the next request when the answer is there, as the Python example does; or
- use a pair of sockets (`socket.socketpair()`), which cannot be opened that way. **Do this if you can;** the Python example does both.

Both help against a text that tries to be taken for right, not against one that sets out to harm you: that one can change your files. For a text that you do not trust use a
separate account or a container.

## What it does not do

- **It is slower than Lean's own server** ([measurements](#measurements)): it answers with a check by another kernel in a clean process, and its compiled Lean code is slower than Lean's.
- One set of imports for each `warm`; one attempt at a time. For several at once start several.
- A start file with a `module` header is refused (status 2).
- An attempt begins after the imports, not at the line that you changed: going on inside a file is the next step
  ([ADR 0035](../adr/0035-warm.md)).
- When a module file changes on the disk, it does not load again by itself.
- When you close your side during an attempt, it ends when that attempt has ended, at its time limit at the latest.

## Measurements

Seconds by the clock, from the request to the answer, one attempt at a time, on one machine with 10 processors on
2026-12-29. Other programs kept 5 to 6 of the processors busy throughout. gforth-fast 1.0.0. Medians of 4 attempts
(`warm`), 5 (`lean`) and 3 (`elab --kept`). Two small files, one with `import Mathlib.Tactic.Linarith` and one with
`import Mathlib`; "wrong" is the same file with a proof that fails.

| | `import Mathlib.Tactic.Linarith` | `import Mathlib` |
|---|---|---|
| `leanforth warm`, an attempt that is accepted | **3.5 s** (Lean's own code 2.4, check 1.1) | **4.9 s** (3.4 and 1.5) |
| `leanforth warm`, a wrong attempt | 2.3 s | 3.4 s |
| `leanforth warm`, first attempt when no proof of the imports is kept yet | 11 s | 16 s |
| `leanforth warm`, from its start until it is ready | 10 s | 28 and 37 s |
| `leanforth elab --kept`, a later run | 13.0 s | 33 s |
| a new process of Lean 4.35.0 | 1.1 s | 4.4 s |

So an attempt costs a quarter of `elab --kept` with the small import and a seventh with all of Mathlib. A new process
of Lean is still faster: three times with the small import, about a tenth with all of Mathlib. Lean's server, which
also keeps the imports in memory, was not measured on this day.

**With [machine code](../design/MACHINE_CODE.md)**, which came after that table (the checker still ran as Forth), against `--no-machine-code`, taken in turns on the same day
with all 10 processors busy (load 11 to 13), medians of 10 attempts each, 6 accepted and 4 wrong, seconds by the clock (processor time): small import 3.9 (3.4)
against 5.0 (4.4), ready after 10.5 against 12.8; `import Mathlib` 6.0 (5.1) against 7.2 (6.3), ready after 31 against 37. So 19 to 23 % less processor time, and the same answers.

Memory: with `import Mathlib`, the machine had about 7 GB less to give while `warm` waited, and about 9 GB less during
an attempt. This is read from the system's total while other programs ran, so it is rough.
