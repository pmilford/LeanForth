# bin/leanforth warm: one attempt after the other, the imports loaded once

`warm` is for trying a proof again and again, by hand or by an AI tool. It loads LeanForth and the imports of one
Lean file, the *start file*, and then waits. Each attempt is a Lean file or a [LeanForth text](#leanforth-texts), with the same imports. It is elaborated by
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
{"format":"leanforth-warm","version":"0.1","seeds":"known","status":"ready","start":"Start.lean","attempts":0,...}
{"format":"leanforth-warm","version":"0.1","seeds":"known","status":"accepted","code":0,"file":"Try.lean","textSha256":"...",
 "restsOn":{...},"report":[{"declaration":"t","verdict":"accepted","proved":true,"axioms":[...]},...],"messages":[],"ms":{...}}
```

By hand, start it without the `printf` and type a file's name whenever you have changed it. Ctrl-D ends it, and so does Ctrl-C at any time.

## Example in Python, as an AI tool would use it

```python
import json, os, secrets, socket, subprocess

LEAN_PATHS = os.environ["LEAN_PATHS"]   # as in the shell example, with its Start.lean
proofs = ["theorem t (a b : Nat) (h : a < b) : a < b + 1 := by exact h",        # wrong
          "theorem t (a b : Nat) (h : a < b) : a < b + 1 := by linarith"]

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

def judged(got, name):                 # what the kernel judged under that name; {} when it refused
    return next((line.get("checked", {}) for line in got.get("report", []) if line.get("declaration") == name), {})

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

`bin/leanforth warm [--lean-path DIR]... [--seeds DIR | --own-seeds DIR] [-D NAME=VALUE]... [--strict-axioms] [--package NAME] [--max-seconds N] [--max-memory MB] [--jobs N] [--loaders N] [--no-machine-code] START.lean`

- `--max-seconds N` (60 when not given) and `--max-memory MB` (4096): the most that one attempt may take. A request can ask for less. The
  time is that by the clock and that of the processor, whichever ends first; the check gets what the elaboration left, a second at least. The memory is what a
  process of the attempt takes beside what it shares with the waiting one.
- `--jobs N` (1 when not given): the check of an attempt on N processors ([ELAB.md](ELAB.md#on-several-processors)). With 2 or more, the run of the text alone that an attempt with `after` needs begins
  beside the quick one ([below](#going-on-from-an-earlier-attempt)). Give it when a processor is free most of the time.
- `--loaders N`: N threads read the module files behind the start file's imports, once, at the start ([ELAB.md](ELAB.md#reading-the-module-files)).
- `--no-machine-code`: everything runs as Forth, as with [`elab`](ELAB.md#usage): slower, the same answers. Without it `report` says `"machineCode":true`, on `gforth-fast` and x86-64.
- The others are [`elab`'s](ELAB.md#usage). `--final`, `--trust-imports`, `--no-kept`, `--compare`, `-o`, `--times` and the options of a list are refused.

## Requests

A request is one line of at most 4 MiB. A line that begins with `{` is a JSON object; any other line is the name of a file, a Lean file or, when it ends in `.lf`, a LeanForth text.

| Member | Meaning |
|---|---|
| `text` | the whole text of the attempt, header included; messages and names are made as for the start file, whose ending also says what it is: behind `Start.lf` it is LeanForth text |
| `file` | or the name of a plain file, read once when the request comes. One whose name ends in `.lf` is a [LeanForth text](#leanforth-texts). The name is not looked at otherwise: `elab` and Lean refuse a file `nul.lean`, `warm` does not |
| `id` | a text of 1 to 200 bytes that the answer repeats; one that was used before is refused |
| `keep` | `true`: later attempts may go on from this one; it needs an `id` then. When it is not given: yes with `after`, else no |
| `after` | the `id` of an earlier attempt that was kept: Lean goes on from there ([below](#going-on-from-an-earlier-attempt)) |
| `quick` | `true`, with `after`: answer from the quick run also when it met no error ([below](#going-on-from-an-earlier-attempt)) |
| `seconds`, `memoryMB` | limits for this attempt, at most those of the command line |
| `op` | `try` (when not given), `status` (answered by a line `ready`) or `end` |

Requests are answered one after the other, in their order.

### Going on from an earlier attempt

With `after`, only what follows the first change is elaborated again, as in an editor: earlier commands of the text keep what they came to, and
inside a `by` block Lean goes on after the last step that is unchanged. The text is still given whole.

**It makes failures quick, not successes.** Most attempts at a proof fail, and an error is answered at once. When the quick run met no error, the same text is run
again by itself, from the start file, and the answer is that of this second run. So `accepted` always means that the text alone was accepted.

**With `--jobs 2` the second run does not wait for the first.** Both begin together; an error in the quick run is answered at once and ends the other. An accepted attempt then takes about as long as without `after`,
and an error comes as early as before. It costs a second processor while both run, and the second run's memory. The answers are the same but for `ms`, also for a text that prints a lot. One thing to know: a text that writes a file
on the disk and reads it can meet its other run there, as it could meet two `lean` processes.

```text
> {"id":"1","text":"import Mathlib\ntheorem t ... := by\n  have h : ... := by simp\n  linarith","keep":true}
> {"id":"2","text":"import Mathlib\ntheorem t ... := by\n  have h : ... := by simp\n  nlinarith [h]","after":"1"}
```

- The answer says what was done: `"after":"1"` when Lean went on from attempt 1; `"judged":"after"` when that quick run is the answer, `"judged":"alone"` when it is a run
  of the text alone; `"kept":true` when a later one can go on from this one. Also one that Lean rejected is kept: go on from it.
- **Why twice?** What the earlier attempt's *code* did outside Lean's environment is still there: a global reference it set, a task it left running, a table it changed. A text can then mean something else than
  it means alone. (Lean's own server keeps such things from one edit to the next too: there you see it when you open the file anew.) If Lean finds an error only in the run alone, a `note` says so.
- **An error that is `judged` `after` can come from such a leftover too.** It is rare: an attempt has to change such a thing first. If you do not believe an error, ask again without `after`.
- With `"quick":true` you get the answer of the quick run also when it met no error, with the kernel's check. It is called `accepted-after`, never `accepted`, and its `code` is 2. Ask without `quick` before you rely on it.
- The run alone has the attempt's whole time again, or, begun beside the quick one, the same time. `ms` has both: `after` is the quick run; `cpu` is of both, but does not count a run that was ended because the other met an error. An attempt that hangs is given up some seconds after its time, 4 and 1.5 more for each step of the chain.
- If the attempt named is gone or was not kept, this one begins at the start file, and its answer has no `after`. The chain that was there is given up then: name an attempt whose answer said `"kept":true`.
- What is kept is one chain: attempt 2 goes on from 1, 3 from 2. An attempt that goes on from 1 *again* and is kept takes the place of 2, and 2 and 3 are gone; with `"keep":false` it takes
  nobody's place, so try many endings of one beginning that way. A chain has at most eight; the next begins at the start file.
- Not kept (`"kept":false`): an attempt that was stopped, one of which the kernel refused something, one that asked for something that LeanForth does not support, and one that sets `internal.cmdlineSnapshots`. One with another header (`other-imports`) is not kept either.
- Each one that is kept holds memory until it is gone ([how much](#measurements)). An attempt can have no more memory than the one that it goes on from had left.

### LeanForth texts

An attempt can be a [LeanForth text](LF_TEXT.md): a `file` whose name ends in `.lf`, behind any start file with the same imports, or a `text` behind a start file `.lf`. It is read by the reader
of `elab FILE.lf`, and the answer is that of `elab --kept FILE.lf`: what `elab` refuses, such as a character that does not show, is `rejected`, and `accepted` says that the kernel accepted each
theorem and definition of the text. As with a Lean file it is no final run, and with `sorry` or an axiom of your own it is `not-proved`, with code 0 unless `--strict-axioms` is given: for the last word on a
finished text run [`bin/leanforth check FILE.lf`](COMMAND_LINE.md#checking-leanforth-text).

A LeanForth text is always judged by itself, from the start file. `after` is not refused: all of the text is run, which takes the time of the whole text, and the answer has `notAfter`, a sentence that says so, in place of `after`. With `keep` it says `"kept":false`: nothing goes on from it, and the chain that was there is
given up, unless the request says `"keep":false`. (Until 2027-01-01 `warm` went on here, and behind a start file `.lf`, or in such a chain, it accepted texts that `elab` refuses, and refused right ones.)

## Answers

Every answer is one line; the [schema](../../schemas/warm-0.1.schema.json) describes them all.

| `status` | `code` | Meaning |
|---|---|---|
| `ready` | | the first line, when attempts can begin; also the answer to `status` |
| `accepted` | 0 | Lean reported no error, and every declaration is accepted and proved |
| `accepted-own-seeds`, `accepted-other-seeds` | 0; 6 | the same, but Lean's own code, which reads the text, is not the one that this LeanForth was made for: from `--own-seeds DIR`, or from a folder that nobody called his own ([other seeds](ELAB.md#other-seeds)). What was accepted may be another statement than the one in the text. |
| `accepted-after` | 2 | only with `quick`: accepted in a run that went on from an earlier attempt; whether the text alone is, is not known |
| `not-proved` | 0, or 6 with `--strict-axioms`; 2 when `judged` `after` | accepted, but something rests on `sorry` or on an axiom that is not one of Lean's three |
| `rejected` | 1 | Lean reported an error, or the kernel refused a declaration |
| `undecided` | 2 | something that LeanForth does not support; try `elab`, and [see what is missing](ELAB.md) |
| `limit` | 3 | a limit of time, or of memory where the system ended the process. When it comes again for each text, the proofs of the imports may need more time than an attempt has: a check that is stopped keeps nothing. Give `warm` a larger `--max-seconds` and the request more `seconds`, or run `elab --kept FILE` once and start `warm` again |
| `malformed`, `fault` | 4, 5 | as for `elab`; no verdict. `fault` too when Lean's code found no memory within `memoryMB`: `printed` has `INTERNAL PANIC: out of memory` then |
| `other-imports` | 4 | the header is not the start file's, the same words at the same places: nothing was tried |
| `line-refused` | 4 | the request cannot be read, for the `reason` given: nothing was tried |
| `imports-changed` | 3 | a module file on the disk is no longer the one that was read: start `warm` again. The command ends |
| `start-failed` | as `elab`'s | the start file's own report, when its header or an import is wrong. The command ends |
| `stopped` | as `elab`'s | the command ends, for the `reason` given |
| `ending` | | the answer to `end` |

**Read `status`, and take only `accepted` for a success, with `declarations` not 0.** No other word that begins with `accepted` is one: compare the whole word. Every answer has `seeds` too (`known`, `own`, `other`), and `accepted` comes with `known` alone. `declarations` is how many declarations and examples of the text the kernel accepted. A text that has none, such as an empty one, is `accepted`, as Lean accepts it: `declarations` is 0 then, and a `note` says that nothing is proved. `code` is what `elab --kept FILE` ends with, and 0 also for a proof with `sorry` in it.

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
(`/proc/PID/fd` on Linux) and write a line that looks like an answer, or a request in your name. This was tried, and it works. The same holds for a script of yours that starts `warm` and stays beside it with the pipe open (let it end with `exec`). No program that writes into a pipe can prevent that. So:

- give every request an `id` that cannot be guessed, take only a line with that `id`, and send the next request when the answer is there, as the Python example does; or
- use a pair of sockets (`socket.socketpair()`), which cannot be opened that way. **Do this if you can;** the Python example does both.

Both help against a text that tries to be taken for right, not against one that sets out to harm you: that one can change your files. For a text that you do not trust use a
separate account or a container.

## What it does not do

- **It is slower than Lean's own server** ([measurements](#measurements)): it answers with a check by another kernel in a clean process, and its compiled Lean code is slower than Lean's.
- One set of imports for each `warm`; one attempt at a time. For several at once start several.
- A start file with a `module` header is refused (status 2).
- When a module file changes on the disk, it does not load again by itself.
- When you close your side during an attempt, it ends when that attempt has ended, at its time limit at the latest.

## Measurements

Seconds by the clock, from the request to the answer, one attempt at a time, on one machine with 10 processors on
2026-12-29. Other programs kept 3 to 5 of the processors busy while Lean was measured, and 5 to 8 while `warm` was. gforth-fast 1.0.0; the proofs of the imports
were kept from an earlier attempt. Medians of 2 to 4 attempts, each with another text. Three files with one theorem each: a small proof,
once with `import Mathlib.Tactic.Linarith` and once with `import Mathlib`, and a dear one with `import Mathlib` whose
tactics take Lean itself about 1.3 s.

| | small proof, narrow import | small proof, `import Mathlib` | dear proof, `import Mathlib` |
|---|---|---|---|
| **an attempt by itself**, accepted | 3.5 s | 5.3 s | 13.1 s |
| ... wrong | 2.5 s | 3.7 s | 6.4 s |
| **with `after`**: wrong, near the end | **0.6 s** | **1.1 s** | **0.9 s** |
| ... accepted, the last line changed (the quick run and then the text alone) | 4.4 s | 6.1 s | 15.5 s |
| ... the same with `quick`: `accepted-after` | 1.6 s | 2.6 s | 5.4 s |
| ... with `quick`, the first line changed, so the whole proof again | 1.8 s | 2.8 s | 8.6 s |
| a new process of Lean 4.35.0 (the small proofs: right or wrong) | 1.3 s | 4.5 s | 8.8 s |
| Lean's server, a change near the end | 0.2 s | 0.2 s | 0.25 to 0.4 s |
| Lean's server, the first line changed | 0.2 s | 0.2 s | 1.3 to 1.5 s |

- `after` pays when most attempts fail: a wrong one takes about a quarter of the time, or less, and an accepted one 0.8 to 2.4 s more than it takes by itself.
- Lean's server is the fastest by far: its 0.2 s is a wait built into it, so its own work is less than that.
- They do not do the same work. The server and `lean` check with the kernel in the process that ran the text's code; `warm`
  has a clean process judge each accepted attempt and says in the answer what it rests on.
- `warm` was ready after 9 s (narrow) and 27 to 29 s (all of Mathlib); Lean's server answered first after 2.0 s and 5.4 s.
  The first attempt when no proof of the imports is kept yet took 10, 16 and 42 s.
- `leanforth elab --kept`, a later run, measured earlier the same day: 13 s and 33 s.

**Later attempts are quicker than the first** (since 2026-12-31). What an attempt needed for the first time, Lean's functions compiled and constants of the imports looked at,
the waiting process has ready for the next ones; `ms.elaborate` shows it. It makes them ready after the answer, for about a second at most. With `import Lean` and `omega` the elaboration took 0.24 s in place of 0.66 to 0.9,
with `import Mathlib` and `ring` 0.6 to 0.9 s in place of 1.1 to 1.2 (a busy machine). An attempt that others go on from (`keep`) does not teach. When a text makes an environment of its own with another constant under the name of one that is ready, it is run again by a new process that has nothing ready: that answer takes as long as the start and the first attempt together, and from then on only functions are made ready. This happens at most once in a run. Nothing of a verdict rests on it: the check is made by another process.

**With [machine code](../design/MACHINE_CODE.md)**, which came after that table (the checker still ran as Forth then; it is machine code too since, and `--no-machine-code` runs all as Forth), against `--no-machine-code`, taken in turns on the same day
with all 10 processors busy (load 11 to 13), medians of 10 attempts each, 6 accepted and 4 wrong, seconds by the clock (processor time): small import 3.9 (3.4)
against 5.0 (4.4), ready after 10.5 against 12.8; `import Mathlib` 6.0 (5.1) against 7.2 (6.3), ready after 31 against 37. So 19 to 23 % less processor time, and the same answers.
`machineCodeRefused` in an answer's `report` counts the functions of Lean that ran as Forth for it: in the attempt and its check, while the header was made, and with
`"judged":"after"` in the attempts that it went on from.

**With Lean's functions and the checker as machine code, and `--jobs 2`** (2026-12-30, gforth-fast 1.0.2, load 5 to 7 on 10 processors, one attempt at a time, the
proofs of the imports kept from an earlier attempt, none taken on trust). The two small proofs of the table above; medians of 8 attempts (4 for `--no-machine-code`), taken in turns; seconds by the clock. The runs:
`.claude/work/speed/warm-table/k.sh`, its output `out-k-N.txt` (narrow) and `out-k-M.txt` (Mathlib) beside it. The gain
over that table is that of the machine code, of Gforth 1.0.2 and of a less busy machine together; the last column tells the first of these.

| | narrow, `--jobs 1` | narrow, `--jobs 2` | Mathlib, `--jobs 1` | Mathlib, `--jobs 2` | Mathlib, `--no-machine-code` |
|---|---|---|---|---|---|
| by itself, accepted | 2.0 | 2.0 | 2.7 | 2.8 | 5.2 |
| ... wrong | 1.5 | 1.4 | 2.0 | 1.8 | 4.0 |
| with `after`, accepted | 2.2 | 2.05 | 3.2 | 2.8 | 6.05 |
| ... wrong | 0.4 | 0.45 | 0.7 | 0.7 | 1.1 |

So with `--jobs 2` an accepted attempt with `after` takes as long as one by itself. `warm` was ready after 20 s with `import Mathlib` (26 s with `--no-machine-code`).
At its highest, an accepted attempt with `after` left the machine 0.2 to 0.5 GB less memory with `--jobs 2` than with `--jobs 1`; that is read from the system's total while other programs ran, so it is rough.

Memory: with `import Mathlib`, the machine had about 9 GB less to give while `warm` waited. Four attempts kept with
`"keep":true` took 0.1 to 0.2 GB each more. This is read from the system's total while other programs ran, so it is rough.
