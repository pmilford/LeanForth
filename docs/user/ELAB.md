# bin/leanforth elab: a Lean file, checked by LeanForth's kernel

`elab` reads a Lean file, elaborates it with Lean 4.35.0's own front end (compiled Lean code run as
Forth words, [RUN.md](RUN.md)) and gives every declaration to LeanForth's kernel. Before a declaration
is checked, every imported constant it rests on is checked too, in the same run. Lean's code finds the
proof and is not trusted; LeanForth's kernel decides. **Not supported yet**: a
recursive `def`, `#eval`, `inductive` and `structure`, `mutual`, notation and macros the file defines and
uses, and a file with a `module` header; such a file ends with status 2. A file works only when all its
declarations are accepted (status 0) and none is marked NOT PROVED (which keeps status 0, as in Lean, unless
`--strict-axioms` is given); with one refused, the file as a whole is not checked, whatever the
lines for the others say.

## Example

The double of a number is twice the number:

- mathematics: for every natural number n, n + n = 2n;
- Lean, the file `double.lean`:

  ```lean
  def double (n : Nat) : Nat := n + n
  theorem double_eq (n : Nat) : double n = 2 * n := by unfold double; omega
  ```

- LeanForth's route: Lean's `omega`, running as Forth words, builds a proof term. The 1,433 imported
  constants the term rests on (`Nat`, `Nat.add`, `omega`'s lemmas, ...) are checked one by one, then
  the theorem.

```
$ bin/leanforth elab --seeds SEEDS --lean-path "$(lean --print-prefix)/lib/lean" double.lean

---- LeanForth's report ----
double: accepted; axioms: none; uses 28 imported constants, all checked in this run
double_eq: accepted; axioms: propext, Quot.sound; uses 1433 imported constants, all checked in this run
accepted: 2 declarations and 1 more the elaborator made for them; refused: 0
imported constants: 1434 reached and checked in this run; the other 64538 were not reached and not checked
```

A wrong statement (`3 * n`) is not accepted: Lean's messages are printed and the status is 1.

Lean's own messages come first and may hold any text the file asks for. The report is what follows the last
line `---- LeanForth's report ----`; a control character in a name is printed escaped there (`\n`), so no name can
start a line of its own. A tool should read `--json`, which has no such line.

## Usage

- `--seeds DIR`: the folder of `init.seed`, `std.seed` and `lean.seed`
  ([SEED.md](../development/SEED.md)); without it, the environment variable `LEANFORTH_SEEDS`.
- `--lean-path DIR`: where imports are found; `A:B` or the option again gives several folders, searched in
  that order, before `LEAN_PATH`. There is no default.
- `--strict-axioms`: as for `check`, status 6 instead of Lean's 0 when something accepted is NOT PROVED.
- `--json`: Lean's messages as `lean --json` prints them, then one JSON object a declaration and a
  last one with the counts and the status
  ([schema](../../schemas/elab-report-0.1.schema.json)).

## What each kind of line gives (2026-12-21)

| Line | Result |
|---|---|
| `theorem`, `def`, `abbrev`, `opaque`, `example`, `instance` | checked: accepted, or `rejected` with the rule broken |
| `axiom`, and anything that uses one or `sorry` | `accepted; NOT PROVED: depends on ...`; status 0 as Lean and `check`, 6 with `--strict-axioms` |
| a recursive `def`, `#eval` | not supported yet: Lean adds an `unsafe` helper, which LeanForth refuses; status 2 |
| `inductive`, `structure`, `mutual` | not supported yet, status 2 |
| `notation`, `macro`, `elab`, `native_decide` | not supported yet when used: they need Lean code run that the seeds do not hold; status 2 |
| a file with a `module` header | not supported yet, status 2 |

A declaration is `accepted` only when LeanForth's kernel accepted it in this run, over constants it
accepted in this run. A false theorem in an imported module is found when a declaration needs it
(`not checked: it uses the imported 'bad', which LeanForth's kernel rejected`), where Lean trusts the
import. Imported constants no declaration reaches are not checked, and the last line says how many.
Constants that Lean code put into the environment without the kernel are listed and give status 2.

## Exit status

0 is given exactly when all of these hold:

1. Lean reports no error;
2. LeanForth's kernel accepted, in this run, every constant of the file in the final environment, and every
   `example`;
3. with `--strict-axioms` only: none of them rests on an axiom other than `propext`, `Classical.choice` and
   `Quot.sound`, nor on `sorry` (without the option each such line says NOT PROVED, the summary counts them, and the
   status stays Lean's 0, as for `check`);
4. nothing was refused for a reason of LeanForth's own: not supported yet, no kernel check asked for
   (`debug.skipKernelTC`), a limit reached, a false import. After such a refusal the run may no longer be Lean's.

A declaration that is wrong, so that Lean's kernel refuses it too, does not change the status when Lean's code goes
on without it and reports no error: `first | decide +kernel | rfl` tries one proof after another. The report names
such an attempt (`t._proof_1: wrong, this attempt is not in the file's result: ...`) and counts it apart. An
`example` refused is never only noted.

**Status 0 speaks of what is in the final environment.** A declaration that does not elaborate, whose error the file
itself drops (`#guard_msgs (drop error) in`), never reaches the kernel and leaves no trace, as in Lean.

| Status | Meaning |
|---|---|
| 1 | a declaration rejected, a false import reached by one, or an error reported by Lean |
| 2 | a part not supported yet, or a constant that Lean code added without the kernel |
| 3 | a resource limit |
| 4 | a malformed command line, no seeds, a file that cannot be read, or a malformed import reached by a declaration (theorems that rest on each other, an inductive type without all its constructors, a name that is not its constant's) |
| 5 | an internal fault |
| 6 | with `--strict-axioms`: accepted, but something is NOT PROVED |

The most severe wins, as for [`check`](COMMAND_LINE.md#exit-status), and each has a line that names its cause.

## Limits and measurements

Loading the seeds takes about 30 to 35 s and 2.1 GB each run; a small file then takes 3 to 5 s, the
first `omega` about 13 s in all. Pinned Lean takes 0.35 s for the file above. `make test-elab SEED=DIR`
compares files, wrong twins and false imports with pinned Lean (`tests/elab/corpus.txt`). Files that
import Mathlib were not tried.
