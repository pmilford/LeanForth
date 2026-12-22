# bin/leanforth elab: a Lean file, checked by LeanForth's kernel

`elab` reads a Lean file, elaborates it with Lean 4.35.0's own front end (compiled Lean code run as
Forth words, [RUN.md](RUN.md)) and gives every declaration to LeanForth's kernel. Before a declaration
is checked, every imported constant it rests on is checked too, in the same run. Lean's code finds the
proof and is not trusted; LeanForth's kernel decides. **Not supported yet**:
an `unsafe` declaration that uses an imported `unsafe` or `partial` constant (`unsafeCast`), an
`unsafe inductive`, and two rare forms of inductive type (the table below); a file with one of these ends with status 2,
but a file with the word `prelude` in which an inductive type is refused ends with 1. A file works only when all its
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
line `---- LeanForth's report ----`, also when the run stops with an `error:` line; a control character in a name is printed escaped there (`\n`), so no name can
start a line of its own. A tool should read `--json`, which has no such line.

## Usage

- `--seeds DIR`: the folder of `init.seed`, `std.seed` and `lean.seed`
  ([SEED.md](../development/SEED.md)); without it, the environment variable `LEANFORTH_SEEDS`.
- `--lean-path DIR`: where imports are found; `A:B` or the option again gives several folders, searched in
  that order, before `LEAN_PATH`. There is no default.
- `-D NAME=VALUE` (or `-DNAME=VALUE`): sets a Lean option, as `lean` has it; several may be given. A wrong
  value (`-D maxRecDepth=abc`) or a missing `=` ends with status 4 and Lean's message, before the file is read. A name
  no import defines (`-D bogus=1`) is an error Lean reports in the file, as `lean` does: status 1.
- `--strict-axioms`: as for `check`, status 6 instead of Lean's 0 when something accepted is NOT PROVED.
- `--json`: Lean's messages as `lean --json` prints them, then one JSON object a declaration and a
  last one with the counts and the status
  ([schema](../../schemas/elab-report-0.1.schema.json)).

## What each kind of line gives (2026-12-21)

| Line | Result |
|---|---|
| `theorem`, `def`, `abbrev`, `opaque`, `example`, `instance` | checked: accepted, or `rejected` with the rule broken |
| `axiom`, and anything that uses one or `sorry` | `accepted; NOT PROVED: depends on ...`; status 0 as Lean and `check`, 6 with `--strict-axioms` |
| `inductive`, `structure`, `class`, a `mutual` block of inductive types, `deriving DecidableEq` | checked: the types, constructors and recursors together, then each definition and theorem Lean makes about them, one line each |
| `notation`, `macro`, `elab` | run as Lean code, compiled when it is first used; what they produce is checked |
| `native_decide` | `accepted; NOT PROVED`: it rests on an axiom Lean adds (`t._native.native_decide.ax_1`) |
| a recursive `def`, structural or well-founded, alone or in a `mutual` block | checked: accepted, like any `def`. Lean also adds a helper for its compiler (`f._unsafe_rec`), which only passes the relaxed check below and is counted, not listed |
| `partial def f` | `f: accepted`: for Lean's logic `f` is an unknown function of its type (`opaque`), so no theorem can use what it computes; its code is a helper as above |
| `unsafe def`, `unsafe axiom` | `relaxed (unsafe); proves nothing`: checked by Lean's looser rules for such declarations, under which even `unsafe def bad : False := bad` passes. Never `accepted`; the status stays 0, as in Lean. A theorem or `def` that uses one is `rejected`, status 1, as by Lean |
| `#eval` | runs, and prints what Lean prints. Lean makes an `unsafe` helper for it and drops it again, so the report does not name it; what `#eval` prints proves nothing |
| an `unsafe` declaration that uses an imported `unsafe` or `partial` constant (`unsafeCast`), `unsafe inductive` | not supported yet, status 2 |
| an inductive type with `@&` where Lean's kernel reads the type as written, or whose header or field shows its form only after a recursor, `match` or projection is reduced | not supported yet, status 2; Lean accepts it |
| any of these inductive types in a `prelude` file | the same refusal, but status 1: Lean's code goes on and adds declarations about the missing type, which are `rejected: it uses an unknown constant` (plan 9.4.9u) |
| a file with a `module` header, as all of Mathlib's | the same as above, each declaration checked twice ([below](#files-with-a-module-header)) |

A declaration is `accepted` only when LeanForth's kernel accepted it in this run, over constants it
accepted in this run. A false theorem in an imported module is found when a declaration needs it
(`not checked: it uses the imported 'bad', which LeanForth's kernel rejected`), where Lean trusts the
import. Imported constants no declaration reaches are not checked, and the last line says how many.
Constants that Lean code put into the environment without the kernel are listed and give status 2.

### Files with a module header

A file that starts with `module` sees its imports without their proofs and without the definitions they keep to
themselves: to Lean's code there, an imported theorem looks like an axiom. `elab` therefore checks such a file twice.
While Lean's code runs, the kernel answers over what the file sees. When Lean is done, every declaration of the
finished file, and every `example`, is checked again in a new session over the real constants, read from the private
part of the module files (`.olean.private`). **`accepted` comes from the second check alone**, and so do the axioms and
the counts. A declaration that the first check refused is listed as refused.
The last line then says how many of the imported constants checked are hidden from the file.

- Run the file from its package's folder and name it by its path below it (`Mathlib/Order/Nat.lean`): the names
  of its private declarations hold its module's name. A path elsewhere is refused, status 4. Symbolic links are not followed.
- Give the options the package builds with. For Mathlib: `-D autoImplicit=false -D maxSynthPendingDepth=3`.
- `the exported and the private part of 'x' (module M) differ`, `the private part of its module M lacks x`: the module's
  files are not of one build. Status 4; build it again. Lean does not compare them.
- `two constants named 'x', in this file and in M`: the file cannot see that an import has the name already. Two equal
  theorems are taken as one, as Lean does; anything else gives status 2, where Lean accepts the file until something
  imports both.
- `it uses the imported 'x', which LeanForth cannot check without the hidden parts of the imports`: during the first
  check an imported constant could not be checked without a definition it hides. A limit of LeanForth's, status 2;
  it says nothing against the import.
- `it uses 'x', which was another constant when it was elaborated`: Lean code of the file added a constant `x`, or
  took another environment, for that declaration only. In the finished file the name is missing or means something
  else, so the declaration is not the one that was proved. Status 2.
- `its imports were read without their hidden parts, in a file without the header`: Lean code of the file made an
  environment of its own with that view (`importModules` with `level := .exported`). LeanForth checks nothing over it,
  as an imported theorem would count as an axiom. Status 2.

## Exit status

0 is given exactly when all of these hold:

1. Lean reports no error, elaborating in one task (`lean -DElab.async=false`; see below for the difference);
2. LeanForth's kernel accepted, in this run, every constant of the file in the final environment, and every
   `example`; or the constant is `unsafe` or `partial` and passed Lean's relaxed check (the report says
   `relaxed`, and the summary counts these apart: they prove nothing);
3. with `--strict-axioms` only: none of them rests on an axiom other than `propext`, `Classical.choice` and
   `Quot.sound`, nor on `sorry` (without the option each such line says NOT PROVED, the summary counts them, and the
   status stays Lean's 0, as for `check`);
4. nothing was refused for a reason of LeanForth's own: not supported yet, a limit reached, a false import, or a
   wrong declaration for which Lean asked no check. After such a refusal the run may no longer be Lean's.

LeanForth elaborates in one task, as `lean -DElab.async=false` does, and that is not quite Lean's default. Some
declarations the elaborator makes get other names (the axiom of `native_decide` above ends in `ax_1_1` by default; in
24 of Mathlib's files, 1,289 of 1,672 constants have the names in Lean's module files, where the default gives all),
and a file can fail that passes by default: pinned Lean itself refuses `Mathlib/Algebra/Polynomial/Identities.lean`
with that option. Compare with `lean -DElab.async=false`.

**The status can differ too, when a file's own code catches a refusal of the kernel**, as in
`#eval try addDecl d catch _ => pure ()` with a wrong `d`. Such a file ends with 0 here and with `lean -DElab.async=false`,
and with 1 with plain `lean`: there the check runs in a task of its own, which logs the error although the code
catches it. No false claim follows:
the report names the refusal (`d: wrong as written: ...`), and since Lean then puts the statement in as an axiom, it says
`d: accepted; NOT PROVED: depends on d`; `--strict-axioms` turns that into status 6.

LeanForth ignores the option `debug.skipKernelTC` and always checks. Lean sets it itself for the lemmas that
`simp [d]`, `rw [d]` and `split` make about a definition; a file that sets it has a wrong theorem refused here,
with status 1, where Lean accepts it.

A declaration that is wrong, so that Lean's kernel refuses it too, does not change the status when Lean's code goes
on without it and reports no error: `first | decide +kernel | rfl` tries one proof after another. The report names
such an attempt (`t._proof_1: wrong as written: ...`) and counts it apart. An
`example` refused is never only noted.

**Status 0 speaks of what is in the final environment.** A declaration that does not elaborate, whose error the file
itself drops (`#guard_msgs (drop error) in`), never reaches the kernel and leaves no trace, as in Lean.

| Status | Meaning |
|---|---|
| 1 | a declaration rejected, a false import reached by one, or an error reported by Lean |
| 2 | a part not supported yet, or a constant that Lean code added without the kernel |
| 3 | a resource limit |
| 4 | a malformed command line, no seeds, a file that cannot be read, or a malformed import reached by a declaration (theorems that rest on each other, an inductive type without all its constructors, a name that is not its constant's, a safe constant that uses an `unsafe` or `partial` one) |
| 5 | an internal fault |
| 6 | with `--strict-axioms`: accepted, but something is NOT PROVED |

The most severe wins, as for [`check`](COMMAND_LINE.md#exit-status), and each has a line that names its cause.

## Limits and measurements

A small file takes about 10 s and 1 GB in all, one with several inductive types about 14 s (2026-12-21,
gforth-fast). Pinned Lean takes 0.35 s for the file above. `make test-elab SEED=DIR`
compares files, wrong twins and false imports with pinned Lean (`tests/elab/corpus.txt`).

### Files that import Mathlib

Give the folders of Mathlib's module files and of its packages' with `--lean-path`. Tried on 2026-12-21, each a
file of its own beside pinned Lean, whose messages were the same but in the file refused:

| File | LeanForth | Pinned Lean |
|---|---|---|
| one theorem by `exact` (`le_antisymm`), `simp` (a group), `omega`, `ring` | accepted; 18, 20, 25, 28 s; 1.9 to 2.7 GB | 1.0 to 1.7 s |
| one theorem by `linarith`, `norm_num`, `positivity`, `nlinarith` | accepted; 57, 27, 35, 40 s; 2.8 GB | 1.8 to 2.0 s |
| one theorem about a finite sum (`Finset.sum_range_succ`, `ring`), one about `ℝ` (`linarith`) | accepted; 52 and 117 s; 2.9 GB | 1.7 to 1.8 s |
| a structure over a group with `@[ext]`, an instance and two theorems; a theorem with `@[to_additive]` | accepted; 24 and 22 s; 2.1 GB | 1.1 to 1.2 s |
| two recursive `def`s, one structural and one well-founded, each with a theorem (`omega`, `simp`) | accepted; 86 s on a busy machine; 2.2 GB | accepted; not timed |

Mathlib's own source files run too, from Mathlib's folder, checked twice as [above](#files-with-a-module-header):

```
$ cd mathlib4
$ bin/leanforth elab -D autoImplicit=false -D maxSynthPendingDepth=3 --lean-path A:B Mathlib/Order/Nat.lean
```

`A:B` stands for all the folders that hold module files: Lean's own library, `.lake/build/lib/lean`, and the same folder
of each package under `.lake/packages`.

Tried on 2026-12-22 on a machine shared with other work (load 25 to 45 on 10 cores), so CPU seconds are given beside
the wall time. Every declaration of these nine files is accepted, and none is NOT PROVED:

| File under `Mathlib/` | Declarations, and helpers the elaborator made | Imported constants checked | Wall, CPU | Memory |
|---|---|---|---|---|
| `Logic/Function/ULift.lean` | 4 + 4 | 27 | 46 s, 15 s | 1.6 GB |
| `Data/Nat/Cast/Pi.lean` | 4 + 1 | 31 | 54 s, 15 s | 1.6 GB |
| `Algebra/PEmptyInstances.lean` | 2 + 4 | 35 | 45 s, 15 s | 1.7 GB |
| `Data/Int/Cast/Pi.lean` | 4 + 1 | 35 | 40 s, 15 s | 1.6 GB |
| `Algebra/Order/Sum.lean` | 4 | 57 | 41 s, 16 s | 1.7 GB |
| `Algebra/Ring/Centralizer.lean` | 2 + 2 | 86 | 57 s, 18 s | 1.9 GB |
| `Dynamics/FixedPoints/Defs.lean` | 7 + 2 | 83 | 52 s, 17 s | 1.7 GB |
| `Order/Nat.lean` | 5 | 225 | 60 s, 17 s | 1.9 GB |
| `Data/Bool/Set.lean` | 3 + 3 | 281 | 67 s, 19 s | 2.0 GB |

A large one too: all 287 declarations of `Mathlib/Order/Basic.lean`, and 142 helpers, are accepted, over 8,092 imported
constants, 1,539 of them hidden from the file; 405 s, 261 s of CPU (44 s for the first check with Lean's code, 217 s
for the second), 2.1 GB. Pinned Lean takes 5.4 s for the file; it does not check the imports.

Most of the time is loading: a file with no theorem at all takes 22 to 27 s. Only the imported constants a
declaration rests on are checked (396 to 7,148 of about 145,000 to 250,000 here).
