# Done check: translation route, step 4a (kernel calls from Lean's front end)

Date: 2026-12-19. Checker: independent done checker (read-only), on `main` at `633de1fc`, pinned Gforth 1.0
and Lean 4.35.0. Verdict: **MIXED - works end to end for the cases run, for `prelude` files; not Done.**

Seed: an existing format-2 seed of Init, Std and Lean (not rebuilt, its SHA-256 not compared); the checker's own
fixture seeds were built with `lean --run scripts/dump_ir.lean ... --file ... --own`.

## Commands run

| Command | Exit | Result |
|---|---|---|
| `make test-kernel-calls SEED=DIR` | 0 | 122 cases, 92 equal to pinned Lean, 30 known differences, 0 failing |
| `make test-il-frontend SEED=DIR` | 0 | 35 of 40 agree with pinned Lean, 5 differ as listed, 0 fail |
| 19 inputs of the checker's own through `bin/leanforth run --lean-path ... --seed ... frontend K`, each compared with `lean` on the same text | 0 each | messages and the "ok"/"failed" result equal to pinned Lean's in all 19 (the file path aside), except the two `import Init` inputs, which LeanForth refuses and Lean accepts |

## What the checker's own inputs showed

- Valid `prelude` inputs (an axiom with a universe, two theorems, a def): accepted by both, same output.
- Three valid-looking inputs made pinned Lean itself report a code-generator error; LeanForth printed the same
  message. They are not clean positives.
- Five wrong `prelude` inputs: refused by both, with Lean's own messages. **Every one was refused by Lean's
  elaborator before any kernel call.** The checker could not write source text that only the kernel refuses, so
  the kernel's own refusals are shown only by the 122 hand-built cases, which were run but not read one by one.
- `import Init`: a theorem using `Nat.add_comm` is refused with "the constant 'Nat' was not checked by LeanForth's
  kernel" (the constant named depends on the input); `#eval` is refused with "unsafe declarations are not
  supported yet". Both fail closed; pinned Lean accepts both.
- Inductive and structure: refused ("quotient and inductive declarations are not supported yet"). `unsafe def`:
  refused, but a later `#check` of it still prints a line; the run result is "failed".
- Mutual and partial: the checker's inputs were stopped by Lean's elaborator first, so LeanForth's own refusal of
  them was not exercised. One run (the partial input) was not read.

## Gaps

- **Exit status.** `bin/leanforth run` exited 0 in every run, including every "failed" one; pinned `lean` exits 1.
  A script cannot tell success from failure; only the printed "ok"/"failed" line does. (Same gap as the 5a check;
  the planned `elab` command carries the status rule.)
- **No user command.** Running one's own text needs a copy of the fixture, the dumper, the Lean toolchain and
  230 MB of seeds; one run takes 15-60 s. A user cannot do this today.
- Not run: planted faults, timing and memory, `make tier`, the 122 cases read individually.
