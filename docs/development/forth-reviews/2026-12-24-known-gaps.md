# Review of `tr-known-gaps`: Lean's exceptions, names and sleeps

Range: `94bd64461..308cf9d12` (7 commits). Findings: **0 high, 7 medium, 9 low.** 24 December 2026.

## Verdict

**Do not merge yet: M1 to M7 first (all small, all in the untrusted bridge and `src/rt`).**

1. **Can it change or skip a verdict of our kernel? No path found.** `src/kernel`, `src/core` and `src/import` are unchanged (empty diff).
   The second look at a refused declaration starts after the refusal is noted (`kept-refusal`, then `refusal-settled`), as a question whose slot
   `judge-slot` always ends rejected; it runs over the same environment, whose constants the add has already met. A THROW in it stops the run or the session (it fails closed).
   The way the file's own import is found (`file-kenv`) was read: without a marked Environment `text-imports?` is false and nothing counts.
2. **Can a file end with status 0 although its code saw another answer? Yes, in seven ways that I ran.** Pinned Lean rejects my file `c1.lean` (status 1, six
   theorems); `elab` accepts all six, status 0, and its report does not say that an answer can be another than Lean's. No false theorem is
   accepted: each is true of what the file's code declared here. Three of the ways (M1, M2) contradict `ELAB.md`, which says that such errors are told.
3. **`IO.sleep` holds up**, with small points (L5, L6, L8).
4. **Status 0 of `kernel-types` is right.** I ran its 65 types with metadata and `Expr.hash` printed too: all equal to Lean's. Two (t29, t34) have other binder names, and the report has the line for them.

## Medium

**M1. Refused mutual and inductive declarations are often not told (status 0).** `src/bridge/add-decl.fs:558` (`refused-exc`), `:362`, `:409`.
`apart!` is set for the codes with a heading alone, after `own-text-exc` has already left. Seen against Lean, none told:

| Declaration | Lean | LeanForth |
|---|---|---|
| a field in too big a universe | `other "universe level of type_of(arg #1) of 'W.mk' ..."` | `other "LeanForth: the universe level of a field ..."` |
| a nested non-positive occurrence | `other "arg #1 of '_nested.List_1.cons' ..."` | `other "LeanForth: arg #1 of a nested occurrence's ..."` |
| `A` with a type that is none, then a type named `Nat` | `typeExpected` | `alreadyDeclared` |
| mutual: `m1` of a wrong type, `m2` with a metavariable | `declTypeMismatch` | `declHasMVars` |
| mutual: the header of `m1` wrong, `m2` with a metavariable, or named `Nat` | `typeExpected` | `declHasMVars`, `alreadyDeclared` |

`ELAB.md:320` and `BRIDGE.md:201` say that these are told. Repair, in `added`, for both kinds:

```forth
\ (Of several members Lean can come to another fault first, or say it in other words.)
: told-apart ( r flag -- r flag ) dup 0= if apart! then ;
```

It also tells a few that are exact. If that is too many, leave out `alreadyDeclared` and `declHasMVars` of a block with one type and no constructor.

**M2. A type of one node is taken for a right one (status 0).** `add-decl.fs:257` (`value-audit`). The value's fault is told only when the type has more than one node, but
a constant or a literal can be no type. Lean against ours, none told: `def b : Nat.zero := ?m` `typeExpected`, `declHasMVars`; the same with an unknown constant as value `typeExpected`, `unknownConstant`;
`theorem b : Nat := ?m` `thmTypeIsNotProp`, `declHasMVars`; a literal as type, and a loose variable as type, the same way. Repair (not tried): simple is only what is a type at sight.

```forth
: sort? ( e -- flag ) peeled expr-kind k-sort = ;
: type-of-const ( e -- type | 0 ) const-name find+ dup if cinfo-val val-type then ;
: plain-type? ( e -- flag )   \ a sort, or a constant whose type is one
  peeled dup sort? if drop true exit then
  dup expr-kind k-const = if type-of-const dup if sort? then else drop false then ;
```

For a theorem the constant's sort must be `Prop`, and a sort is never simple. (`tests/bridge/ask.fs` has a private `sort?`; choose the name.)

**M3. The second look takes a limit for a refusal and can give a wrong exception as Lean's, untold.** `src/bridge/fault.fs:62-66, 127`. `typed?`, `sort?` and the let comparison ask `ok? 0=`, so
"out of fuel" and "out of memory" count as "refused here"; `pi-shown` drops the outcome. The walk goes down into a right part and stops at a right application, where the code fits. Shown with the unit doubles: a function of 40
applications given a wrong argument, the second look given 40 units of fuel: `appTypeMismatch` with an inner, right application as its term, `lost` 0. In use the second look has `default-fuel` (1e8), while the first
has the caller's heartbeats (`fuel-of`; by reading 2e8 with Lean's default option, more with a larger `maxHeartbeats`). I ran no real file that needs that much. Repair, tried in my copy: unit tests pass, and the case above becomes `other`, told.

```forth
: passes? ( outcome -- flag )   \ true, or false for a refusal; a limit ends the look
  dup ok? if drop true exit then  outcome-rejected = if false else unreadable throw then ;
```

Use it in `typed?`, `sort?` and `let-checked`, and `went` in `pi-shown`. Add the case as a test and a planted fault.

**M4. The exception of an unsafe definition has the wrong environment (status 0).** `fault.fs:73` (`env-lctx`), `:146`. Lean checks the value of an unsafe definition in the environment that already has the definition
(`environment.cpp`, `add_definition`), and gives that one: `declTypeMismatch env ..` with `env.find? 'u1` is true in Lean, false here; the same for `appTypeMismatch`. Cheapest repair: tell it, `mode 0=` in `settled-by` gives `lost-noted`.

**M5. An exception's type can lack Lean's `mdata`, untold (status 0).** `fault.fs:81` (`type-read`). `ELAB.md` lists this, but it does let a file pass that Lean rejects (`saw2` in `c1.lean`: the value `let k := 0; fun x : mdata Nat => x`; Lean's
type has 2 mdata, ours 0). `mdata.fs` already answers the question for `check`. Repair: `type-read` sets a flag when the guess does not fit; then ask `looked-mdata` and `mdata-lost?` of the read type and call `lost-noted`. Status 2 only when there was an mdata to lose.

**M6. A name taken from Lean's cache of types is given as exact, and neither the report nor `ELAB.md` says so (status 0).** `guess.fs:57`. Lean's cache finds a term by `==`, which ignores binder names, so of two equal functions the
second gets the first one's names and kinds. `fun h : (fun first => first) = (fun first => first) => mdata (fun {second} => second)`: Lean's type has `first`, explicit; ours `second`, implicit; no line "answered without binder names". `BRIDGE.md` admits it, `ELAB.md` does not.
Repair: when the guess went through `fun-guess` and the term has another binder node that is `==` but not `expr-equal`, note it with `bare-noted` (the status stays 0); and a sentence in `ELAB.md`.

**M7. Reuse (blocking by the project's rule): `nul-inside?`** (`src/rt/io.fs:294`) is a hand-written byte search. `src/lib/bytes.fs` has `byte-index ( addr u char -- n )`, which gives u when there is none:

```forth
: nul-inside? ( c-addr u -- flag ) tuck 0 byte-index <> ;
```

## Low

- **L1. `getDiagnostics`: cheap to tell.** `g1.lean`: with `set_option diagnostics true` Lean counts 1 unfolding, we give 0; a theorem that says 0 is accepted with status 0, rejected by Lean. Lean's kernel asks `lean_kernel_diag_is_enabled` once an add; ask the same and note the function, status 2.
- **L2. The second look is slow on deep terms.** `succ (succ ... "a")` 20,000 deep: 41.8 s, Lean 0.12 s. With the unit doubles 10.4 s, and 0.6 s with `fault-depth` 1, so the look is the cost: each of 1,000 levels types the rest again. Repair: one budget of fuel for the whole look, not a new one for each question; out of it is `other`, told.
  (A slow comparison is not repeated: 1.3 s below 0, 20 and 200 applications.)
- **L3. `_kernel_fresh.N`.** Can turn a file: code that takes the context of one exception and asks again under a new binder gets, in Lean, the same variable twice (`==` true), here two (`f1.lean`, `again`: true, false). A line each time would be noise, and Lean's N cannot be had without its whole run. Leave it, but `ELAB.md` should say that variables of two exceptions can be equal in one and not in the other.
- **L4. `LEAN_NAT_MAX_SIZE`.** Not in a file's hand, but with it set low Lean rejects what we accept. One `getenv` at the start and a line, status 2, is cheap. (By reading.)
- **L5. The sleep's clock can go back.** `src/rt/tasks.fs:283` uses `wall-clock`; Lean's `sleep_for` does not follow the system's time. Set back by an hour, a sleeper among other tasks sleeps an hour more; set forward, it wakes at once. Repair: `clock_gettime` (228) with the monotonic clock through `system-call`, else a line in `RUNTIME.md`. (By reading.)
- **L6. A signal starts a sleep again from its beginning.** `process.fs:123` (`again-3`) repeats the whole wait after an interruption. Repair: work out the end first. (By reading.)
- **L7. Tests: six of my eight planted faults survive the unit tests they name.** In `fault.fs`: the let's value in the exception's context replaced by its type; the binder's kind there always explicit; a function type that must be unfolded first not unfolded; the let's expected type left
  with loose variables. In `guess.fs`: a `fun`'s binder kind lost. In `tasks.fs`: `0 max` in `rest-until` left out (needs a clock double). Caught: a stale `kd-apart`, microseconds for milliseconds. I ran only the two unit files, not the corpus. Missing too: M1 to M6. The corpus case `kernel-types` leaves metadata out of what it prints, so it cannot prove its new status by itself: print it, and the hash.
- **L8. A test that depends on the machine's load.** `tests/rt/waits.fs:427` wants two naps of 60 ms over within 80 ms. It passed here at load 15, but nothing guarantees it. Compare with the sum of both, or give it a second.
- **L9. `ELAB.md:320` "in rare cases"** should name what M1 to M6 leave open. "All rare" at line 330 is a judgment, not measured.

## The other questions

- **When is a guess equal?** Up to binder names and kinds, by Lean's `==` with the guess's metadata taken off. Levels, `have` marks and structure count. There is one guess a term, so two cannot compete; what can be wrong is a name (M6). A guess that throws is none (`exact?`).
- **The order of the walk** agrees with `type_checker.cpp` for application, `fun`, `forall`, `let`, projection and the declaration. A place whose code does not fit gives `other`, told. Below 1,000 levels it is told (1,100 and 20,000 deep, `fun` and application). A context at 990 levels has Lean's 990 entries.
- **Sleep**: 0 ms in a loop ends (the queue's first has its turn after 256 passes); two sleepers wake in order; a lock held over a sleep keeps the other task out; a `sync` task may sleep; 8 naps of 200 ms run together; at the end of the file sleeping tasks are waited for (Lean ends without them; `ELAB.md` says so). In `unswitched`, while Forth compiles, or at 4,000 waits it only sleeps.

## Forth style

`python3 scripts/forth-metrics.py --words 10` on the 12 changed files: 880 words; 71% of 1-2 lines, 28% of 3-5, none longer; no word without a stack comment; no line over 90; no `VARIABLE`. New state: the context record `ft` alone, `pf` and `ti` are gone. The table `downs` and `guesses` are written while loading.

- `process.fs:210-214`: `16 + @`, `24 + @`, `48 + @`, `72 +`, `88 +` are raw offsets. Name them once with `begin-structure /stat` and `+field`.
- `tests/forth-quality-baseline.json` allows `fault.fs` 5 deep shuffles and has 35 words; the script counts 3 and 37. Tighten it.
- `fault.fs` is well factored: one word a node, a table by kind, no typing rule of its own.

## Reuse

Searched: `LIBRARY_WORDS.md` and all of `src/` for byte searches, walks, `instantiate-rev`, `enter-binder`, `let-bound`, array pops, `stat`, folders, sleeps and clocks. `check-duplicates.py`: 184 known groups, none new. `check-lib-callers.py`: clean.
**The second walk is no copy.** It follows one path, asks `lf-minfer-walk`, `-compare` and `-whnf-job`, and uses `xt-table`, `expr-instantiate-rev`, `lctx.fs` and `read-back.fs`; `lib/walk` visits all nodes and does not fit. `ask.fs`'s `lam-entered` and `let-entered` share two kernel calls with it, not worth a word. The one finding is M7.

## What I ran

In `/home/peter/code/LeanForth/.claude/work/int/review-gaps/` (`tree`, `mut`, `seeds` are private copies; `lean/` the files, `out/` the outputs), Gforth 1.0.0, pinned Lean 4.35.0, nice 10, one after another:

- With Lean and `elab`: `a1`, `b1` (five of my probe files joined, and deep terms), `c1`, `d1`, `e1`, `f1`, `g1`, `s1`, `s2`: nine runs with about 45 separate probes. `s1` agrees with Lean; its first two tries stopped on mistakes of mine (a type error in the file, then my own limits on threads and address space).
- `tests/bridge/ask.fs` and `tests/rt/waits.fs` as they are (pass); eight planted faults (`plant.py`); the probe and the repair of M3 (`fix-fault.fs`); the cost of L2.
- `forth-metrics`, `check-duplicates`, `check-lib-callers`, `check-forth-quality`, `check-portable-forth`: clean.

Not run: the corpus, `tests/kernel-calls`, `make tier`, Gforth 0.7.3, `elab --all`, `--trust-imports`, a clock set back, signals. The order of checks was compared by reading and by the probes, not for every pair of faults. This is an AI review and does not replace the owner's.

## Answers

By the writer of the branch, 24 December 2026, in one round on 308cf9d12. A reviewer has not read these repairs. Every medium and low finding is taken; what differs from the
proposed repair:

- **M1.** Told in `ask.fs` (`with-own?`), where the exception is settled, and not by `apart!`: every refusal by Lean's rules of an inductive declaration, and of a mutual one once its
  members are begun. The two sentences about the mutual definition itself (empty; not `unsafe` or `partial`) come first in Lean too and stay untold. A refusal of
  LeanForth's own ("not supported") is not told a second time.
- **M2.** `surely-type?` in `add-decl.fs`: a sort, or a constant whose type is a sort; for a theorem a constant of type `Prop`.
- **M3, L2.** `passes?` as proposed; and one amount of fuel (`look-fuel`, 2,000,000) for the whole look. A comparison that says no leaves the job without fuel, so what it left is taken from
  its own frames (`fuel-kept`). A test gives the look every amount from 0 to 199: the right place or none.
- **M4.** Told: `kd-own` says that the Environment in Lean's exception has the definition.
- **M5.** `fault-made` gives the types that no guess fitted; `made-lacks?` asks `mdata.fs` about each.
- **M6.** `names-shared?` in `guess.fs`. It enters the binders as Lean does, so the same variable under more binders counts as the same; the plain comparison of the nodes would miss that. It is asked for exceptions too. Of more
  than 256 different binders it says yes. The report's line now reads "its binders can have other names and kinds than Lean's (x, or an equal one's)".
- **M7.** Done, both.
- **L1, L4.** Told, status 2. `getDiagnostics` for each file that adds a declaration to an Environment with `diagnostics` on; `LEAN_NAT_MAX_SIZE` whenever it stands in the shell with another value than Lean's default.
- **L3.** In `ELAB.md`.
- **L5, L6.** `steady-us` and `sleep-until` in `lib/process.fs`; without the system's calls (Gforth 0.7.3) it is the wall clock, said in `RUNTIME.md`.
- **L7.** The six faults are planted in `tr-known-gaps.toml` but for `0 max`, which is gone with `rest-until`: `sleep-until` waits only while time is left. `kernel-types` prints the metadata and the hash of each type.
- **L8.** The two naps are 20 and 400 ms and the test asks for their order alone; no upper bound on the time.
- **L9.** `ELAB.md` lists the cases; the judgment is gone.

## Re-check of the answers

Range: `308cf9d12..4931a6054` (2 commits, `0dc13a2e4` and `4931a6054`). Findings: **0 high, 0 medium, 3 low.** 24 December 2026.

**Mergeable.** M1 to M7 and L1 to L9 are closed. The low findings can go in before the join or into one plan row. `src/kernel`, `src/core` and `src/import` are unchanged (empty diff).

### The five questions

1. **My files again.** Of those that pinned Lean rejects, none ends with status 0 any more: `c1`, `a1`, `g1` now have 2, each with its line. `d1` and `f1` stay 2, `s1` and `e1` 0 (as Lean). What is left with status 0 is `kernel-lent-names` alone (it has a line)
   and N of `_kernel_fresh.N` (`ELAB.md` only). **For t6 I recommend status 2: it costs nothing that I could find** (R1).
2. **The second look.** I found no way for it to end by a limit untold. 20,000 deep: 1.5 s in `elab` (41.8 before), about 5 s on plain `gforth`, then `other`, told; the same for a function that is none, a `fun`'s domain that is no type, and 20,000 `fun`s. At 900 deep the exact place, untold, as it should be.
   I suspected that `fuel-kept` could take an old number from an earlier comparison: not so. Only a comparison that says no leaves the job at 0; other refusals leave the real rest (tried with 0, 3 and 1e8 in the frames; and with the first question of a file, `k1.lean`, equal to Lean's).
   State afterwards: the diagnostic, the notes and the mask are put back by the code, each new question sets its own fuel, and the terms go with the question's slot. After a look that ended by its limit a right declaration is accepted, nothing noted, and the next wrong one gets its exact exception.
3. **Told when it can matter?** `getDiagnostics`: the flag read is the one Lean's kernel reads, in the Environment of the add, so every add that Lean counts is told. `set_option diagnostics true in theorem ..` is told (`h1.lean`), and so is all that follows while the flag stands;
   `set_option diagnostics true in #check a` is not (`h2`, `h3`: status 0). More is told than differs: `h1` prints exactly what Lean prints and has status 2, since nobody knows whether the counts are looked at. Mathlib pays nothing: none of its 8,624 files sets the option.
   `LEAN_NAT_MAX_SIZE=8`: Lean rejects `n1.lean`, ours 2 with the line. A value that is no number (`abc`) is told too, though Lean takes its default: harmless. The `mdata` line: `saw2` is told; `e1` (65 types) has no needless one.
4. **Sleep.** Right on Gforth 1.0: `clock_gettime` with the monotonic clock, the end worked out once, each wait of the system for what is left; the test with signals is a real one. Gforth 0.7.3 has the wall clock: said in `RUNTIME.md` and in the header of `process.fs`, not in `ELAB.md`, which is right, as `elab` needs 1.0's areas for tasks. Not run on 0.7.3.
5. **New faults or copies:** none beyond R1 to R3.

### Low

- **R1. Names lent by Lean's cache: status 2 instead of 0** (`src/bridge/ask.fs:329`). Who asks for a type: in Lean's own source only `checkWithKernel`, called at two places of `grind`, which throws the type away; in Mathlib's source nobody (one file asks `whnf`); of 200 surveyed Mathlib files one reached `Kernel.check`.
  Those types have no binder as a rule (`IsCharP ..` is a `Prop`), and then nothing is asked. So only code of a file that looks at the type itself would pay. Tried in my copy: `kernel-lent-names` ends with 2, `kernel-types`' 65 types stay 0, four `grind` examples over fields and `Rat` stay 0. One row of `tests/bridge/ask.fs` (`over-fun`, "p") and the corpus case change.

  ```forth
  \ (Lean's cache of types can still have given it the names of another part of the term: the
  \ code that asked is the file's own, so it counts.)
  : names-noted ( -- )
    of-check? read-binders? and if aq aq-term @ names-shared? if lost-noted then then ;
  ```

  Leave `names-doubted` (the exceptions) at status 0: a refused `addDecl` that a tactic catches is ordinary, and large proofs do have equal functions with other names. `ELAB.md` and `BRIDGE.md` need the sentence changed.
- **R2. Three of my seven new faults survive the unit file they reach.** (a) `src/bridge/fault.fs`, `pi-shown`: `drop` for `went`, so running out while a function's type is unfolded is no limit; the test with every fuel from 0 to 199 has no such function: run it for `hg` (`env8`) too. (b) `src/cli/elab.fs`, `all-refused`: the shell's variable is never asked; the test calls `nat-size-told` itself. One run of `elab` with the variable set would do.
  (c) `search-new`: `ft-named` not cleared, which only tells too much. Caught: a question's locals forgotten in `own-kept`, `ft-made` never freed, a theorem's type of any sort, microseconds for milliseconds.
- **R3. `IO.monoMsNow` and `IO.monoNanosNow` are still the wall clock** (`src/rt/io.fs:312`, said in `RUNTIME.md`), though `steady-us` is now in the library that `io.fs` loads. A file that measures its sleep sees another clock than the sleep has. Older than this branch; use `steady-us` (it counts microseconds), or a plan row.

### Style, reuse

`forth-metrics` on the 8 changed files: 1,032 words, 68% of 1-2 lines, 31% of 3-5, none longer, no word without a stack comment. New state: the context record `binders-met`, empty between two calls. `aq-lost` now has two meanings (its comment says so); a field of its own would read better.
Reuse: searched `src/` and `LIBRARY_WORDS.md` for clocks, waits, `sort?`, `type-of-const`, binder openers. `fun-opened-in` looks like `lctx.fs`'s `open-pi`, which also takes annotations off the domain, so it is no copy; `steady-us` is the first such clock. `check-duplicates` (184 groups, none new), `check-lib-callers`, `check-forth-quality`, `check-portable-forth`: clean.
Cost of `names-shared?`: 250 nested `fun`s that all use every variable, 20,000 applications below: 6.8 s and 0.2 GB; ordinary terms some milliseconds.

### What I ran

In private copies of 4931a6054 (`tree2`, and `mut2` for faults and the trial of R1): `elab` on `c1 a1 g1 f1 d1 s1 e1 h1 h2 h3 n1 k1`, and with R1's change `t6 e1 k2`; pinned Lean on the new ones (`h1 h2 h3 n1 k1 t6 k2`); `tests/bridge/{ask,add-decl}.fs`, `tests/rt/{waits,io}.fs`, `tests/lib/process.fs`, `tests/cli/elab.fs`: pass; seven planted faults (`plant2.py`); the probes `probe4.fs`, `probe5.fs`.
Not run: the corpus and module suites, `tests/kernel-calls`, `elab --all`, `make tier`, Gforth 0.7.3, a clock that is set back. This is an AI review and does not replace the owner's.

### Answers to R1 to R3

By the writer of the branch, 24 December 2026; not read by a reviewer yet.

- **R1.** As proposed: `names-noted` tells it by `lost-noted`, `kernel-lent-names` ends with status 2.
- **R2.** (a) Every amount of fuel from 0 to 199 for `hg` too; (b) `tests/cli/elab.fs` gives the shell's variable itself and runs the whole report. Both faults are planted (`trkg-fault-fuel-lost-unfolding`, `trkg-nat-size-unasked`).
  (c) tells too much and never too little: left.
- **R3.** Both words read `steady-us`, in microseconds (`trkg-mono-by-the-wall-clock`).

## Re-check of the low points, and of the join

Range: `4931a6054..dd1509b6c` (src: `531b471ce`, `b663e4207`, `dd1509b6c`) and the join `20e59b42c..30d985d94` (branch tr-next), of which the check once itself was reviewed by another reviewer (`review-once.md`). Findings: **0 high, 0 medium, 3 low.** 24 December 2026.

**Mergeable.** No told status 2 gets lost in the join, and I found no file that stands on the library with status 0 although its code was told something of status 2.

1. **R1 to R3: done as asked.** Lent names are status 2 for `Kernel.check`'s answers alone; the two test gaps have a test and a planted fault each; `IO.monoMsNow` and `monoNanosNow` read `steady-us`. The nine field words of `process.fs` are private and nobody outside uses them (searched in `src`, `tests`, `scripts`); `/stat` stays public for `io.fs` and the test.
2. **The join.** I made the merges again in a private object store: `src` is what git gives in all three merges of tr-known-gaps and in that of tr-lib-once. (By hand: `LOG.md`, `ELAB.md`, `PLAN_DRAFT.md`, the coverage baseline. An older merge inside tr-lib-once, `ade221ed0`, did change `src/cli/elab-all.fs` by hand; it was reviewed, LOG row `110331614..ade221ed0`, and I read it: both sides are kept.)
   *The meaning.* The elaborating copy closes the library first and asks in sessions of its own. The notes are two masks (`io-refused-mask@`, `kernel-told@`), written with the declarations after all tasks have ended, and by a run that stopped too. The checking copy takes them over before it checks, so its status is 2, and `may-stand?` lets a report over the library stand with 0 or 7 only.
   2 is more severe than 7, so a comparison cannot hide it. The third copy reads the same notes. `LEAN_NAT_MAX_SIZE` is asked in the checking copy itself.
   *Run*, one job, pinned Lean beside it:

   | File: its code | alone | `--all` | `--separate` |
   |---|---|---|---|
   | `Told`: lent names | 2 | 2, checked again | not run |
   | `Bare`: a binder without a name | 0, line | 0, line, over the library | not run |
   | `Unsafe`: catches the refusal of an unsafe definition | 2 | 2, checked again | 2 |
   | `Exit`: asks, then ends the process | 2 | 2, checked again | 2 |
   | `Late`: asks in a task that nobody waits for | 2 | 2, checked again | 2 |
   | `Wrong`: asks, and has a wrong theorem | 2 | 2, checked again | 2 |
   | `Diag`: `set_option diagnostics true in` | 2 | 2, checked again | 2 |

   Each has the same line in each way; the other lines, verdicts and axioms are the same too (`Exit` alone lists its declarations only with `--separate`). As before, what the file's code hands over is its own word: code made to deceive can leave a line out, as `ELAB.md` says of refusals.
3. **"Verdict version kept": true.** `ef7d21524` takes back `9bfb8fc7c` in `environment.fs` and `bits.fs` letter by letter; the diff `0eea7d3ef..30d985d94` over `src/kernel`, `src/core`, `src/import` and `bits.fs` is empty, and no other commit touches them. In between only the loop of `lf-axd-or` had moved into `bits-join`, the same loop. `check-verdict-version.py --base 20e59b42c` passes (run on fac154f7b, two texts later).
4. **`checkedAgain`** should end with the reason: `...; refused: 0; not supported, or can differ from Lean: 1`. The place is `.in-short` in `src/cli/elab.fs`, not `doubted`: then the line of each file in the text of `--all` says it too, which now reads `accepted: 1 declarations; refused: 0 (status 2)`. Tried in my copy: both come out so, and `tests/cli/elab.fs` and `elab-all.fs` pass as they are.

   ```forth
   : .not-leans ( -- )   \ the lines that alone can make the status 2
     el el-operations @ ?dup if ." ; not supported, or can differ from Lean: " .decimal then ;
   : .in-short ( -- )
     cut-short? el el-told @ 0= or if .stopped exit then
     no-errors? 0= if ." Lean reported errors; no declaration counts as accepted" exit then
     t-accepted# ." ; refused: " el el-refused @ .decimal .not-leans ;
   ```

### Low

- **J1.** The line of question 4, with a row in `tests/cli/elab-runs.fs` and a planted fault.
- **J2. `ELAB.md:333` and `BRIDGE.md:207` say that the status is 2 "unless the file has errors anyway".** It is 2 then as well: `Wrong.lean` has 1 in Lean, 2 here, all three ways ("LeanForth does not support part of this file yet; that can be what caused them"). The code (`errors`) is right and older than this branch, as the other answer can have caused the error; correct the two sentences. Only a declaration of the file that is itself rejected gives 1.
- **J3. A told file is dear by `--all`.** `Unsafe` and `Late` took 396 s each, 145 s with `--separate`: they are checked over the library, then again with all imports, though a status 2 that comes from the handed notes alone must come out the same. The second check is the rule of ADR 0025 (B-a) and safe, so nothing for this merge. If told files turn out to be common in Mathlib (one of 200 surveyed asked `Kernel.check`), a plan row: with such a note in the text, go to the check with all imports at once, or let a report stand that accepts everything and has 2 from notes alone.

### Style, reuse, run

`forth-metrics` on `ask.fs`, `process.fs`, `io.fs`: 299 words, 74% of 1-2 lines, none over 5, none without a stack comment; no new state. `check-duplicates`, `check-lib-callers`, `check-forth-quality`, `check-portable-forth`: clean. No new general word in the answers; `steady-us` is used instead of a second clock.
In private copies of 30d985d94 (`tree3`; `mut3` with question 4's lines): the runs above (`ways.sh`, `ways2.sh`, `join/`), `tests/bridge/ask.fs`, `tests/cli/{elab,elab-all}.fs`, `tests/lib/process.fs`, `tests/rt/{io,waits}.fs`: pass. My first run of `--all` was cut off by my own limit of 900 s after two files (`Told`, `Bare`); the other five ran in a second one.
Not run: `elab_all.py`, the corpus, any suite, the new planted faults, `--compare-all` with a told file (read), more than one job, Gforth 0.7.3. This is an AI review and does not replace the owner's.

### The row for LOG.md

```
| 2026-12-24 | `4931a6054..dd1509b6c` (branch tr-known-gaps) and the join `20e59b42c..30d985d94` (branch tr-next) | the answers to R1 to R3: src/bridge/ask.fs, src/lib/process.fs, src/rt/io.fs; how the notes on the kernel's answers go through the check once: src/bridge/units.fs, src/cli/{elab,elab-all}.fs, read and run in three ways; the two "Verdict version kept" lines | Forth reviewer (AI), second re-check | [2026-12-24-known-gaps.md](2026-12-24-known-gaps.md) ("Re-check of the low points, and of the join") | mergeable: R1 to R3 closed; 0 high, 0 medium, 3 low (J1 the short report does not say why the status is 2, J2 a sentence in ELAB.md and BRIDGE.md, J3 the cost of a told file by `--all`) | 3 low |
```

### Answers to J1 to J3

By the coordinator, 24 December 2026.

- **J1.** The reviewer's lines, in `src/cli/elab.fs`; a row in `tests/cli/elab-runs.fs`, fault `trnext-short-without-why`.
- **J2.** Both sentences corrected.
- **J3.** Not changed; to be counted in the run of all of Mathlib (plan row 9.4.9zo).
