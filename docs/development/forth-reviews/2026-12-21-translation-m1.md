# Forth review of slice M1 (branch tr-m1)

Range: 9b6ba52f..0519cfd6. Findings: 0 high, 5 medium (F3 and F4 block as duplication, F1 and F2 differ from pinned
Lean), 8 low. Verdict: **fix F1-F5, then merge**; no path was found that accepts a declaration without the kernel.
Paths are relative to the worktree. `cpp` = src/library/ir_interpreter.cpp of the pinned commit.

## Medium

**F1. A nullary extern gives another error text than Lean.** src/il/program.fs:131-135 (`no-native`,
`compile-record`), reached from `run-constant` (:151). Lean's `load` never says "Could not find native ...": it checks
the init attribute, then `decl_fun_body` raises another text (cpp, `decl_fun_body` and `load`).
Reproduction: `@[extern "review_nope_c"] opaque fooC : Nat`, `def ext2 : String := toString fooC`, evalConst of ext2:
- Lean: `(interpreter) IR of declaration 'PA.fooC' not available; this may point to a missing `meta` check in a metaprogram`
- LeanForth: `Could not find native implementation of external declaration 'PA.fooC' (symbols ...`
By reading only (not reproduced): a closure of an extern that has no boxed declaration reaches `decl_fun_body` too
(cpp `stub_m`), so `own-boxed`'s fall-back (:213-214) should give the same text. Fix:

    : no-ir-text ( n -- s ) s" (interpreter) IR of declaration '" mk-string swap name+     \ interp.fs
      s" ' not available; this may point to a missing `meta` check in a metaprogram" push-chars ;
    : no-ir ( info -- ) info-decl @ decl-name-of [rt] no-ir-text [rt] raise ;              \ program.fs
    : run-constant ( info -- v ) dup init-constant? if init-read exit then
      dup info-decl @ extern-decl? if no-ir then dup compile-record info-thunk @ execute ;

with a unit test (a `p0` d-extern read as a constant) and a planted fault.

**F2. Two of Lean's lookup rules are missing and have no plan row.**
(a) src/il/program.fs:183 `image-record`: after the stem, Lean looks for the symbol of the declaration's `@[export]`
name (cpp `lookup_symbol`). Reproduction: `@[export lean_nat_gcd] def expG (a b : Nat) : Nat := 42 + a + b`; `expG 12 18`
is 6 in Lean, 72 in LeanForth. A wrong value against Lean, disclosed in the header (:17-18). I searched Mathlib and its
packages: no `@[export` there. (b) src/rt/interp.fs:27: `interpreter.prefer_native=false` is ignored in silence.
Fix: (a) here, by getExportNameFor?'s export and the image's X records, or both as named rows of slice M2 in
IMPLEMENTATION_PLAN.md (a grep for prefer_native and M2 there finds nothing) and in the user manual.

**F3. Reuse, blocking: a text record is written twice.** src/il/ir-object.fs:72 `put-text` and src/il/seed-read.fs:81
`>text` both allot a count cell and the characters in an il arena. One word in src/il/il.fs, beside `il-allot`:

    : il-text ( c-addr u arena -- text ) >r dup cell+ r> il-allot {: a u t :} u t ! a t cell+ u move t ;

`>text` keeps `decoded` and calls it; `put-text` goes. (Check il-allot's order ( n arena -- addr ) when applying.)

**F4. Reuse, blocking: taking an Option's value is written again.** src/il/program.fs:96 `opt-take` is
src/bridge/replace.fs:180 `option-val` with 0 for the flag, and src/rt/interp.fs:130-131 `need-decl` has the same phrase
inline. One `option-take ( opt -- x | 0 )` in src/rt/ctor.fs; `opt-take` goes, `need-decl` and `option-val` call it.
(`option-held`, uncounted, stays.) check-duplicates.py misses it: the copies are under its size or differ in the end.

**F5. Tests: own faults that no unit test catches** (scratch copy; each run on the module's test files):

| Fault | Where | Missing test |
| --- | --- | --- |
| self call of a run's function not seen as a tail call | emit.fs:175 `calls-self?` | a tail-recursive Decl of 1,000,000 steps in program.fs's test |
| pap of an undeclared callee | emit.fs:328 `unusable?` in `pap,` | such a pap: compiles, raises "unknown declaration" |
| UInt32 unboxed, Float32 boxed by the wrong word | interp.fs:135-141 | eval-const and run-init over every scalar type of both tables |
| environment never given back after the compile | program.fs:123 `env-done` | its count before and after the first call |
| second emitter never freed | program.fs:89 `give-emitter` | the nested-compile test counting allocations |
| folder left open | io.fs:259 `folder?` | many metadata calls under a low file limit |

The first three can give wrong results, so each also needs a planted fault in tests/mutants/faults.d/tr-m1.toml. My
end-to-end probe `PA.rec1` does run the first path and agrees with Lean.

## Low

- L1. program.fs:40-42: "native Lean does not compile, so the heartbeat count is put back". Native Lean does run
  findInterpDecl and getSymbolStem, once a name for each interpreter (cpp `lookup_symbol`, `get_decl`), and they
  allocate. So LeanForth may count fewer heartbeats than Lean. From reading, not measured: correct the comment and
  give the comparison to M2.
- L2. Two environments of one process with one name in two packages: Lean's native-symbol cache is keyed by name for
  the process, so after a module without a package has used the image's `Lean.Json.renderString`, a package's own
  function of that name runs the image's too. LeanForth runs the package's own code, as Lean does when that module is
  imported alone. Record it (BEYOND_LEAN.md); no change advised.
- L3. ir-object.fs:169: nesting has no limit (seed-read has 256). At run's stack sizes 100,000 nested join points read
  and compile; 1,000,000 end in a THROW -2058 (locals stack overflow), which `refuse-read` passes on without the
  declaration's name. The header promises seed-fail. Add a depth count giving outcome full, or say so in the header.
- L4. ir-object.fs:94-158: each row's field count is written by hand and checked by nothing. A defining word that
  counts the pairs (`row{ ' >index 0 expr-i field, ... }row`) would remove that class of mistake.
- L5. tests/forth-quality-baseline.json: src/il/load.fs still allows 3 globals; it has 2 since `why-names` moved.
- L6. tests/il/program.fs, near the end: "the memo program-counts the environment it is of" (a search-and-replace slip).
- L7. After a refused theorem, `#print axioms bad1` still prints "'bad1' does not depend on any axioms". The refusal is
  reported and the result is "failed", and this branch does not change it, but RUN.md should say that such a line
  about a refused name is no evidence.
- L8. PROGRESS-NOTES.md must leave the branch before the merge, as it says itself.

## 1. Trust

The branch changes no file of src/bridge or src/kernel. `add-decl-without-checking` and its elab twin still refuse
always (src/bridge/add-decl.fs:273-274). One file on Mathlib.Order.Basic, run in both: `theorem` under
`debug.skipKernelTC`, `axiom`, `example`, `instance`, `run_cmd`, `#eval`, `native_decide`, `by omega` with its
auxiliary lemma, and `example : False := by simp`. Each declaration was refused with an error line and the run ended
"failed". `#check` lines without an auxiliary declaration, and the error lines of a wrong term and of a failed
`#synth`, read as in Lean (looked at by eye, not by a byte comparison: the file is meant to differ).

## 2. Values

Own modules built with pinned Lean, imported and evaluated with evalConst by one driver, natively and in LeanForth: about
80 result lines, none of them the implementer's. All equal but F1, F2(a) and L2. Covered: UInt64, USize, UInt8, UInt16
and UInt32 literals and wrap-around, Float and Float32 literals, NaN and infinities, big Nat and Int, a structure of ten
fields of every scalar kind updated shared and unshared, products with scalars, join points, a pap of 16 arguments
of 20, closures over scalars, mutual and 1,000,000-step recursion, reset and reuse, a type of 300 constructors, string
and Char matches, HashMap, StateT over Except, tasks, thunks, refs, implemented_by, borrowed parameters, missing
externs (three texts equal), a sorry, a theorem and a noncomputable asked for, a private name in two modules, one name
with different code in two environments, a package function named like an image function, `initialize` and `@[init]`
of String, UInt64 and Float, a failing initialiser, a module-system file at two levels.
Not covered: struct and union returns (pinned Lean's IR has the types, I built no module that yields them; the refusal
is unit-tested), and C++'s 14th expression kind IsTaggedPtr, which Lean's own Expr type lacks (refused as malformed).

## 3. Malformed input

- 20,000 randomly altered Decls of every form but `jmp`, read and compiled, on gforth and gforth-fast: 2,792 compiled, 16,705 refused by
  the reader, 472 by the emitter, 31 ended in THROW -2058 (L3). I take these for objects made cyclic, which a
  module file cannot hold (a child comes before its parent); I did not look at each. No crash, no other THROW.
- A module file rewritten by Lean with one body replaced: exit 5, "refused: the IR of Fuzz.q", and its neighbour ran.
- Truncated `.ir` files and random byte changes of a file were not tried by me (the implementer pins a truncated one).

## 4. State

By reading, but for the nested environments above: the program record is in the context and freed at teardown;
records are keyed by the counted Decl; names are remembered for one counted environment, and the Name objects belong to
counted Decls. After a refusal the stub or the failed mark stays, and no half-made word can be reached. The dictionary
only grows, as the header says. New globals: read-only tables written while loading. No finding. Two *contexts* in one
process were not run. One process that imported nine times, two of them all of Lean, peaked at 9.0 GB: for M4.

## 5. Reuse and Forth style

Searched: LIBRARY_WORDS-style names and shapes by grep over src/lib, src/rt, src/bridge and src/il (text records, Option
values, arena arrays); scripts/check-duplicates.py: 187 baseline groups, none new or grown; check-lib-callers.py: clean.
Findings F3 and F4. The two readers otherwise share il.fs's records and not code: one parses text fields, the other
checks objects by rows; that is not a copy.
Metrics (7 files): 445 words, 81% of 1-2 lines, 18% of 3-5, none longer; no missing stack comment.
Raised baselines, my judgement: ir-object.fs's 28 globals are read-only rows and justified (xt-table.fs holds one token
an entry, a row holds pairs; see L4); interp.fs's second table and emit.fs's `why-names` are justified; program.fs's five
are rt-needs imports, not state.

## 6. Start-up

Measured with other work on the machine (load about 7), gforth-fast: reading lean.seed without compiling 2.8 s; loading all four seeds
without initialisers 21.0 s and 2.1 GB, for 381,809 bodies. So most of the start-up is compiling bodies.
**Cheapest large saving: this slice's own stubs for the seeds.** Index each body's place in the seed, compile it at its
first call. The design measured 6,518 of 66,529 functions reached for Order.Basic's import. Estimate, not measured: from
28 s to about 10 s, and less memory. A saved image would save more, but needs heap objects in the image.

## What was run

Pinned Lean 4.35.0, Gforth 1.0.0 (gforth, gforth-fast), in a scratch copy of the branch
(not kept in the repository). 13 own
faults: 5 caught, 8 survived; one of the 8 is equivalent (names-of makes that memo again), the other 7 are in F5.
check-forth-quality.py: ratchet holds, review log open. Not run: the implementer's suites, the tier, Gforth 0.7.3,
Linarith- or Ring-sized imports, folder listings. The owner's gate does not apply (untrusted code, no kernel change).

## Outcomes (fix round, 2026-12-21, branch `tr-m1-fix`, `0519cfd6..7f3b0cb9`)

The fix commits are not re-reviewed.

- **F1 fixed.** An extern read as a constant, and the closure of an extern without a boxed form, raise Lean's
  "IR of declaration ... not available" text (`no-ir`). A module of the implementer's own (ten values: externs called,
  read and mapped over, Float32 and UInt32 constants, a loop of 1,000,000 steps) gives the same text in pinned Lean and
  LeanForth. Faults `tr-m1-extern-constant`, `tr-m1-extern-closure`; the second path is tested on a stand-in only.
- **F2 refused by name.** (a) The image cannot tell which C names Lean's executable holds (many functions of `lean.h`
  are inline and are none), so a declaration with `@[export]` is refused when it would run: `expG` prints "refused: the
  IR of Fix.expG" and ends with exit 5 (Lean: 6). (b) `interpreter.prefer_native=false` is refused by `eval-const` and
  `run-init` (THROW -4316, exit 5). Both are rows of slice M2, plan 9.4.9k.
- **F3 fixed.** `il-text` in il.fs; `put-text` and the body of `>text` are gone.
- **F4 fixed.** `option-take` in rt/ctor.fs, used by program.fs, rt/interp.fs (two places), bridge/replace.fs's
  `option-val` and one copy more, rt/sync.fs's `option-get-or-block`.
- **F5 fixed.** A unit test and a recorded fault for each of the seven: `tr-m1-self-by-record`, `tr-m1-pap-missing`,
  `tr-m1-unbox-uint32`, `tr-m1-box-float32`, `tr-m1-env-kept`, `tr-m1-emitter-kept`, `tr-m1-folder-open`. The two
  recorded for the tables differ from the review's: `unbox-uint32` is `unbox`, so putting `unbox` in its place changes
  nothing; and `box-float` for `box-float32` keeps the low 32 bits, the only ones a Float32 has.
- **L1** comment corrected, the comparison planned (9.4.9k). **L2** recorded in RUNTIME.md. **L3** fixed: a depth count,
  65,536 at run's stack sizes, and a refusal that prints the limit (`tr-m1-nesting`). **L4** planned (9.4.9k). **L5**,
  **L6**, **L7**, **L8** done.
