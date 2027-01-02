# The kernel bridge (`src/bridge/`)

Part P4a of the translation route ([TRANSLATION_ROUTE.md](../design/TRANSLATION_ROUTE.md)).
Lean 4.35.0 implements some functions on `Expr`, `Level` and `Name` in C++ with no Lean
body. Translated Lean code calls them as `@[extern]` functions. The bridge is a Forth port of
that C++, on the runtime of `src/rt` ([RUNTIME.md](RUNTIME.md)) and the libraries of
`src/lib`. It is untrusted: it is not the kernel and confers no validity on anything.
It shares a process with the kernel, and so does the code a Lean file runs while it is elaborated: such code can write into
the kernel's memory if it sets out to ([ELAB.md](../user/ELAB.md) says what that means for a user; `elab --all` checks
in a process that never ran the file's code, [below](#a-check-in-another-process-than-the-files-code)).
`bin/leanforth run` ([RUN.md](../user/RUN.md)) loads it through `src/load/run.fs`.

## What it provides

Every word below is in the word list `lf-rt` under Lean's C name without `lean_` (`_` as
`-`). The IL binds the extern to it. Each borrows its arguments and gives a counted result,
as the C signatures do. The two exceptions are `instantiate-expr-mvars` and
`instantiate-level-mvars`: they own both arguments and give the pair `(mctx, x)`.

| Words | C++ ported | File |
|---|---|---|
| `expr-mk-data`, `expr-mk-app-data`, `level-mk-data` | `kernel/expr.cpp` 105-126, `level.cpp` 44-52 | `data.fs` |
| `expr-instantiate`, `-rev`, `-range`, `-rev-range`, `expr-instantiate1` | `kernel/instantiate.cpp` | `bvars.fs` |
| `expr-abstract`, `expr-abstract-range` | `kernel/abstract.cpp` | `bvars.fs` |
| `expr-lift-loose-bvars`, `expr-lower-loose-bvars`, `expr-has-loose-bvar` | `instantiate.cpp`, `for_each_fn.cpp` | `bvars.fs` |
| `expr-eqv`, `expr-equal` | `kernel/expr_eq_fn.cpp` | `eq.fs` |
| `level-eq` | `kernel/level.cpp` | `level.fs` |
| `expr-lt`, `expr-quick-lt` | `library/expr_lt.cpp` | `lt.fs` |
| `replace-expr`, `find-expr`, `find-ext-expr` | `kernel/replace_fn.cpp`, `for_each_fn.cpp` | `replace.fs` |
| `instantiate-expr-mvars`, `instantiate-level-mvars` | `library/instantiate_mvars.cpp`, `scope_cache.h` | `mvars.fs`, `scope.fs`, `names.fs` |
| `expr-dbg-to-string` (`Expr.dbgToString`, which `toString` of an `Expr` gives) | `library/print.cpp`, `kernel/level.cpp` 344-384, `util/escaped.cpp` | `print.fs` |
| `kernel-check`, `kernel-whnf`, `kernel-is-def-eq` (`Lean.Kernel.check`, `whnf`, `isDefEq`) | `kernel/type_checker.cpp`, `library/elab_environment.cpp` 48-67 | `ask.fs`, `read-back.fs` |
| `internal-get-option-overrides` (Lean's empty Options, by the export `lean_options_get_empty`; part P3a) | `util/options.cpp` 59-65 | `options.fs` |
| `profileit` (the function run, as with the option `profiler` off, read through the export `lean_get_profiler`; with it on an internal panic; part P3a) | `library/time_task.cpp` 85-90 | `profile.fs` |

`words.fs` holds the import mechanism. `import:` names a Lean function the C++ calls back,
such as `Lean.Expr.app._override` or `lean_assign_mvar`, by its C name or its Lean name.
`bridge-bind` finds every import once the seeds are compiled, before they are initialised
(`src/load/run.fs` sets IL's `load-bind` to it), by `bridge-find`, which the same file sets to
IL's `il-find` (the runtime's words, the not-yet words, the compiled Lean code): the bridge
looks up no name itself, as `tests/core/check_log_isolation.py` requires of every layer but
the runtime and IL, since the bridge will share a dictionary with the kernel; once the
compiled program is sealed,
nothing is bound or added (`bridge-sealed?`), and an import not found THROWs
`bridge-unbound` when called.
`expr.fs` holds the field, data and update words. The update words give back the node itself
when no child changed, as `update_app` and the other C++ update functions do.

## Fidelity to the C++

The port keeps the C++'s order of visits, caches and sharing, so the results match pointer for
pointer as well as structurally:

- Clang evaluates call arguments left to right.
- `map_reuse` runs from the last element back.
- `replace_rec_fn` caches by `(node, offset)` when a node is not likely unshared.
- `for_each` visits constants, bvars and sorts every time.
- `expr_eq_fn` checks the hash first and keeps a pair cache below the root.
- `instantiate_mvars.cpp` has two passes. Its write-backs go through Lean's own
  `assignExp` and `assignLevelMVarExp`.
- Its `lift_fn` keeps an origin map.
- `scope_cache.h` checks generations and walks down after a scope is re-entered.

The caches of the walks over terms live on `lib/duo.fs` (until 2026-12-27 on `lib/memo.fs`),
one table in each call's own record, or in a context's (`alike`, the read-back, the module's
parts): empty when the call begins, given back when it ends, also on a THROW (`finally`). No
entry outlives the object whose address is its key:

| Cache | Key | What holds the key's objects while the table lives |
|---|---|---|
| replace, for each (`replace.fs`) | node, binders above it | they lie below the term walked, which the caller holds |
| equality (`eq.fs`) | the two nodes | they lie below the two terms, which the caller holds |
| levels, pass 1, resolvable (`mvars.fs`) | node, 0 | they lie below the input, the first pass's result or an assignment; an assignment written over is kept in `mv-saved` |
| lift (`mvars.fs`) | node, cutoff and amount | the node is kept in `mv-saved` |
| a lift's origin (`mvars.fs`) | the lift, 0 | it is a counted value of the lift table |
| scope cache (`scope.fs`) | node, binders crossed | as pass 1's |
| patterns alike (`mdata.fs`) | the two nodes | emptied after each answer, also on a THROW |
| a module's private part (`module-parts.fs`) | its data, 0 | it lies in the file's region, which goes after the table |

Each value is counted by its table. `read-back.fs` and the pairs of `staged.fs` have numbers for
keys; the pairs are emptied with the stage whose numbers they are.

Tables that live longer than a walk are memos (`lib/memo.fs`), and also have an address as key:

| Table | Key | What holds the key's object |
|---|---|---|
| `ks-set`, `ks-steps-of` (`session.fs`) | a ConstantInfo | `ks-held`, an array that goes when the session does |
| `cl-marks` (`closure.fs`) | a ConstantInfo | the caller, as long as the closure is open (its header asks for it) |
| `rv-homes` (`recheck.fs`) | a ConstantInfo of the file | its unit's `unit-cinfos` |
| `el-met` (`cli/elab.fs`) | a ConstantInfo of the final environment | that environment; the table lives for one loop |
| `prog-codes` (`il/program.fs`) | a Decl object | the table: `keep-code` counts it |

No result depends on
address order: the values are let go in insertion order, as with a memo.

## Recursion

The walks recurse natively, as the C++ does, instead of on `lib/frame.fs` (the review's M5,
accepted by the lead architect on 2026-12-19). The C++ order of visits is observable in caches
and sharing, and the native form keeps it with no extra state. The cost is depth, so `run`
gives Gforth `-d 64M -r 128M -l 64M` (virtual memory: a run uses only what it reaches). An
overflow is Gforth's THROW (-3 the data stack, -5 the return stack, -2058 the locals stack),
never a wrong result; the walk's records are freed on that path (`tests/bridge/deep.fs`), and
the partial results on the data stack are left, which is accepted because the run then ends.

Depth of `F (F (... leaf))` that each function survives, measured 2026-12-19 on gforth-fast
1.0.0 with `run`'s stacks (`-m 1G -d 64M -r 128M -l 64M`; pinned Lean 4.35.0: the review's
measurement of the same day):

| Function | LeanForth | Pinned Lean |
|---|---|---|
| `expr-instantiate1`, `expr-abstract` | ok at 3M, THROW -5 at 4M | ok at 4M |
| `expr-eqv` | ok at 2M, THROW -2058 at 3M (the locals stack since the re-check's S3; -5 before) | ok at 4M |
| `instantiate-expr-mvars` | ok at 3M, THROW -5 at 4M | ok at 2M, overflow at 4M |

At `-d 16M` the data stack filled first (THROW -3 near 2M for instantiate, 0.5-0.7M for
`eqv`), so `run`'s data stack was raised with its return stack. `eqv` reaches about half of
Lean's depth; the others reach Lean's range. `run-bridge.py --deep` (in `make test-bridge-e2e`)
pins these stacks: `BridgeTest.deepCheck 1000000` runs a term a million levels deep through
`instantiate1` and `eqv` by `bin/leanforth run` and must print pinned Lean's line
(`tests/bridge/fixtures/bridge-deep.expected`). With `-r 16M` it stops with THROW -5, with
`-d 16M` with THROW -3 (fault `bridge-run-stacks-small`).

## Adding declarations

Slices 4a and 4b-1 of the translation route. Lean's elaborator hands each `axiom`, `def`,
`theorem`, `opaque`, `example`, `inductive` and `structure` to the kernel through `lean_elab_add_decl` (`Lean.Environment.addDeclCore`)
or `lean_add_decl` (`Lean.Kernel.Environment.addDeclCore`). Both are `lf-rt` words of
`add-decl.fs`, `elab-add-decl` and `add-decl`; LeanForth's kernel (`src/kernel`, unchanged)
decides, and the word gives back Lean's `Except Kernel.Exception Environment`.

The add path, for a declaration `d` on the environment `env`:

1. **Lean's audits, in the C++ order** (`environment.cpp` `add`, `check_name`,
   `check_duplicated_univ_params`, `check_no_metavar_no_fvar`, `type_checker::check` of
   the constants and levels): `d`'s names not declared yet (`alreadyDeclared`), no repeated
   universe parameter, no metavariable (`declHasMVars`) and no free variable (`declHasFVars`)
   in the type, then in the value, each constant known (`unknownConstant`) with the number
   of universe levels it declares, each universe parameter declared.
2. **The imported constants it needs** (`session.fs`'s `ks-need`, `closure.fs`): each constant
   `d`'s type and value name that the kernel's session does not hold, wherever it came from, is
   read from `env` itself, written with all it needs first, and checked as one step of the
   session, a constant or a whole inductive block. A block that the kernel accepts with a
   warning (its flags or counts differ from those the kernel computed) fails too, as the
   object in Lean's environment is then not the one checked. A constant that fails is remembered, and
   every declaration that needs it is refused by name
   (`LeanForth: 'd' is not checked: it uses the imported 'c', which LeanForth's kernel rejected`).
   The session's base is `Eq` and the quotient, written from `env`; in a file that has not declared them, nothing.
3. **The step** (`export.fs`, `kernel/env-session.fs`): `d`'s names, levels and expressions
   are handed to the session's stage piece by piece (`import/pieces.fs`,
   [ADR 0030](../adr/0030-constants-without-text.md)), its own record as a line of lean4export
   3.1.0's; with `--final` all of it as such lines. It is then checked over a set the kernel admitted (`kss-set`): the library slots and the user
   slots visible to `d`, those whose very ConstantInfo object `env`'s kernel map finds. A library
   constant is checked over the library slots alone. Nothing is checked again.
4. **The insert:** on acceptance the very objects written are inserted
   (`Lean.Kernel.Environment.add` of the ConstantInfo made from `d`'s Val), and the session
   remembers each pointer. `elab-add-decl` then calls `updateBaseAfterKernelAdd`, as
   `addDeclCore` does.

Measured on 2026-12-21 (gforth-fast, load about 10): the closure of one `omega` theorem, 1,495
slots in 1,328 steps, 7.7 CPU s without the sets, against 6.6 s as one export.

An `inductive` or `structure` block goes the same way, with one step more. Its types and
constructors are audited, the constants they name are checked (step 2; the block's own names
are passed by), `inductive.fs` builds its recursors ("Building recursors", below), and one
step of the session checks the types, constructors and recursors together: the kernel builds its own
recursors and refuses the block when the given ones differ (step 13 of
`src/kernel/check-block.fs`). Every member is then inserted, or none: all types, all constructors, all
recursors, but with nested types type by type, each with its constructors and its recursor, and the nested types' recursors last,
as Lean's kernel does (a module file shows the order). A count or flag of the
block's own members that the kernel only warns of (`isRec`, `numIndices`) refuses the block too.

**The quotient** (`init_quot`; [ADR 0037](../adr/0037-quotient-in-the-session.md)). When `env` has it already, nothing changes, as in
Lean. Otherwise `add-decl.fs`'s `quot-refusal` asks what Lean asks, in Lean's order and with its texts: `Eq` there, an inductive type of one
universe with Lean's type and one constructor of Lean's type (whatever its name), then the four names free. `quot-decl.fs` writes the four
constants as Lean does, and four steps of the session check them, `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`, each over those before it: the
kernel's own rules for a quotient record, none new. All four are inserted and Lean's flag is set, or nothing changes. A type that is
not the kernel's own, of which it only warns, is a refusal here. These steps, and `Eq`'s block, are never assumed: `--trust-imports` and the first pass of a
`module` file check them too. What stays different from Lean: over an `unsafe` `Eq` the answer is `not supported` (status 2), and the rule of
`Quot.lift` belongs to the environment that has the quotient, where Lean's kernel takes every environment with an import for one (BI-37).

**Unsafe and partial declarations** ([ADR 0023](../adr/0023-relaxed-mode.md), a proposal the
owner has not approved yet), given alone or as mutual definitions, are checked in Lean's relaxed
mode and then go into Lean's map, as Lean's own add puts them there. They prove nothing:
`unsafe def u : False := u` passes. So the run answers *rejected* for one, and `ks-relaxed?`
says it passed the relaxed check; `bin/leanforth elab` prints
`relaxed (unsafe); proves nothing` for it, never `accepted`. The audit follows `add_mutual`'s order (the
group's rules and each header, then the values with the group's names known), and a constant the
declaration's mode does not allow is refused with Lean's text (`invalid declaration, it uses
unsafe declaration 'u'`; `..., safe declaration must not contain partial declaration 'p'`). The mark
(`export.fs`'s `"group"` member) tells the kernel a partial definition given alone, which does
not see its own name, from a mutual one of one definition, which does. A declaration in Lean's
relaxed mode may use *imported* unsafe and partial constants (ADR 0027; `unsafe def c : Nat :=
unsafeCast (3 : Nat)`, case `unsafe-cast` of `tests/elab/corpus.txt`). They are checked in the same
mode, once, as library steps, and get relaxed slots, never accepted ones; a definition is given to
the kernel as a mutual group of itself. The closure knows who asks (`cl-asking!`, `ks-need-for`): for
an unsafe or partial constant or declaration they are written, for a safe one refused. That no safe
declaration rests on one does not depend on this: the kernel's look-up (`lf-slot-usable?`) shows a
relaxed slot to no safe check, and `tests/bridge/unsafe-imports.fs` asks it with the closure's
refusal out of the way. When it uses a *safe* imported constant that rests on an unsafe one, the import is wrong, and
the refusal says so with exit code 4, as for a safe declaration (case `false-import-by-unsafe`).

**Unsafe inductive types and imported `mutual` groups** (ADR 0023, Amendment 1; `unsafe inductive T | mk
(f : T → Nat) : T`). The kernel checks an unsafe block in the same mode, by all of Lean's rules but positivity, when its
line has the mark `"group":"alone"` (`export.fs`'s `block-mark`), and gives relaxed slots to the types, constructors and
recursors, all or none. The recursors are built as for a safe block; a field has an induction hypothesis only when its
type ends in a type of the block *and* no index of it names the block (`index-mentions?` in `inductive.fs`, Lean's `is_valid_ind_app`). An imported
unsafe type is written as its whole block, whose members must all be unsafe; an imported marked definition as the group
that its `all` list names, in that order (`bx-group`). That list is the file's word: each name in it must be a definition of the same
safety with the same list (`in-group?` in `closure.fs`), else the import is malformed, status 4. A block without all its
recursors is refused too (diagnostic 110): the kernel makes a missing one only for safe types.
The unit tests are `tests/core/unsafe-block.fs` and `tests/bridge/unsafe-blocks.fs`; Lean's answers beside ours are the `ind-` cases of
`tests/core/relaxed/cases.lean` and the `unsafe-` cases of the kernel calls.

A safe declaration that uses an
unsafe or a partial one gets Lean's own refusal (`invalid declaration, it uses unsafe
declaration 'c'`). A mutual block of safe
definitions, an empty one and a mixed one get Lean's own messages. Every limit of LeanForth's
kernel is an exception, never an acceptance: fuel run out (five steps for each
heartbeat of `maxHeartbeats`, so 1,000,000,000 by default and for 0) gives `deterministicTimeout`, a full store `excessiveMemory`, a stack overflow
(THROW -3 or -5) `deepRecursion`, a set cancel token `interrupted`.

`add-decl-without-checking` and `elab-add-decl-without-checking` (`debug.skipKernelTC`, which
Lean's `realizeConst` also sets itself while it makes `d.eq_1` for `simp [d]`, `rw [d]` or
`split`) check the declaration like any other, with the default fuel. Lean never checked
what they refuse, so such a refusal is never counted as one of Lean's.

**Lean's stand-in** (`stand-in-noted`, `user-noted` in `add-decl.fs`; plan 9.4.9zzb). When an add fails, Lean's `addDecl` puts an axiom of the same name in the
Environment (`addAsAxiom`), of the declaration's type or of a type over `sorryAx`. If LeanForth gave no verdict on the declaration (a form that is not supported, or a limit), then a refusal of that axiom is no verdict either: `not supported yet`, status 2, not `rejected`
(after a limit, its status 3). So is the refusal of a declaration whose terms name the axiom, but only where the axiom can be why:

- the kernel refused it (`verdict-exc`), and the exception does not show that the axiom has no part in it. It shows that (`apart-for-sure?` in `fault.fs`, `reason-judged` in `ask.fs`) when the two types that are apart are made of the imports'
  constants alone, without a variable and without `sorryAx`: the axiom has the declaration's own type or one over `sorryAx`, so it cannot have changed these types, and they do not unfold to it. Then it stays `rejected`, status 1;
- its count of universe levels is wrong at the axiom, and that has the type over `sorryAx`, which comes without universe parameters.

What the audit finds otherwise (a taken name, a metavariable, an unknown constant, another unsafe constant) is wrong whatever the axiom is, and stays `rejected`. The axiom is known by its name among those without a verdict and by
its kind. A refusal of anything else stays `rejected`; so does, still, one that comes from the axiom through a declaration that was accepted over it. Nothing is accepted by this rule: it changes the reason of a refusal alone.

### Lean's exceptions and Lean's names

LeanForth's kernel writes a term into its stores without names, and a refusal leaves a code, not the terms. Two untrusted files give Lean's
code back what Lean's kernel has there. Neither changes a verdict: both start after one. (Built 2026-12-24, plan 9.4.9zw and zj, from a design
of four ways that an architect read; a walk in the whole order of `type_checker.cpp` was dropped as a second type checker by hand.)

**The exception** (`fault.fs`). `declTypeMismatch`, `funExpected`, `typeExpected`, `letTypeMismatch`, `appTypeMismatch` and `invalidProj` carry
terms and a local context. The kernel's code already says which of them it is, as it checks in Lean's order. So the refused term is taken
apart in the same step of the session, the Lean expression beside the stored node, and each part is put to the kernel's own inference, whnf and
comparison: down into the first part that is refused when all asked before it pass. No rule of typing is in the file, only the order of the parts:

| Node | Order |
|---|---|
| `f a` | `f`; is its type a `forall` (`funExpected`, with the whole application); `a`; else `appTypeMismatch` |
| `fun`, `forall` | the domain; is it a type (`typeExpected`); the body, with a new local variable; of a `forall`, is that a type |
| `let` | the type; is it one; the value; its type against the let's (`letTypeMismatch`); the body |
| projection | its structure; else `invalidProj` |
| declaration | its type; is it one; its value; else `declTypeMismatch` |

A place counts only when its throw is the one that the code names; else, or below 1,000 levels, the exception stays `other` and is told. What
passed is in the inference's cache, so a part costs about nothing the second time; what is refused is asked again at each level, so the whole look has one amount of
fuel (`look-fuel`, about 4 seconds; a term 20,000 deep took 42 before). Out of fuel or memory is never taken for a refusal: it ends the look without a place. The kernel's refusal of a declaration (`add-decl.fs`) is asked for so afterwards
(`add-settled` in `ask.fs`): the type applied to the value is the term of a question of LeanForth's own, whose notes for the report are
taken back. The report's own text of the refusal stays the heading.

**The names** (`guess.fs`). The type of a variable, of a constant, of an application of one and of a `fun` over these is put together from the
Lean terms themselves, with their names, kinds and metadata. A function's type that is no `forall` is reduced to one by Lean's own steps, on Lean's own terms (`pi-guess`,
Lean's `ensure_pi_core`): the step at the head is in `reduce.fs` (`head-reduced`: beta, a `let`, an `mdata`, a definition; shared with `inductive.fs`), and so is Lean's `cheap_beta_reduce`
for the type of a `fun`'s or a `let`'s body. So a type behind `Monotone f` or a `have` has the `mdata` that Lean's has, or none as Lean's (three files of Mathlib, 2026-12-25: 13 exceptions of
`to_dual`'s first attempts, one of them with an `mdata`). Another step (projection, recursor, a `let` around a type that uses its variable) gives no guess. It is a guess: it is given only when Lean's `==` says that it equals what
the kernel found, but for the metadata, which the guess has as Lean has it. A normal form that equals the term asked about is that term. Every other binder is `x` and explicit, and told.

**What is told, and what is not.** `kernel-lost-each` has a fourth name, `Lean.Environment.addDeclCore`, for an exception that can be another
than Lean's: every one of an inductive declaration and of a mutual one after its own rules (`with-own?`), as Lean goes through the members in another order and has
sentences of its own; one whose place was not found; an unknown constant, a metavariable or a wrong universe
level in a term where Lean can come to a type error first, or in a value whose type is not surely one (`surely-type?`: a sort, or a constant whose type is a sort, for a theorem `Prop`);
that of an unsafe definition's value, whose Environment has the definition in Lean; and a type that the guess does not fit, when an `mdata` may have been in it (`made-lacks?`, by `mdata.fs`). The status is then 2,
also when Lean reported an error, which the other answer can have caused; 1 only when a declaration of the file is itself rejected. `kernel-bare-each` has it for a given type with made-up names, and for one that was reduced (`names-lent?`): Lean's caches of normal forms find a type by `==`, so that of an earlier constant can lend its names (corpus case `kernel-lent-names`), never its `mdata`, which `==` compares. It has it, too, when the names are the guess's but the term has two binders that are equal by `==` and not the same
(`names-shared?`): Lean's cache of types finds a term by `==`, so the second gets the names of the first; but for the type that `Lean.Kernel.check` answers this counts as an answer that can be another (`kernel-lost-each`, status 2), since the code that asked is the file's own. More is told than differs, in both.
The fourth name is told, too, for a declaration, accepted or refused, that nests deeper than 16 times the recursion depth given to `addDeclCore` (`depth-settled`): Lean's kernel counts its calls of `infer_type_core`, `whnf_core`
and `is_def_eq_core` in each other (`scope_rec_depth`), LeanForth's counts none (BEYOND_LEAN BL-9). `nests-past?` (`nests.fs`) counts the calls of the first alone and, as Lean's cache does, goes into a term once for all that are equal to it by `==`, in the type and the value together. A tower of `Nat.succ` is told from the very depth at which pinned Lean refuses it (320 at depth 20, 1,600 at 100). Not told: a depth that only `whnf` or the equality test reaches, and a
heartbeat limit that ends one kernel and not the other (plan 9.4.9zz). Told for nothing, near the limit alone: a refused declaration whose fault Lean finds before the deep part (but for a name that is taken), and one with a deep term over a bound variable that stands again below a further binder, where Lean has a free variable and its cache (`fun x => H (f^12 x) (fun y => f (f (f (f^12 x))))` at depth 1).
A fifth name, `Lean.Kernel.getDiagnostics`, is told when a declaration is added to an Environment whose `diagnostics` are on.
Not told: the numbers in the names `_kernel_fresh.N` of the variables in an exception's context. Lean counts all that its
check made until the throw, so the number needs Lean's whole run, with its caches.

### Questions to the kernel

`ask.fs` answers the questions of Lean's code about a term over an Environment and a local context: `Lean.Kernel.check` (its
type, the whole term checked), `Lean.Kernel.whnf` (its weak head normal form) and `Lean.Kernel.isDefEq` (of two terms, which go
as one application, never typed). The kernel here checks one declaration in one slot, so a question takes a slot of its own that
**always ends rejected** ([ADR 0012](../adr/0012-checked-environment.md), Amendment 4). `session.fs` alone says so: the
session's check word is `judge-slot`, which takes a waiting question, runs it and ends the check with `rejected`.

1. **Before the kernel.** `toKernelEnv`; then the refusals that touch nothing: the session at work (`ks-busy?`), hidden
   parts of the imports not read. Lean's own refusals of a metavariable, a loose bound variable, an unknown free
   variable, a missing or unsafe constant: exactly Lean's when the term is that one node, else told as an error that can be
   another (`audit-refuses`), as Lean names the first fault it comes to. A free variable that only a local's type or value has and the
   context lacks: no answer, as Lean's `check` never looks there.
2. **The term.** Closed over the locals it reaches, through types and let values, as `fun` and `let` (`lctx.fs`). The
   rest of the context stays out: its types can hold metavariables. Every universe parameter met is declared.
3. **The step.** `ks-ask` writes it as the value of a theorem whose type is `Prop`, which the ordinary check would
   reject too. In the check the binders of the locals are entered without a check of their types, as Lean has them in
   its context; the question's job is done on the rest (inference, `lf-whnf-on`, the comparison) and its result read back
   (`read-back.fs`) as a Lean object into a cell. A no of `isDefEq` counts only when the kernel decided it.
4. **The answer** is read from that cell and from how the check ended before it was rejected, never from the outcome.
   Without one: for `check`, when the kernel gives a rule, Lean's exception with its terms (above), or, when its place is not found,
   `other` with Lean's heading, told as an error that can be another than Lean's (`kernel-lost-each`, status 2); else `other "LeanForth: Lean.Kernel.X has no
   answer: ..."`, noted (`rt/io.fs`'s `io-asked-noted`), so that `elab` ends with status 2. A THROW of a kernel word breaks the session, as in a
   declaration's check; only the reading back is caught.

What it leaves: the slot, without owner, and the imported constants it needed, checked and counted as a declaration's.
**A question changes nothing for a later declaration** (`ks-apart`):

- It is asked over the file's own imports. Lean's front end marks the Environment that it imported persistent before any code
  of the file runs (`Environment.lean` 2403), and the runtime holds the first object given to that word (`runtime-first-marked`; it marks
  nothing); every Environment
  made by adding to it shares its map of the imports (`file-kenv`, `imports-of`). Over another map (one changed by hand,
  or of `importModules` or `mkEmptyEnvironment`) only a term that needs no constant has an answer, also when the session
  has the constant already: it would be the file's, not the asked Environment's.
- A constant that the session does not know and the file did not import, put in without the kernel, is refused before it is
  written (`strange?`). So each constant that a question adds rests on the file's imports alone, as a declaration would have added it.
- After such a refusal, or a THROW, what was met and not written is forgotten (`cl-forget`). A refusal by the kernel is kept:
  the import is at fault, for a declaration too.
- The first check of a `module` file notes no name for it, and looks for hidden constants in the modules of the file's own
  imports, whoever asks first (`parts-ready`).
- A session that it opened over an Environment without the quotient is closed again.

What is left: the room its slot takes among the session's expressions; and in a `module` file a hidden constant that a question
needed counts as one that a declaration needed, so a declaration of the same name is then `not supported` (`ks-clash`).

**Differences from Lean.** The stores have no binder names and no `mdata`: each binder of an answer that `guess.fs` cannot name is `x`, with
the default binder info, and `kernel-bare-each` then gives `elab` a line for its report; the status stays. An `mdata` counts for
Lean's `==`, so an answer that may have lost one is noted apart (`kernel-lost-each`), and the status is 2. `mdata.fs` says when: the term under
each mdata node of the term asked about (with its free variables, and of its locals' types and values), and of every constant that the check looked up by name (the only ones whose type, value or
rules it can have copied: the check's candidate lists its look-ups; a constant's type for `check` alone, as `whnf` copies none), is a pattern (for `check`, when one matches, a second step infers
the type without checking, and only what that looks up counts, not what was unfolded to compare two types), whose bound variables stand for anything, and
the answer has a node that matches one (but for the head of a normal form and of the term it is of, where Lean strips it). A match can be chance. Most
mdata are the `@&` of a binder's type, matched with the types of binders alone. One around nothing but a
parameter (`@& α`, `inaccessible(n)`) matches every node of an answer, so each answer made of such a constant is told; and one around a
`fun`, or around one applied, since it stops Lean's `cheap_beta_reduce`. Two binder types leave their binder and are matched with every node: that
of a `fun`'s variable in the question's own term (`infer_lambda`; types of a constant's own terms are never inferred), and a field's
in its constructor (`infer_proj`). The stores have no nondep flag either: a `have` is a pattern like the term under an mdata. When a term has two faults the exception can be the other one, as
metavariables and constants are looked for first (told, status 2). A universe metavariable, which Lean's kernel takes, is not answered.
Lean's kernel puts a term that `check` refuses (a metavariable, an unknown constant, a wrong type) through `whnf` and `isDefEq` all the
same; here such a question has no answer when the audit or a rule refuses it, never a `false`: always for a metavariable, an unknown or
loose variable or an unknown constant, while a wrong type that the reduction does not meet leaves the answer Lean gives.

**Differences from Lean** (each pinned by `tests/kernel-calls/differences.txt`, a unit test or a case of
`tests/elab/corpus.txt`):

- The kernel's refusal of a mutual or inductive declaration, and one whose place is not found, is `other` with
  Lean's heading and the declaration's name, such as `"declaration type mismatch in declaration
  'W4'"`, where Lean's exception has terms: told, status 2 (above).
- `thmTypeIsNotProp` is given with Lean's constructor; the loose bound variable refusal with
  Lean's exact text.
- Where the type has a kernel error and the value an audit error (or a type error comes
  before an unknown constant in the same term), Lean may report the other one first: told, status 2.
- Names are printed without Lean's `«»` escaping, but an empty part is `«»`, as the C++ writes it.
- A name part or a number too large for a cell ends the step without a verdict
  (`other "LeanForth: 'n' is not checked: the kernel's step ended without a verdict: unsupported"`).
- An unsafe block is refused where a field's type names the block and ends in a recursor, a projection or a constant
  of the quotient applied to something, as the builder of recursors does not reduce these: not supported, status 2.
- The quotient over an *unsafe* `Eq`, which Lean accepts, is refused: not supported, status 2 (ADR 0037, Q5).
- A refused mutual declaration is named by its first definition, whichever one failed.
- An inductive block whose header or field shows its binders, or the type it ends in, only after
  a match or a projection is reduced is refused where Lean accepts it (`other "LeanForth: 'W'
  is not checked: its recursors were not built: 'W.mk' shows a binder or its target only after reducing a
  match or a projection"`; cases `gap-ind-field-proj` and `gap-ind-header-proj`). None of the
  4,503 safe blocks of Mathlib outside Lean's own library needs it (a Lean probe of the same algorithm).
- An inductive block with an mdata node (Lean's `@&` makes one) where Lean's kernel reads the
  block as written is refused (`.. 'R.mk' has metadata (@& makes some) where Lean reads it: not
  supported yet`; 17 cases `mdata-ind-*`, front-end input 46). Lean refuses 13 of the 17 with its
  own rule and accepts 4. LeanForth's kernel sees no mdata, so it cannot tell; plan 9.4.9n. The
  places are listed under "Building recursors"; mdata anywhere else is accepted.
- A structure in `Sort (imax u 1)` with a field of type `α : Sort u` is refused, where Lean accepts
  it: LeanForth's kernel gives no verdict on the levels (diagnostic 36; case `gap-ind-imax`, plan 9.4.9o).
- A field that is ill typed and grows at each reduction is refused with Lean's heading only
  (`other "function expected in declaration 'W'"`, where Lean gives `funExpected` with the terms;
  case `bad-ind-field-grows`).
- Some refusals of an inductive block name less than Lean's, because LeanForth's kernel does
  not give the part back: which field's universe is too big, the auxiliary constructor of a
  nested type, the type applied to wrong parameters in a mutual block, the nested type whose
  parameters hold a local variable. These texts begin `LeanForth:`.
- A declaration named `Name.anonymous` is refused, failing closed
  (`other "LeanForth: '[anonymous]' is not checked: the kernel's step ended without a verdict:
  invalid"`),
  where Lean accepts it: the importer reads name 0 as no name, and the importer is outside
  this slice (no front end gives such a name).
- A constant Lean code inserted without a kernel check is checked when a declaration needs it,
  and refused if it is wrong, where Lean accepts it; `elab` reports each one left unchecked.

### No other task runs in a check

The records of an add and of a question (`kd`, `aq`), and the kernel's session, are one per context. Lean's tasks share
the one thread ([RUNTIME.md](RUNTIME.md#tasks-on-one-thread)), so Lean code called inside a check could run another
task, and that task could add a declaration of its own: until 2026-12-23 such an add ended the outer one with a fault, or had
its refusal booked under the wrong name. No case was found where a wrong declaration was accepted, and no file that does it by itself.
`unswitched` (`rt/tasks.fs`) now runs each entry into the kernel: the whole of `guarded` (every add), a
question after `toKernelEnv`, and the whole of `recheck-over`: the second check of a `module` file, and with `elab --all` the check of every file handed over. There the copy that
ran the file's code reads the alarm below as well (`?undisturbed`), before it hands anything over, and says it on the stop's line.

- **While it runs no task does.** A wait for a task not finished is refused before any task leaves its queue
  (`INTERNAL PANIC: a task was waited for while the kernel was at work`); a look (`IO.hasFinished`) only reads, however often;
  a `sync` task that a finished or freed promise wakes is queued at the highest level instead of run at once.
- **A second lock that does not rest on these:** the number of tasks run and the running task are compared before and after.
- **Either alarm stays set** (`pin-broken?`), since a THROW can be caught on its way: the reading back of an answer makes
  one of any THROW (`answer-read`). `elab` asks for it before it reports anything: status 5, "another task was to run while the
  kernel was at work; nothing of the file counts", whatever else happened.
- What may wait comes before: `toKernelEnv`, whose task is another declaration's. A lock around it would refuse right files. The one call of it
  inside (`file-kenv`) is for the Environment that the import made: its `checked` is finished from the start (`Environment.lean`, the field's default).

When Lean is done no task may still wait (`?none-waits`, at the end of `elaborated`, and again before a second check).

A new entry into the kernel goes through `unswitched` too. Tests: `tests/bridge/pinned.fs`.

### The constants of the finished file

Lean code of a file can add a constant, have a theorem checked over it, take the Environment back, add another constant
of the name and put the theorem there again without the kernel (`Lean.Environment.setCheckedSync`, private, but reachable
from any file). Pinned Lean accepts such a file and names no axiom. LeanForth's kernel accepted the theorem too, over a
constant that the finished file does not have. So a declaration is reported as accepted only when every constant it rests
on, all the way down, is what the final Environment has under that name. `settled.fs` asks this of each slot of the session
that is reported, in files with and without a `module` header, before `elab` prints a line:

- a slot's own constant is the same when the final Environment has that very object, or an equal one (`compare.fs`'s
  `same?`: every field, binder names apart; the constants the two name are asked about by their own slots). An
  import's is compared in the same way with the constant its library slot was made of (`ks-library-of`). In pass 2 of
  a `module` file `recheck.fs` compared the imports that the file sees; one it does not see is changed when the
  finished file gives its name to another constant (an equal theorem is the same);
- in a file without the header an import must also be what its own module holds (`module-holds?`, `recheck.fs`): the module that
  `const2ModIdx` names, in the data that Lean read, or an equal theorem. Lean code can replace an import before it is used and leave
  it so; whoever imports the file gets the module's constant. (With the header pass 2 checks over the modules' constants anyway.)
  The modules of both are those of the file's text (below, "The imports of the file's text");
- a slot rests on what the slots it uses rest on, those that the kernel looked up on its own account too
  (`ks-looked`): a string literal stands for `String.ofList [Char.ofNat 97]`, whose constants the declaration does not
  name; the members of a block or a mutual declaration count as one.

One over a changed constant is refused, status 2, with that constant's name; so is one over a constant that the
finished file does not have, but for an `example` that is not in the finished file, as none is: Lean adds helpers for
it that it drops with it. A relaxed declaration and Lean's axiom for a refused one prove nothing and are not asked. In
a run cut short there is no finished file to compare with.

Lean code of a file can make a second Environment (`importModules`), whose ConstantInfos are other objects for the same
imports. The session has one library slot a name. A constant met again under a checked name counts as that one when it is
equal (`same?`); what it uses was met before
it, so the two agree all the way down. (Not where Lean code changed the map by hand under a constant that was met: a later
declaration is then checked over the first one, and what `settled.fs` finds at the end decides.) A constant of that name that is not
equal is refused as not supported, and so is every declaration beside a library slot of a name that the file declares
itself (`ks-clash`): the kernel admits no set with both, so it has judged nothing and nothing is called rejected.

Lean writes a module file from the file's own map alone (`map₂`, `mkModuleData`), and `find?` looks in the imports' map first. So
before a line is printed `elab` asks that the accepted constants found in the final Environment are those of the own map, each
there once; else nothing is judged, status 5.

**The imports of the file's text** ([ADR 0024](../adr/0024-two-checks-of-a-module-file.md), R10; proposed). Lean code of a file can change the header of its environment, the
list of what it imports among it, or put the whole environment of a second import in place. `text-imports.fs` compares with the header that Lean's import of the file's text
made: that of `file-kenv`, the first Environment that Lean's front end marks persistent, before the file's
first command. `text-imports?` asks that the finished file has the very same arrays of imports, modules, data and regions, in the kernel's copy of the header and in `env.header`, which
Lean's writer reads. `?text-imports` (`cli/elab.fs`) asks it after the second check, so that a rejected proof is told; else nothing counts, status 2. Not covered: code that writes into memory, code that an
import runs while it is read, module files changed on disk (by the file's own code during the run too), code that acts otherwise here than in Lean.

### A file with a module header

Slice K3. Lean gives a file that starts with `module` the exported view of its imports: a theorem is an axiom there,
a body that is not exposed is missing. The real constants are in the private parts, which Lean has mapped too
(`header.regions`). `elab` makes two passes.

- **Pass 1** (`exported-pass`) is the add path above, over the Environment Lean gives it. Its answers serve Lean's code only. Every imported constant or
  block is *assumed* (`ks-assumes!`, `session.fs`; [ADR 0024](../adr/0024-two-checks-of-a-module-file.md), the last amendment): `new-unit` takes its step with
  `ks-assuming` set, and `judge-slot` ends it after the structural audit (`judge-assumed`; a block's shape is taken from its own record). The slot serves later checks, but is
  no verdict. Two locks say so, each with status 5 (`cli/elab.fs`): `?none-assumed` asks the session's count (`ks-assumed#`) before each line of `held-one`, and `?judged` the mark of each
  slot (`ks-assumed?`) that the declaration reaches. A name that the Environment lacks (`IO.Promise` names a private constant) stays a name: the closure asks `unseen?` (`cl-bare!`), which gives it one
  slot, an axiom's line that is refused unread, so that the stage knows the name and no set has it. The kernel's refusal there is Lean's `unknownConstant` (`unseen-exc`).
  But every library slot is in every set, also one that another Environment of the file's code brought: `judge-slot` goes through what each check and question looked up (`strays-noted`, the candidate's look-ups), and `ks-ended`
  makes the outcome unsupported when the call's Environment lacks one of them (`ks-strayed`, its name). A missing *member of a block* is a limit of
  LeanForth's (`unexplained?`); any other refusal of the audit is the import's own fault. After one of the file's own ran out of more than `late-fuel` steps, the later ones have that many (`ks-ended`, `own-budget`).
  The find hook (`exported-finds`) is the Environment's, but before an unsafe or partial constant is refused under a safe import it asks `sole?`, so the modules are read for that refusal alone.
  Every `ks-over!` clears the rule.
- **With `--trust-imports`** no pass 2 follows and the rule is off (`lone-pass`): the imports are checked over the exported view. A refusal of one there is LeanForth's limit, never the import's fault.
  LeanForth's kernel checks a body that the file sees, so a hidden constant that it names is an axiom, of the type in the private part, and `unsafe` when the constant is unsafe or partial
  (`as-axiom`, as `addDecl` writes it). A safe body over such a one is refused as in pass 2: the one refusal that is told as the import's
  fault, status 4 (`cl-withheld?`, asked by `told?`). Before that the modules that Lean left out are read (`sole?`, below). A private theorem that the file
  sees with its proof (`backward.privateInPublic`) is an axiom too: the proof may need a hidden body.
- **The view.** With a pass 2, no slot of pass 1 is ever reported. The add path refuses the exported view (`parts-hidden?`, told by the
  Environment's own header) in every file but one whose `module` the front end's parser reads, and that file is
  reported after pass 2 or not at all. File code that reaches Lean's private parts (`import all Lean.Environment`) can
  forge that header. An imported theorem then counts as an axiom, as if the file had declared it: what rests on it is
  `accepted; NOT PROVED: depends on` its name, status 0, or 6 with `--strict-axioms` (case `forged-header`).
- **Pass 2** is `recheck` (`recheck.fs`), after `runFrontend`. It turns the slots of pass 1 into units (one
  declaration, or a block whole), closes the session, and checks in a new one each unit that the final environment
  holds, each `example`, and what those rest on, in the order of pass 1. For such a file
  `cli/elab.fs` takes every accepted declaration, its axioms and the counts from this pass's slots alone; it lists
  the refusals of both passes.
  An unsafe or partial declaration is checked again in Lean's relaxed mode, a `mutual` one whole, and stays `relaxed`,
  never accepted. A safe constant of an import whose private part rests on an unsafe or partial one is refused, and so
  is what uses it.

Which constant a name means depends on who uses it. In a declaration of the file it is the file's own when pass 1
rested on that very object, and an import's otherwise; a constant that Lean code put into the file's map without the
kernel is refused, whether it is still there at the end or not. For the second case pass 1 notes the object that its Environment had for each name a
declaration uses, and pass 2 asks that the final Environment has the same: file code can add a constant, or take
another Environment, for one declaration and go back.
In an imported constant it is always an import's. An import's constant that the file sees comes from the private part
of exactly the module that `const2ModIdx` names (of a theorem that several modules prove, the module whose object the environment has: ADR 0025, B-k), and must be what the file saw: the same object, or an axiom or
a theorem of equal type and universe parameters. One that the file does not see is found by name in all the private
parts, those of the modules Lean left out too. Two constants of one name are one only as equal theorems
(`subsumesInfo`); any other two are refused where they are used, both modules named.
One word asks for that, `sole?`: it reads the modules that Lean left out, once, before a constant of an import is taken, since an import can mean
the one of that name in there. Pass 2 asks it of every name (`real-new`), and so does the pass of `--trust-imports` (`barred?`); pass 1 reads no module. A module that cannot be read refuses each name, as a limit of LeanForth's.

**The file's own public part** ([ADR 0024](../adr/0024-two-checks-of-a-module-file.md), R9). What a `module` file that imports this one reads is
not the kernel's environment but what `mkModuleData` takes from `env.setExporting true`, and Lean code can give the two different
constants. `cli/elab.fs` calls Lean's `mkModuleData` on the final environment at the exported level (`public!`, while the file's code is
still let run: Lean's writer calls predicates that a file can register), and `settle`
compares each constant with the one the finished file has under the name inside it (`shown-as?`, `compare.fs`): the same, or an axiom of the same type
that is unsafe just when the constant is unsafe or partial (`hidden-as?`). A slot whose constant is shown otherwise is *misshown* and refused,
status 2, with every slot that rests on it, relaxed ones and Lean's stand-ins included; a name that the finished file
lacks, or gives to an import, has a line of its own (`strays-each`). A part that cannot be read leaves nothing judged, status 5.
`module-export.fs` and `library-session.fs` (`check --olean` without and with `--session`, every module read: `module-agrees`) and `compare.fs` (`--compare`, the file named) ask the same of the
parts on disk with `unlike-each`, before a constant is written or compared; there it is malformed, status 4.

**Handed over** (`elab --all`, [ADR 0025](../adr/0025-library-checked-once.md)). The process that ran the file's code decides what its code alone can
show, by the same words as `elab FILE.lean` and before it hands anything over: that no copy of the header was changed (`?own-header`), that the
own map and the imports' modules are readable (`?paired`, `?readable`), which names the public part misshows (`public-judged`), and whether the file still has the imports of its text (`text-imports?`). It hands over
those names, and that answer on its last line; the checking process marks its own slots of the names (`units-settle`) and refuses as above, and asks the answer after its check
(`?text-imports`), so that a rejected proof is told in either way. None of this makes
a declaration accepted that the kernel refused. But it is the word of the process that ran the file's code: code that leaves such a name out, or a refusal, gets
a better status for its file than it deserves. `--compare-all` finds that, as it asks the parts of Lean's built module (`units-compare-with`); without such a module the report says that the declarations were checked "as the file's code handed them over".

**With `--trust-imports`** ([ADR 0026](../adr/0026-trusting-the-imports-of-a-module-file.md)) there is no pass 2: `imports-judged` (`cli/elab.fs`) calls
`imports-believed` (`believed.fs`) in its place, and the slots of pass 1 are the verdicts.

- *Believed* is a library slot that is an axiom and whose constant in the private part of its module is none and has the same statement (`hides-proof?`, by `shown-as?`), and is not unsafe or partial, whatever its axiom says (`proof-behind?`).
  A constant that is an axiom there, `unsafe` or `partial` behind a safe axiom, of another statement, or missing, counts as an axiom, so a gap here gives NOT PROVED and not less. `believed?` is asked by
  every word that reads a slot's axioms (`unlisted?`, `.axiom`, `j-axiom`).
- `settle` runs as for every file, with a rule of its own for the imports' slots (`imports-shown`; the other two are `imports-real` after pass 2 and
  `imports-whole` in a file without the header). The object that a declaration's name meant in pass 1 (`meant`) must be the final Environment's; the
  slot's constant must be what the module's data shows, the data that Lean read (header field 6), or the axiom in place of it, or a theorem that a later module shows and that the module named hides
  with the same proof (`hidden-twin?`); a slot that the file does not
  see must be the axiom in place of the private part's constant.
- The modules are those of the file's text: `imports-believed` asks `text-imports?` (above) before it reads one, else status 2.
- The index of the modules is made once, over the Environment that the file's own import made (`parts-ready`, `file-kenv`), so an environment that Lean code of the file imports itself
  does not come into it. The final Environment's header must have the arrays of regions, modules and data that were indexed (`same-reads?`), else nothing counts, status 2. Since `text-imports?` is
  asked before, that is a second lock (plan row 9.4.9zy).
- The report has its words from one place (`accepted-text`), and `report` sets status 6 before the first line, so that no path gives 0.

`module-parts.fs` reads the parts and holds the index; the writer of `check --olean` uses it too. So does
`library-session.fs` (`check --olean ... --session`, ADR 0025 slice 1), which checks a whole library with this session, each
module as soon as it is read; it counts as accepted what the kernel's slots say (`ks-accepted#`), and its other counts, made one constant at a time, must
add up with that to the constants met (`lib-balanced?`), else the command reports an internal fault. A constant that its own
dump did not write (a constructor or recursor that the block of its type does not have) is refused by `closure.fs`
(`must-be-written`), for every caller. A theorem that an earlier module has too, with another
proof, has no slot of its name: `second-proofs.fs` checks that proof as a step under a number for a name (`ks-run-apart`), over the library's slots, and then asks the
kernel's record of what each step used whether, within the module, the proof leads back to its own name. The session takes
pass 2's lookup, its rule of visible slots and its test of the names a declaration uses by `ks-over!`.

### Times and the comparison

`times.fs` is `elab --times`: a stopwatch (`lib/stopwatch.fs`) whose parts are entered at five places: the seeds, `profileit` of
Lean's category `import`, `ks-need` and the opening of a session (imported constants), `guarded` and `verdict-now` (the file's own).
Nothing reads it but the report. `compare.fs` is `elab --compare`: the final environment's own constants beside those of
the module file's private part, read by `module-parts.fs`'s `mp-file`, field by field, expressions by `same-by?`: first with binder names, kinds and hints, then
with the names but for the numbers in those that Lean makes up (`expr-renumbered` of `eq.fs`, `like-name?` of `level.fs`), then without names, kinds and hints.

### A check in another process than the file's code

`elab --all` ([ADR 0025](../adr/0025-library-checked-once.md)) runs a file's code in one copy of the process and checks what it declares in another.

- `units.fs` alone writes and reads the text between them. The writer runs after pass 1 and tells each unit `recheck.fs` would check, as the lines of its export; what each imported name
  meant, as the address of the object (all copies have the module files at the same addresses); the refusals; the names of constants no slot holds, or that stand beside an import; those that the public part misshows; and how many constants the file ended with.
- `units-check.fs` is `recheck.fs`'s check over that text: `recheck-over` takes a *source*, a table of eight words, and Lean's Environment is one source and the text the other. Nothing in the text is believed: a name must mean the
  very object that one of the file's imports has for it, a declaration goes to the kernel as lines, and a text that is cut or of another form is refused whole.
  Of an imported constant that no unit names, but one that they name rests on, the text says nothing: in a `module` file it is compared with the exported part of its own module (R6), which the checking process has read itself.
- `kept.fs`, `kept-doubles.fs` and `kept-store.fs` keep which proofs of the imports were accepted ([ADR 0029](../adr/0029-kept-results.md), `elab --kept`). A *row* says of one theorem of one module that the kernel accepted its proof and all it rests on, inside that module and what it imports; it is found only by a SHA-256 over those files.
  A theorem with a row goes to the kernel as an axiom of its statement (`ks-stated!`, `session.fs`); its object stays the real one. `units-check.fs` decides whether a file may use rows at all, and `whnf.fs` notes when the kernel wanted the inside of such a theorem: then an answer other than "accepted" says nothing and the check is made again.
- `replaced.fs` says which imports the finished file has otherwise than their modules, by the question that `elab FILE.lean` asks (`own-state`, or `agrees?` in a file with the header). The text names each, and
  `units-check.fs` refuses what rests on one (`handed-real`), also when the file names it only through another import. In a file with the header all constants of the imports are asked, but only when the file's code made another map of them or of their modules' numbers (`const2ModIdx`; Lean's own maps are the same objects from the import to the end) or declared an import's name. The constants come from the modules themselves: an import that the map of numbers gives no module, or one without that constant, is told as well.
- `staged.fs` holds declarations as the numbers of a stage and compares them; `units-compare.fs` compares the file's constants with a module file so. What the lines lack (metadata, a `let`'s nondep mark) is not compared there.
- `renamed.fs` holds which made-up number of a file goes with which of Lean's module, one to one, and compares names so; `inits.fs` reads from a module's data which program `initialize` leaves for which constant; `paired.fs` uses both for the constants that only one side has: a program of `initialize` or `register_option`, whose own name holds a number made from the command's characters ([the five conditions](../user/ELAB.md#programs-of-a-command)). As objects (`eq.fs`'s `expr-by-names`) and as lines (`staged-renamed?`) the answer is one. The entries come from the environment of the process that ran the file's code, by Lean's `mkModuleData`, and are handed over as the lines `b` and `t` of `units.fs`.
- `load-ahead.fs` has the module files behind a file's imports read by the workers of the job pool, before Lean's loop asks for them ([ADR 0041](../adr/0041-loading-with-workers.md)): which modules and which files of each, by the rules of Lean's `importModulesCore` (`need-of`), one job a module; then no worker is left. `rt/region-ahead.fs` hands them over. A worker writes to nothing but its own context: `tests/bridge/load-closed.fs` runs it with the dictionary closed to writing. For a list, `lines-ahead` takes the imports of all files.
- `snapshots.fs` holds what more than one file asks of a command that Lean ran: what a `SnapshotTask` came to (`task-result`), and whether a `MessageLog` has an error (`errors-in?`).
- `module-view.fs` lets one index of every module read answer for the imports of one file (`mp-view`): the same constant for a name as if only these had been read.
- `library-plan.fs` checks, in the process of the run, what a file's built module needs (`library-plan`); it decides about time only. `taken.fs` says which of these slots a file's check may go on over: whole steps, each slot
  the object that `handed-real` gives this file for its name, and all that it rests on likewise. `session.fs`'s `ks-go-on`, `ks-take` and `ks-slots-each` are the session's side: from then on no other slot of the library is seen by a loop or a set. The kernel itself asks for each set that all it rests on is in it.
- `cli/elab.fs` has the two halves, `elab-first-half` and `elab-second-half`; `cli/elab-all.fs` makes the copies (`lib/copies.fs`). `rt/region.fs` keeps every module file read (`regions-keep`) and then refuses any other (`regions-only-kept`).

## Building recursors

Lean's kernel gives back the recursors it generates; LeanForth's compares given ones and gives
no terms. So `inductive.fs` builds them on Lean's objects, as `kernel/inductive.cpp` does,
binder names and binder kinds included, and the kernel judges the result. The builder is
untrusted: a wrong recursor is refused, except in what the kernel does not compare: the names
and kinds of binders, which the comparisons with pinned Lean below cover, and mdata nodes.

The kernel never sees an mdata node (`export.fs` writes the term under it), but `inductive.cpp`
reads parts of a block as written, where one counts. The build stops at one in these places
(lines of `inductive.cpp`), and only there:

| Lines | What Lean reads as written | Effect of an mdata node in Lean |
|---|---|---|
| 1141 | the binders of the parameters in the first header and each constructor | refused |
| 473 to 600, 606, 757 | a constructor's binders | refused |
| 383 | a constructor's target: its head and parameters | refused |
| 146 | an occurrence of the block in a constructor: its head and parameters | refused |
| 1059 | the parameters' binders of a nested type and its constructors | refused, "ill-formed declaration" |
| 1025 | the head of a nested occurrence | not taken as nested |
| 1087 | two nested occurrences compared | two types, not one |
| 344 | a field's type a function (`isReflexive`) | `isReflexive` false |
| 573 | a field of a proposition among the indices | eliminates into `Prop` only |

For 573 the build also stops when the marked field is itself a proof, where it makes no difference.

A nested type's names `T.rec_1`, `T.rec_2` are looked up in Lean's environment after the kernel's
run and before anything is added, as Lean looks them up last; `T.rec` is looked up before.

1. **Types and nested types.** The block's types are applied to the parameters. Each nested
   occurrence `J Ds` (a type declared earlier, with the block inside `Ds`) adds `J`'s block as
   further types, in the C++ order; their recursors are `T.rec_1`, `T.rec_2` and so on.
2. **Telescopes** (`lctx.fs`): a type's indices and major premise, a constructor's fields, a
   recursive field's arguments. Headers and fields are reduced by beta, let, mdata and the
   unfolding of definitions, at most 100,000 steps a block (after 1,000 the kernel first checks the
   types and constructors, since an ill-typed term may grow at each step); past that, or where only a match or
   a projection would show the binder, the build stops and the kernel is asked for its own error.
3. **The motives' universe.** Computed from the block, but for a possibly propositional type
   of one constructor with fields: that needs typing, so the kernel checks the types and
   constructors first and its flag (`lf-ind-large`) is read. 138 of Init's 605 blocks ask.
4. **Motives, minor premises, recursor types and rules**, closed over the telescopes.

Example: for `inductive N : Type | z : N | s : N → N` the builder gives, as `#check @N.rec` prints,
`{motive : N → Sort u_1} → motive N.z → ((a : N) → motive a → motive a.s) → (t : N) → motive t`.

**Measured** (2026-12-21, Gforth 1.0): `make test-recursors-bulk MODULE=Init` rebuilds the 605 safe
inductive blocks of `Init` from their types and constructors alone: 605 equal to the module
files' `InductiveVal`s, `ConstructorVal`s and `RecursorVal`s in every field (terms by
`Expr.equal`: names and kinds too), 1 block nested, 607 recursors, 830 rules, about 1 s for
the rebuilding, about 3 minutes with the reading of `Init`. `make test` runs the 127 blocks of
`Init.Prelude`.
In this measure the answer to step 3's question is read from the file's recursor, not asked.

Costs: a rule repeats the motives and minor premises, as Lean's does, so a block of `c`
constructors costs `c` closings over `c` minor premises. Measured by the reviewer (2026-12-21, unit
test with the environment's double, busy machine): 100, 200 and 400 constructors 0.9, 3.7 and
16.2 s; a field with 1,000 and 3,000 nested binders 1.1 and 7.3 s; one with 100,000 did not finish
in 150 s.

### casesOn

Lean's elaborator then asks for `T.casesOn` of each type `T` (`Lean.mkCasesOnImp`, C++ in
Lean: `library/constructions/cases_on.cpp`). `mk-cases-on` (`cases-on.fs`) makes the
definition from the type of `T.rec`, on Lean's objects and with the same words for binders
(`lctx.fs`): the parameters, `T`'s own motive, the indices and the major premise, then the
minor premises of `T`'s constructors without their induction hypotheses. The value applies
`T.rec`; the motives of the block's other types become `PUnit`, their minor premises
`PUnit.unit`. It is untrusted: Lean adds the definition, and LeanForth's kernel checks it.

Example: for `inductive N : Type | z : N | s : N → N` it gives `N.casesOn : {motive : N → Sort u} →
(t : N) → motive N.z → ((a : N) → motive a.s) → motive t`, where `N.rec`'s last minor premise is
`(a : N) → motive a → motive a.s`.

`make test-recursors-bulk MODULE=Init` compares the results with the module files' too: 469 of
469 equal in name, universe parameters, type and value (the other types of `Init` have a `casesOn`
that Lean builds from projections instead, or none).

## Tests

- **No other task in a check:** `tests/bridge/pinned.fs` (a wait planted at a call of Lean's inside each entry; a promise
  freed in one), `tests/rt/tasks.fs`, `tests/rt/sync.fs`, and `tests/cli/elab.fs` for the status; faults in
  `tests/mutants/faults.d/tr-tasks.toml`.
- **casesOn:** `tests/bridge/cases-on.fs`, and `make test-recursors-bulk`; faults in
  `tests/mutants/faults.d/int-elab.toml`.
- **Inductive blocks:** `tests/bridge/inductive.fs` (each sentence of a refusal, recursors
  spoiled after the build, each allocation refused in turn, what counts as a step), `tests/bridge/lctx.fs`, `tests/bridge/reduce.fs`
  (each step at a term's head, `cheap_beta_reduce`; its faults in `tr-status2.toml`), and
  `make test-recursors-bulk`; faults in `tests/mutants/faults.d/tr-4b1.toml`.
- **Kernel calls:** `make test-kernel-calls SEED=DIR` runs 344 hand-built declarations
  (`tests/kernel-calls/KernelCalls.lean`) in pinned Lean and in `bin/leanforth run`;
  `scripts/kernel_calls.py` compares each verdict and exception constructor. The first 81
  (45 accepted, 30 wrong, 6 not supported) go through `Environment.addDeclCore`; the 41 of
  the review of slice 4a go through `Kernel.Environment.addDeclCore` after steps (adds, side
  adds, inserts no kernel checked, a checked object moved): big Nat and string literals with
  a quote, newline, backslash, NUL and UTF-8 text, universe order, names that print alike,
  level metavariables, the visible-set rule on Lean's own objects and audit order, each
  acceptance checked to insert the declaration's own object. The last 110 are of slice 4b-1:
  inductive blocks (enumerations, indexed families, mutual, reflexive and nested ones,
  propositions of each elimination) with every field of each ConstantInfo compared, definitions by
  their recursors, and 38 `bad-ind-*` cases, 36 of them
  refused by Lean and by LeanForth and 2 accepted by both (a type or a constructor named `_nested`), and the 28 of its review (mdata in each
  place above, a name `T.rec_1` taken, a field that grows). On 2026-12-30, with
  the unsafe blocks and `init_quot`: 299 equal, 45 known differences (`differences.txt`, the list above), 0 failing. `python3 scripts/kernel_calls.py --make
  [LEAN]` remakes the seed and `lean.expected`.
- **Front end:** `make test-il-frontend SEED=DIR` runs `Lean.Elab.runFrontend` on the 28
  `prelude` inputs of `tests/il/fixtures/Frontend.lean` (and on 12 that import Init, slice 5a:
  [RUN.md](../user/RUN.md), their 5 differences in `frontend.differences`), 24 of them inputs of axioms,
  definitions, theorems, opaque constants and examples (several in one input, 10 with errors:
  type mismatches, a redeclaration, too many universe levels, the code generator's), and
  compares the messages and results with pinned Lean's. On 2026-12-19: 28 of 28 agree, in
  6 min 13 s at `--jobs 2`. On 2026-12-21 the 6 inputs of inductive types (29, 30 and 42 to 45: a
  type, a structure, a nested type, an indexed family with a theorem by its recursor, a mutual
  block, and a type that is not positive) agreed, 6 of 6. Every accepted declaration went through LeanForth's kernel; only
  input 45 is refused by the kernel alone (elsewhere the elaborator finds the error first).
- **Differential test:** `make test-bridge-e2e`, or by hand
  `GFORTH=... python3 tests/bridge/run-bridge.py`. `bin/leanforth run` of
  `BridgeTest.report` on `tests/bridge/fixtures/bridge.seed` must print pinned Lean's lines,
  `bridge.expected`. Run on 2026-12-23, it printed `9413 of 9413 lines equal`:
  - 375 terms (200 constants of Init, hand-made edges, the review's 111 probe cases and the
    re-check's 10), each through every function above;
  - 600 metavariable cases, 33 expressions and 9 levels in 8 contexts, with direct, delayed,
    nested, short and unresolvable assignments and the write-backs;
  - every pair of 66 terms through `eqv`, `equal`, `lt` and `quickLt`;
  - the reviews' probe lines (351): 32 expressions with delayed assignments, redirects and
    origins in `lift_fn`, their sharing signature after `instantiateMVars`, 29 levels for each
    branch of `mk_max` and `mk_imax`, and 53 terms built at run time against a second build
    of each (binder info, `KVMap` and data-value orders, bvars past 32 bits); the re-check's
    42 expressions and 6 levels (`nestExprs`, `nestLevels`): delayed chains three deep, a
    delayed mvar nested in its own argument (the result scopes that `scope_cache` merges),
    pending values with a let, mdata and a projection, lifts to 1048574;
  - `dbgToString` of each of the 375 terms and of 146 more (`dbgExprs`): binders whose name a
    constant or free variable of the body has, numbered and anonymous names, each binder info,
    arrows, `have`, levels of every kind, literals with quotes and a NUL, mdata of every value.

  `python3 scripts/bridge_fixtures.py [LEAN]` remakes the fixtures from
  `tests/bridge/fixtures/Bridge.lean` and `tests/bridge/make_cases.lean`, in about 65 s.
- **Unit tests:** `make test-bridge` runs these files on both engines:
  - `tests/bridge/data.fs`;
  - `terms.fs`: each extern's results, panics, arguments that are not scalars, stack effects
    and counts;
  - `print.fs`: `dbgToString`'s text for each kind of expression, a binder's new name, counts
    and refused allocations;
  - `maps.fs`: the name maps and the scope cache;
  - `mvars.fs`: write-backs, malformed nodes, the lift cache keyed by its input, and every
    allocation refused in turn (`heap-throw-sweep` of `tests/support/heap-watch.fs`, also in
    `terms.fs` and `maps.fs` for each walk's memo);
  - `report.fs`: the whole report in-process, each term case's lines (one term parsed at a
    time; 11 terms on gforth, 13 on gforth-fast, are too deep for a unit test's stacks and
    are checked by the differential test alone), then the metavariable, pair and probe lines;
  - `imports.fs`: binding before the seeds initialise, an unbound import's THROW, `il-find`'s
    three word lists, the sealed state (no import bound or made);
  - `inner.fs`: the branches the externs cannot reach, called directly (level flags, the
    hash order of levels, kinds with no node, lifts, origins and redirects, pass 2's words);
  - `deep.fs`: the stack overflow THROW of each walk, its records freed;
  - `add-decl.fs`: the add path on an environment double (`find?`, `add`, `toKernelEnv`,
    `updateBaseAfterKernelAdd` and `IO.CancelToken.isSet` as Lean code): each record line the
    writer gives, each refusal and its exception, the visible set (backtracking, a replaced
    name, a second context), every verdict code's heading, fuel, cancel and stack limits, and
    every allocation refused in turn in the add, the refusal and the writer;
  - `ask.fs`: a question's answers, Lean's refusals, the questions without an answer, and what one may not leave behind (above);
    the same types node by node against pinned Lean: `kernel-types` of `tests/elab/corpus.txt`, 65 terms, and
    `kernel-forms`, 51 normal forms and 28 comparisons;
  - the depth of a declaration (`nests.fs`): `tests/bridge/ask.fs`, one call more and one less for each kind of node; against pinned Lean the case `kernel-depth`;
  - Lean's exceptions and names (`fault.fs`, `guess.fs`): `tests/bridge/ask.fs`, each throw at each place, two orders of two faults, a type that is
    none, a wrong part under `fun`, `forall` and `let`; against pinned Lean the cases `kernel-refuses` (each constructor printed with its terms and
    context, and a theorem that rests on which one it was) and `kernel-names`, and 20 of the hand-built declarations of `tests/kernel-calls`;
    faults in `tests/mutants/faults.d/tr-known-gaps.toml`;
  - `compare.fs` (`elab --compare`): each way two constants of one name can compare, those only one side has, the unsafe
    and partial apart, names that Lean makes up with other numbers, malformed module data; what a module's public part may show of a constant (`shown-as?`), and parts that differ;
  - the constants of the finished file (`settled.fs`): in `tests/cli/elab.fs` on the double, in `tests/elab/corpus.txt`
    (`swapped-constants`, `swapped-by-branches`) and `modules.txt` (`swapped-in-module`) with Lean's own code;
  - the public part of a `module` file: `tests/cli/elab.fs` on a double of `mkModuleData`, `recheck.fs`, `modules.txt` (`two-faced`,
    `restated`, `unsafe-shown-as-safe`, `missing-in-public`, each with an honest twin or an importer), `elab_compare.py` and
    `tests/cli/test_olean.py`; faults in `tests/mutants/faults.d/tr-gaps-3.toml`;
  - `recheck.fs`: pass 2 on worlds of modules built in the test (`module-double.fs`), each outcome of a declaration
    and why; `tests/elab/elab_modules.py` has the real module files, altered ones among them.
  - the imports of the file's text (`text-imports.fs`): `tests/cli/elab.fs`, each of the four arrays and each copy of the header changed alone, in both kinds of file, and a
    rejected proof beside it; `modules.txt`, the forged headers (`import-written-otherwise` to `imports-read-again`) and files that import for their own use (`imports-for-itself` to `front-end-in-the-file`);
  - `--trust-imports` (`believed.fs`): `tests/cli/elab.fs` on the double, one case for each way out of a word; `tests/elab/elab_modules.py` runs every
    case of `modules.txt` with a header a second time with the switch; `tests/elab/elab_compare.py` runs the command itself (JSON against the schema,
    `--compare` refused, the switch in the environment or the file's text without effect).
- **Planted faults:** `tests/mutants/faults.d/bridge.toml` plants 61 faults, one or more in
  each function (56 in the bridge, 4 in `lib/memo.fs`'s `memo-each` and `lib/bounds.fs`'s
  `finally`, 1 in `run`'s stack sizes), and `il.toml` two in `src/il`'s `il-find`, which binds
  the imports. All were caught on 2026-12-19. `tr-4a.toml` plants 63 in the add path's
  trust boundary (the object writer, one or more for every field it writes, the verdict
  reading, the visible-set rule, the insert of the very objects written, the audits and the
  record layer), all caught on 2026-12-19. `tr-survey-gaps.toml` plants 93 in `print.fs`,
  `kexc.fs`, `ask.fs`, `mdata.fs`, `read-back.fs`, `closure.fs`, `session.fs`, `recheck.fs`, `elab.fs`,
  `rt/nat.fs` and `rt/externs.fs`, all caught on 2026-12-23.

## Limits and not yet

- `eval-const`, compacted regions and the LLVM bindings are outside P4a and
  slice 4a. They stay counted as missing runtime words (`bin/leanforth run --missing`).
  `add-decl`, `elab-add-decl`, their without-checking twins, `kernel-check`, `kernel-whnf` and `kernel-is-def-eq` are written.
- When the kernel refuses an unsafe or partial declaration over a marked import, its
  exception can lack the terms that Lean's has (told, status 2): a question to the kernel is a safe one.
