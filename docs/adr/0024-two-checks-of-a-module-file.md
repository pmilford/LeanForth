# ADR 0024: A file with a `module` header is checked twice

Approval status: proposed 2026-12-22, both rules approved by the owner the same day (slice K3, plan 9.4.9s, branch tr-k3; the merge into `main` waits for the full tests and the done check); gate: import (which constants of the imports a verdict rests on). The questions and the answers are in [OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md), section "Files with a `module` header: two questions for the owner (2026-12-22, both approved)"

It was written after the code, which its design review (2026-12-22) and two code reviews had read; the rule asks for an ADR
first. No kernel rule and no file of `src/kernel` or `src/import` changes. The words are described in
[BRIDGE.md](../development/BRIDGE.md#a-file-with-a-module-header).

## Context

Lean is 4.35.0; the lines are of `src/Lean/Environment.lean`.

- Nearly all of Mathlib's own files start with the word `module`. Lean gives such a file its imports without their proofs and
  without the bodies they do not expose (`importModules` at level `.exported`, 2439). An imported theorem is then an axiom
  to Lean's kernel.
- The hidden parts are in the third file of each module (`.olean.private`), which Lean maps too (`readModuleDataPartsOfMod`).
- Lean does not compare the exported with the private part of a module.
- A verdict over the exported view would rest on theorems nobody checked in this run. `elab` promises the opposite: accepted
  only over constants that LeanForth's kernel accepted in the same run.
- Lean's own code must see the exported view, or elaboration takes another course than Lean's.

## Decision

- **R1 Two passes.** While Lean's code runs, the kernel answers it over the exported view (pass 1). When the file is done, that
  session is closed and every declaration of the finished environment, every `example` and what those rest on is checked
  once more in a new session over the real constants of the imports (pass 2).
- **R2 Only pass 2 gives "accepted"**, the axioms and the counts. No slot of pass 1 is reported. A refusal in pass 1 of an
  imported constant is LeanForth's limit (status 2), never the import's fault.
  (2026-12-24) But for one: a safe constant that the file sees uses an unsafe or partial one. The axiom that pass 1 has for a hidden constant
  is `unsafe` when the constant is unsafe or partial, as `addDecl` writes it, so pass 1 refuses the import itself, with the
  reason and the status 4 of pass 2. Lean's kernel never passes such a module. When another module has a constant of that
  name too, R7 says so, and not that the import is wrong.
  (2026-12-26, approved by the owner on 2026-12-27: the last amendment below) And a safe imported constant that the kernel *rejects* over the exported view is
  *assumed* in pass 1, as Lean takes every import. It is no verdict, and pass 2 judges the constant.
- **R3 The exported view needs pass 2.** Whether the file has the header is read with the front end's own parser. In any other file
  the add path refuses an environment whose own header says that its imports were read without their hidden parts.
- **R4 Which constant a name means** goes by who uses it. In an imported constant: an import's. In a declaration of the file: the
  file's own when pass 1 rested on that object, else the import's in the private part of the module that Lean's environment names (of a theorem that several modules prove, of the module whose object it has: [ADR 0025](0025-library-checked-once.md), B-k, 2026-12-24).
- **R5 The same constant in both passes.** The final environment must have, for each name a declaration uses, the very object that it had
  when the declaration was elaborated. Else the declaration is refused as not supported. This holds all the way down, for the constants
  that those rest on too, and in files without the header as well (`src/bridge/settled.fs`, 2026-12-22): until then a theorem put
  back without the kernel beside another constant of the name it uses was reported as accepted. In a file without the header an equal
  constant (all but the names of binders) counts as the same one, since Lean code can load an import twice (`importModules`); in a
  file with it the rule stays the very object. In a file without the header each import used must also be what its own module holds.
  The limit, for both kinds of file: the modules are those that the finished environment's own header names, so Lean code that forges
  the header is not noticed; `check --olean` reads the module file itself. (R10, the amendment below, would end this limit for what the code does in the checked run.) (These four sentences are of 2026-12-22, later than
  the owner's yes to this ADR; he confirmed them the same day.) An `example` over a constant that
  the finished file lacks is checked over the constant it was elaborated with.
- **R6 The parts must agree.** What the file saw of an import is the same object as in the private part, or a theorem or a hidden
  body shown as an axiom of equal type and universe parameters. Else the module's files are not of one build: refused as
  malformed, status 4.
- **R7 Two constants of one name** are one only as equal theorems (Lean's `subsumesInfo`). Any other two are refused as not
  supported, both modules named.
  (2026-12-24, the code brought to this rule) The second one can be in a module that Lean left out, which the file cannot see. So pass 2 reads
  those modules before it takes any constant of an import (`sole?` in `src/bridge/recheck.fs`, the one place). Until then it read them only for a
  name that no other module had: when a body `v := A` meant the `A` of a left-out module and the file imported another `A`, the check used the wrong one,
  with status 0 (cases `left-out-namesake-wrong`, `left-out-axiom-namesake`, `left-out-unsafe-namesake`). Pass 1 asks the same for an unsafe or
  partial constant, before an import is called wrong (R2), and for every constant when no pass 2 follows
  ([ADR 0026](0026-trusting-the-imports-of-a-module-file.md)).
  **What it costs in answers:** a file that uses such an `A` itself, or declares one, gets status 2 also when no import that it needs means the other;
  `elab --all` has always said so. A left-out module that cannot be read stops, with status 2 and the reason, every declaration that needs an import;
  no import is blamed for it.
- **R8 Relaxed declarations** ([ADR 0023](0023-relaxed-mode.md)) are checked in the relaxed mode in both passes and never accepted.
- **R9 The file's own public part must agree too.** (2026-12-22; confirmed by the owner the same day.) Lean writes a
  `module` file in parts, and what another `module` file imports is the public one: `mkModuleData` (1859) takes its constants from
  `env.setExporting true`, not from the kernel's environment, and Lean code of the file can put another constant there with public words
  (`addConstAsync`, `commitConst`). So for every constant that a public or server part holds, the one of the name *inside* it that the
  kernel checked must be the same (the object, or equal but for the names of binders), or be shown as an axiom of equal type and
  universe parameters that is `unsafe` just when the constant is unsafe or partial (as `addDecl` writes it for a hidden proof or body; any
  constant shown so passes, since an axiom says less than the constant does).
  Else that declaration, and what rests on it, is refused:
  - by `elab`, over the part that Lean's own `mkModuleData` makes of the final environment, as not supported, status 2, as in R5: the
    file is one that Lean takes, and rebuilding it changes nothing;
  - by `check --olean`, for every module it reads, and by `elab --compare` for the module file named, as malformed, status 4, as in R6:
    the files given do not agree. `check --olean` then checks nothing, as after any other malformed module.

  Whether the file is a `module` has one answer, read from its text before any of its code runs. Lean keeps two copies of it that count: the
  writer and `setExporting` read `env.header` (`base.private.header`), and the kernel's environment (`checked`) has its own. When either
  says otherwise at the end, Lean code of the file changed it, and nothing of the file counts, status 2. The public part is made while the file's
  code is still let run, before the report: `mkModuleData` calls code that a file can register (`reservedNamePredicatesExt`).

  All 10,976 modules that Mathlib imports keep the rule (661,703 public constants: 203,566 the same object, 458,137 such axioms).
  What else an importer reads from the public part: its list of imports (`check --olean` asks that it is the private part's);
  extension entries (`#print axioms` in the importer is answered from them) and `extraConstNames`, which say nothing to a kernel and are
  not compared; and `.ir`, which is code. **Open:** a public constant may name one that the public part lacks. A `module` file that
  imports it can then declare that name itself, and Lean takes its constant for the missing one. Honest files have such names (Init 931
  uses, Mathlib 5,265, helpers such as `match_1`), so they cannot be refused; `elab` refuses the importer (R7).

## Consequences

- Mathlib's own files can be checked, down to the hidden proofs they use.
- Differences from Lean, all on the refusing side: a module whose parts differ (R6), a name that a hidden import has too (R7), a
  false hidden proof, a constant that file code adds or swaps for one declaration (R5).
- A file is checked twice and the hidden proofs are read, so it takes longer: `Mathlib/Order/Basic.lean` 282 s, pinned Lean 5.4 s.
- File code that reaches Lean's private parts can forge the header of R3. An imported theorem then counts as an axiom, like one that the
  file declares; what rests on it is NOT PROVED and names it (case `forged-header`).

## Rejected alternatives

- **Report the check over the exported view, as Lean does.** Fast, but a declaration over a false hidden proof would be accepted.
- **Give Lean's code the real constants from the start.** One pass, but proofs could then unfold what Lean hides, and files that Lean
  refuses would pass.
- **Take the real constants in pass 1 behind Lean's back.** One pass, but Lean's code would get answers over constants it cannot see, and
  a file's own name may be a hidden import's too.
- **Take the module's word for its parts and warn.** Lean's answer to R6; the file's text would then speak of another theorem than the one
  that was checked.

## Amendment (2026-12-23): R10, a file imports what its text says

Approval status: proposed 2026-12-23, **accepted** by the owner on 2026-12-24 ([OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md), "Four parts of `elab`: the merge approved"; plan 9.4.9zc); gate: import (which modules a verdict rests on)

### For the owner, in plain words

1. **The gap.** A Lean file may contain code, and that code can change the list of what the file imports, unseen by the checker. `elab` says `accepted`, status 0;
   whoever then imports the file gets the other modules, where a definition can mean something else, and proves `False`. Lean does not notice it either.
2. **What is refused in addition.** Such a file: status 2, `the file's code changed or reloaded what the file imports: nothing of it counts`, with and without the word `module`.
3. **Evidence.** The six attack files that led to the rule are refused, and so was every file of the review whose list was still changed at the end of the checked run. Three Mathlib files and one Physlib file give the same report as before, all constants equal to Lean's.
4. **What it could refuse wrongly.** A file whose own code reads its imports again and goes on with the new copy. No such file was found in Mathlib, its packages or Physlib.
5. **What remains.** Code that acts otherwise in LeanForth than in Lean; code that replaces an import's file on disk; code that writes into the program's memory;
   code that an import runs while it is read. For a file you do not trust: `check --olean`, which runs none of its code.
6. **Recommendation: yes.** It only refuses more, costs no time worth naming, and, but for the ways of point 5, no change of the list that is still there at the end of the checked run goes unseen, as far as we know.

### The rule

- **R10 A file imports what its text says.** The module file that Lean writes names the imports of the finished environment's header, and whoever imports it reads those.
  Lean's own import of the file's text is the first of the run and over before the file's first command; the header it makes is held from then on. The
  finished file must have that header's `imports`, `modules`, `moduleData` and `regions` still, the very same objects. Both copies are asked: the kernel's (over which the file was
  checked) and `env.header` (which the writer reads); Lean code can change either alone. Else nothing of the file counts: not supported, status 2.
- It is asked after the second check: what the checks rejected is still told, and `rejected`, status 1, stays the status. When Lean reports errors, or
  the run stops early, there is no finished file, and it is not asked.
- With `elab --all` ([ADR 0025](0025-library-checked-once.md)) the copy that ran the file's code asks it, as only it has the finished environment, and hands the answer over on its last line; the
  checking copy refuses the file by it, after its check. Like all of the hand-over it is the word of a process that ran the file's code.
- It replaces the limit that R5 states ("Lean code that forges the header is not noticed"), for files with and without the header. With `--trust-imports` the same rule holds
  already ([ADR 0026](0026-trusting-the-imports-of-a-module-file.md), T2).
- The very object, not an equal one: a held object is never changed in place by Lean code, so the question is four comparisons of addresses for each copy, and no reading of what the modules hold.
- Of the rest of the header, `isModule` is asked by R3 and R9; `mainModule`, which Lean sets after the import, the trust level and the list of modules read whole say nothing to an importer.
- Code may import for its own use (`importModules`, `withImportModules`, a second run of the front end) and may put another environment in place and the old one back.

### What remains

- Code that writes into memory (`unsafe`) can change what is held. `check --olean` on the module file that Lean wrote reads it in another process, and is still the advice for a file that is not trusted.
- Two ways need no `unsafe` code. Each was run (2026-12-23, [review](../development/forth-reviews/2026-12-23-import-list.md), M2): `elab` gives status 0, and pinned Lean then proves `False` in the importer.
  - Code that acts otherwise in LeanForth than in Lean: it asks for the name of the process, or an environment variable, and changes the list only when Lean itself builds the file. Nothing is changed in the checked run, so there is
    nothing to see; `--compare` with that module file says `all Lean's`, as it compares constants only.
  - Code that replaces an import's file on disk during the run, after Lean has read it. The checks are over what was read; whoever imports the file reads the new one.
- Code of an import that runs while Lean reads it (`initialize`), and module files changed on disk before the run: both are part of what Lean read.
- It does not end the class of plan row 9.4.9zf: `elab` still judges the environment, not the module as written.

### Evidence (2026-12-23)

- The attacks `F1`, `F2`, `F3`, `F5`, `F6` of the review of the second environment and `At1` (as a `module` file and as a plain one) are cases of `tests/elab/modules.txt`, with files that import for
  their own use and go on (`importModules`, `withImportModules`, a second run of the front end, an environment put back), which stay accepted.
  All cases (148 runs, each `module` file with `--trust-imports` too) and the corpus of plain files (179 runs) beside pinned Lean: no failure.
- `Mathlib/Data/Nat/Choose/Sum`, `Order/Monotone/Basic`, `Logic/Relation` and Physlib's `LineY3B3`, each before and after with `--json --compare`: the outputs are the same byte for byte, status 0, 35, 179, 293 and 13
  constants equal to Lean's. Processor seconds before and after: 90 and 91, 57 and 54, 36 and 34, 105 and 110 (a shared machine).
- A text search of 9,942 files of Mathlib and its packages and 1,155 of Physlib: none makes an environment that its own code imported the file's. Lean's own tests are not on this machine and were not searched.

### Rejected alternatives

- **Compare the lists by content with the text's imports.** `F3` renames the modules as well, so names prove nothing; the data would have to be compared too.
- **Ask it before the second check.** Faster for a forged file, but a false proof that the check rejects would be "not supported" in place of `rejected`.
- **Judge the module as the writer would write it (9.4.9zf).** Covers more, costs a check of files that are checked once today; it stays a row of its own.

## Amendment (2026-12-26): an import that only its hidden parts make right

Approval status: proposed 2026-12-26, **accepted** by the owner on 2026-12-27 ([OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md), "The Witt vector batch merged, and four kernel repairs to be built"); gate: what `elab` accepts. Plan 9.4.9zzg. Its rule is replaced by the next amendment ("the first check takes imports as Lean does", proposed the same day).

### For the owner, in plain words

1. **The gap.** 17 files of Mathlib (Witt vectors, perfectoid rings) get "not supported yet" because of one definition of an import. The definition is right. Lean shows
   a file only a part of its imports, and over that part alone it does not type-check. Pinned Lean's own kernel refuses it there too; Lean never asks it.
2. **The change.** In the first check, which only answers Lean's code, such an import is taken as Lean takes it: without a verdict. The second check, which alone says
   "accepted", checks it over the whole imports, as it does today.
3. **The risk.** The first check then holds a definition that our kernel refused. If a result of that check reached the report, a false theorem could count. The first check's
   results are thrown away before the second begins; and there is a second lock: a line that says "accepted" over a session with such a definition is an internal fault, status 5.
4. **What changes for a wrong import:** the file is `rejected`, status 1, by the second check, where it was "not supported", status 2. The text names the module and says that Lean does not check imports.
   The same change of status is seen where the import is right and the file declares a name that the import hides, to prove `False` by it (case `missing-in-public-declared-by-importer`): status 1, it was 2.
5. **What remains.** A hostile import can keep `elab` busy, and in one known case `elab` gives status 0 where pinned Lean refuses the file. Neither accepts a false theorem.
6. **Recommendation: yes.**

### The rule

- **In pass 1 of a file with a `module` header that pass 2 follows, a safe constant that the file's environment has, that no step of the kernel in this run added, and that the
  kernel rejects over the exported view is *assumed*: it gets a slot after the kernel's structural audit alone.** It is no verdict. Pass 2 checks the constant over the real
  constants like any other, and no report is made over a session that has an assumed slot.
- "That the file's environment has" is nearly always an import. But Lean code of the file can put a constant into Lean's map without the kernel, and serve it to one declaration; Lean
  takes it there, and so does pass 1. Pass 2 refuses what rests on it, as before (R4; case `assumed-put-by-code`).
- Only a unit of one constant: a definition, a theorem shown with its proof, an axiom, an opaque constant. Not an inductive block, not an unsafe or partial constant.
- Only the outcome `rejected`. Malformed, unsupported, undecided, out of fuel or memory stay what they are, status 2.
- The audit is what does not depend on another constant: closed and well-formed terms, no metavariable, no unsupported form, the constant's name not taken, its universe parameters
  distinct. An axiom gets its mark, as everywhere. A constant that names itself is refused, never assumed.
- With `--trust-imports` pass 1 is the verdict, so nothing is ever assumed ([ADR 0026](0026-trusting-the-imports-of-a-module-file.md), T2).
- In a session with an assumed slot each declaration and question of the file has at most 10^8 steps (10^9 otherwise): an assumed body can reduce without end. (The dearest declaration of the 17 files takes 2.3 million.) Out of steps is a limit, status 3 or 2, never 0.
  An *import* that rests on an assumed one keeps the 10^9 of every import (Mathlib's dearest theorem needs 226 million): over an endless body that is about twenty minutes, by estimate, for each such import.

No typing rule changes and no file of `src/kernel`. The code: `new-unit` and `judge-slot` (`src/bridge/session.fs`), `exported-pass` (`src/bridge/recheck.fs`), `accepted-one` (`src/cli/elab.fs`).

### What remains

- **A hostile import can still keep `elab` busy.** The steps end most loops, in about two minutes where a declaration of the file meets one and in about twenty where another import does, but not one whose term grows as it runs (`fun x => x x x` applied to itself): there a step costs more and
  more time. Pinned Lean ends by its stack. No wrong answer comes of it, and `--max-seconds` ends the file in a list when its own declarations or code run on (`--all`; without the option nothing does; not the check of an import, which the process that holds the library makes: plan row 9.4.9zzl). A file can do the same to itself today. A brake in the kernel is plan row 9.4.9zzh.
- **An answer where Lean stops.** Pinned Lean's kernel stops with "unknown constant" when it needs the *type* of a constant that the file cannot see; pass 1 has an axiom there and goes on. So a file can get status 0
  that Lean refuses, and code that catches the error can go another way (cases `hidden-type-asked`, `hidden-type-asked-assumed`, `hidden-type-caught`). What is accepted is checked by pass 2, so no
  false theorem comes of it. The difference is as old as pass 1; with assumed constants more files can meet it (status 2 before). Where the type of a constant is *inferred* is known only inside the kernel
  (`src/kernel/env-signature.fs`): its record of look-ups does not tell that from asking whether a constant unfolds, which Lean answers without an error. So the repair needs the kernel, and is plan row 9.4.9zzi.

### Rejected alternatives

- **Give pass 1 the real hidden definition.** Tried: a file that pinned Lean refuses then gets status 0, as our kernel unfolds what Lean's cannot see.
- **Check that import at once over the real constants.** Its slot could not be used beside the axioms of pass 1, and pass 2 does the same work anyway.
- **An axiom in place of the import too.** The next import that needs it to unfold fails.
- **Accept the file's declaration unchecked and let pass 2 decide.** Lean's code would be told "accepted" of its own wrong declarations.
- **Assume every safe import in pass 1, without asking the kernel first.** One rule fewer, and nearer to Lean; but every file would then run with fewer steps, and the gain in time is small. Plan row 9.4.9zzj.

## Amendment (2026-12-26): the first check takes imports as Lean does

Approval status: proposed 2026-12-26, **accepted** by the owner on 2026-12-27 ([OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md), "The speed branch merged, kept import results as the default, and the conversion next"); gate: what `elab` accepts. Plan 9.4.9zzj. It replaces the rule of the amendment above,
"an import that only its hidden parts make right"; what that says of the second check stays.

### For the owner, in plain words

1. **What it is.** The first check of a `module` file only answers Lean's code; the second one decides. Until now the first one also asked our kernel about every import that the file uses. Lean never does.
   No verdict rests on it, and it costs time.
2. **The change.** The first check no longer asks. A wrong import is found by the second check, as today, and the message names it. A constant that Lean hides from the file is only a name there, as for Lean's
   own kernel; before it was an axiom, and that made a few files pass that Lean refuses.
3. **The risk.** If the rule were ever on where a verdict is given, a false theorem could be accepted. Two independent locks stand before every line that says "accepted" or "relaxed"; each alone gives status 5, an internal
   fault. Both were tried alone, with the mistake put in on purpose (`make test-elab-assumed`).
4. **What a user sees.** Files with a `module` header are checked faster (processor work: 5 % less for 20 files of Mathlib, 17 % for 17 dear ones). Some statuses change, below.
5. **What remains.** Files written for the purpose that Lean refuses can still get status 0 (no false theorem): one that uses a part `s.1` of something hidden (cases `hidden-name-*`; repaired with ADR 0014, Amendment 13, not merged yet), and one whose code looks at the names of bound
   variables in a kernel's answer (`binder-name-asked`, told by a line of the report); and, older than this change and without a `module` header, one that asks the kernel after its code used another constant of an import's name
   in a second Environment (`another-body-no-header`, plan row 9.4.9zzn). A file whose code makes a second Environment that holds a hidden constant can get "not supported", status 2, also where Lean accepts it.
   A hostile import can still keep `elab` busy.
6. **Recommendation: yes.**

### The rule

- **In pass 1 of a file with a `module` header that pass 2 follows, no import is judged.** Each gets a slot after the kernel's structural audit alone, whatever its kind: single constants, inductive
  blocks, unsafe and partial constants. (The audit is what does not depend on another constant; of a block also that its types, constructors and recursors belong together.) The quotient is in the checked base.
- **A constant that the file's environment lacks is a name.** It has a slot that is refused unread and is in no set. Where our kernel looks for it, it stops, and Lean's code gets `unknownConstant`, for a
  declaration and for a question (`Kernel.check`, `whnf`, `isDefEq`). The head of a projection is the one place that differs, see below. A *member of a block* that the file does not see (the second
  recursor of a nested block) is not only a name: what uses it is a limit of LeanForth's, status 2.
- **A constant of another Environment counts for that one only.** The file's code can make a second Environment that has the hidden constant; the kernel's session, one for all, then knows it. So after each check and
  question of pass 1 the names that the kernel looked up are gone through: if an import answered that the Environment of the call lacks, or of whose name it has another constant (one shown without its body, say), nothing is told of the kernel's answer, and the declaration or question is a
  limit, status 2, with the name (`strays-noted`, `stray?`; cases `another-*`). It does not matter which Environment came first, nor how far down the name was met. Where the name is not looked up, the answer stands. The price: a right file that
  waits for Lean's exception there gets 2 too (`another-caught`).
- **Two locks.** The session counts the imports that it took unjudged, and each such slot is marked. No line says "accepted" or "relaxed" over a session with a count, nor of a declaration that
  reaches a marked slot: status 5. Neither lock is a copy of the other: a session left judging by the audit alone has no count, but marks.
- Pass 2 checks every import that a declaration rests on over the real constants, as before (R2 to R7 unchanged).
- **Steps.** Each declaration and question of the file has its full number in pass 1. After one ran out of more than 10^8, over an assumed import, the later ones have at most 10^8.
- With `--trust-imports` pass 1 is the verdict: nothing is assumed, hidden constants are axioms, as before ([ADR 0026](0026-trusting-the-imports-of-a-module-file.md), T2). A file without the header has one check, without the rule.
- The rule of 2026-12-24 (which of two constants of one name is meant) is asked by pass 2, and by the pass of `--trust-imports`; pass 1 reads the modules in one case
  alone, before it says that a safe import uses an unsafe or partial constant: another module can have a safe one of that name, or the file an unsafe one of its own beside the hidden one that the import means (`exported-finds`).
- No typing rule changes, and no file of `src/kernel` or `src/import`.

The code: `new-unit`, `judge-assumed`, `unseen?`, `strays-noted`, `ks-ended` (`src/bridge/session.fs`), `exported-pass`, `exported-finds`, `lone-pass` (`src/bridge/recheck.fs`), `unseen-exc`, `unexplained?` (`src/bridge/add-decl.fs`), `?none-assumed`, `?judged`
(`src/cli/elab.fs`).

### What changes for files

| File | Before | Now |
|---|---|---|
| Lean refuses it with `unknown constant`, in a question or a declaration | often 0 | 1, Lean's text (cases `hidden-type-asked`, `-asked-assumed`); code that catches the error goes Lean's way (`hidden-type-caught`) |
| it rests on an import that names itself, or on a wrong import that the first check could not judge | 2 | 1, `rejected`, the import named (`assumed-itself`) |
| it rests on an import that is malformed (a loose variable, no list of types in a block) | 2, or 5 for that list | 4, the reason told (`assumed-unfit`, `blocks-no-types`) |
| its code uses a hidden constant through a second Environment that has it, and the kernel meets it again in the file's own | 0 when the import over it was used there first, 1 when the hidden name was met first, else 2 | 2, or 1 when something else in it is rejected (`another-*`) |
| the file has an unsafe constant of its own under the name of a hidden safe one that an import means (with `--trust-imports` too) | 4, the right import blamed | 2, `two constants named 'A', in this file and in M` (`own-unsafe-namesake`) |

### What remains

- **An answer where Lean stops, in one place.** To reduce `s.1` where `s` unfolds to a hidden constant, pinned Lean stops with `unknown constant`; ours takes the missing constant for one that does not reduce and goes on.
  So `hidden-name-projected`, `-asked` and `-answered` get 0 where Lean gives 1. What is accepted is checked by pass 2. The repair is one look-up in the kernel (plan row 9.4.9zzm; 9.4.9zzi is narrowed to it). *Repaired on branch `tr-kernel` (2026-12-27; ADR 0014, Amendment 13, proposed): the three cases get 1 there.* An older way to the same status: `whnf`
  gives a function without the names of its bound variables, and the report says so (`binder-name-asked`; [ELAB.md](../user/ELAB.md)); over a hidden name it can now be met too.
- **A hostile import can still keep `elab` busy.** In pass 1 an endless one costs one full number of steps, then a tenth for each further declaration. In pass 2 each well-typed dear import has its full number (about
  half an hour each, by estimate), and in a list `--max-seconds` does not end that (row 9.4.9zzl). A term that grows as it runs (`fun x => x x x` applied to itself) is ended by no number of steps (row 9.4.9zzh).

### Rejected alternatives

- **A flag set when the session is opened, in place of the count.** A rule that comes back later is not seen.
- **Assume single constants only, or keep the axioms for hidden ones.** The difference from Lean stays. Tried: `IO.Promise`, a type of Lean's core, names a hidden constant, so blocks have to be taken too.
- **Refuse the other Environment's constant when an import that names it is written.** Built first, and wrong: an import is written once a session, so one order gave status 0 where Lean refuses, and `main` did not.
- **10^8 steps for every declaration.** Tried: `CategoryTheory/Abelian/Indization.lean` of Mathlib is lost.
- **10^9 always.** Each further declaration of a hostile file costs another thirteen minutes.
- **Ask the kernel only when a declaration is dear.** Needs both ways of taking an import, and the dear declaration runs twice.
