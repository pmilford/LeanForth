# Source layout

All Forth source lives here. Nothing in this tree is verified yet: it is
code in progress, and the checker in `kernel/` becomes trusted only when the
owner declares it so after the review gate in `AGENTS.md`.

| Folder | Holds | Loaded by `main.fs` |
| --- | --- | --- |
| `main.fs` | One loader that requires every current module, through the layer entries of `load/` and then the command line, and the command-line entry point: `bin/leanforth` runs `gforth src/main.fs -e cli-main COMMAND ...`. Run `gforth src/main.fs` for a Forth session. | — |
| `load/` | The layer entries ([below](#layer-entries)): `kernel.fs` (the kernel on `lib/` and `core/`), `import.fs` (the importer on `lib/` and `core/`), `checker.fs` (both, and the checked environment's snapshots), `program.fs`, `present.fs`, `front.fs`, `syntax.fs` (the Lean-source parser), `cli.fs` (the whole command line) and `cli-checker.fs` (the checker and the command line of exports and snapshots, which `bin/leanforth-checker` runs), `elab.fs` and `run.fs` (the translation route's two) and `elab-native.fs` (`elab.fs`, whose words but the checker's then get machine code). Each loads one layer and what it stands on, and nothing else; a test loads the smallest entry it needs. They define no word. | yes, but `cli-checker.fs`: they are how `main.fs` loads the modules |
| `lib/` | General Forth tools with no Lean knowledge: the portability adapter, range checks, the `store:` bounded-store defining word, tagged node records, the shared outcome vocabulary, `walk:` and paired `walk2:` re-entrant DAG walks, `frames:` records for bounded recursive passes, run-time versions of stores and walks (`store-init`, `walk-init`) and heap stores that grow up to a limit (`store-heap-init`, `store-grow`) and side columns that grow with them (`store-columns.fs`), and per-task checker contexts with owners (`context.fs`, where every `core/` and `kernel/` module keeps its state), which `lib.fs` loads; and, loaded only by the modules that use them, the job pool for parallel checking (`task.fs`, a fixed pool of worker tasks fed from a bounded queue), the line reader with UTF-8 checks (`bytes.fs`), the fields of a seed file's lines (`fields.fs`), the JSON reader (`json.fs`) and the deterministic JSON writer (`json-write.fs`), big natural numbers for Lean's `Nat` literals (`bignum.fs`, not yet used by the kernel), visible text (`text-rule.fs`: UTF-8 without control, format or separator characters, and not blank-looking; the run records' text rule), stable sorting of records in place (`sort.fs`, the kernel's sorts; see [FORTH_LIBRARY.md](../docs/development/FORTH_LIBRARY.md#sorting)), keyed memo tables (`memo.fs`, the checker's caches, Lean's replace memo and the NDJSON reader's index maps), priority queues (`pqueue.fs`, the parallel scheduler's ready queues), FIFO queues (`fifo.fs`, the runtime's task queues), a stopwatch of nested parts (`stopwatch.fs`, `elab --times`), work done in copies of the process with limits of their own (`copies.fs`, on `process.fs`, `message.fs` and `proc-status.fs`; `elab --all`), a word for the shell (`shell-word.fs`), marks on numbers that a new pass takes off all at once (`marks.fs`), sequences of cells that never change and share their cells (`runs.fs`, the front end's local contexts and goal lists), the SHA-256 of a text by the system's own word (`span-sha256.fs`), the bytes of a file that a reader used told to who wants them (`bytes-used.fs`), short words compiled in place (`macro.fs`, `macro:`, loaded by nearly every file), machine code for finished colon words (`native/`, only by `load/elab-native.fs`; [MACHINE_CODE.md](../docs/design/MACHINE_CODE.md)); and the general part of the compact store ([ADR 0016](../docs/adr/0016-compact-store.md)): packed 32-bit fields (`u32.fs`), portable 32-bit hashing (`hash32.fs`), growable heap stores with marks (`slab.fs`), open-addressing hash tables (`htab.fs`), hash-consed sets in two tiers (`cons.fs`) with interned lists and texts (`pools.fs`), and the library's wordlists of [ADR 0010](../docs/adr/0010-wordlists.md) (`module.fs`). | `lib.fs` yes, through `core/`; `task.fs` no |
| `core/` | Lean's data model: the term store and Lean's node data in each term's 32-bit data word, built by the one library both term stores share (`expr-data.fs`, ADR 0022), names, universe levels and their parameter scope (heap stores whose capacities are per-context settings, with per-index side columns that grow with them, `lib/store-columns.fs`; names may be a sealed compact input tier's, attached with `lf-name-attach`), the Sort representation, sessions and stale-handle checks, constant references and their structural audits; free variables and the local context of a check (`local-context.fs`, ADR 0014 Q2), and the joint marks a check rolls its terms, levels, references and local context back to (`scratch-marks.fs`); a check's memory limit, which meters the records its scratch makes (`scratch-meter.fs`, `check --memory-per-check`); and the checker's diagnostic record (`diagnostics.fs`, why a check failed; see [DIAGNOSTICS.md](../docs/programming/DIAGNOSTICS.md)); structural name equality (`name-equal.fs`), Lean's identifier characters (`lean-chars.fs`, shared by the name speller and the Lean-source lexer), Lean's `resolveGlobalName` over name texts (`resolve-name.fs`, shared by the authoring words and the converter) and the input of a checking run (`input.fs`: its declarations, marks and fingerprint; `input-session.fs`: a session's input, grown a step at a time); and the leaves an importer stages for term forms the first checker does not support (`unsupported-forms.fs`); the axiom allowlist v1 (`axiom-allowlist.fs`, plan task 5.3.1) and the matcher of a term against a fixed statement text that it uses (`statement-match.fs`); the derivation log (`derivation-log.fs`, ADR 0013: the optional record of the rules the checker applies, written by the kernel and never read by it; see [DERIVATION_LOG.md](../docs/programming/DERIVATION_LOG.md)); and the compact store's Lean layer (`compact.fs` and the `compact-*.fs` it loads: names, levels, lists, literals and 16-byte expression records in a shared input tier and per-check scratch tiers, ADR 0016), whose names the checker reads through a name view. | yes (`input.fs`, `name-equal.fs` through the environment, once `main.fs` requires it; `compact*.fs` through `import/stage.fs`) |
| `kernel/` | The proof checker, under development: universe substitution, value and comparison; candidate signatures; the `mixed-*` shift, instantiate, beta, compare, convert and inference passes, which reject by ADR 0011's rules (`mixed-head.fs`: the head kinds they read), inference over free variables (`mixed-open.fs`: Lean's `instantiate_rev`, `abstract`, `mk_pi`; plan task 4.2.2a); Lean's weak head normal form with unfolding (`whnf.fs`) and definitional equality (`defeq.fs`, which conversion runs; plan tasks 4.2.2b-c, ADR 0014); the definition and theorem probe; the checked environment v0 and its publisher (`environment.fs`, `env-publish.fs`) and its session, one declaration checked and added at a time in a visible set (`env-session.fs`, ADR 0012 Amendment 3; no command uses it yet; see [CHECKED_ENVIRONMENT.md](../docs/programming/CHECKED_ENVIRONMENT.md)). See [`kernel/README.md`](kernel/README.md). | yes, through `load/kernel.fs` and `load/checker.fs` |
| `import/` | The reader of Lean's lean4export NDJSON files (`ndjson.fs`, see [NDJSON_READER.md](../docs/development/NDJSON_READER.md)), the check of its manifest (`manifest.fs`) and its record-counting tool (`ndjson-count.fs`); the re-exporter, which writes every record back in the exporter's exact bytes (`ndjson-emit.fs`; see [Re-export](../docs/development/NDJSON_READER.md#re-export)); staging of decoded expression records into the term store (`load.fs`); the importer stage (`stage.fs` and `stage-records.fs`, ADR 0016 C9 step 2): an export, checked against its manifest by default, staged into a compact input tier with 32-byte declaration records, the name-to-declaration array and constants resolved when sealed; the feed (`feed.fs`, plan task 3.2.2, ADR 0016 C9 step 3), which makes a sealed stage the current context's checker input in file order, its names and expressions read from the stage in place (lets and projections too; only an mdata expression and the terms above one copied) and its levels and declarations copied into the context's stores, any size; names, levels and expressions given to a stage by a program without text (`pieces.fs`, ADR 0030); their session forms, an open tier over a sealed stage that takes one declaration or block a step and gives a refused one back (`stage-session.fs`, `feed-session.fs`, ADR 0012 Amendment 3); the checker's input read directly from an export (`checker-input.fs`, plan task 3.2.2 v0: the stores' default capacities, small exports only); run records, the evidence of one check of an export, and their replay (`run-record.fs`, `run-replay.fs`, whose texts follow `lib/text-rule.fs`; see [run records](../docs/programming/RUN_RECORDS.md)): the one place outside `kernel/` that runs checks and reads the checked environment, only through its public words. | yes, through `load/import.fs` and `load/checker.fs` (some through `cli/`) |
| `cli/` | The command line (`leanforth.fs`, plan tasks 3.4.1-3.4.2; a LeanForth text's check, on the front end, in `leanforth-text.fs`): `check` (with `--record`), `replay`, `print` (with `print.fs`: proof outlines from the derivation log), `count`, `reexport`, `version`, `capabilities`, the exit codes 0-5, and the Forth words behind them; see [the command line](../docs/user/COMMAND_LINE.md). Uses `lib/`, `core/`, `kernel/`, `import/` and `present/`; nothing but `main.fs` uses it. Untrusted: it prints a declaration's verdict as the checker published it. | yes |
| `syntax/` | The Lean-source parser (converter slice 1a, `bin/leanforth parse`; [PARSE.md](../docs/user/PARSE.md)): the syntax tree store (`stx.fs`), the reader of the syntax data, Lean's grammar written by pinned Lean (`grammar.fs`; [SYNTAX_DATA.md](../docs/programming/SYNTAX_DATA.md)), Lean's parser state, context and cache (`state.fs`), its lexer (`lexer.fs`), its combinators, longest match and Pratt loop run from the data's trees (`parse.fs`) and the command loop with Lean's recovery and scopes (`module.fs`). No word per Lean construct. Uses `lib/`, `core/lean-chars.fs` and `front/data-file.fs`, never `kernel/`. Untrusted: it only prints trees. | yes, through `load/syntax.fs` |
| `convert/` | The Lean-to-LeanForth converter (converter slices 1b and 1c, `bin/leanforth convert`; [CONVERT.md](../docs/user/CONVERT.md)): the engine that reads one row per Lean form and resolves names, applications and dot notation as Lean does (`convert.fs`), the rows and the writers of the forms that need logic (`forms.fs`), the binders Lean adds itself for an auto-bound implicit or a `variable`, written from the library's stored statement (`implicit.fs`; the library's side is `cli/convert-stored.fs`), dot notation by the constant heading the term's type and the structure's fields, as Lean's `elabAppLValsAux` (`dot.fs`, batch 1e; the fields from the elaboration data's projection records, in `cli/convert-stored.fs`), named arguments `(x := e)` placed by the function's binders as Lean's `elabAppArgs` (`named.fs`, batch 1h; the binder types' dependence in `cli/convert-stored.fs`), and the commands: which convert, their names, modifiers and `X in`, the refusals and `convert-text` (`command.fs`). Uses `lib/`, `syntax/` and `present/print-forth.fs`, never `kernel/`. Untrusted: only `check` accepts the text it writes. | yes, through `load/convert.fs` |
| `rt/` | The Lean runtime of the translation route (part P1 of [TRANSLATION_ROUTE.md](../docs/design/TRANSLATION_ROUTE.md); [RUNTIME.md](../docs/development/RUNTIME.md)): Lean 4.35.0's object model as the word list `lf-rt` on `lib/` alone (objects and counts, constructors, closures and application, Nat and Int, the fixed widths, Bool, Char, Float, arrays), its checking variant and its table of inline forms; loaded by `load/rt.fs`. | no |
| `program/` | Verified-program track: the example words (clamp, checked add, abs, factorial, gcd, in-range), the stack-depth analyzer, the IR interpreter (`ir-run.fs`) and `leanforth verify`'s reader (`verify.fs`, loaded by `scripts/program_verify.py`); the IR 0.1 reader `ir-reader.fs` is the tests' oracle only. | yes, but `verify*.fs` and `ir-reader.fs` (review R1, 2026-11-18) |
| `il/` | Lean's compiled functions run as Forth words (the translation route, part P2; [TRANSLATION_ROUTE.md](../docs/design/TRANSLATION_ROUTE.md)): the seed file's reader (`seed-read.fs`, on `lib/fields.fs`; [SEED.md](../docs/development/SEED.md)) into the records of `il.fs`, the declarations' word lists and information (`decls.fs`), the bodies compiled at their first use (`stubs.fs`), the frames on Gforth's locals stack (`frame.fs`), the emitter of Lean's IR statements as Forth code that calls only the runtime words of `lf-rt` ([RUNTIME_WORDS.md](il/RUNTIME_WORDS.md); `emit.fs`), the loader with Lean's module initialisation (`load.fs`), the code that arrives with an import, read from Lean's own IR objects (`ir-object.fs`) and compiled at its first call (`program.fs`, slice M1), and `bin/leanforth run` (`run.fs`; [RUN.md](../docs/user/RUN.md)). Uses `lib/` only; the runtime it calls is `src/rt/` (part P1, loaded by `load/rt.fs`). Untrusted: it runs programs and proves nothing. | no: `bin/leanforth run` loads it on the runtime |
| `present/` | Presentation: untrusted output formatting that the checker never reads. The presentation side table (`binder-table.fs`: binder names and kinds, source record IDs, declared types) and the term printer (`term-printer.fs` and the `print-*.fs`, `latex-text.fs` modules it loads) in Lean's notation, ASCII and LaTeX; the labels and notes of proof steps (`note-table.fs`) and the printer's Forth mode (`print-forth.fs`, a declaration as the LeanForth words that build it); the proof outline printed from the derivation log (`proof-outline.fs` and `log-view.fs`, plan task 2.4.4, in plain text or as LaTeX, 8.6.1; its header shows the statement in Lean notation, mathematics and LeanForth words, `statement-forms.fs`, 8.6.2; the log's structural check, `log-check.fs`, which the outline applies before it prints; [PROOF_OUTLINE.md](../docs/user/PROOF_OUTLINE.md)). See [the user guide](../docs/user/TERM_PRINTER.md). Uses `lib/` and `core/`, never `kernel/`. | yes, `term-printer.fs` and `proof-outline.fs`; the checker never uses them; `note-table.fs` and `print-forth.fs` no |
| `front/` | The untrusted front end ([ADR 0021](../docs/adr/0021-front-end.md), proposed; plan FE1), started 2026-11-12: the natural reader (`reader.fs`, FE1a), which gives LeanForth's words their meaning in natural LeanForth, the default form (`author/form.fs`; the kernel form needs the word `kernel-form`), and builds Lean-shaped syntax trees with positions in the syntax store (`syntax.fs`), stopping as not supported yet where elaboration or a tactic would begin; and the metavariable context (`mvars.fs`, FE1b), after Lean's `MetavarContext`, whose metavariables are leaves of the term and level stores (`core/mvar-leaves.fs`) that the export writer refuses (ADR 0021 D2), with bottom-up walks on heap stacks (`dag-walk.fs`; a leaf search on them, `term-find.fs`); and the first pieces of the Meta layer (FE1c, tested alone and compared with pinned Lean): level unification (`level-defeq.fs`), bound-variable instantiation, abstraction and head beta (`instantiate.fs`, on the memoised (node, depth) rebuild walk `offset-walk.fs` that `beta-inst.fs` and `binder-hint.fs`, Lean's `resolveBinderNameHint` for simp's and rw's results, share), level equality and Lean's cheap level simplifications (`level-simp.fs`), `Level.normalize` (`level-normalize.fs`), universe-parameter instantiation (`level-params.fs`), the rebuild of a Sort or constant over new levels it shares with `mvars.fs` (`level-map.fs`), the view of the environment (`meta-env.fs`: reducibility and unfolding under each transparency, from the input and the elaboration data), `whnfCore` and `whnf` (`whnf.fs`, with the spine and level-list words in `meta-spine.fs`; Meta's `reduceNat?` in `reduce-nat.fs`, over the Nat operation table `core/nat-ops.fs` the kernel shares, plan S3a; `unfoldDefinition?`'s steps in `unfold.fs`, plan S2), instantiation with beta (`beta-inst.fs`), the first cases of type inference (`infer.fs`) and term unification (`defeq.fs`, Lean's `isDefEq`, with its lazy delta reduction in `defeq-delta.fs`, with Lean's `==` and eta shapes in `term-eqv.fs`, the quick proposition and proof tests in `prop-quick.fs`, `checkAssignment` and `mkLambdaFVars` in `assign-check.fs`, `Nat` values and offsets in `nat-offset.fs` and parameter facts in `fun-info.fs`; `acLt`, the term order of simp's ordered rewriting, in `ac-lt.fs`); for the tactic framework (FE1g-1), Lean's local declarations and local contexts, one per metavariable (`lctx-views.fs`), goals, clear, rename and the goal list (`goals.fs`) and the goals' text as Lean's `trace_state` prints it (`goal-print.fs`); tactic proofs read into a record of steps (`tactic-syntax.fs`, FE1g-2) and run at `end NAME` (`tactic-run.fs`, FE1g-3: blocks as heap frames, focus and done, saved states, fuel, `by-sorry`, the closing over the binders and the hand-over; the statement from FE1e's hook) and the first tactics (`tactic-basic.fs`, FE1g-4: `by-intro:`, `by-exact`, `by-rfl`); the tactic library they are written on (plan slice a2-i; the layers in [FRONT_LAYERS.md](../docs/development/FRONT_LAYERS.md)): the throwing faces of the Meta words and the bridge back to outcomes (`meta-must.fs`), Lean's term builders from `mkConst` to `mkAppM` (`app-builder.fs`) and its binders and telescopes, `withLocalDecl`, `forallMetaTelescopeReducing`, `mkLambdaFVars` and `mkForallFVars` (`telescope.fs`); the elaborator (plan S1, FE1e6-7, branch `s1-elab`): pending instance problems and default instances (`elab-pending.fs`), ensureHasType, mkCoe and the CoeT search (`coerce.fs`, batch 10), applications (`elab-app.fs`, Lean's `elabAppArgs` on frames), terms, numerals and `binop%`/`binrel%` (`elab-term.fs`), binders inside terms, `∀`, `fun`, `∃` and `→` (`elab-binders.fs`, Lean's `Elab/Binders.lean`, statement slice B), and the glue that elaborates a natural declaration at `end NAME`, by-exact's term and `#check` (`elab-decl.fs`, which sets the hand-over's, the runner's and the tactics' hooks). Uses `lib/`, `core/`, `present/` and `author/`, never `kernel/`, and `import/` only for the stage's names (`meta-env.fs`, as `elab-data.fs`); the command line hands it a library constant's argument count (`cli/check-lf.fs`). | yes, through `load/front.fs` |
| `author/` | The untrusted authoring layer (plan task 8.1.2, ADR 0017): theorems and proofs written as LeanForth words and run by Forth's own interpreter, line by line (`runner.fs`, the top module), with case-sensitive names, namespaces, labels and notes and errors with line and column; a library's constants named through a finder (`library.fs`), and the declarations a run made written as export records (`export.fs`), which `leanforth check FILE.lf` reads into the importer stage (`cli/check-lf.fs`; plan tasks 8.2.1c-d, ADR 0017 Amendment 2). See [the reference](../docs/programming/LEANFORTH_WORDS.md). Uses `lib/`, `core/` and `present/`, never `kernel/` or `import/`; the kernel, the data model and the importer never load it (`tests/author/check_author.py` checks that). | yes, through `cli/check-lf.fs` |
| `front/` | The front end's modules (plan FE1-FE12, ADR 0021; untrusted, never loaded by the kernel): `elab-data.fs`, the reader of a library's elaboration data (plan row FE1d, [ELABORATION_DATA.md](../docs/programming/ELABORATION_DATA.md)), checked against the importer stage's names and kept in the checker context for the elaborator, with format 4.5's export aliases and theorems' binder names in `name-data.fs` (converter batch 1e), framed by `data-file.fs` (a whole data file read by `dfile-read` from a spec of its header and record kinds, members read into a record by `dfile-fields`, and the shared framing error codes of LeanForth's data files; the syntax data's reader uses the same words). Uses `lib/` and `import/`, never `kernel/`. | yes, through `cli/check-lf.fs` |
| `front/num/` | The numerals library (library 3 of [LF_LIBRARIES.md](../docs/design/LF_LIBRARIES.md#appendix-f-libraries-3-8-of-pd20)): `lit-values.fs`, Lean's readers of literal values (`getNatValue?`, `getOfNatValue?`, `getIntValue?`) and the fixed-width integer types' `fromExpr`/`toExpr` from one table, with values in `lib/bigint.fs` (simp batch 3, A1). Used by simp's simprocs (`front/simp/simprocs.fs`, `simprocs/nat.fs`, and `simprocs/fixed.fs` and `simprocs/int.fs`, the fixed-width integer and Int simprocs laid from one table of Lean's two macros' members, simp batch 3, A2). Untrusted. | yes, through `front/simp/default-set.fs` |

## Rules

- Dependencies point one way: `lib/` ← `core/` ← `kernel/`, and
  `lib/` ← `core/` ← `present/` ← `author/` ← `front/`; `cli/` loads
  `author/` and `front/` too (`leanforth check FILE.lf`). `lib/` uses
  nothing outside `lib/`; `core/` never uses `kernel/`; neither uses
  `import/` or `program/`. `cli/` sits on top: it uses `kernel/`,
  `import/` and `present/`, and only `main.fs` uses it.
- One variant per operation. The superseded variants that used to live in
  `legacy/` were retired on 2026-11-02 (see below); do not re-add them or
  keep a second version of a current module beside it.
- Each file loads exactly what it uses (owner rule, 2026-11-02): after its
  header comment a module `require`s its direct dependencies, with paths
  relative to itself (`./x.fs` in its own folder, `../core/x.fs` elsewhere)
  and the library as a whole as `../lib/lib.fs`. `REQUIRE` loads a file once
  however many modules ask; `INCLUDE` of a source module is refused by
  `make check-portable-forth`, because a second load would make a second copy
  of its stores. `main.fs` requires the layer entries of `load/` and the
  command line; each entry requires the top modules of its layer, the ones
  no other module requires. `make smoke` loads every module on its own and fails if
  any of them, or `main.fs`, prints anything (a missing dependency or a
  "redefined" warning).
- Every mutable cell that a check writes lives in the checker context
  (`lib/context.fs`, ADR 0009), one copy per context: stores, walk,
  frames and module records are declared with `context-store:`,
  `context-walk:`, `context-walk2:`, `context-frames:` and
  `context-record:`, and what used to run while loading with
  `context-setup`; such modules define no `VARIABLE`, `store:`, `walk:` or
  `frames:`. Constants, tables filled while loading and deferred words set
  once while loading are shared and read-only. Shared and writable, besides
  the job pool's own records (`lib/task.fs`), are only the checked
  environment's registry (`lf-envs` in `kernel/environment.fs`; the
  environments themselves are on the heap), which only the task driving
  the checks writes, outside jobs; the parallel scheduler's record
  (`lf-sched` in `kernel/env-schedule.fs`), written only by that task
  outside jobs; the snapshot's (`kernel/env-snapshot.fs`): `snap-loading`
  (the record a load's check word reads), `snap-stale-allowed` (a flag
  set before loading), `snap-site-tables` and `snap-outers` (the
  writer's, one save at a time), and the import pass's `imp-current`
  (`kernel/env-import.fs`, one pass at a time); the NDJSON counter's export record
  (below), the re-exporter's module and export records
  (`import/ndjson-emit.fs`: they own heap buffers, so one re-export runs
  at a time), the checker input's export and manifest records
  (`import/checker-input.fs`, likewise), the run record's and the
  replay's records (`import/run-record.fs`, `run-replay.fs`: one run at a
  time) and the command line's manifest record for re-exports
  (`cli/leanforth.fs`).
  `tests/core/contexts.fs` (the core and kernel modules) and
  `contexts-main.fs` (everything `main.fs` loads) check this without a
  list: the dictionary the modules lay down while loading must be
  unchanged, byte for byte, after real checker work in contexts, so a
  forgotten `VARIABLE` fails even when it is only a register within one
  call. Converted: all of `core/` and `kernel/`, `import/load.fs`,
  `import/ndjson-count.fs` (its tally; its export record owns heap
  buffers and stays shared, so one count runs at a time),
  `import/checker-input.fs` (its tables), `cli/leanforth.fs` (its options and
  counts, set up with the defaults in every context), `present/` and
  the program reader and interpreter (`program/ir-reader.fs`,
  `ir-run.fs`); `import/ndjson.fs` and `import/stage.fs` keep no state
  of their own (every word takes an export or a stage record). `author/` keeps its state in context members
  too, but grows the dictionary while a proof runs (a word per name
  spelling): one more reason the kernel never loads it; `leanforth
  check FILE.lf` runs it once per process, within a dictionary reserve
  (ADR 0017 Amendment 1, A5 row 11).
- Tests `require` the modules whose words they use, or the smallest layer
  entry that serves them ([below](#layer-entries)); only a test that runs the
  command line's own words requires `main.fs`. They live in `tests/lib/`,
  `tests/core/` (for `core/`, `kernel/` and `import/` modules),
  `tests/present/`, `tests/author/`, `tests/program/` and `tests/cli/`.
- Style: [the Forth style guide](../docs/development/FORTH_STYLE.md);
  `make forth-metrics` reports per-folder totals.

## Layer entries

`scripts/tested-tree.py` reuses a target's recorded pass while the files it
reads are unchanged, following `require` from what its recipe runs. A test
that loads `main.fs` reads every module, so any change re-runs it; a test
that loads only its layer re-runs only for changes it can reach. The entries
of `load/` (2026-11-19, branch `layered-loads`) are those layers; each loads
its layer and what that layer stands on, and nothing else:

| Entry | Loads | Used by |
| --- | --- | --- |
| `load/kernel.fs` | the definition and theorem probe and check-declaration, on `lib/` and `core/` | the kernel's unit tests and pinned-Lean tables (`tests/core/*-table.fs`, the first-checker driver, the stream readers) |
| `load/import.fs` | the NDJSON reader, staging, the importer stage, the feed and the saved input tier, on `lib/` and `core/` | the fed first-checker driver, after the kernel |
| `load/checker.fs` | `kernel.fs`, `import.fs`, and the checked environment's snapshots and import pass (which read run records and print their names with `present/name-text.fs` and the three modules it needs) | the snapshot tests (with `cli/check-run.fs`), the front end's tests that hand declarations to the kernel |
| `load/program.fs` | the verified-program track's examples, depth analyzer and IR interpreter, on `lib/` | — (`main.fs`) |
| `load/present.fs` | the term printer and the proof outline, on `lib/` and `core/` | — (`main.fs`) |
| `load/front.fs` | the Meta layer, the elaborator and the tactics, on `lib/`, `core/`, `present/`, `author/` and the importer stage's names | the front end's tests (those that open a library add `checker.fs` before it and `cli/check-lf.fs` after it) |
| `load/syntax.fs` | the Lean-source parser (`syntax/module.fs` and what it loads), on `lib/`, `core/lean-chars.fs` and `front/data-file.fs` | `load/cli.fs`; `tests/syntax/parse.fs` loads `syntax/module.fs` |
| `load/cli-checker.fs` | `checker.fs` and the command line of exports and snapshots (`cli/print.fs`, `cli/leanforth.fs` and what they load): no front end, authoring words or program track | `bin/leanforth-checker`, and through it the export-only tests and comparisons; `tests/core/env-import.fs` |
| `load/cli.fs` | the whole command line, a LeanForth text's check included (`cli/leanforth-text.fs` on `cli/check-lf.fs`), the modules before `cli/leanforth.fs` in the order it once required them | `main.fs`; with `checker.fs`, `present.fs` and `front.fs`, the front end's tests that check a text through the command line |

`main.fs` requires `checker.fs`, `program.fs`, `present.fs`, `front.fs`
and `cli.fs`: the order in which it listed the modules itself before, so
every definition comes in the same order (every wordlist's words compared
byte for byte on Gforth 1.0 and 0.7.3), but for the 17 words of a text's
check that `cli/leanforth-text.fs` took over from `cli/leanforth.fs`, which
come after the rest of it, in their order (`cli-text-run` keeps its place,
now a deferred word that file sets). `bin/leanforth` runs `main.fs`;
`bin/leanforth-checker` runs `cli-checker.fs` and prints the same for every
export and snapshot command (`make test-cli-checker`). The kernel and the importer are not two separate
layers above `core/`: the kernel's snapshot modules (`env-snapshot.fs`,
`env-import.fs`, `env-layers.fs`) use the importer, and
`import/run-record.fs` uses `kernel/check-declaration.fs`; they meet in
`checker.fs`. `make check-layers` (`scripts/check-layers.py`, part of `make
test`) fails when an entry loads a folder its layer may not use, when a
file of `lib/` or `core/` loads outside its rule above, when `main.fs` loads
a module through no entry or command-line file, when a test requires
`main.fs` without being in its list (the tests of the whole load), or when
Gforth, loading an entry alone, loads a file the static closure lacks. Add a new top module to its layer's entry, not to `main.fs`.

## Where things moved (2026-11-02)

`src/experimental/` was split by computing which modules the current
`mixed-*` path actually uses: 9 data-model modules went to `core/` (joining
`terms.fs`), the 13 checking modules to `kernel/`, `load.fs` to `import/`,
`program-depth.fs` to `program/`, and the remaining 27 modules plus
`core/arena.fs` to `legacy/`. File names were kept. `src/leanforth.fs` (a
one-word placeholder) was replaced by `main.fs`. Dated review records keep
the old paths.

Later the same day `legacy/` (28 files) and its tests in `tests/legacy/`
(91 files) were deleted, with the owner's approval, once the current code
had at least the same test coverage; what replaced each capability is in
[the decisions record](../docs/project/DECISIONS.md) ("Legacy retired —
2026-11-02").
