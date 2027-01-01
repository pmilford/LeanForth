# Agent instructions — LeanForth

The short form of the rules, loaded by every agent (Codex reads it directly, Claude Code through `.claude/CLAUDE.md`).
Full wording, dates and reasons: [WORKING_RULES.md](docs/development/WORKING_RULES.md), same headings; read the
paragraph you need. A rule change goes into both.

**Large files: search, never read whole.** `docs/project/PROJECT_PROGRESS.md` (read only "Now, next, later"),
`docs/project/OWNER_DECISIONS.md`, `docs/project/PLAN_DRAFT.md`, `docs/development/FORTH_LIBRARY.md` and
`LIBRARY_WORDS.md` (grep for the operation you need). Before an architecture change read
`docs/design/TRANSLATION_ROUTE.md` and `docs/programming/INTERFACE_CONTRACTS.md`.

## Non-negotiable design decisions

- **Goal:** a finished, usable product: a theorem prover compatible with Lean 4.35.0 and all of Mathlib, and a checker
  for provably correct executable Forth programs. Prototypes are stages, not deliverables.
- **Route** (owner, 2026-12-18): Lean's own source, compiled through its small intermediate language to Forth. No hand
  ports of Lean's tactics or elaborator. What a user runs is Forth and needs only Gforth and downloaded data.
- **Trust:** a small kernel checks every proof term. Everything else (parsers, tactics, compilers, solvers, LLMs,
  explanations) is untrusted and can never make a theorem valid. Never assert an unchecked theorem as an axiom, treat a
  failed check as success, bypass the kernel or change the specification silently.
- **Exactly Lean by default, better than Lean with switches** (owner, 2026-12-21). An improvement that could change an
  answer is opt-in, runs only after Lean's own way failed, and is labelled in the result. Add a row to
  `docs/project/BEYOND_LEAN.md` the day you meet a limit of Lean or a possible improvement, with what was run.
- The canonical language is ordinary Forth tokens and words; mathematics is typed data. Infix notation belongs to an
  outer layer. Program correctness is against stated semantics; report the assumptions and the trusted boundary.
- Interfaces for tools are versioned, documented with JSON Schema and structured error codes, usable without a UI.
- Tensors carry explicit shapes, types, ownership and aliasing contracts, with a CPU fallback; no GPU in the kernel.
- Portable: Forth-2012 core, Gforth 1.0.2 as host, Linux and WSL, architecture-independent stored terms.

## Work process

- **Follow the critical path:** the "Now, next, later" list of `PROJECT_PROGRESS.md`, updated in the commit that changes
  a status. Do not build around a gate: ask the owner, in plain language, with a recommendation and reasons.
- **Design before code:** an architect step lists the words needed, those that exist and those that belong in a library;
  slices end in a command a user can run; an independent review of the design; kernel designs also need an ADR.
- **Test by what a change reaches, and never re-test an identical tree.** While working: the focused tests
  (`make test-changed`). Before handing back: `scripts/pre-tier.sh` (it ends with `make test-hosts`: the reached unit
  tests on gforth, gforth-fast and 0.7.3) and `make cover-changed`. Once per branch, on its
  final head: `make tier` (it picks the suite by what the branch touches and reuses recorded passes). `make daily` runs
  by itself, once a night and before a tag. Every run is under `ulimit -u 1200`. A worktree has no `.tools`: pass
  absolute `GFORTH=` and `LEAN=`, never create or link one. Details: `docs/development/TESTING_STRATEGY.md`.
- **Large work packages** (owner, 2026-12-31, asked four times): an agent gets a whole result (design, code, tests,
  pages, answers to the review), not a step; a batch holds several finished parts or one large one, with one review of
  the joins, one done check and one full run.
- **Order before the one full run:** reviews answered, planted faults, `scripts/pre-tier.sh`, `make cover-changed` and
  the done check clean; after it only documents change. Nothing starts without a memory limit; when memory is short,
  wait, do not restart. **After every batch** list what failed or ran twice by cause (memory, time limit, stale test
  data, unchanged code tested again) in `.claude/work/RETRO.md` and repair the method, not only the test.
- **"110% coverage":** every new or changed word has tests in each class that applies (pass and fail with every outcome,
  malformed input, interfaces, workflows, resources, state and rollback, regressions) and a planted fault in
  `tests/mutants/` for each risky word. **No coverage debt:** a never-run branch is tested in the branch that adds it, or
  removed, or recorded with a reason starting "unreachable:".
- **Reuse first.** Before writing a word, search `src/lib/` (`docs/development/LIBRARY_WORDS.md`) and the modules beside
  the change. Never hand-write a sort, table, map, heap, stack, walk, memo, growable array, bounds check, outcome chain,
  parser or printer helper that exists.
  - **Library first:** a general operation that two places need becomes a library or shared word, with tests, and every
    existing copy is replaced in the same branch. A library lands with its first caller and documents its profile
    (algorithm, cost, measured speed, callers).
  - **Reviews block on duplication.** Your report lists each general helper you wrote and why no existing word served.
- **Forth style** (`docs/development/FORTH_STYLE.md`): words of one or two lines with stack comments, data on the stack,
  locals only rarely and with the reason in a comment (owner, 2026-12-31; section 4),
  named fields, dispatch tables, one outcome vocabulary, no new module-level state. Run `scripts/forth-metrics.py` on
  every file you change; the style ratchet may not grow. Source goes in the folder `src/README.md` names.
- **Every change to Forth source gets an independent Forth review** (`docs/development/FORTH_REVIEWER.md`), saved in
  `docs/development/forth-reviews/` and logged there, before it reaches `main`. Fix each finding or make it a plan row.
- **Nothing is called done until the done checker says so** (`docs/development/DONE_CHECKER.md`): it runs the user's
  command on real input. Say exactly what was run; never "LeanForth proved". A file "works" only when its theorems and
  definitions are accepted by our kernel. Never claim a run that was not made.
- **Reports to the owner:** what a user can do now, with the command; what changed; what does not work; questions, each
  with a recommendation. Plain language: the owner knows Forth well and is not a Lean expert.
- **Documentation** changes with the feature, in the same branch; `docs/user/LANGUAGE_REFERENCE.md` with every LeanForth
  word. New documents go into the index `docs/README.md`.
- **Models** (owner, 2026-12-21): orchestrator Opus 5.6 at extra-high effort; subagents Opus 5.6 or Sonnet, always at
  high effort, both stated at the start. Opus for Forth code, reviews, designs, kernel work and the language reference;
  Sonnet for done checks, scripts, test vectors and routine documentation.
- **Commit as you go; push `main` only with `scripts/push.sh`**, at checkpoints every two to three hours, without asking.
  Never force-push or rewrite pushed history. GitHub CI is off; the script runs its jobs locally.
- **Merge without asking** (owner, 2026-12-31) when reviews, full run and done check are clean, then report. What the
  review gates below give to the owner is asked early, with the design, so that a finished batch does not wait.
- **The owner must approve:** GitHub authentication, remotes, tags, external services, destructive actions, privileged
  installs, new runtime or network dependencies.
- **Never delete what was not explicitly planned.** `.tools/` and other ignored folders are user data. List exact paths,
  look, then delete those by name in a separate command; no pattern-based cleaners. Never commit secrets.

## Review gates

A change to what the checker accepts, rejects, reads or writes (kernel rules, declaration import, certificate formats,
axioms, compiler or FFI assumptions, the meaning of mathematical text) needs all of:

1. The rules follow Lean's published kernel behaviour; no invented typing or conversion rule. An ADR first.
2. Comparisons with pinned Lean 4.35.0 agree, wrong and mutated proofs included, with tests that reach accepted, rejected
   and unsupported or unknown. No failure is ever reported or stored as accepted; malformed input fails closed.
3. An independent AI review of the exact change has no open finding.
4. The owner approves a short plain-language summary: what it does, evidence, risks, recommendation.

Refactoring that keeps behaviour the same in `src/kernel`, `src/core` and `src/import` is ordinary work: Forth review,
full tier, reported afterwards. Axioms: only `propext`, `Classical.choice` and `Quot.sound`, with Lean's exact
statements; never `Lean.ofReduceBool` or `Lean.trustCompiler`. Report each theorem's axioms. Results carry no
"experimental" or "pre-alpha" label.
