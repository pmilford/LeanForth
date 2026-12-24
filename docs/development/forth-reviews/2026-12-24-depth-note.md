# Forth review: a declaration too deep for Lean's kernel is told (branch tr-all, 2026-12-24)

Range 2bd72066c..402094c8b, by an independent AI reviewer (forth-reviewer, Opus 5.6). Verdict: 0 blocking, 1 medium, 4 low; nothing changes what the kernel accepts: the note is made after the add has its result and only sets bits for the report.

- **D1 (medium). A false "past".** Lean caches the types of terms by `==`, and one checker serves a declaration's type and then its value; the walk knew only the same object, and began anew for each term. Two shapes run at depth 1 (limit 16): a type `P x` with a value `(fun h : P x => h) (t x)`, the ordinary `have`, and two equal terms that are separate objects. Pinned Lean accepts both; the walk called both too deep.
- **D2 (low).** A declaration whose name is taken is told, though Lean says `alreadyDeclared` before it goes into any term.
- **D3 (low).** Five planted faults pass the tests: `let` without its value or its type, the overflow answering false, its `catch` removed, the missing value of an axiom walked.
- **D4 (low).** The header says "met before" where Lean asks `==`.
- **D5 (low, style).** An IF chain before a table in `parts-visit`; a line of 91 characters.

No fault found: the limits (exact at 8,191 and 8,192 levels with depth 512; 2^60 wraps to 0 as in C++), leaks, stale fields, the order of the notes, the copies of `--all`. No existing word measures this depth; `noted-at` and `note` of `mdata.fs` should serve for D1.
Run: probes on a private copy of `tests/bridge/ask.fs`, six planted faults, pinned Lean on seven declarations. Only read: the launcher, `elab.fs`, the survey, the corpus cases, Lean's `inductive.cpp`.

## Answers

- **D1 mended.** The walk notes each term that it goes into by `noted-at` and `note`, and one set of notes serves all terms of the declaration. (Lean's checkers are several for an inductive, a mutual and an `unsafe` declaration: there the count can be too low, never too high.) Left open by the reread, below. The depth that an Expr has cached is asked first, so nothing is walked in ordinary files. The heartbeats of the comparisons are taken back. Both shapes are tests.
- **D2 mended** for a taken name. Another fault that Lean finds before the deep part is told for nothing: BRIDGE.md says so.
- **D3 mended**: tests for each, and planted faults (`tests/mutants/faults.d/tr-check-once.toml`).
- **D4 mended.** **D5**: the line is short; a table of its own counts as one more global in the style ratchet, so the two special kinds stay before the shared table.
- Found by the test of the overflow: a THROW of the locals stack (-2058) was not among those that count as deep recursion (`deep?`); an add that ended so was a fault of the run (status 5). It is now refused as Lean's `deepRecursion`, a limit.

## Reread of 402094c8b..c26da12d7 (the same reviewer)

0 blocking, 1 medium, 0 low. D2 to D5 closed; one set of notes for the whole declaration gives no false line; the wider `deep?` is safe at its three callers, as each gives a refusal, no answer or a note. D1 is closed for closed terms and open below binders: `fun x => H (f^n x) (fun y => f (f (f (f^n x))))` at depth 1 is accepted by pinned Lean at n = 10 and 12 and refused at 13; LeanForth accepts all three and tells all three.

Answer: left, and said in the header of `nests.fs`, in BRIDGE.md and in plan row 9.4.9zz. At Lean's default depth it needs more than 8,192 levels; the line then says "can be another", the status is 2 and nothing false is accepted. Opening each binder would bring a local context into a walk that serves the report alone.
