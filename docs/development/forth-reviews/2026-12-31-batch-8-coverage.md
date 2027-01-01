# Review of the repair after `make cover-changed` of batch 8 (tr-batch-8, df7acf91f), 2026-12-31

**GO.** Range: `49e011c90..df7acf91f`, one commit. **0 high, 0 medium, 3 low.**
Opus 5.6, a fresh reviewer; an AI review, which does not replace the owner's yes. Shortened by the integrator.

`make cover-changed` had found two places on changed lines that no test ran: `first-child` in `src/text/same.fs`, and the step of `(bye)` in
`src/lib/native/prims.fs`, known as unreachable. The commit tests the first, gives the two new names beside the second a line of their own, and plants two faults.

**The parts are right.** The list of names behind `engine:` is the same, in the same order; the engine's sum (1197865185) and `native-engine?` are as before on gforth-fast 1.0.2. The
line in the recorded reason is that of `(bye)`. The test holds `;` against none both ways, with the flag, another action, and equal ones. Both faults make it fail.

**Findings**, all in the row of `same.fs` for `doSeqItem`, which `cd3f5261b` had brought: no wrong answer. All three are plan row 9.4.10p.
1. Low, speed, `same.fs:135` with `:144-146`. Of two actions that differ, the first part is walked twice, so the time doubles with each `do` inside another: 2 ms at depth 8, 66 ms at 12,
   1.3 s at 16. `∀` did so before (1.9 s at 16). Asking for the sign first, then once for the action, took 0.2 ms at 16 on the reviewer's copy, where six test files of `tests/text` passed.
2. Low, `same.fs:125,135`. Whatever stands second is passed over: `doSeqItem[ a null[ x ] ]` counts as `doSeqItem[ a null[ ] ]`. Lean's grammar has only `;` or nothing there (`Do.lean:27`), so
   no file that was read has it. Say so, or ask for `;`.
3. Low, tests, `step-words.fs:217`. Not tested for actions: `;` in what Lean keeps as data (`binderTactic`), parentheses in the action beside a `;`, two actions in a row. The reviewer's
   probes of the three gave the right answers. The first is the one worth adding.

**Run by the reviewer**, on a private copy: step-words.fs; 15 pairs of trees; the times above (single runs, load about 20); the two faults and six more, of which one survived step-words.fs (that
of finding 3; `same-data-any-sign` is the general fault for it). **Not run by the reviewer:** `cover-changed`, `pre-tier`, `make tier`, Gforth 0.7.3, `convert`.
