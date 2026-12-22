NOT DONE: works end to end (claim holds for the cases run; user sentences below are wrong)

Checker B, slice 4b-1, commit ecb05050 (git archive copy), 2026-12-22. One run at a time, nice 5, ulimit -u 1200.
Claim: "A user can have the inductive types and structures of a file that imports nothing (`prelude`) checked by
LeanForth's kernel." Stage: works end to end for the cases run.
Entry: `GFORTH=.../gforth-fast bin/leanforth elab --seeds .claude/work/seed-format2 --lean-path LEAN_LIB FILE.lean`;
compared with `lean -DElab.async=false FILE.lean` (pinned 4.35.0). Inputs: /tmp/claude-1000/s/332615979086/scratchpad/done-4b1/in/, output .../out/.

Accepted (lean exit 0, leanforth exit 0, "refused: 0"), each with a def/theorem by the recursor, about 9-11 s:
  enum (12 decls), rec (12), mutual Tree/Forest (21), indexed Vec (17), nested List-in-Rose with rec_1 (22),
  Prop large elimination T/And/False/Eq/Acc (35), structures dependent + extends + Ext.rec (38).
  (My first inputs lacked lcAny/lcErased/explicit refl arg; both programs gave the same errors.)
  Same kinds in a file that imports Init (init.lean): exit 0 / 0, "accepted: 143 declarations ... refused: 0",
  135 imported constants checked, 16 s.
Refused twins (lean 1, leanforth 1): non-positive (`Bad: rejected: arg #1 of 'Bad.mk' has a non positive occurrence`),
  nested and mutual non-positive (rejected; nested message is worded differently from Lean's). Universe too small,
  wrong constructor type, wrong recursor use written in a file: stopped by the elaborator, same text as Lean.
  Kernel path for those (meta.lean, `import Lean`, addDeclCore, lean 0 / leanforth 2, 253 s): universe, constructor,
  positivity, recursor use all refused; then `ghost`/`ghost2` naming Box, Box.mk refused "unknown constant 'Box'",
  and a good `Box` under the same name is added. Nothing of a refused block stayed.
  Hand-built `Sort (imax u 1)` block: refused "'Y' is not checked: LeanForth's kernel gave no verdict" (Lean adds it).
LeanForth-only refusals, each said by name, none silent: unsafe inductive; `@&` in a constructor's target
  ("'R.mk' has metadata (@& makes some) ..."); header visible only after a recursor reduces ("'M' shows a binder or
  its target only after reducing a match or a projection"). `@&` on a binder's type or an index: accepted, as Lean.

FINDING 1: in a `prelude` file those three refusals end with exit 1, not 2, and the report adds lines that say
rejected, although Lean accepts the file (lean exit 0). unsafe_min.lean (`prelude` + one `unsafe inductive`):
  W: not supported yet by LeanForth: unsafe inductive types are not supported yet
  W: rejected: it uses an unknown constant        (and the same for W.rec, W.mk)
  --json: "refused":4,"status":1
  unsafe_init.lean, meta_tgt_init.lean, matchhead_init.lean (imports Init): exit 2, one line each, plus "LeanForth
  does not support part of this file yet". The prelude report lacks that line.
  Cause as far as seen: Lean re-adds a refused block as axioms typed `sorry` (pos_init shows `axiom Bad : sorry`);
  a prelude file has no `sorry`, so they fail. Also seen after a real rejection (Bad, Bad.rec, Bad.mk lines).

Wrong sentences and corrected wording:
1. docs/user/ELAB.md:8 "such a file ends with status 2" and :69 "`unsafe inductive` | not supported yet, status 2"
   (also :121 for these refusals). Fix the code, or add: "In a `prelude` file a refused inductive block ends with
   status 1, and the report also says `rejected: it uses an unknown constant` for its names; Lean accepts the file."
2. docs/user/ELAB.md:6-8 "Not supported yet" (and the table :58-70) omits two refusals `elab` gives. Add: "an
   inductive type with `@&` where Lean's kernel reads it as written, or one whose header or field shows its form only
   after a recursor, match or projection is reduced".
3. docs/project/PROJECT_PROGRESS.md:36 "It does NOT work in a file that imports anything whose constants the block
   names: imported constants are still unchecked and refused (slices 6a)." False now (init.lean above). Write:
   "In a file that imports, `elab` checks the imported constants the block names, then the block."
4. PROJECT_PROGRESS.md:36 "a structure in `Sort (imax u 1)`": a structure written so in a file is ACCEPTED (Lean's
   elaborator makes it `Sort (max u 1)`, both `#check` lines say so). Only a hand-built declaration is refused.
5. PROJECT_PROGRESS.md:33 "Refused still: ... `unsafe inductive`, `unsafeCast`" lists no other inductive refusal;
   add those of 2.
True as run: PROJECT_PROGRESS.md:36 first sentence; ELAB.md:62; ELAB.md:131 (inductive timing, 16 s here).

Not run: any make target or suite, so line 36's counts (6 of 7 inputs, 605 Init blocks, 232 kernel cases) are
unverified; Gforth's checking engine and 0.7.3; `bin/leanforth run`; Mathlib files; `deriving` beyond DecidableEq;
the CI jobs and the review log were not checked. Meaning of BRIDGE.md's 17 metadata cases was not repeated.
