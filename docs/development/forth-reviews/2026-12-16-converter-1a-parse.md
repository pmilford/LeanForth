# Forth review: converter slice 1a, `bin/leanforth parse FILE.lean` (2026-12-15 and 2026-12-16)

A Lean-source parser in Forth, the first slice of the Lean-to-LeanForth converter: it reads a
Lean file with only Gforth and a syntax data file that pinned Lean writes once
(`scripts/export-syntax.sh`: tokens, syntax kinds, and Lean's own parsers as combinator trees),
and prints Lean's syntax tree of each theorem command. New: src/syntax/ (grammar.fs, lexer.fs,
module.fs, parse.fs, state.fs, stx.fs), src/lib/prefix-table.fs, src/front/data-file.fs (the
data-file reader taken out of elab-data.fs and shared with it), src/core/lean-chars.fs (moved
from present/name-text.fs), the command in src/cli. Everything is untrusted front end: no path
reports a proof accepted.

Range `ec9e4509..18d09600` (branch fconv-1a): reviewed on `ec9e4509..67f304d1`; fix round
`67f304d1..56e6faf0`, re-checked by a second independent reviewer; second fix round
`56e6faf0..18d09600`, whose one finding with a wrong answer (N1) the orchestrator reproduced
on the final head. Independent Forth reviewers (Opus).

## Review: 2 high, 8 medium, 8 low. Merge after fixes.

Thirty-five Lean texts of the reviewer's own against pinned Lean's tree: 27 equal node for
node with positions.

- H1: a file that declares syntax (`notation`, `syntax`, ...) got a tree without that syntax,
  exit 0. Fixed: the data marks syntax-declaring commands; the parser stops with exit 2.
- H2: a 2,500-term expression overflowed the return stack (exit 5). Fixed: nodes store their
  first and last token, the tree walk uses lib/walk.fs; 5,000 nested terms parse.
- M1 CRLF refused where Lean reads it as LF: fixed (`crlf>lf`, lib/text-run.fs).
- M2 forms of `open` refused: `hiding`, `renaming` and `(a b)` now as Lean; an `open` the data
  cannot resolve stops with exit 2.
- M3 imports not checked against the syntax data: fixed, exit 2.
- M4 the test oracle dropped Lean's error at the end of input: fixed.
- M5 `gr-primitive` wrote a table after load: fixed (aborts once a context exists).
- M6, M7 reuse: `dfile-read` and `dfile-fields` in data-file.fs serve grammar.fs and
  elab-data.fs (eight small-copy allowances removed); the walks use lib/walk.fs; atoms print
  through json-write.fs; elab-data.fs uses the shared error codes again.
- M8 87 never-run blocks: tested or removed; `make cover-changed` passes.
- Low: named error codes and record fields, comments corrected.

## Re-check of the first fix round: 1 high, 4 medium, 6 low. Merge after fixes.

Forty-nine texts; the first review's findings confirmed fixed except part of M2.

- N1 (high): after `open X in` Lean switches on X's scoped syntax for that parse; the parser
  did not and printed a different tree with exit 0 (`open Int in def x : Int := -[3+1]`).
  Fixed in `6b677265`: an `open .. in` (command, term and tactic forms) naming a namespace
  with scoped syntax stops with exit 2. Reproduced on `18d09600` by the orchestrator: the
  three forms exit 2; a file declaring a notation exits 2; a `prelude` file and a 5,000-term
  theorem parse with exit 0.
- N2 files starting with `prelude` or `module` refused: fixed, the data carries the header's
  own tokens.
- R1 the shared reader threaded four values through every word (deep shuffles 3 to 18):
  rewritten around the `/dfile` record and a step table run by `outcome-steps`
  (lib/outcome.fs, with the new `outcome-steps2`); shuffles back to 3.
- N4 three surviving faults: two now caught, one recorded as equivalent with a pinning test.

Open, as plan tasks (9.4.8z21): N3, `namespace X` followed by `open Y` is refused where Lean
parses (the data cannot resolve a relative open); N5, the list of syntax-declaring commands
in the generator is written by hand; N6, the parser's helper words are public (ADR 0010 asks
for a private wordlist); three small copies (`pt-slab`, `pt-fail3` in prefix-table.fs,
`counted-index` in bytes.fs); R2 and R3, the kind names, counts and elab-data.fs's member
reads onto the shared row tables (about 50 to 70 lines less), as the first step of slice 1b;
lines over 90 characters in parse.fs and lexer.fs.

Size: 1,150 code lines in the new files (grammar 311, parse 286, module 171, lexer 145,
state 80, stx 71, prefix-table 62, command 24) against the design review's estimate of 1,060;
grammar.fs and module.fs are over, the first by the record reader, the second by the stops
the reviews added.

Not run by the reviewers: the tier, `make test`, the Init measure, Gforth 0.7.3. An AI review
does not replace the human gate (mathematical parser semantics): the owner approves a
summary before the merge.
