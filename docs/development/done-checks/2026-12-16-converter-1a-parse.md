# Done check: converter slice 1a, `bin/leanforth parse` (2026-12-16)

Independent done checker (Sonnet), on main 235e5ae6. Nothing in the repository was changed. The checker followed docs/user/PARSE.md and docs/programming/SYNTAX_DATA.md as written.

MIXED, works end to end for the cases run; not Done (the Init measure, the tier and the other engines were not run by the checker). One sentence of PARSE.md was corrected after this check (the hand comparison covers 16 files).

1. Syntax data and trees (works end to end).
   - `scripts/export-syntax.sh <scratch>/init.syntax.ndjson - Init`: exit 0 in 6.8 s, "963 registrations, 1196 parsers, 0 unsupported".
   - `GFORTH=.tools/gforth/bin/gforth bin/leanforth parse --syntax <that file> tests/front/hand/le_sub_of_add_le.lean`: exit 0, 171 lines: the theorem command, its name, the implicit and explicit binders, `«term_≤_»` and `«term_+_»`, with byte positions.
   - The checker's own file of two theorems (one by `induction .. with` and `simp`, one by a term): exit 0, two commands, every tactic step and name present. Plausible; not compared with Lean by hand.
2. The tree equals pinned Lean's (works end to end on the hand files).
   - `make reference-parse-hand` with pinned Gforth and Lean: exit 0 in 36 s; 16 files "commands equal", no "different" line; the refused files stop with exit 2 after their equal commands.
3. Fails closed (works end to end). No run ended in a Gforth error or backtrace.
   - A syntax error: exit 4, `error 1:15 unexpected token`.
   - A file declaring `notation`: exit 2, "unsupported: the file declares syntax".
   - `open Int in` before a definition using its scoped syntax: exit 2, "unsupported: open .. in a namespace with scoped syntax".
   - No `--syntax`: exit 4, "parse needs --syntax DATA". A syntax file with one byte changed: exit 4 (the line it reports is not the changed line). A Lean file given as the syntax data: exit 4. An empty file: exit 0, no output. A missing file: exit 4.
4. The documents say that a parse tree is no check of a proof and list what is not supported; no output says "accepted".

Not run by the checker: `make reference-parse-init` (the 9,089-command measure), `make tier`, `make test`, gforth-fast and Gforth 0.7.3, deep nesting, `--all`, CRLF files, files with imports.
