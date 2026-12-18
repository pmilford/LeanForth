# Parsing Lean source: `bin/leanforth parse`

`bin/leanforth parse FILE.lean --syntax init.syntax.ndjson` reads a Lean 4
source file and prints Lean's syntax tree of each theorem command in it,
node for node as pinned Lean 4.35.0's own parser builds it (converter
slice 1a). It needs only Gforth and the syntax data file: no Lean and no
Python. The parser is written in Forth (`src/syntax/`) and has no Forth
word per Lean construct: every parser of Lean's grammar, the built-in ones
included, comes from the syntax data, which pinned Lean writes
([SYNTAX_DATA.md](../programming/SYNTAX_DATA.md)).

Parsing is the first step of converting a Lean proof to LeanForth (slice
1b, `convert`, is not built yet). A parse tree says nothing about whether a
theorem is true: the parser is untrusted, like the rest of the front end,
and nothing it prints is a check.

## The example in three forms

The statement 1 + 1 = 2, proved by `rfl`:

- Mathematics: 1 + 1 = 2.
- Lean (the input file `two.lean`):

  ```lean
  theorem two_eq : 1 + 1 = 2 := by
    rfl
  ```

- Lean's syntax tree, as `bin/leanforth parse --syntax init.syntax.ndjson
  two.lean` prints it (abridged; exit status 0):

  ```text
  command 1:0
  node Lean.Parser.Command.declaration
    node Lean.Parser.Command.declModifiers
      node null
      ...
    node Lean.Parser.Command.theorem
      atom "theorem" @0
      node Lean.Parser.Command.declId
        ident "two_eq" @8
        node null
      node Lean.Parser.Command.declSig
        node null
        node Lean.Parser.Term.typeSpec
          atom ":" @15
          node «term_=_»
            node «term_+_»
              node num
                atom "1" @17
              atom "+" @19
              node num
                atom "1" @21
            atom "=" @23
            node num
              atom "2" @25
      node Lean.Parser.Command.declValSimple
        atom ":=" @27
        node Lean.Parser.Term.byTactic
          atom "by" @30
          ...
  ```

The LeanForth form of the same theorem is what `convert` will print; see
[LANGUAGE_REFERENCE.md](LANGUAGE_REFERENCE.md) for the words.

## Usage

```text
bin/leanforth parse FILE.lean --syntax SYNTAX.ndjson [--all]
```

- `--syntax SYNTAX.ndjson` (required): the syntax data of the library the
  file imports. For files that import only Lean's `Init`, make it once with
  `scripts/export-syntax.sh .claude/work/fconv/init.syntax.ndjson - Init`
  (a developer's step that needs pinned Lean; see SYNTAX_DATA.md).
- `--all`: print every command, not only theorems (`#check`, `open`,
  `namespace`, definitions).

Each printed command starts with `command LINE:COLUMN` (line from 1,
column in characters from 0, as Lean counts), then one line per node,
indented two spaces a level: `node KIND`, `atom "TEXT" @BYTE`, `ident
"NAME" @BYTE` (the byte offset of the token's start; TEXT and NAME are
JSON strings as Lean's `Json.compress` writes them: `\"`, `\\`, `\n`,
`\r`, and `\u00XX` for the other control characters; literals are atoms inside a `num`, `str`, `char`,
`scientific` or `name` node), or `missing` where an error left a gap. The
whitespace and comments around tokens are not printed. The header
(`import` lines) is read but not printed. Namespaces, sections and `open`
are followed, so scoped syntax opened by `open` is available afterwards.
Each CR LF of the file is read as LF first, as Lean does.

## Exit status

| Status | Meaning |
| --- | --- |
| 0 | every command parsed |
| 4 | text it cannot parse: each error is printed as `error LINE:COLUMN MESSAGE` at Lean's position, and parsing goes on after it as Lean's does; also a file that is missing, unreadable or not UTF-8, a missing `--syntax`, or damaged syntax data (`error: ...`) |
| 2 | a form LeanForth does not parse yet (`error LINE:COLUMN stopped: unsupported`, with the reason when there is one): an antiquotation (`$x`), an interpolated string (`s!"..."`), a parser the data marks unsupported, an `import` the syntax data does not cover, a command that declares syntax (`notation`, `syntax`, `macro` and the others; the commands after it could use it), or an `open` (also `open X in`) whose namespace the data cannot resolve (below) |
| 3 | a limit: nesting deeper than the host's stacks (`stopped: exhausted`; 557 nested categories, such as parentheses or arguments, under `bin/leanforth`), or memory refused (`stopped: full`) |

`bin/leanforth-checker parse` exits 4: the export-only launcher has no
parser.

## What was measured

`make reference-parse-hand` (in `make check`) compares the trees of the 12
hand-translated proofs of `tests/front/hand/`, of a file of parse errors
(`tests/syntax/errors.lean`), of a `prelude` and a `module` header, of commands other than
theorems (`tests/syntax/commands.lean`: inductive constructors, with and without a doc comment,
a structure; 2026-12-16, after the fix that trims a symbol's newlines as Lean's `symbol` does)
of `open X in` with X's scoped syntax (`tests/syntax/open-in/`, five files since converter batch
1h's fix round) and of a copy with CRLF line ends with pinned Lean's, node for node, positions
included; errors by position. Files it must refuse (`tests/syntax/refused/`) must stop with exit 2. `make reference-parse-init` (in `make daily`)
does the same for Init's theorems proved by a `by` block of two or more
tactics, 9,089 commands in one file: on 2026-12-15 all 9,089 were equal,
none different and none refused (Forth about 23 s on Gforth 1.0, Lean
about 11 s, one thread each).

## Limits

- Messages are short (`unexpected token`, `position`); Lean's say what was
  expected. Positions are Lean's; the measure compares positions only.
- `open X` (also `open scoped X` and `open X hiding ...`) makes the
  syntax scoped to X active when it is at the top level and no `open` came
  before it, as Lean resolves X there. Elsewhere Lean may resolve X to a
  namespace N.X (N the current namespace or one opened) that the data
  cannot see; when a scoped namespace is X or ends with `.X`, the parse
  stops (exit 2) instead of guessing. So does `open «X»`.
- `open X in` (the command `open X in cmd`, the term `open X in e` and the
  tactic `open X in tac`) parses what follows `in` with the syntax scoped
  to each namespace X names active, and after it not (Lean's `withOpen`
  and `withOpenDecl`, since converter batch 1h; format 2 of the syntax
  data marks where). X is resolved as for `open X`, and the parse stops
  where the data cannot resolve it (above). As in Lean's
  `withNamespaces`, that part is read with a parser cache of its own and
  the whole syntax stack in view (`withResetCacheFn`). `open X hiding ..
  in`, `open X (a) in` and `open X renaming .. in` activate nothing and
  read what follows as it is, as in Lean (`withOpenDeclFnCore`).
- No antiquotations, interpolated strings or syntax quotations
  (`unsupported`); a file that declares new syntax stops there (exit 2).
- The header (`module`, `prelude`, `public`, `meta`, `import all`) is read
  with the whole token table and the header's own tokens, which are the
  header's alone, as in Lean's `parseHeader` (`prelude` after it is an
  identifier); Lean uses the empty environment's table there, which
  matters only for unusual `import` lines.
