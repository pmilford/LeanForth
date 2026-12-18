# The syntax data: Lean's grammar for `bin/leanforth parse`

`bin/leanforth parse` ([PARSE.md](../user/PARSE.md)) has no Forth word per
Lean construct. Its grammar is a data file that pinned Lean 4.35.0 writes:
every token, every parser category and every parser that Lean's own parser
uses with a library imported, the built-in parsers of the Lean binary
included, each parser as a tree of Lean's combinators. The Forth parser
(`src/syntax/`) compiles each tree into cells when it reads the file and
runs Lean's combinators on them (converter slice 1a). The data and the
parser are untrusted: a tree is only ever printed, never checked.

## Making it (developers only)

```text
scripts/export-syntax.sh OUT EXPORT MODULE...
```

`LEAN` names pinned Lean's binary, never an elan proxy (default: the
project's `.tools` toolchain). For
`Init`: `scripts/export-syntax.sh .claude/work/fconv/init.syntax.ndjson -
Init` (EXPORT `-` records no export; give the library's export file to tie
the data to it, its SHA-256 in the header). It runs
`scripts/export_syntax.lean` (prints `export_syntax: 963 registrations,
1196 parsers, 0 unsupported` for Init) and adds the header; it writes
OUT only when every step succeeds.
The file for Init is 0.7 MB. Users get the file; they need neither Lean nor
Python.

## The file

NDJSON, one JSON object per line, framed like LeanForth's other data files
by `src/front/data-file.fs`: a header line, then the records, whose bytes
(each line and its newline) hash to the header's `records_sha256`.

```json
{"syntax_data":{"export_sha256":null,"format":"leanforth-syntax-data","format_version":"2","lean_githash":"eb6cafb7...","lean_version":"4.35.0","modules":["Init"],"records":{"category":24,"leading":840,"parser":1196,"token":456,"trailing":123},"records_sha256":"..."}}
{"token":{"text":"theorem"}}
{"token":{"scope":"Mini.Sc","text":"★"}}
{"category":{"behavior":"default","name":"term"}}
{"leading":{"category":"term","first":["("],"parser":"Lean.Parser.Term.paren","prio":1000}}
{"trailing":{"category":"term","first":["+"],"parser":"«term_+_»","prio":1000}}
{"parser":{"name":"«term_+_»","tree":["trailingNode","«term_+_»",65,0,["andthen",["symbolNoAntiquot"," + "],["categoryParser","term",66]]]}}
```

| Record | Members |
| --- | --- |
| `token` | `text`; `scope`, the namespace whose `open` makes a scoped token active, or `Lean.Parser.Module.header` for the header's own tokens (`all`, `module`, `prelude`: Lean's `parseHeader` adds them for the header alone, `bin/leanforth parse` while it reads the header) |
| `category` | `name`; `behavior`: `default`, `symbol` or `both` (Lean's `LeadingIdentBehavior`) |
| `leading`, `trailing` | `category`, `parser` (a `parser` record's name), `prio`, `first` (the first tokens or kinds it is indexed by, or `null` when Lean does not index it), `scope` as for tokens |
| `parser` | `name`, `tree`; `declares_syntax`, true for a command whose elaboration declares syntax (`notation`, `syntax`, `macro`, `declare_syntax_cat` and the others of the generator's `declaring` list) |

A tree is a JSON array `[KEY, ARG...]`. KEY is one of the primitives the
parser implements (`src/syntax/parse.fs` registers each by name with the
types of its arguments): sequencing and choice (`andthen`, `orelse`,
`atomic`, `lookahead`, `notFollowedBy`), nodes and precedence (`node`,
`leadingNode`, `trailingNode`, `checkPrec`, `checkLhsPrec`, `setLhsPrec`),
repetition (`manyNoAntiquot`, `many1NoAntiquot`, `optionalNoAntiquot`,
`sepByNoAntiquot`, `sepBy1NoAntiquot`, `many1Unbox`), tokens and literals
(`symbolNoAntiquot`, `nonReservedSymbolNoAntiquot`,
`unicodeSymbolNoAntiquot`, `identNoAntiquot`, `rawIdentNoAntiquot`, the
literal kinds, `fieldIdx`, `hygieneInfoNoAntiquot`, `rawCh`), position and
whitespace checks (`checkWsBefore`, `checkColGe`, `checkLineEq` and the
others), context (`withPosition`, `withForbidden`, `withCache`,
`withResetCache` and the others; since format 2, converter batch 1h,
`withOpen` and `withOpenDecl`, after which `open X in` parses the rest with
X's scoped syntax active, as Lean's `withOpenDeclFnCore` does), `categoryParser`,
and `["ref", NAME]`, the parser record NAME. LeanForth reads format 2 only:
format 1 dropped those two wrappers, so a parse with it could not know where
X's syntax starts. Lean's antiquotation and pretty-printing wrappers are
left out by the generator; a Lean definition that is no combinator tree is
written `["unsupported", NAME]` and stops a parse that reaches it as
unsupported (none in Init's data). `interpolatedStr` and `parserOfStack`
are read but not run yet (unsupported).

## Reading it

`grammar-read ( c-addr u -- outcome )` reads the file into the current
checker context: ok, invalid for a malformed or damaged file, unsupported
for another format version or Lean, full when the heap has no room; a read
that is not ok keeps nothing. `grammar-error ( -- line code )` says where
and why; `bin/leanforth parse` prints `error: the syntax data, line L:
code C` and exits 4 (2 for unsupported).

The data holds the grammar of its header's `modules` with everything they
import, and nothing more; its `export_sha256` is not compared (the data of
Init has none). So a parse stops as unsupported (exit 2) at an `import` of
a module that is neither one of them nor below one (`Init.Data.List` is
below `Init`; the grammar is then the whole data's, a superset of what that
import alone declares), and at the first command that declares syntax (a
`parser` record with `declares_syntax`): the commands after it may use
syntax the data does not hold.

| Code | Meaning |
| --- | --- |
| 1 | the file cannot be opened |
| 2, 3 | a line cannot be read; a line too long |
| 4 | a line is not JSON |
| 5, 6, 7, 8 | the header: missing or malformed, another format, another format version, another Lean |
| 10 | a malformed record or tree |
| 11 | a record of an unknown kind |
| 12 | a tree names a combinator the parser lacks (`gr-e-combinator`) |
| 14 | a parser names an unknown category (`gr-e-category`) |
| 15 | a parser given twice (`gr-e-twice`) |
| 20, 21, 22 | the counts differ from the header's; the SHA-256 differs; no room |

## The Forth interface (`src/syntax/`)

`src/load/syntax.fs` loads the layer: `stx.fs` (the syntax tree store),
`grammar.fs` (the reader above, with the token table on
`lib/prefix-table.fs`), `state.fs` (the parser's state: Lean's
`ParserState`, its context and cache), `lexer.fs` (Lean's whitespace,
tokens, identifiers and literals), `parse.fs` (the primitives, longest
match, the Pratt loop, the cache and the nesting guard) and `module.fs`:
`parse-text ( c-addr u all? -- outcome )` parses a whole file and prints
its commands (all of them when `all?`), ok, invalid when an error was
printed, unsupported, exhausted or full when a parse stopped (the place
printed); `parse-errors ( -- n )` the errors printed. Every state lives in
the current checker context (`lib/context.fs`), so two tasks can parse at
once. Nesting is bounded by the host's stacks (`parse-depth-most`, 557
under `bin/leanforth`'s `-r 1M`, 46 on default stacks), declared with
`context-need` so that a worker's stacks are made big enough.

## Tests

`make test-syntax` (unit, both engines): `tests/syntax/stx.fs` and
`tests/syntax/parse.fs` on the small grammar
`tests/syntax/mini.syntax.ndjson` (written by `tests/syntax/mini_syntax.py`),
damaged data with each code, and every heap request refused in turn.
`make reference-parse-hand` and `make reference-parse-init` compare with
pinned Lean's trees ([PARSE.md](../user/PARSE.md#what-was-measured)).
Planted faults: `tests/mutants/faults.d/fconv-1a.toml`.
