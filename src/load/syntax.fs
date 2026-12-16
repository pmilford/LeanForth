\ Layer entry: the parser of Lean source (converter slice 1a; untrusted,
\ never loaded by the kernel), on the general library, Lean's identifier
\ characters (core/lean-chars.fs) and the data files' framing
\ (front/data-file.fs, with the manifest reader of import/manifest.fs),
\ never the kernel, the elaborator or the command line: the syntax tree store, the grammar read from the syntax data that
\ pinned Lean exports (docs/programming/SYNTAX_DATA.md), the lexer, the
\ combinators that data names, the Pratt loop and the command loop.
\ src/load/cli.fs loads it for bin/leanforth parse (cli/leanforth-parse.fs).
require ../syntax/module.fs
