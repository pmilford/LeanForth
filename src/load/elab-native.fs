\ Layer entry of bin/leanforth elab and convert as elab.fs, whose words but the checker's
\ then get machine code (src/cli/machine-code.fs). The launcher chooses it on gforth-fast
\ and x86-64, but for --final and --no-machine-code. The hook that notes primitives is set
\ before the first file loads; the checker's files come first, so that they are known.
require ../lib/native/noted.fs
require ./checker.fs
require ../cli/check-run.fs
require ../cli/machine-code.fs
checker-loaded
require ./elab.fs
require ../il/native/compile.fs
machine-code-made
code-mode @ machine-code = [if] lf-il order+ lean-functions-native order- [then]
