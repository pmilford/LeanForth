\ Layer entry of bin/leanforth run as run.fs, whose words but the checker's then get
\ machine code (docs/design/MACHINE_CODE.md); the launcher chooses it (elab-native.fs).
require ../lib/native/noted.fs
require ./checker.fs
require ../cli/check-run.fs
require ../cli/machine-code.fs
checker-loaded
require ./run.fs
machine-code-made
\ The launcher's first word: run's output is the function's own, so a note goes
\ elsewhere.
: code-mode-told ( -- )
  code-mode-note dup if stderr write-line drop else 2drop then ;
