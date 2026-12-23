\ Layer entry of bin/leanforth run (docs/user/RUN.md): the checker (src/load/checker.fs
\ and cli/check-run.fs's run, for the bridge's add path: bridge/add-decl.fs), the
\ runtime, the kernel bridge and the loader of compiled Lean code (src/il/run.fs),
\ in that order: src/il leaves its word list first in the search order, whose names
\ (decl-name, item, expr-kind ...) the code compiled after it would find before the
\ checker's own. The bridge's imports are then
\ bound to the Lean functions the seeds export under C names (src/bridge/words.fs,
\ found by src/il's il-find: the bridge looks up no name) when the seeds are
\ compiled, before they are initialised (load-bind), and sealed with the compiled
\ program (lean-code-sealed?). The interpreter's exports (src/rt/interp.fs) answer
\ from the image (src/il/image.fs): its module initialisers' symbols (init-symbol?) and
\ its Name.toString; and from the run's program (src/il/program.fs), which finds a
\ declaration's code in the image or compiles the environment's IR of it.
require ./checker.fs
require ../cli/check-run.fs
require ./bridge.fs
require ../bridge/add-decl.fs
require ../bridge/kernel-debug.fs
require ../bridge/ask.fs
require ../bridge/cases-on.fs
require ../il/run.fs
require ../il/program.fs
lf-bridge order+  ' il-find is bridge-find  ' bridge-bind is load-bind
' lean-code-sealed? is bridge-sealed?
lf-rt order+  ' init-symbol? is image-init?  ' name-string is image-name
' code-value-of is code-value  ' code-boxed-of is code-boxed
' init-value! is code-init!  order-
order-
