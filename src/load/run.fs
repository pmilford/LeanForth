\ Layer entry of bin/leanforth run (docs/user/RUN.md): the runtime, the kernel bridge
\ and the loader of compiled Lean code (src/il/run.fs); the bridge's imports are then
\ bound to the Lean functions the seeds export under C names (src/bridge/words.fs,
\ found by src/il's il-find: the bridge looks up no name) when the seeds are
\ compiled, before they are initialised (load-bind), and sealed with the compiled
\ program (lean-code-sealed?). The interpreter's exports (src/rt/interp.fs) answer
\ from the image (src/il/image.fs): its module initialisers' symbols (init-symbol?),
\ its Name.toString and its compiled constants and functions.
require ./bridge.fs
require ../il/run.fs
lf-bridge order+  ' il-find is bridge-find  ' bridge-bind is load-bind
' lean-code-sealed? is bridge-sealed?
lf-rt order+  ' init-symbol? is image-init?  ' name-string is image-name
' compiled-constant is image-constant  ' compiled-function is image-function  order-
order-
