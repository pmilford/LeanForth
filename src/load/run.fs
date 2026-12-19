\ Layer entry of bin/leanforth run (docs/user/RUN.md): the runtime, the kernel bridge and the
\ loader of compiled Lean code (src/il/run.fs); the bridge's imports are then bound to the
\ Lean functions the seeds export under C names (src/bridge/words.fs, bridge-import-from).
require ./bridge.fs
require ../il/run.fs
lf-bridge order+  lf-rt bridge-import-from  lf-rt-missing bridge-import-from
lean-code bridge-import-from  order-
