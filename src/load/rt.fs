\ Layer entry: the Lean runtime (src/rt/, part P1 of docs/design/TRANSLATION_ROUTE.md;
\ docs/development/RUNTIME.md), on the general library (lib/) alone: the word list lf-rt
\ that translated Lean code calls. Define lf-rt-check before loading it for the checking
\ variant. src/main.fs does not load it: the checker does not use it.
require ../rt/object.fs
require ../rt/ctor.fs
require ../rt/closure.fs
require ../rt/nat.fs
require ../rt/fixed.fs
require ../rt/float.fs
require ../rt/array.fs
require ../rt/string.fs
require ../rt/io.fs
require ../rt/tasks.fs
require ../rt/math.fs
require ../rt/ir.fs
require ../rt/externs.fs
require ../rt/facts.fs
require ../rt/sync.fs
require ../rt/region.fs
require ../rt/region-write.fs
require ../rt/share.fs
require ../rt/interp.fs
