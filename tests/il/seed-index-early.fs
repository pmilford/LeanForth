\ A constant read before the modules are initialised, by the index beside the seeds: the word
\ that reads it was compiled for its export, before the seed said that the constant has an
\ initialiser, and is refused as with seeds read whole (emit.fs's constant-value).
include ./seed-index-cases.fs
require ../../src/il/run.fs
lf-lib order+  lf-il order+  lf-il-private order+
\ (By the word of a run, which counts the seeds.)
new-run constant rn  ld rn rn-ld !
: run-indexed ( -- why ) ['] seed-name index-name rn load-by-index ;
T{ make pin run-indexed rn rn-seeds @ -> outcome-ok 0 3 }T
T{ 0 s" Ix.reads" ' call1 catch nip nip nip -> decl-failed-throw }T
cr .( tests/il/seed-index-early.fs: all tests passed) cr
bye
