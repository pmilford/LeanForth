\ A constant read before the modules are initialised, by the index beside the seeds: the word
\ that reads it was compiled for its export, before the seed said that the constant has an
\ initialiser, and is refused as with seeds read whole (emit.fs's constant-value).
include ./seed-index-cases.fs
T{ make pin indexed -> outcome-ok 0 outcome-ok }T
T{ 0 s" Ix.reads" ' call1 catch nip nip nip -> decl-failed-throw }T
cr .( tests/il/seed-index-early.fs: all tests passed) cr
bye
