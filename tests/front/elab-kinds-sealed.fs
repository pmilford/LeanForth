\ Unit tests of the seal of src/front/elab-data.fs's registry of the
\ kinds other files add (ed-added-open): after context-new a kind added
\ aborts, the registry unchanged. Loaded with src/front/simp-data.fs
\ alone, which adds congr (format 4) and realized (format 4.1): the
\ registry has room, and a format-4.1 kind added late comes in order, so
\ the seal alone refuses it (review of simp batch 8, M2: a test with every
\ kind loaded aborted for want of room first). tests/front/elab-kinds.fs,
\ which never makes a context, tests the registry's other refusals.
include ../support/tester.fs
require ../../src/front/simp-data.fs

: add-kind41 ( c-addr u -- ior )
  0 ['] noop 2swap 1 ['] elab-add-kind-at catch dup if nip nip nip nip nip else nip then ;
T{ context-sealed? ed-added# dup ed-added-most < -> false 2 true }T
T{ context-new throw context-free throw context-sealed? -> true }T
T{ s" late" add-kind41 s" late" ed-kind-index ed-added# -> -2 false 2 }T
bye
