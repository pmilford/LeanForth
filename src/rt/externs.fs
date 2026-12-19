\ Externs of Lean 4.35.0's Init, Std and Lean that the runtime's groups 1 to 9 lack,
\ found by loading the seeds (`bin/leanforth run --seed ... --missing`; tr-s1, step 3 of
\ docs/development/RUNTIME.md's "Not here yet"), each Lean's C function under its rule
\ name (lean_array_uget_borrowed is array-uget-borrowed). Untrusted.
\
\ Arrays (lean.h 1076-1118): array-uget-borrowed ( a i -- x ), array-fget-borrowed
\ ( a i -- x ) and array-get-borrowed ( def a i -- x ), the reads that leave the
\ element's count alone; an index out of bounds panics as array-get does (def counted
\ up, Lean's message).
\
\ State: none. Requires array.fs. Example:
\   0 box mk-empty-array-with-capacity 7 box array-push
\   dup 0 array-uget-borrowed unbox .  0 box over 3 box array-get-borrowed unbox .
\   \ prints: 7 0 (and Lean's index message on standard error)

base @ decimal
require ./array.fs

rt-open
lf-rt set-current
\ ---- array reads, borrowed
: array-uget-borrowed ( a i -- x ) array-get-core ;
: array-fget-borrowed ( a i -- x ) unbox array-get-core ;
lf-rt-private set-current
: in-bounds? ( a i -- a i flag )
  dup scalar? if 2dup unbox swap array-size u< else false then ;
lf-rt set-current
: array-get-borrowed ( def a i -- x )
  in-bounds? if rot drop array-fget-borrowed exit then array-get ;
lf-rt-private set-current
rt-close
base !
