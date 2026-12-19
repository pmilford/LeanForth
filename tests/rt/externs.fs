\ Unit tests of src/rt/ir.fs (the IR forms' del and unreachable) and src/rt/externs.fs
\ (externs of Init, Std and Lean the groups 1 to 9 lack): every outcome of each word,
\ their stack effects (rs-checked), and the counts left as lean.h leaves them.
include ../support/tester.fs
include ../support/checks.fs
require ../../src/rt/ir.fs
require ../../src/rt/externs.fs
lf-rt order+

\ del-object: an object's memory back, its children untouched; a scalar left alone.
: leaf ( -- o ) 0 0 0 alloc-ctor ;
T{ leaf dup inc 1 1 0 alloc-ctor dup 0 3 pick ctor-set del-object rc@ -> 2 }T   \ not counted down
T{ 7 box del-object -> }T
T{ 7 box ' del-object rs-checked -> }T
\ internal-panic-unreachable: Lean's message, then the internal panic's THROW.
T{ ' internal-panic-unreachable catch -> rt-internal-panic }T

\ The borrowed array reads: the element's count unchanged; out of bounds the default,
\ counted up, and Lean's message (on standard error).
: arr ( -- a ) 0 box mk-empty-array-with-capacity leaf array-push 9 box array-push ;
arr constant a2
T{ a2 0 array-get-core rc@ a2 0 array-uget-borrowed rc@ -> 1 1 }T
T{ a2 1 array-uget-borrowed a2 1 box array-fget-borrowed -> 9 box 9 box }T
T{ a2 0 box array-fget-borrowed a2 0 array-get-core = -> true }T
leaf constant def
T{ def a2 0 box array-get-borrowed a2 0 array-get-core = a2 0 array-get-core rc@ -> true 1 }T
T{ def a2 2 box array-get-borrowed def = def rc@ -> true 2 }T
T{ def a2 -1 1 rshift box array-get-borrowed def = -> true }T   \ the largest small index
s" 99999999999999999999" cstr-to-nat constant huge
T{ def a2 huge array-get-borrowed def = -> true }T            \ a big Nat index: out of bounds
T{ def a2 1 box ' array-get-borrowed rs-checked -> 9 box }T
T{ a2 1 ' array-uget-borrowed rs-checked a2 1 box ' array-fget-borrowed rs-checked
   -> 9 box 9 box }T
cr .( src/rt/ir.fs and externs.fs: all tests passed) cr
bye
