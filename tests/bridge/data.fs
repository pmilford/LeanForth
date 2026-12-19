\ Unit tests of src/bridge/data.fs: Expr's and Level's data words against pinned Lean
\ 4.35.0's values (`#eval (Expr.mkData ...).toNat`, 2026-12-19), the caps and the
\ internal panics of a range or depth too large or not a scalar, and stack effects.
include ../support/tester.fs
include ../support/checks.fs
require ../../src/load/rt.fs
require ../../src/bridge/data.fs
lf-rt order+

\ expr-mk-data: the hash cut to 32 bits, approxDepth capped at 255, flags, range.
T{ $123456789ABCDEF0 5 box 300 1 0 1 0 expr-mk-data -> 94556301090544 }T
T{ 7 1048575 box 255 0 1 0 1 expr-mk-data -> 18446738571856445447 }T
T{ 0 0 box 0 0 0 0 0 expr-mk-data -> 0 }T
T{ 1 0 box 256 0 0 0 0 expr-mk-data 32 rshift -> 255 }T
T{ 1 0 box -1 32 rshift 0 0 0 0 expr-mk-data 32 rshift -> 255 }T   \ the largest u32 depth
\ Its range: 2^20-1 the largest, one more or a big Nat the panic (the range not consumed).
T{ 0 1048576 box 0 0 0 0 0 ' expr-mk-data catch nip nip nip nip nip nip nip -> rt-internal-panic }T
s" 99999999999999999999" cstr-to-nat constant huge
T{ 0 huge 0 0 0 0 0 ' expr-mk-data catch nip nip nip nip nip nip nip -> rt-internal-panic }T
T{ huge rc@ -> 1 }T
T{ 0 2 box 0 0 0 0 0 ' expr-mk-data rs-checked 44 rshift -> 2 }T

\ expr-mk-app-data: flags or-ed, larger range, depth + 1 capped, mixHash cut to 32 bits.
: d1 ( -- u ) 11 3 box 7 1 0 0 0 expr-mk-data ;
: d2 ( -- u ) 22 9 box 254 0 0 1 1 expr-mk-data ;
T{ d1 d2 expr-mk-app-data -> 173722239559417 }T
T{ 11 0 box 255 0 0 0 0 expr-mk-data 22 0 box 1 0 0 0 0 expr-mk-data expr-mk-app-data
   -> 1097865076000 }T
T{ d1 d2 expr-mk-app-data 32 rshift 255 and -> 255 }T
T{ d2 d1 expr-mk-app-data 44 rshift -> 9 }T
T{ d1 d2 ' expr-mk-app-data rs-checked -> 173722239559417 }T

\ level-mk-data: depth 2^24-1 the largest, flags at bits 32 and 33.
T{ $FFFFFFFF12345678 16777215 box 1 1 level-mk-data -> 18446742987388245624 }T
T{ 2221 0 box 0 0 level-mk-data -> 2221 }T
T{ 5 3 box 0 1 level-mk-data -> 3307124817925 }T
T{ 0 16777216 box 0 0 ' level-mk-data catch nip nip nip nip -> rt-internal-panic }T
T{ 0 huge 0 0 ' level-mk-data catch nip nip nip nip -> rt-internal-panic }T
T{ 5 3 box 0 1 ' level-mk-data rs-checked -> 3307124817925 }T
bye
