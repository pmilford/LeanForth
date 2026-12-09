\ Unit tests of src/lib/ucell.fs, natural-number arithmetic on unsigned
\ cells with a fit flag, outside the checker, in the classes of
\ docs/development/TEST_COVERAGE_REVIEW.md. Interfaces: the public words
\ and hidden helpers, the header's example, stack effects. Results: each
\ word at 0, 1, the largest cell and around the carry or the product's
\ high cell; Nat's edge cases (truncated subtraction, a / 0 = 0,
\ a mod 0 = a, 0^0 = 1); powers of 0, 1, 2 and 3 up to and past a cell;
\ and 2,000 random pairs against double-cell models (D+, UM*, UM/MOD).
\ Loaded under HEX: the module must not depend on BASE. T{ }T checks
\ results and stack depth.
include ../support/tester.fs
include ../support/checks.fs
require ../../src/lib/bits.fs   \ cell-bits, for the tests only
hex require ../../src/lib/ucell.fs base @ decimal constant base-after-load

T{ base-after-load -> 16 }T
-1 constant top   \ the largest cell
1 cell-bits 2/ lshift constant half   \ 2^(cell-bits/2): half * half is past a cell

\ ---- The interface (ADR 0010).
T{ [defined] u+? [defined] u-? [defined] u*? [defined] u/? [defined] umod? [defined] u^?
   -> true true true true true true }T
T{ [defined] u^-unit [defined] u^-loop -> false false }T

\ ---- Addition: the carry past the largest cell.
T{ 0 0 u+? 2 3 u+? top 0 u+? 0 top u+? -> 0 true 5 true top true top true }T
T{ top 1 u+? nip 1 top u+? nip top top u+? -> false false top 1- false }T
T{ max-n max-n u+? max-n 1+ max-n u+? -> top 1- true top true }T
\ ---- Subtraction: truncated at 0, never past a cell.
T{ 5 3 u-? 3 5 u-? 0 top u-? top 1 u-? 7 7 u-? -> 2 true 0 true 0 true top 1- true 0 true }T
\ ---- Multiplication: the product's high cell.
T{ 0 top u*? 1 top u*? 6 7 u*? top 2 u*? nip -> 0 true top true 42 true false }T
T{ half half u*? nip half half 1- u*? nip -> false true }T
\ ---- Division and remainder: by 0 as Nat (0 and a).
T{ 7 2 u/? 7 0 u/? 0 5 u/? top 1 u/? -> 3 true 0 true 0 true top true }T
T{ 7 2 umod? 7 0 umod? 0 0 umod? top 2 umod? -> 1 true 7 true 0 true 1 true }T
\ ---- Powers: 0 and 1 at once (0^0 = 1), 2 and 3 to the cell's edge
\ and past it.
T{ 0 0 u^? 0 5 u^? 1 0 u^? 5 0 u^? 5 1 u^? -> 1 true 0 true 1 true 1 true 5 true }T
T{ 2 10 u^? 2 cell-bits 1- u^? 2 cell-bits u^? nip 2 cell-bits 1+ u^? nip
   -> 1024 true 1 cell-bits 1- lshift true false false }T
T{ 3 4 u^? 3 cell-bits u^? nip -> 81 true false }T
\ Exponents of any size: 1^top and 0^top at once, 2^top stopped at the
\ first product past the cell (last: a fault that drops either loops).
T{ 1 top u^? 0 top u^? 2 top u^? nip -> 1 true 0 true false }T

\ ---- Random pairs against double-cell models.
variable uc-seed  12345 uc-seed !
: r31 ( -- u ) uc-seed @ 1103515245 * 12345 + $7fffffff and dup uc-seed ! ;
: uc-rnd ( -- u ) r31 16 lshift r31 xor 16 lshift r31 xor ;
\ Operands: wide, half-width (products that fit), or 0.
: shape ( u -- u' ) r31 3 and ?dup if 1 = if half 1- and then exit then drop 0 ;
: pair ( -- a b ) uc-rnd shape uc-rnd shape ;
: add-model ( a b -- v flag ) 0 tuck d+ 0= ;
: sub-model ( a b -- v ) 2dup u< if 2drop 0 else - then ;
: div-model ( a b -- v ) dup if 0 swap um/mod nip else 2drop 0 then ;
: same2? ( a b c d -- flag ) rot = >r = r> and ;
: add-ok? ( a b -- flag ) 2dup u+? 2swap add-model same2? ;
: mul-ok? ( a b -- flag ) 2dup u*? 2swap um* 0= same2? ;
: sub-ok? ( a b -- flag ) 2dup u-? drop -rot sub-model = ;
: div-ok? ( a b -- flag ) 2dup u/? drop -rot div-model = ;
: one-pair ( -- flag )
  pair 2dup add-ok? >r 2dup mul-ok? >r 2dup sub-ok? >r div-ok? r> r> r> and and and ;
: random-pairs ( -- flag ) true 2000 0 do one-pair and loop ;
T{ random-pairs -> true }T

\ ---- The header's example (2^64 is past any cell of 64 bits or fewer).
T{ -1 1 u+? nip 2 3 u+? 3 5 u-? 7 0 u/? 7 0 umod? 2 10 u^? 2 64 u^? nip
   -> false 5 true 0 true 0 true 7 true 1024 true false }T
bye
