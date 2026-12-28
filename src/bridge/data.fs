\ The cached data words of Lean 4.35.0's Expr and Level (Lean/Expr.lean 119-176,
\ Lean/Level.lean 23-50): the three externs Lean's computed fields call to pack
\ them, ported bit for bit from kernel/expr.cpp 105-126 and kernel/level.cpp
\ 44-52 (no Lean body exists for them: each is an opaque with @[extern]).
\ Untrusted.
\
\ An Expr's data, low bit first: hash 32 bits, approxDepth 8, hasFVar,
\ hasExprMVar, hasLevelMVar, hasLevelParam one bit each, looseBVarRange 20.
\ A Level's: hash 32 bits, hasMVar, hasParam one bit each, 6 bits unused,
\ depth 24.
\
\ expr-mk-data ( h range depth fv em lm lp -- u ) lean_expr_mk_data: the low 32
\ bits of h, depth capped at 255, the four flags (0 or 1, added as C does) and
\ range, a Nat (an object, never consumed: C++ reads it only when it is a
\ scalar); range above 2^20-1, or not a scalar, is Lean's internal panic "too
\ many bound variables" (rt's internal-panic, THROW -4310).
\ expr-mk-app-data ( fdata adata -- u ) lean_expr_mk_app_data: the data of an
\ application from its function's and argument's: the flags or-ed, the
\ larger range, the larger depth plus one capped at 255, and the hash of the
\ two words (runtime/hash.h's hash, rt's uint64-mix-hash) cut to 32 bits.
\ level-mk-data ( h depth mv p -- u ) lean_level_mk_data: depth a Nat as
\ range is, above 2^24-1 or not a scalar the panic "universe level depth is
\ too big".
\
\ Example (Lean's `.bvar 0`: `#eval (Expr.bvar 0).data.toNat` is 17592537633786 in
\ pinned Lean, its hash 351589370 and its range 1):
\   351589370 1 box 0 0 0 0 0 expr-mk-data .   \ prints 17592537633786
\
\ State: none. Requires src/rt (object.fs, externs.fs).

base @ decimal
require ./words.fs
require ../rt/externs.fs
require ../lib/u32.fs

bridge-open
\ A Nat argument as a number below limit+1, else the internal panic of text c-addr u.
: small-nat ( x limit c-addr u -- n )
  2>r over scalar? 0= if 2r> internal-panic then
  swap unbox tuck u< if 2r> internal-panic then 2r> 2drop ;
\ The flags hasFVar .. hasLevelParam at bits 40 .. 43, added as C adds them.
: expr-flags ( fv em lm lp -- u )
  43 lshift swap 42 lshift + swap 41 lshift + swap 40 lshift + ;
: expr-range ( x -- n ) 1048575 s" too many bound variables" small-nat ;
macro: approx-depth ( u -- n ) 32 rshift 255 and ;macro
macro: bvar-range ( u -- n ) 44 rshift ;macro
macro: app-depth ( fdata adata -- n ) approx-depth swap approx-depth max 1+ 255 min ;macro
macro: app-range ( fdata adata -- n ) bvar-range swap bvar-range max ;macro
macro: app-hash ( fdata adata -- u ) uint64-mix-hash u32-mask and ;macro
\ (fData | aData) & (15 << 40): the four flags of either.
macro: app-flags ( fdata adata -- u ) or 15 40 lshift and ;macro
lf-rt set-current
: expr-mk-data ( h range depth fv em lm lp -- u )
  expr-flags >r 255 min 32 lshift >r expr-range 44 lshift
  swap u32-mask and + r> + r> + ;
: expr-mk-app-data ( fdata adata -- u )
  2dup app-flags >r 2dup app-hash >r 2dup app-depth 32 lshift >r
  app-range 44 lshift r> or r> or r> or ;
: level-mk-data ( h depth mv p -- u )
  33 lshift swap 32 lshift + >r
  16777215 s" universe level depth is too big" small-nat 40 lshift
  swap u32-mask and + r> + ;
bridge-close
base !
