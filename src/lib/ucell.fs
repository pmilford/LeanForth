\ Natural-number arithmetic on unsigned cells, with a flag for a result
\ that fits a cell. A general tool with no Lean knowledge; untrusted.
\ Written for the copies the Forth review of simp batch 2 (2026-12-09, B2)
\ found: evalNat's six operations (front/nat-offset.fs) and the overflow
\ tests written out by hand in lib/sections.fs, lib/bignum.fs,
\ core/nat-ops.fs and front/discr-keys.fs.
\
\ The method. Every word takes two cells a and b and gives ( v flag ):
\ flag true when the exact natural-number result fits a cell, v that
\ result; when flag is false v is the result's low cell, to be dropped.
\ Addition tests the carry (a + b wraps below a); multiplication and
\ power use the double-cell product of UM* (its high cell nonzero: past a
\ cell). Subtraction, division and remainder always fit, so their flag is
\ always true; their edge cases are those of natural numbers as Lean's
\ Nat defines them: a - b is 0 when b is larger, a / 0 is 0, a mod 0 is
\ a, and 0^0 is 1.
\
\ Genericity. Any cell width; unsigned throughout (a cell's top bit is a
\ value bit). Cost: constant time but for u^?, whose loop multiplies at
\ most b times and, for a >= 2, at most cell-bits times before a product
\ leaves the cell (a base of 0 or 1 answers at once): O(min(b,
\ cell-bits)), no memory, no recursion.
\
\ Example:
\   -1 1 u+? . drop  2 3 u+? . .  3 5 u-? . .  7 0 u/? . .  7 0 umod? . .
\   2 10 u^? . .  2 64 u^? . drop
\   \ prints: 0 -1 5 -1 0 -1 0 -1 7 -1 1024 0
\
\ Interface: u+? u-? u*? u/? umod? u^?.
\ State: none. Requires macro.fs, module.fs; helpers private in lf-lib-private
\ (ADR 0010). Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./macro.fs
require ./module.fs

lf-lib-private module-open

\ a^b for a base of 0 or 1: 1 for b = 0, else a.
: u^-unit ( a b -- v ) 0= if drop 1 then ;
lf-lib set-current
: u+? ( a b -- v flag ) over + tuck u> 0= ;
: u-? ( a b -- v true ) 2dup u< if 2drop 0 else - then true ;
macro: u*? ( a b -- v flag ) um* 0= ;macro
macro: u/? ( a b -- v true ) ?dup if 0 swap um/mod nip else drop 0 then true ;macro
: umod? ( a b -- v true ) ?dup if 0 swap um/mod drop then true ;
lf-lib-private set-current
\ a^b for a >= 2, by b multiplications, stopped at the first past a cell.
: u^-loop ( a b -- v flag )
  1 swap 0 ?do over u*? 0= if unloop nip false exit then loop nip true ;
lf-lib set-current
: u^? ( a b -- v flag ) over 2 u< if u^-unit true else u^-loop then ;

module-close
base !   \ the BASE this file was loaded with
