\ A test's own seeds taken for the ones that LeanForth knows (src/il/seed-pins.fs, ADR
\ 0039). pin-seeds ( xt -- ): xt ( k -- c-addr u ) gives the names of its three seeds.
\ strangely ( i*x k xt -- j*x ): xt run while seed k is another than the known one.
get-current base @ decimal
require ../../src/lib/span-sha256.fs
require ../../src/il/seed-pins.fs
lf-lib >order lf-il >order
: pin-seed ( xt k -- xt )
  {: xt k :}  k xt execute slurp-file {: a u :}  a u k seed-pin span-sha256  a free throw  xt ;
: pin-seeds ( xt -- ) seeds# 0 do i pin-seed loop drop ;
: pin-flipped ( k -- ) seed-pin 31 + dup c@ 1 xor swap c! ;   \ twice: as it was
: strangely ( i*x k xt -- j*x )   \ xt run while seed k is not the known one
  over pin-flipped swap >r execute r> pin-flipped ;
previous previous base ! set-current
