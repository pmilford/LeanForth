\ Module files of pinned Lean read and written again, byte for byte (src/rt/region.fs and
\ region-write.fs): the parts of each module as Lean reads and writes them, .olean,
\ .olean.server and .olean.private in one chain, .ir.sig and .ir in another.
\   LF_LEAN_LIB   the folder of the module files (lean --print-prefix, /lib/lean)
\   LF_MODULES    a file with a module's path a line (Init/Core); else five of Init's
\ Run through scripts/with-scratch.sh. Status 1 when a file is not the same.
include ../support/scratch.fs
require ../../src/rt/region-write.fs
lf-rt-private order+ lf-rt-hooks order+ lf-rt order+ get-current order+
: user-error ( s -- e ) 18 ctor-1 ;
' user-error is mk-io-user-error
s" resaved" scratch-file 2constant copied
variable same#  variable other#
2variable module
: file-of ( ending -- c-addr u )
  2>r s" LF_LEAN_LIB" getenv s" /" s+ module 2@ s+ 2r> s+ ;
: there? ( c-addr u -- flag ) file-status nip 0= ;
\ Init/Core as Lean's name.
: name+ ( name c-addr u -- name' ) mk-string name-mk-str ;
: module-name ( -- name )
  0 box module 2@ begin 2dup [char] / byte-index {: a u n :}
    a n name+  a u n /string dup while 1 /string repeat 2drop ;
: taken ( r -- x )
  dup io-result-is-ok 0= if io-result-get-error 0 ctor-get string-text type cr abort then
  io-result-take-value ;
: judged ( c-addr u -- )
  2dup slurp-file copied slurp-file 2over 2over compare 0= >r
  drop free throw drop free throw
  r> if 2drop 1 same# +! else ." not the same: " type cr 1 other# +! then ;
0 value deps   0 value prev   0 value chain-key
: part ( ending -- )   \ read with the parts before it, written after them
  file-of 2dup there? 0= if 2drop exit then  2dup {: a u :}
  mk-string deps compacted-region-read taken {: got :}
  deps got 1 ctor-get dup inc array-push to deps
  copied mk-string chain-key got 0 ctor-get mk-empty-array prev 0 compacted-region-save
  taken option-some to prev  a u judged ;
: chain-begun ( -- ) mk-empty-array to deps  0 box to prev ;
: regions-go ( -- )   \ what was read: the files are many
  deps array-size 0 ?do deps i array-get-core compacted-region-free drop loop ;
: chain-ended ( -- ) prev dec  regions-go ;
: resaved ( c-addr u -- )
  dup 0= if 2drop exit then  module 2!  module-name to chain-key
  chain-begun s" .olean" part s" .olean.server" part s" .olean.private" part chain-ended
  chain-key s" ir" name+ to chain-key   \ (Lean's name of that chain: Environment.lean, writeModule)
  chain-begun s" .ir.sig" part s" .ir" part chain-ended  chain-key dec ;
: some ( -- c-addr u ) s\" Init/Prelude\nInit/Core\nInit/Data/Nat/Basic\nInit/Meta/Defs\nInit/GrindInstances\n" ;
: modules ( -- c-addr u ) s" LF_MODULES" getenv dup if slurp-file else 2drop some then ;
modules ' resaved lines-each
cr same# @ . .( files the same, ) other# @ . .( not) cr
other# @ 0<> same# @ 0= or [if] 1 (bye) [then]
bye
