\ Doubles of Lean's functions that the unit tests of tests/text share. Load it behind
\ src/load/elab.fs, before bridge-bind. The comparison of two trees is right for two leaves,
\ which is all that src/text/same.fs asks (both are borrowed, as Lean's own takes them). A
\ message log is an Array.
get-current lean-code set-current
: Lean.Syntax.structEq ( leaf1 leaf2 -- u8 )
  over scalar? over scalar? or if = 1 and exit then
  over obj-tag over obj-tag <> if 2drop 0 exit then
  dup obj-tag 2 = if 1 ctor-get string-text rot 1 ctor-get string-text compare 0= 1 and exit then
  2 ctor-get swap 2 ctor-get name-eq ;
: Lean.MessageLog.toArray ( log -- array ) counted ;
: Lean.MessageLog.hasErrors ( log -- u8 ) array-size 0<> 1 and ;   \ (each is one here)
: Lean.Parser.mkInputContext._redArg ( s file normalize end -- ictx )
  {: s file normalize end :} s file s counted end 0 4 0 ctor-n ;
set-current
\ A constant of Lean's and its value, once the functions are bound.
: constant! ( x c-addr u -- )
  info-make {: x info :} info cell-make x info info-cell @ ! info-constant info info-kind ! ;
