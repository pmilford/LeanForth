\ A double of Lean's comparison of two trees, for the unit tests of tests/text: right for two
\ leaves, which is all that src/text/same.fs asks. (Both are borrowed, as Lean's own takes them.)
\ Load it behind src/load/elab.fs, before bridge-bind.
get-current lean-code set-current
: Lean.Syntax.structEq ( leaf1 leaf2 -- u8 )
  over scalar? over scalar? or if = 1 and exit then
  over obj-tag over obj-tag <> if 2drop 0 exit then
  dup obj-tag 2 = if 1 ctor-get string-text rot 1 ctor-get string-text compare 0= 1 and exit then
  2 ctor-get swap 2 ctor-get name-eq ;
set-current
