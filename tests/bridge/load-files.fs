\ For the tests of src/bridge/load-ahead.fs: module files as Lean writes them, made by
\ rt/region-write.fs in the scratch folder, a double of Lean's findOLean that gives them,
\ and the module under test. Included by load-ahead.fs and load-closed.fs.
: task-cores-test ( -- n ) 6 ;   \ (as many workers here on any machine)
include support.fs
include ../support/scratch.fs
require ../../src/rt/region-write.fs
require ../../src/lib/task.fs
: file$ ( c-addr u c-addr2 u2 -- c-addr' u' ) 2>r scratch-folder s" /" s+ 2swap s+ 2r> s+ ;
defer path-asked ( -- )  ' noop is path-asked   \ at each question for a module's path
get-current lean-code set-current
: IO.Error.toString ( e -- s ) drop s" ?" mk-string ;
: Lean.Environment.getModuleIdxFor? ( env n -- opt ) 2drop 0 box ;
: Lean.findOLean ( mod w -- r )   \ NAME.olean; an error for the module Unknown
  path-asked  drop  s" " msg-new swap msg-name+ string-text
  2dup s" Unknown" compare 0= if 2drop 0 box 1 ctor-1 exit then
  s" .olean" file$ mk-string 0 ctor-1 ;
set-current
require ../../src/bridge/load-ahead.fs
bridge-bind
lf-rt-private order+ lf-bridge-private order+ lf-lib-private order+
wordlist dup >order set-current   \ (these tests' own names come first)
: ref ( x -- x ) dup inc ;
: flag-at ( o offset u -- o ) >r over swap r> ctor-set-uint8 ;

\ An import with the flags named: a all, e exported (`public`), m meta.
: in-it ( c-addr u char -- n ) {: c :} 0 -rot bounds ?do i c@ c = 1 and or loop ;
: flagged ( name c-addr u -- import )
  {: a u :}  0 1 3 alloc-ctor 0 field!
  1 cells a u [char] a in-it flag-at
  1 cells 1+ a u [char] e in-it flag-at
  1 cells 2 + a u [char] m in-it flag-at ;
\ ---- Files: a tree of modules without a header, and one with.
: saved ( root prev name-addr name-u ending-addr ending-u -- prev' )
  file$ mk-string mk-empty-array {: x prev fname none :}
  fname 0 box x none prev 0 compacted-region-save
  dup io-result-is-ok 0= abort" not saved"  io-result-take-value option-some ;
: data ( imports module? -- md )
  {: i m :}  i mk-empty-array mk-empty-array mk-empty-array mk-empty-array 0 5 1 alloc-ctor
  4 field! 3 field! 2 field! 1 field! 0 field!  5 cells m flag-at ;
: ir-saved ( imports name-addr name-u -- )
  {: a u :}  dup 0 data 0 box a u s" .ir.sig" saved
  swap 0 data swap a u s" .ir" saved drop ;
: plain-saved ( imports name-addr name-u -- )
  {: i a u :}  i 0 data 0 box a u s" .olean" saved drop  i a u ir-saved ;
: header-saved ( imports name-addr name-u -- )   \ (the later parts point into the first)
  {: i a u :}  i 1 data 0 box a u s" .olean" saved
  i 1 data swap a u s" .olean.server" saved
  i 1 data swap a u s" .olean.private" saved drop  i a u ir-saved ;
: plainly ( c-addr u -- import ) nm s" " flagged ;
mk-empty-array s" D" plain-saved
s" D" plainly 1 exprs s" B" plain-saved
s" D" plainly 1 exprs s" C" plain-saved
s" B" plainly s" C" plainly 2 exprs s" A" plain-saved
mk-empty-array s" P" header-saved
s" P" nm s" e" flagged 1 exprs s" Q" header-saved
s" Q" plainly 1 exprs s" R" header-saved
\ And a longer way to Q, by `public meta` at its end.
s" Q" nm s" em" flagged 1 exprs s" U" header-saved
s" U" nm s" e" flagged 1 exprs s" V" header-saved
s" V" nm s" e" flagged 1 exprs s" W" header-saved

: path ( c-addr u -- fname ) scratch-folder s" /" s+ 2swap s+ mk-string ;
