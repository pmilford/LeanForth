\ The bridge's unit tests' common part: the runtime, the bridge and the
\ compiler of seeds loaded, tests/bridge/fixtures/bridge.seed compiled and
\ initialised (its Lean constructors are the ones the bridge imports), and
\ words that build Lean objects with them for the tests.
include ../support/tester.fs
include ../support/checks.fs
require ../../src/load/run.fs
lf-rt order+ lf-bridge order+ lf-bridge-imports order+
10000000 load-new drop constant ld
s" tests/bridge/fixtures/bridge.seed" true ld load-seed 0<> [if] .( bridge.seed did not load) cr bye [then]
: lean' ( "name" -- xt ) parse-name il-find dup 0= abort" no such Lean function" ;
lean' Lean.Expr.fvar._override constant 'fvar
lean' Lean.Expr.mvar._override constant 'mvar
lean' Lean.Expr.lit._override constant 'lit
lean' Lean.Level.param._override constant 'param
lean' Lean.Level.mvar._override constant 'lmvar
\ Names a, a.b, a.3; levels; expressions (each word counted, as Lean's).
: nm ( c-addr u -- n ) mk-string 0 box swap name-mk-str ;
: nm. ( n c-addr u -- n' ) mk-string name-mk-str ;
: nm# ( n k -- n' ) box name-mk-num ;
: zero ( -- l ) 0 box ;
: param ( c-addr u -- l ) nm 'param execute ;
: lmvar ( c-addr u -- l ) nm 'lmvar execute ;
: succ ( l -- l' ) level-mk-succ ;
: bv ( i -- e ) box expr-mk-bvar ;
: fv ( c-addr u -- e ) nm 'fvar execute ;
: mv ( c-addr u -- e ) nm 'mvar execute ;
: sort ( l -- e ) expr-mk-sort ;
: cst ( c-addr u -- e ) nm 0 box expr-mk-const ;
: cst-u ( c-addr u l -- e ) 0 box list-cons >r nm r> expr-mk-const ;
: app ( f a -- e ) expr-mk-app ;
: lam ( t b -- e ) >r >r s" x" nm r> r> 0 expr-mk-lambda ;
: all ( t b -- e ) >r >r s" x" nm r> r> 0 expr-mk-forall ;
: nat-lit ( n -- e ) box >r 0 1 0 alloc-ctor dup 0 r> ctor-set 'lit execute ;
: str-lit ( c-addr u -- e ) mk-string >r 1 1 0 alloc-ctor dup 0 r> ctor-set 'lit execute ;
\ An array of the expressions e1 .. en (consumed).
: exprs ( e1 .. en n -- a )
  dup >r box mk-empty-array-with-capacity r>
  begin dup while dup 1+ roll rot swap array-push swap 1- repeat drop ;
\ ---- What a word leaves behind. Small objects are slots of big chunks, so a lost one does not
\ change the number of allocated blocks. Counted are the slots in use: those ever taken from
\ a class's page less those on its free list (one taken from that list and lost counts too).
lf-rt-private order+
: free-slots ( class -- n ) 0 swap class-free begin @ dup while swap 1+ swap repeat drop ;
: class-used ( class -- n ) dup class-bump @ over class-size @ / swap free-slots - ;
: slots-used ( -- n ) 0 #classes 0 do i class-at class-used + loop ;
previous
\ The slots lost by a second and a third run of xt ( -- ): 0 when each gives all back.
: leaked-by ( xt -- n )
  dup execute slots-used swap  2 0 do dup execute loop drop  slots-used swap - ;
