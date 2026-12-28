\ Made modules for the tests of kept proofs (kept.fs, kept-doubles.fs, kept-store.fs). Included
\ after support.fs. PP is the true statement "for all p : Prop, p implies p".
require ../../src/bridge/recheck.fs
require ../../src/bridge/units-check.fs
require ../../src/bridge/library-plan.fs
require ../../src/lib/file-sums.fs
lf-bridge-private order+
wordlist dup order+ set-current   \ the test's own names first
include module-double.fs
include base-double.fs
bridge-bind

: consts-of ( list -- a ) mk-empty-array swap [: ( a cinfo -- a' ) counted array-push ;] list-each ;
: PP ( -- e ) prop 0 bv 1 bv all all ;
: proof1 ( -- e ) prop 0 bv 0 bv lam lam ;                       \ fun p h => h
: proof2 ( -- e ) prop 0 bv 1 bv 0 bv lam 0 bv app lam lam ;     \ fun p h => (fun x => x) h
: by ( c-addr u e -- cinfo ) PP swap thm ci ;
: by-name ( c-addr u c-addr' u' -- cinfo ) cst by ;
: base ( -- cinfos ) none quotient consts-of ;
: imports-of ( mod1 .. modn n -- a )
  exprs mk-empty-array swap [: ( a mod -- a' ) counted import-of array-push ;] array-each ;
: module ( imports consts c-addr u -- ) 2>r 0 md-of 2r> nm swap mp-known ;
/sums context-record: no-sums   \ of no file: these modules have none
: index-begun ( -- ) library-close mp-closure 0 ['] 2drop ['] 2drop mp-start ;
: index-ended ( -- flag )
  mp-index-all  no-sums sums-free no-sums sums-begin drop
  no-sums sums-end drop  no-sums kept-keys  7 kept-day! ;
\ A file that imports these modules and uses these constants: what it needs, checked.
: user-of ( imports e -- md ) s" user" rot 0 ax ci 1 exprs 0 md-of ;
: planned ( imports e -- flag ) user-of 0 library-plan ;
: session-anew ( -- ) ks-close ;
: row-of ( c-addr u -- row )   \ of the constant that the view finds
  nm mp-find if kept-row else -1 then ;
: day-of-row ( c-addr u -- day bits ) row-of dup row-day swap row-axioms ;
\ That of the module of a number, whatever the view.
: row-in ( c-addr u m -- row )
  {: m :} nm m md@ md-names array-size 0 ?do
    m md@ md-names i array-uget-borrowed over name-eq
    if drop i m kept-row@ unloop exit then loop drop -1 ;
