\ Unit tests of bridge/closure.fs's marks after a refusal (cl-again): the constants that
\ were being met have failed, those written stay written, and the marks visited are those
\ few, however many constants were written before (plan 9.4.9zn).
include ../support/heap-watch.fs
include support.fs
require ../../src/bridge/closure.fs
lf-bridge-private order+
wordlist dup order+ set-current   \ the test's own names first
include env-double.fs

/memo context-record: world        \ a name -> its constant
variable emitted   variable visited
: ci ( decl -- cinfo ) dup obj-tag swap decl-val swap cinfo-new ;
: world+ ( decl -- ) ci dup info-name world nmap! ;
: find-in ( name -- cinfo true | false ) world nmap@ ;
: emitted+ ( cinfo n xt -- outcome ) 2drop drop 1 emitted +! outcome-ok ;
: begun ( -- )
  world nmap-free 1 1 world memo-init drop 0 emitted ! 0 visited !
  ['] find-in [: ( name -- 0 ) drop 0 ;] ['] emitted+ cl-start ;
: dump ( name -- outcome ) dup cl-dump dec cl-outcome ;
\ As cl-again, the marks it visits counted.
: dump-again ( -- ) cl-ok? 0= if cl cl-open slab-count visited +! then cl-again ;
: numbered ( n c-addr u -- name ) nm swap nm# ;
: ax-of ( name -- decl ) none prop cval 0 axiom-val 0 decl ;
: good ( n -- ) s" good" numbered ax-of world+ ;
\ bad.n rests on good.n and on a constant that does not exist; user.n on bad.n.
: def-of ( value name -- decl )
  dup 0 box list-cons {: v n all :} n counted none type0 cval v 1 regular all 1 defn-val 1 decl ;
: const-n ( n c-addr u -- e ) numbered none expr-mk-const ;
: bad ( n -- ) dup s" good" const-n s" nowhere" cst app swap s" bad" numbered def-of world+ ;
: user ( n -- ) dup s" bad" const-n swap s" user" numbered def-of world+ ;

begun  0 good 0 bad 0 user
T{ 0 s" user" numbered dump emitted @ cl cl-open slab-count -> outcome-invalid 1 2 }T
T{ dump-again cl-ok? 0 s" good" numbered dump emitted @ -> true outcome-ok 1 }T
\ Both failed with it, for the same reason and about the same constant; nothing is written.
: why ( -- c-addr u ) cl-reason string-text ;
T{ 0 s" bad" numbered dump why s" unknown constant 'nowhere'" compare cl-culprit 0= emitted @
   -> outcome-invalid 0 false 1 }T
T{ dump-again 0 s" user" numbered dump dump-again emitted @ -> outcome-invalid 1 }T
T{ 0 s" good" numbered find-in drop cl-written? 0 s" bad" numbered find-in drop cl-written?
   -> true false }T
\ The marks visited for 20 refusals, over 100 and over 2,000 constants written before.
: visits ( n -- visits )
  begun 0 ?do i good i s" good" numbered dump drop loop
  20 0 do i bad i user i s" user" numbered dump drop dump-again loop  visited @ ;
T{ 100 visits emitted @ 2000 visits emitted @ -> 40 100 40 2000 }T
\ One that is written while another is met leaves only the one still met.
begun  1 good 1 bad
T{ 1 s" bad" numbered find-in drop met! 1 s" good" numbered dump cl cl-open slab-count
   -> outcome-ok 1 }T
T{ cl-free cl cl-open slab-count world nmap-free -> 0 }T
cr .( bridge/closure: done) cr bye
