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
\ What is asked quietly refuses nothing, and a refusal from before stays as it was.
: refuses ( n -- n+1 ) 1+ s" not this" msg-new outcome-rejected cl-refuse s" x" nm blame ;
: reason= ( c-addr u -- flag ) cl-reason ?dup if string-text compare 0= else 2drop false then ;
begun
T{ 4 ' refuses cl-quietly cl-outcome cl-reason cl-culprit -> 5 outcome-ok 0 0 }T
s" the first" msg-new outcome-invalid cl-refuse
T{ 4 ' refuses cl-quietly cl-outcome s" the first" reason= cl-culprit -> 5 outcome-invalid true 0 }T
cl-again
\ A constant that the caller has is asked for once, before what it uses (bad uses one that
\ does not exist), and counts as written; what uses it is written.
variable had#
: have-bad? ( cinfo -- flag )
  1 had# +!  info-name name-pre s" bad" nm name-eq 0<> ;
begun 0 had# !  ' have-bad? cl-had!  0 good 0 bad 0 user
T{ 0 s" user" numbered dump 0 s" bad" numbered dump emitted @ had# @
   0 s" bad" numbered find-in drop cl-written? -> outcome-ok outcome-ok 1 2 true }T
\ The constant refused is unsafe or partial, also when it is met again; or it is not; or there is
\ none, or no constant of its name.
: over ( c-addr u c-addr' u' -- ) 2>r type0 2r> cst 1 def world+ ;
begun  s" m" prop type0 0 def world+  s" p" prop type0 2 def world+
s" um" s" m" over  s" up" s" p" over  s" un" s" nowhere" over
: withheld-by? ( c-addr u -- outcome flag ) nm dump cl-withheld? cl-again ;
T{ cl-withheld? s" um" withheld-by? s" um" withheld-by? s" up" withheld-by? s" un" withheld-by?
   -> false outcome-invalid true outcome-invalid true outcome-invalid true outcome-invalid false }T
\ An unsafe inductive type is one too; a safe one whose list "all" is malformed is refused for that.
: type+ ( name all unsafe? -- )
  {: n all unsafe? :} n counted none type0 cval 0 0 all none 0 false false ind-new
  unsafe? info-induct 1 flagged info-induct cinfo-new n world nmap! ;
: unsafe-type ( c-addr u -- ) nm dup counted none list-cons true type+ ;
begun  s" W" unsafe-type  s" uW" s" W" over  s" B" nm 1 box false type+
T{ s" uW" withheld-by? s" B" withheld-by? -> outcome-invalid true outcome-invalid false }T
begun  0 good
T{ s" refused" msg-new outcome-rejected cl-refuse 0 s" good" numbered blame cl-withheld? -> false }T
cl-again
\ For one that is unsafe itself they are written as any other, and then a safe one that uses it
\ is refused all the same; who asks is as before after each.
: asked ( c-addr u marked? -- outcome ) cl-asking! nm dump cl-again ;
begun  s" m" prop type0 0 def world+  s" p" prop type0 2 def world+  s" um" s" m" over
: loosely ( c-addr u c-addr' u' -- ) 2>r type0 2r> cst 0 def world+ ;
s" lm" s" m" loosely  s" lp" s" p" loosely  s" lum" s" um" loosely
s" uw" s" m" over
T{ s" um" true asked s" lm" false asked s" m" true asked s" um" true asked
   -> outcome-invalid outcome-invalid outcome-ok outcome-invalid }T
\ (uw is met for the first time when m has long been written.)
T{ s" uw" false asked -> outcome-invalid }T
T{ s" lm" true asked s" lp" true asked s" lum" true asked emitted @ cl cl-asking @
   -> outcome-ok outcome-ok outcome-invalid 4 true }T
\ What the kernel says of an unsafe one that it was given is no such refusal, nor is a
\ malformed record of a safe one (um).
: said-of ( s|0 outcome name -- flag )   \ 0: refused without a reason
  {: s outcome name :} s if s outcome cl-refuse else outcome refused then
  name blame cl-withheld? cl-again ;
T{ 0 outcome-invalid s" m" nm said-of  s" no" msg-new outcome-rejected s" m" nm said-of
   s" no" msg-new outcome-invalid s" m" nm said-of  s" no" msg-new outcome-invalid s" um" nm said-of
   -> false false true false }T
T{ cl-free cl cl-open slab-count world nmap-free -> 0 }T
cr .( bridge/closure: done) cr bye
