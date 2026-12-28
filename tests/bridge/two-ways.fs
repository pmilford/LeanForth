\ Unit tests of ADR 0030: Lean's objects given to a stage without text (bridge/export.fs's
\ bx-direct, import/pieces.fs) and as the lines of an export. Each made declaration, sound
\ or damaged, is given both ways to a fresh stage and to a step on a base; the outcome,
\ the reason and every byte that the stage holds must be equal. (tests/bridge/two-ways-run.fs
\ asks the same of the steps of a whole Lean file.) A fault in the walk through Lean's
\ objects, which both ways begin with, cannot show here: tests/bridge/add-decl.fs and
\ tests/bridge/module-export.fs are for that.
include ../support/heap-watch.fs
include support.fs
require ../../src/bridge/export.fs
require ../../src/import/stage-session.fs
require ../support/stage-bytes.fs
lf-bridge-private order+
wordlist dup order+ set-current   \ the test's own names first
include module-double.fs

\ ---- Two stages, each filled anew: way 0 the text, way 1 without it.
create base-stage /stage allot   create st /stage allot
create shots 2 /slab * allot   create outcomes 2 cells allot
: shot ( way -- slab ) /slab * shots + ;
: outcome-at ( way -- a-addr ) cells outcomes + ;
shots 2 /slab * erase  0 shot shot-new  1 shot shot-new
variable way   variable making   \ xt ( -- cinfos )
: st-line ( c-addr u -- outcome ) st stage-line ;
: lines ( cinfos direct? -- outcome )
  ['] st-line bx-start  if st bx-direct then  dup bx-cinfos dec bx-end ;
: body ( -- outcome ) making @ execute way @ lines ;
: any-version ( stage -- ) true swap stage-any-version! ;
: must ( outcome -- ) abort" the test's stage" ;
: d1 ( type value -- cinfos ) 2>r s" d" 2r> 1 def ci 1 exprs ;
: v1 ( value -- cinfos ) type0 swap d1 ;
\ The base: names, a level and expressions that the cases use again.
: base-line ( c-addr u -- outcome ) base-stage stage-line ;
: base-body ( -- outcome )
  ['] base-line bx-start
  s" a" nm none type0 cval 0 axiom-val 0 decl ci 1 exprs dup bx-cinfos dec bx-end ;
base-stage /stage erase  12 base-stage stage-init must  base-stage any-version
' base-body base-stage stage-produce must  base-stage stage-seal must

\ A case both ways: xt ( -- ) makes the stage, run ( -- outcome ) reads the body into it.
: fresh ( -- ) 12 st stage-init must st any-version ;
: on-base ( -- ) base-stage st stage-session must st any-version ;
: read ( -- outcome ) st shot-from ['] body st stage-produce ;
: step ( -- outcome ) st shot-from ['] body st stage-step ;
: thrown ( n -- outcome ) 1000 + ;   \ apart from every outcome
: one-way ( new run way -- )
  {: new run k :}  k way !  st /stage erase  new execute
  run catch ?dup if thrown then k outcome-at !
  st k shot shot!  st stage-free ;
: both-ways ( new run -- same? )
  2dup 0 one-way 1 one-way  outcomes 2@ =  0 shot 1 shot same-shots? and ;
\ ( xt -- outcome fresh? on-base? ): the text's outcome, and whether all was equal.
: both ( xt -- outcome same? same? )
  making !  ['] on-base ['] step both-ways  ['] fresh ['] read both-ways
  0 outcome-at @ -rot ;
\ The reader's reason, a counted string of ndjson.fs's (the shots hold its address).
: reason ( xt -- c-addr u )
  making !  1 way !  st /stage erase  fresh read drop
  st stage-export export-why @ st stage-free  dup if count else 0 then ;
: refused-as ( xt c-addr u -- outcome same? same? reason? )
  2>r dup both 2r> 5 roll reason compare 0= ;

\ ---- Sound pieces: each of the sixteen kinds, and what no text can go wrong with.
: anon ( -- n ) 0 box ;
: raw ( c-addr u -- s ) dup mk-string-unchecked ;
: raw-nm ( c-addr u -- n ) raw 0 box swap name-mk-str ;
: raw-lit ( x tag -- e ) 1 0 alloc-ctor dup 0 3 roll ctor-set 'lit execute ;
: str-e ( c-addr u -- e ) raw 1 raw-lit ;
: cst-of ( n -- e ) 0 box expr-mk-const ;
: big ( k -- x ) 2 box swap box nat-pow ;       \ 2^k
: big-1 ( k -- x ) big 1 box nat-sub ;
: idx-e ( x -- e ) >r 0 bv dup 0 r> ctor-set ;
: proj-e ( n x -- e ) prop expr-mk-proj ;
: uv ( -- u v ) s" u" param s" v" param ;
: x-prop ( -- n t ) s" x" nm prop ;
: with-levels ( list -- e ) >r s" c" nm 0 box expr-mk-const dup 1 r> ctor-set ;
: levels-e ( n -- e ) >r 0 box r> 0 ?do zero swap list-cons loop with-levels ;
T{ :noname prop v1 ; both -> outcome-ok true true }T
T{ :noname s" a" nm 5 box name-mk-num s" b" mk-string name-mk-str cst-of v1 ; both
   -> outcome-ok true true }T
T{ :noname uv succ level-mk-max sort v1 ; both -> outcome-ok true true }T
T{ :noname uv succ level-mk-imax sort v1 ; both -> outcome-ok true true }T
T{ :noname x-prop type0 1 expr-mk-lambda v1 ; both -> outcome-ok true true }T
T{ :noname x-prop type0 2 expr-mk-lambda v1 ; both -> outcome-ok true true }T
T{ :noname x-prop type0 3 expr-mk-forall v1 ; both -> outcome-ok true true }T
T{ :noname s" x" nm type0 prop s" a" cst 0 expr-mk-let v1 ; both -> outcome-ok true true }T
T{ :noname s" S" nm 2 box s" a" cst expr-mk-proj v1 ; both -> outcome-ok true true }T
T{ :noname s" f" cst s" a" cst app s" b" cst app v1 ; both -> outcome-ok true true }T
T{ :noname 7 nat-lit s" abc" str-lit app v1 ; both -> outcome-ok true true }T
T{ :noname uv 0 box list-cons list-cons with-levels v1 ; both -> outcome-ok true true }T
T{ :noname 3000 levels-e v1 ; both -> outcome-ok true true }T
T{ :noname anon prop prop 0 expr-mk-lambda v1 ; both -> outcome-ok true true }T
T{ :noname 1048574 bv v1 ; both -> outcome-ok true true }T
T{ :noname s" S" nm 32 big-1 proj-e v1 ; both -> outcome-ok true true }T
T{ :noname s" a" nm 32 big-1 name-mk-num cst-of v1 ; both -> outcome-ok true true }T
\ Texts: every byte that Lean's writer escapes, the empty one; numbers of any size.
T{ :noname s\" a\z\r\n\q\\\e\x7f\xef\xbb\xbf\xe2\x80\xa8" str-e v1 ; both
   -> outcome-ok true true }T
T{ :noname s\" a\zb" raw-nm cst-of v1 ; both -> outcome-ok true true }T
T{ :noname s" " raw-nm cst-of v1 ; both  :noname s" " str-e v1 ; both
   -> outcome-ok true true outcome-ok true true }T
T{ :noname 0 nat-lit v1 ; both  :noname 5000 big 0 raw-lit v1 ; both
   -> outcome-ok true true outcome-ok true true }T
\ Constants that share pieces, the last one twice; an mdata node is what it holds.
: shared ( -- cinfos )
  prop type0 app {: e :}
  s" d" type0 e ref 1 def ci  s" e" type0 e ref 1 def ci
  s" f" type0 e e ref app 1 def ci  3 exprs ;
T{ ' shared both -> outcome-ok true true }T
T{ :noname prop 0 box swap expr-mk-mdata v1 ; both -> outcome-ok true true }T

\ ---- Damaged ones: the same refusal, and nothing of them left in the stage.
\ A reference to the anonymous name where a name must be, in each of the three places.
T{ :noname anon cst-of v1 ; s" bad reference" refused-as
   -> outcome-invalid true true true }T
T{ :noname anon 'param execute sort v1 ; s" bad reference" refused-as
   -> outcome-invalid true true true }T
T{ :noname anon 0 box proj-e v1 ; s" bad reference" refused-as
   -> outcome-invalid true true true }T
\ Not UTF-8: a lone continuation byte, a surrogate, an overlong NUL, too large, cut off.
T{ :noname s\" \x80" raw-nm cst-of v1 ; both -> outcome-invalid true true }T
T{ :noname s\" \xed\xa0\x80" raw-nm cst-of v1 ; both -> outcome-invalid true true }T
T{ :noname s\" \xc0\x80" raw-nm prop prop 0 expr-mk-lambda v1 ; both
   -> outcome-invalid true true }T
T{ :noname s\" \xf4\x90\x80\x80" str-e v1 ; both -> outcome-invalid true true }T
T{ :noname s\" ab\xe2\x82" str-e v1 ; both -> outcome-invalid true true }T
\ Numbers beyond what a field holds (the stage refuses), and beyond a cell (the walk).
T{ :noname 32 big idx-e v1 ; both  :noname 62 big idx-e v1 ; both
   -> outcome-invalid true true outcome-invalid true true }T
T{ :noname s" S" nm 32 big proj-e v1 ; s" number beyond 32 bits" refused-as
   -> outcome-full true true true }T
T{ :noname s" a" nm 32 big name-mk-num cst-of v1 ; s" number beyond 32 bits" refused-as
   -> outcome-full true true true }T
T{ :noname 70 big idx-e v1 ; both -> outcome-unsupported true true }T
T{ :noname s" S" nm 70 big proj-e v1 ; both -> outcome-unsupported true true }T
T{ :noname s" a" nm 70 big name-mk-num cst-of v1 ; both -> outcome-unsupported true true }T
\ Objects of a wrong shape: the walk refuses them, before either end.
: byte-3! ( e v -- e ) >r dup 3 past-data r> ctor-set-uint8 ;
T{ :noname x-prop prop 0 expr-mk-lambda 4 byte-3! v1 ; both
   :noname x-prop prop 0 expr-mk-forall 255 byte-3! v1 ; both
   -> outcome-invalid true true outcome-invalid true true }T
: level-mvar ( -- l ) 5 1 8 alloc-ctor dup 0 s" u" nm ctor-set ;
: sort-raw ( l -- e ) >r prop dup 0 r> ctor-set ;
T{ :noname level-mvar sort-raw v1 ; both  :noname s" x" fv v1 ; both
   -> outcome-unsupported true true outcome-unsupported true true }T
T{ :noname 5 box v1 ; both  :noname 7 box with-levels v1 ; both
   -> outcome-invalid true true outcome-invalid true true }T
T{ :noname 9 box 0 box list-cons with-levels v1 ; both -> outcome-invalid true true }T
\ The first of two refusals is the one that is told; nothing is given after it.
T{ :noname anon cst-of  s" S" nm 32 big proj-e  app v1 ; s" bad reference" refused-as
   -> outcome-invalid true true true }T
\ A piece before the metadata, and one given while a handler runs, as a line would be.
: a-sort ( -- outcome ) 0 0 st piece-sort ;
: why-is ( c-addr u -- flag ) st stage-export export-why @ count compare 0= ;
T{ st /stage erase fresh  ' a-sort st stage-produce  s" first record is not metadata" why-is
   st stage-free -> outcome-invalid true }T
T{ st /stage erase fresh  true st stage-export export-busy !  a-sort
   s" export read again by its own handler" why-is  st stage-export export-at @
   false st stage-export export-busy !  st stage-free -> outcome-invalid true 0 }T
\ A number that no piece has: the walk gives none, so this one asks the words themselves.
: unknown-part ( -- outcome )
  ['] st-line lrw-start lrw-meta  a-sort drop  1 0 7 st piece-app ;
T{ st /stage erase fresh  ' unknown-part st stage-produce  s" bad reference" why-is
   st stage-free -> outcome-invalid true }T
\ The refusal before a name is looked up stays the one told: here the metadata's, where the
\ name, the anonymous one, would give another. A constant whose list was not begun.
: a-proj ( -- outcome ) 0 0 0 0 st piece-proj ;
T{ st /stage erase fresh  ' a-proj st stage-produce  s" first record is not metadata" why-is
   st stage-free -> outcome-invalid true }T
: listless ( -- outcome )
  ['] st-line lrw-start lrw-meta  1 0 s" a" st piece-name-str drop  0 1 st piece-const ;
T{ st /stage erase fresh  ' listless st stage-produce  st stage-export export-expr-map 0 swap
   st stage-export ref-in nip  st stage-free -> outcome-invalid outcome-invalid }T
\ The one difference (ADR 0030): a line has room for 65,536 tokens, and the direct way has
\ no line.
T{ :noname 66000 levels-e v1 ; both -> outcome-full false false }T
T{ 1 outcome-at @ -> outcome-ok }T
\ A sound one after all that; the taker is let go by the end of a run and after a THROW.
T{ :noname prop v1 ; both  bx bx-taker @ line-taker =  bx bx-stage @
   -> outcome-ok true true true 0 }T
T{ st bx-direct bx-let-go  bx bx-taker @ line-taker =  bx bx-stage @ -> true 0 }T

cr .( bridge/two-ways: done) cr bye
