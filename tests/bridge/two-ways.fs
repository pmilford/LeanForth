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
\ The base: names, a level and expressions that the cases use again. It has each constant
\ that a sound case names: a step is sealed, which asks for them.
: anon ( -- n ) 0 box ;
: raw ( c-addr u -- s ) dup mk-string-unchecked ;
: raw-nm ( c-addr u -- n ) raw 0 box swap name-mk-str ;
: big ( k -- x ) 2 box swap box nat-pow ;       \ 2^k
: big-1 ( k -- x ) big 1 box nat-sub ;
: known ( name -- cinfo ) none type0 cval 0 axiom-val 0 decl ci ;
: ab-5 ( -- n ) s" a" nm 5 box name-mk-num s" b" mk-string name-mk-str ;
: a-big ( -- n ) s" a" nm 32 big-1 name-mk-num ;
: known-all ( -- cinfos )
  s" a" nm known  s" b" nm known  s" c" nm known  s" f" nm known
  ab-5 known  a-big known  s\" a\zb" raw-nm known  s" " raw-nm known  8 exprs ;
: base-line ( c-addr u -- outcome ) base-stage stage-line ;
: base-body ( -- outcome )
  ['] base-line bx-start
  known-all dup bx-cinfos dec bx-end ;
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
\ The text's outcome in a fresh stage, whether all was equal there, and on the base, where
\ the outcome must be that of the fresh stage too: a step refused for another reason would
\ compare two empty ones.
: both ( xt -- outcome fresh? on-base? )
  making !  ['] on-base ['] step both-ways 0 outcome-at @ {: base? base :}
  ['] fresh ['] read both-ways 0 outcome-at @ swap  over base = base? and ;
\ The reader's reason, a counted string of ndjson.fs's (the shots hold its address).
: reason ( xt -- c-addr u )
  making !  1 way !  st /stage erase  fresh read drop
  st stage-export export-why @ st stage-free  dup if count else 0 then ;
: refused-as ( xt c-addr u -- outcome same? same? reason? )
  2>r dup both 2r> 5 roll reason compare 0= ;

\ ---- Sound pieces: each of the sixteen kinds, and what no text can go wrong with.
: raw-lit ( x tag -- e ) 1 0 alloc-ctor dup 0 3 roll ctor-set 'lit execute ;
: str-e ( c-addr u -- e ) raw 1 raw-lit ;
: cst-of ( n -- e ) 0 box expr-mk-const ;
: idx-e ( x -- e ) >r 0 bv dup 0 r> ctor-set ;
: proj-e ( n x -- e ) prop expr-mk-proj ;
: uv ( -- u v ) s" u" param s" v" param ;
: x-prop ( -- n t ) s" x" nm prop ;
: with-levels ( list -- e ) >r s" c" nm 0 box expr-mk-const dup 1 r> ctor-set ;
: levels-e ( n -- e ) >r 0 box r> 0 ?do zero swap list-cons loop with-levels ;
T{ :noname prop v1 ; both -> outcome-ok true true }T
T{ :noname ab-5 cst-of v1 ; both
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
T{ :noname a-big cst-of v1 ; both -> outcome-ok true true }T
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
T{ x-prop prop 0 expr-mk-lambda 4 byte-3! expr-shaped?
   x-prop prop 0 expr-mk-forall 4 byte-3! expr-shaped?
   x-prop prop 0 expr-mk-forall 3 byte-3! expr-shaped? -> false false true }T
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
\ A binder kind that is none, which the walk gives to nobody either: 4 more in the tag of a
\ `fun` is a `forall`. The last kind that there is, 3, is taken.
variable kind   variable given   \ the piece's outcome; the read has no declaration, and fails
: a-binder ( xt -- outcome )
  ['] st-line lrw-start lrw-meta  a-sort drop
  >r 1 kind @ 0 0 0 st r> execute dup given ! ;
: a-lam ( -- outcome ) ['] piece-lam a-binder ;
: a-forall ( -- outcome ) ['] piece-forall a-binder ;
: with-kind ( xt n -- outcome )
  kind !  st /stage erase fresh  st stage-produce drop  st stage-free  given @ ;
T{ ' a-lam 3 with-kind  ' a-lam 4 with-kind  ' a-lam -1 with-kind
   -> outcome-ok outcome-invalid outcome-invalid }T
T{ ' a-forall 3 with-kind  ' a-forall 4 with-kind -> outcome-ok outcome-invalid }T
\ A piece from a handler leaves the record that the handler reads as it is.
create kept-record /record allot
: a-record ( -- c-addr u ) st stage-export export-record /record ;
: record-kept? ( -- flag ) a-record kept-record over compare 0= ;
: all-pieces ( -- )
  0 0 s" x" st piece-name-str drop  0 0 5 st piece-name-num drop
  1 0 st piece-succ drop  1 0 st piece-param drop  1 0 0 st piece-max drop
  0 77 st piece-bvar drop  a-sort drop  0 0 0 st piece-app drop
  0 2 0 0 0 st piece-lam drop  0 0 0 0 0 st piece-let drop
  0 0 77 0 st piece-proj drop  0 s" 5" st piece-nat drop  0 s" s" st piece-str drop
  st piece-list drop  0 0 st piece-const drop
  1 0 0 st piece-imax drop  0 2 0 0 0 st piece-forall drop ;
T{ st /stage erase fresh  a-record 171 fill  a-record kept-record swap move
   true st stage-export export-busy !  all-pieces  record-kept?
   false st stage-export export-busy !  st stage-free -> true }T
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
\ A stage that may use little memory, from too little to enough: both ways the same.
variable limit   variable oks   variable fulls   variable others
: limited ( xt -- outcome ) limit @ st stage-limit! execute ;
: read-limited ( -- outcome ) ['] read limited ;
: step-limited ( -- outcome ) ['] step limited ;
: many ( -- cinfos )
  uv level-mk-max sort 100 0 do 1048000 i - bv app loop
  s" abcdefgh" str-lit app  5000 big 0 raw-lit app  v1 ;
: counter ( outcome -- a-addr )
  dup ok? if drop oks exit then  outcome-full = if fulls else others then ;
: tally ( outcome -- ) counter 1 swap +! ;
: tallied ( -- ok? full? others )
  oks @ 0<>  fulls @ 0<>  others @  0 oks !  0 fulls !  0 others ! ;
: limits ( new run -- differ )
  0 {: new run differ :}
  12 0 do  i 8000 * 3000 + limit !  new run both-ways 0= if differ 1+ to differ then
    0 outcome-at @ tally  loop  differ ;
' many making !
T{ ' fresh ' read-limited limits tallied -> 0 true true 0 }T
T{ ' on-base ' step-limited limits tallied -> 0 true true 0 }T
\ A heap that refuses the n-th request of the reading: ok or full, each way.
variable refusal
: refusing ( -- cinfos ) many refusal @ heap-refusals ! ;
: read-refused ( -- outcome ) ['] read catch  0 heap-refusals !  throw ;
: refusals ( -- )
  40 1 do  i refusal !  ['] fresh ['] read-refused both-ways drop
    0 outcome-at @ tally  1 outcome-at @ tally  loop ;
' refusing making !
T{ refusals tallied -> true true 0 }T
\ A sound one after all that; the taker is let go by the end of a run and after a THROW.
T{ :noname prop v1 ; both  bx bx-taker @ line-taker =  bx bx-stage @
   -> outcome-ok true true true 0 }T
T{ st bx-direct bx-let-go  bx bx-taker @ line-taker =  bx bx-stage @ -> true 0 }T

cr .( bridge/two-ways: done) cr bye
