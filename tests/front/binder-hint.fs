\ Unit tests of binderNameHint's resolving (src/front/binder-hint.fs; Lean
\ 4.35.0's Meta/BinderNameHint.lean), by the classes of
\ docs/development/TEST_COVERAGE_REVIEW.md: the has-test, positive (the
\ constant alone, a partial application, under a binder, inside an
\ annotation: term-find.fs's lf-term-holds-through?, with its heap sweep)
\ and negative (another constant); the resolve of a six-argument application at the
\ top, nested in its own last argument, inside an application, under a
\ lambda and a pi, in a let, in a projection and in an annotation; one
\ with seven arguments rebuilt over its head's image; five arguments,
\ another constant and a term with no hint kept, the same node; a shared
\ subterm made once (sharing off); lf-binder-hint-resolved resolving only
\ for a second term that holds a hint; a term not in the store (invalid,
\ and the throwing word's throw); 20000 binders on no host stack; heap
\ and store sweeps (full or the same answer, never another). Every T{ }T
\ checks the data stack's depth. simp's and rw's use of it are tested
\ end to end in tests/front/tactics/simpa/hint.lf. Nothing here checks
\ or accepts a theorem.
include ../support/tester.fs
include ../support/heap-watch.fs
include ../support/meta-sweeps.fs
require ../../src/load/front.fs

lf-author-begin lf-mctx-reset lf-lctx-reset 100000 lf-term-capacity! drop
: made ( x outcome -- x ) ok? 0= abort" binder-hint: not made" ;
: app ( f a -- t ) lf-mk-app ;
: lam ( type body -- t ) lf-term-lam lf-made! ;
: forall ( type body -- t ) lf-term-pi lf-made! ;
: fvar ( type -- fvar ) lf-lctx-local made ;
: parts ( t -- first second ) dup lf-term-first@ swap lf-term-second@ ;
0 lf-term-sort drop constant prop
prop fvar constant x   prop fvar constant y   prop fvar constant z
0 lf-term-bvar drop constant b0
s" binderNameHint" 0 0 0 3 lf-mk-const constant bnh
s" binderNameHintX" 0 0 0 3 lf-mk-const constant other
\ binderNameHint {prop} {prop} {prop} v b, and applied to e too.
: args3 ( f -- f' ) prop app prop app prop app ;
: hint5 ( v b -- t ) bnh args3 rot app swap app ;
: hint ( v b e -- t ) >r hint5 r> app ;
: resolve ( e -- e' outcome ) lf-meta-resolve-binder-name-hint ;
: kept= ( t t' outcome -- flag outcome ) >r = r> ;
: hint? ( e -- flag ) lf-has-binder-name-hint? ;

\ ---- hasBinderNameHint: the constant anywhere, applied or not.
T{ x y z hint hint? x y hint5 hint? bnh hint? -> true true true }T
T{ prop  b0 y b0 hint  lam hint? -> true }T
T{ x y app hint? other args3 x app y app z app hint? prop hint? -> false false false }T
\ Inside an annotation, as Lean's find? goes into mdata (re-check R2):
\ term-find.fs's lf-term-holds-through?, where lf-term-holds? sees a leaf.
: ann ( t -- t' ) lf-annot-match lf-annot made ;
: through ( e -- flag outcome ) ['] bh-const? lf-term-holds-through? ;
T{ x y z hint ann hint? bnh ann ann hint? x ann bnh app hint? -> true true true }T
T{ x ann y app hint? prop x ann lam ann hint? -> false false }T
T{ bnh ann ' bh-const? lf-term-holds? bnh ann through -> false outcome-ok true outcome-ok }T
\ The annotation node itself is never shown to the test, and its key
\ (a number, not a term) is never walked: x's is the one leaf tested
\ (second re-check S1).
variable tested
: not-x ( leaf -- flag ) 1 tested +! x <> ;
T{ 0 tested ! x ann ' not-x lf-term-holds-through? tested @ -> false outcome-ok 1 }T
\ A shared annotation is walked once: both parts are the same node.
T{ bnh ann dup app through x ann dup app through -> true outcome-ok false outcome-ok }T

\ ---- Resolved: the six-argument application's last argument.
T{ x y z hint resolve -> z outcome-ok }T
T{ x y  x y z hint  hint resolve -> z outcome-ok }T
T{ x  x y z hint  app resolve swap parts -> outcome-ok x z }T
\ Under a binder: fun _ : prop => binderNameHint #0 y #0 is fun _ => #0.
: under ( -- t ) b0 y b0 hint ;
T{ prop under lam resolve swap dup lf-term-lam? swap parts -> outcome-ok true prop b0 }T
T{ prop under forall resolve swap dup lf-term-pi? swap parts -> outcome-ok true prop b0 }T
\ In a let (LET(v, fun _ : T => b)), a projection and an annotation.
: let ( value lam -- t ) lf-tag-let lf-term-binary lf-made! ;
T{ x  prop under lam  let resolve swap parts parts -> outcome-ok x prop b0 }T
: proj ( e -- t ) s" Prod" lfa-intern 0 lf-proj-of made ;
T{ x y z hint proj resolve swap dup lf-proj? swap parts nip -> outcome-ok true z }T
T{ x y z hint lf-annot-match lf-annot made resolve swap dup lf-annot? swap lf-annot-child
   -> outcome-ok true z }T
\ Seven arguments: the head's image applied to the seventh, no beta.
T{ x y z hint x app resolve swap parts -> outcome-ok z x }T

\ ---- Kept, the same node: five arguments, another constant, no hint.
T{ x y hint5 dup resolve kept= -> true outcome-ok }T
T{ other args3 x app y app z app dup resolve kept= -> true outcome-ok }T
T{ prop  x y app  lam dup resolve kept= -> true outcome-ok }T

\ ---- A shared subterm made once: with sharing off, y z twice is one node.
: shared ( -- t ) y  x y z hint  app dup app ;
: unshared ( xt -- )
  lf-term-sharing? >r false lf-term-sharing! execute r> lf-term-sharing! ;
: shared-run ( -- t' outcome ) shared resolve ;
T{ ' shared-run unshared swap parts over = swap parts -> outcome-ok true y z }T

\ ---- The callers' word: resolved only when the second term holds a hint.
x y z hint constant hinted
T{ hinted bnh lf-binder-hint-resolved hinted x lf-binder-hint-resolved hinted = -> z true }T

\ ---- Malformed input: a term not in the store; the throwing word.
T{ -5 resolve lf-term-count @ 1000 + resolve -> -1 outcome-invalid -1 outcome-invalid }T
T{ x y z hint lf-resolve-binder-name-hint -> z }T
T{ -5 ' lf-resolve-binder-name-hint catch nip 0<> -> true }T

\ ---- Deep terms need no host stack: 20000 binders over a hint.
: deep ( n -- t ) x y z hint swap 0 ?do prop swap lam loop ;
: inner ( t n -- t' ) 0 ?do lf-term-second@ loop ;
T{ 20000 deep resolve swap 20000 inner -> outcome-ok z }T

\ ---- Resources: every heap refusal and every store room in turn gives
\ full or the same answer, never another.
: s-binder ( -- e xt ) prop  x  under app  lam ['] resolve ;
: s-shared ( -- e xt ) shared ['] resolve ;
: s-seven ( -- e xt ) x y z hint x app proj ['] resolve ;
T{ s-binder heap-sweep swept? s-binder room-sweep swept? -> true true }T
T{ s-shared heap-sweep swept? s-shared room-sweep swept? -> true true }T
T{ s-seven heap-sweep swept? s-seven room-sweep swept? -> true true }T
: s-through ( -- e xt ) prop  x y z hint ann  lam ['] through ;
T{ s-through heap-sweep swept? -> true }T

T{ depth -> 0 }T
cr .( binder-hint.fs: all tests passed) cr
bye
