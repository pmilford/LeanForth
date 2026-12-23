\ Unit tests of src/bridge/lctx.fs (docs/development/BRIDGE.md, "Building recursors"):
\ binders opened to locals and closed again, applications rebuilt, and every object a
\ build made let go, on the Lean constructors of tests/bridge/fixtures/bridge.seed.
include ../support/heap-watch.fs
include support.fs
require ../../src/bridge/lctx.fs
require ../../src/bridge/eq.fs
bridge-bind

: same? ( a b -- flag ) expr-equal 0<> ;   \ binder names and infos too
s" A" cst constant A   s" f" cst constant f   s" n" nm constant n
\ A term given to a build is its caller's: made once, let go at the end.
: opt ( e -- e' ) s" optParam" cst swap app A dup inc app ;
: pi ( name-a name-u t b info -- e ) >r 2swap nm -rot r> expr-mk-forall ;
\ forall (x : optParam A A) {y : f x}, f y
: tele ( -- e )
  s" x" A dup inc opt  s" y" f dup inc 0 bv app  f dup inc 0 bv app 1 pi 0 pi ;
: plain ( -- e )
  s" x" A dup inc  s" y" f dup inc 0 bv app  f dup inc 0 bv app 1 pi 0 pi ;
tele constant t1   plain constant p1

\ ---- Opening: a local a binder, its name, info and type (marks removed), and the body.
lx-start
T{ locals# -> 0 }T
t1 open-pi constant b1   b1 open-pi constant b2
T{ locals# 0 local-info 1 local-info -> 2 0 1 }T
T{ 0 local-name s" x" nm dup rot name-eq swap dec -> 1 }T
T{ 0 local-type A same? -> true }T
T{ 1 local-type app-arg 0 local same?  b2 app-arg 1 local same? -> true true }T
T{ 0 local 1 local same? -> false }T
\ ---- Closing: the same Pi without the mark; one binder, none, and lambda.
T{ b2 0 2 ' expr-mk-forall close p1 same? -> true }T
T{ b2 1 1 ' expr-mk-forall close 0 1 ' expr-mk-forall close p1 same? -> true }T
T{ b2 2 0 ' expr-mk-forall close b2 same? -> true }T
T{ b2 0 2 ' expr-mk-lambda close expr-kind -> k-lam }T
\ ---- Applications.
T{ f 0 2 ap-locals dup app-args# swap app-arg 1 local same? -> 2 true }T
T{ f 2 0 ap-locals f = -> true }T
T{ A f 0 2 ap-locals 1 ap-last dup app-args# swap app-arg 1 local same? -> 1 true }T
T{ A f 0 2 ap-locals 0 ap-last A = -> true }T
T{ f 0 2 ap-locals A re-head A 0 2 ap-locals same? -> true }T
\ ---- Free variables that the caller has: one with a value is closed as a let, and a later
\ binder's type may use both.
lx-start
: fv ( c-addr u -- e ) nm expr-mk-fvar ;
s" p" fv constant fp   s" q" fv constant fq   s" r" fv constant fr
f dup inc fp dup inc app constant f-p   f dup inc fq dup inc app constant f-q
n A 1 fp known-local+   n A fp fq known-let+   n f-q 0 fr known-local+
\ fun {n : A} => let n : A := bvar 0; fun (n : f (bvar 0)) => f (bvar 2)
: closed-by-hand ( -- e )
  n dup inc A dup inc
  n dup inc A dup inc 0 bv
  n dup inc f dup inc 0 bv app f dup inc 2 bv app 0 expr-mk-lambda
  0 expr-mk-let 1 expr-mk-lambda ;
closed-by-hand constant c1
T{ locals# 1 local fq = 1 local-value fp = 0 local-value -> 3 true true 0 box }T
T{ f-p 0 3 ' expr-mk-lambda close c1 same? -> true }T
T{ fp rc@ fq rc@ -> 4 3 }T
lx-start
T{ fp rc@ fq rc@ -> 2 2 }T
\ ---- A new build forgets the last; what the build kept is let go, its inputs are not.
lx-start
T{ locals# -> 0 }T
lx-free lx-free
T{ t1 rc@ p1 rc@ -> 1 1 }T
: build ( -- ) lx-start t1 open-pi open-pi 0 2 ['] expr-mk-forall close drop lx-free ;
build
T{ live-blocks @ build live-blocks @ = -> true }T
cr .( src/bridge/lctx.fs: all tests passed) cr
bye
