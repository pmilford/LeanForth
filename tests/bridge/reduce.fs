\ Unit tests of src/bridge/reduce.fs: one step at the head of a Lean term as Lean 4.35.0's
\ kernel takes it, its cheap_beta_reduce, and every object that a step made let go. (The
\ steps beside pinned Lean's own, in a real file: tests/elab, case kernel-unfolds.)
include ../support/heap-watch.fs
include support.fs
include leaks.fs
include env-double.fs
require ../../src/bridge/reduce.fs
require ../../src/bridge/eq.fs
lf-bridge-private order+
: reduced1 ( e look -- e' | 0 ) head-reduced ;   : cheaply ( e -- e' ) cheap-beta ;
: first-of ( e n -- e' | 0 ) first-args ;   : found-as ( name kind look -- val | 0 ) looked-by ;
previous

: same? ( a b -- flag ) expr-equal 0<> ;   \ names, kinds and metadata too
: marked ( e -- e' ) 0 box swap expr-mk-mdata ;
: A ( -- e ) s" A" cst ;   : a ( -- e ) s" a" cst ;   : b ( -- e ) s" b" cst ;
: f ( -- e ) s" f" cst ;   : x ( -- e ) 0 bv ;   : y ( -- e ) 1 bv ;
: fun ( body -- e ) >r s" x" nm A r> 0 expr-mk-lambda ;
: all ( type body -- e ) 2>r s" x" nm 2r> 0 expr-mk-forall ;
: let-a ( body -- e ) >r s" x" nm A a r> 0 expr-mk-let ;

\ ---- An Environment: D := fun x => f x; E := mdata D; T a theorem, X an axiom;
\ L.{u} := Sort u.
: info ( decl -- cinfo ) dup 0 ctor-get swap obj-tag cinfo-new ;
: L-def ( -- decl )
  s" L" nm s" u" nm none list-cons s" u" param sort cval  s" u" param sort 1 box none 1 defn-val 1 decl ;
none s" D" A f x app fun 1 def info swap list-cons
s" E" A s" D" cst marked 1 def info swap list-cons
s" T" A a thm info swap list-cons   s" X" A 0 ax info swap list-cons
L-def info swap list-cons constant world
: look ( name -- cinfo | 0 ) world swap scan-env ;
: step ( e -- e' | 0 ) ['] look reduced1 ;
: steps-to? ( e e' -- flag ) swap step dup if same? else nip then ;
: ends-as? ( e e' -- flag )   \ after every step that there is
  swap begin dup step ?dup while nip repeat same? ;

lx-start
\ ---- Beta, a let, an mdata at the head, a definition: Lean's order, one at a time.
T{ x fun a app a steps-to?  f x app fun a app b app f a app b app steps-to? -> true true }T
T{ x fun marked a app x fun a app steps-to?  a marked a steps-to? -> true true }T
T{ f x app let-a f a app steps-to?  x fun let-a b app x fun b app steps-to? -> true true }T
T{ s" D" cst a app f x app fun a app steps-to?  s" E" cst s" D" cst marked steps-to? -> true true }T
T{ s" E" cst a app f a app ends-as?  y fun marked fun a app b app a ends-as? -> true true }T
\ The metadata of what is put in, and under the head, stays.
T{ f x marked app fun a app f a marked app steps-to?  x fun a marked app a marked steps-to? -> true true }T
\ A definition's universe levels.
: L1 ( -- e ) s" L" zero succ cst-u ;
T{ L1 zero succ sort steps-to? -> true }T
\ No step: a theorem, an axiom, an unknown constant, a variable, a type, a value.
T{ s" T" cst step s" X" cst a app step s" gone" cst step -> 0 0 0 }T
T{ s" h" fv a app step prop step A A all step x fun step s" S" nm 0 box a expr-mk-proj step -> 0 0 0 0 0 }T
\ A constant of the kind asked for.
T{ s" D" nm kind-defn ' look found-as 0<>  s" D" nm kind-thm ' look found-as  s" gone" nm kind-defn ' look found-as
   -> true 0 0 }T

\ ---- cheap_beta_reduce: a body without the variables, or one of them; else nothing.
: cheap? ( e e' -- flag ) swap cheaply same? ;
: stays? ( e -- flag ) dup cheaply = ;
T{ b fun a app b cheap?  f fun fun a app b app a app f a app cheap? -> true true }T
T{ x fun a app a cheap?  y fun fun f app b app f cheap?  x fun fun a app b app b cheap? -> true true true }T
T{ y fun fun f app b app a app f a app cheap?  x fun f app a app b app f a app b app cheap? -> true true }T
T{ f x app fun a app stays?  y fun fun a app stays? -> true true }T
T{ b fun marked a app stays?  b fun a app marked stays?  b fun marked fun a app b app b fun marked b app cheap?
   -> true true true }T
T{ a stays?  f a app stays?  b fun stays? -> true true true }T

\ ---- The first arguments of an application.
: fab ( -- e ) f a app b app ;
T{ fab 2 first-of fab same?  fab 1 first-of f a app same?  fab 0 first-of f same?  fab 3 first-of
   -> true true true 0 }T

\ ---- What a step made is let go with the build.
lx-free
: stepped ( -- )   \ (its own terms are kept by the build, which borrows them)
  lx-start  s" E" cst a app lx-keep begin dup step ?dup while nip repeat drop  L1 lx-keep step drop
  f fun fun a app b app a app lx-keep cheaply drop  lx-free ;
T{ ' stepped leaked-by -> 0 }T
cr .( src/bridge/reduce.fs: all tests passed) cr
bye
