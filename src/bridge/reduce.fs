\ Head reduction of a Lean term, a step at a time, as Lean 4.35.0's kernel reduces one
\ whose head is a `fun` with an argument, a let, an mdata or a definition
\ (type_checker.cpp whnf_core and unfold_definition), with its names and metadata; and
\ cheap_beta_reduce (instantiate.cpp 211). Not reduced: a projection, a recursor, a
\ quotient's function, a let variable, a theorem. Untrusted: what is built is a term that
\ the kernel checks (inductive.fs), or a guess that is compared with the kernel's type
\ (guess.fs).
\
\ Words (private to the bridge; every term borrowed, a result kept by lx-keep):
\   head-reduced ( e look -- e' | 0 )  e after one step at its head, or 0: none is known.
\       look ( name -- cinfo | 0 ) finds a constant. Lean's order: beta before a
\       definition. A caller that repeats it counts the steps: a term that no kernel
\       accepted can go on for ever
\   cheap-beta ( e -- e' )  e, a term without loose bound variables; when it is a `fun`
\       applied whose body, under the binders that have an argument, uses none of them or
\       is one of them, that body or argument, applied to the other arguments
\   looked-by ( name kind look -- val | 0 )  the constant of that name, if of that kind
\   first-args ( e n -- e' | 0 )  e, an application, with its first n arguments alone
\   at-levels ( e val levels -- e' )  e with those levels for val's universe parameters
\
\ Example (a build of lctx.fs running, the Environment in kd):
\   type ['] find+ head-reduced ?dup if go-on else stuck then
\
\ State: none.

base @ decimal
require ./lctx.fs
require ./level.fs
require ./decl.fs

bridge-open
import: with-levels Lean.Expr.instantiateLevelParams ( e names levels -- e' )
import: head-beta Lean.Expr.headBeta ( e -- e' )
lf-bridge-private set-current
: looked-by ( name kind look -- val | 0 ) {: kind look :}
  look execute dup if dup cinfo-kind kind = if cinfo-val else drop 0 then then ;
: at-levels ( e val levels -- e' ) {: v ls :}
  v val-params counted ls counted with-levels lx-keep ;
: unfolded ( const look -- e | 0 ) {: c look :}
  c const-name kind-defn look looked-by dup if
    dup 1 ctor-get swap c const-levels at-levels then ;
: let-in ( let -- e ) dup let-body swap let-value expr-instantiate1 lx-keep ;
: head-step ( head look -- e | 0 ) {: h look :}
  h expr-kind case
    k-const of h look unfolded endof  k-let of h let-in endof
    k-mdata of h mdata-expr endof  0 swap endcase ;
: redex? ( e -- flag ) dup app? swap get-app-fn expr-kind k-lam = and ;
\ (Lean's headBeta is one pass, which may leave another redex.)
: head-reduced ( e look -- e' | 0 )
  over redex? if drop counted head-beta lx-keep exit then
  over get-app-fn swap head-step dup if re-head else nip then ;

\ ---- e as an application of the first n arguments; cheap_beta_reduce.
: first-args ( e n -- e' | 0 )
  over app-args# swap - dup 0< if 2drop 0 exit then 0 ?do app-fn loop ;
: under-funs ( f n -- body i ) {: n :}   \ under f's first n binders, or all i there are
  n 0 ?do dup expr-kind k-lam <> if i unloop exit then binding-body loop n ;
: spare-args ( f e i -- e' ) over app-args# swap - ap-last ;   \ f to e's from the i-th on
\ What a body under i binders gives: itself, the argument that it is, or 0.
: body-of ( e body i -- f | 0 ) {: e body i :}
  body has-loose-bvars? 0= if body exit then
  body expr-kind k-bvar = if e i body bvar-idx unbox - first-args app-arg else 0 then ;
: cheap-beta ( e -- e' )
  dup redex? 0= if exit then
  dup get-app-fn over app-args# under-funs {: e body i :}
  e body i body-of dup if e i spare-args else drop e then ;
bridge-close
base !
