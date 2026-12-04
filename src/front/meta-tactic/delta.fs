\ Delta expansion of one definition (plan row TB2, tactic batch 1; on
\ transform.fs since simp family slice 2, plan row 9.4.8z19): Lean
\ 4.35.0's deltaExpand and delta? (src/lean/Lean/Meta/Tactic/Delta.lean:
\ 13-26) over Core.transform (Lean/Meta/Transform.lean:44-72,
\ front/transform.fs's lf-transform).
\ Public word:
\   lf-delta-expand ( e name -- e' )  deltaExpand e (· == name): every
\       application f a1 .. an met, f the constant name with as many
\       universe arguments as its parameters, becomes f's value at those
\       universe arguments (instantiateValueLevelParams: unfold.fs's
\       lf-unfold-value) applied to a1 .. an with head beta (betaRev:
\       instantiate.fs's lf-meta-beta-rev), which is visited again
\       (TransformStep.visit: an argument that is itself name applied, put
\       in head position by the value, is expanded with all its arguments
\       there); f alone becomes its value; every other node is rebuilt
\       from its parts' images. Bound variables stay loose, as
\       Core.transform leaves them. A name that is no definition (an
\       inductive type, an axiom, an opaque one: no value, Lean's hasValue
\       false) leaves e as it is; a theorem, whose value Lean would put in,
\       is not supported yet (thrown unsupported: the runner's 93); an
\       unknown name is invalid (a fault: the tactic gives a constant).
\ Not ported (unsupported): head beta of an argument with loose bound
\ variables under a binder of f's value (instantiate.fs); and the zeta
\ step betaRev's useZeta takes when a let sits between f's lambdas with
\ arguments left over (instantiate.fs's head beta stops at the let: the
\ term would differ from Lean's, so it is refused).
\ Lean call list: delta? -> mdl-pre; matchConst -> lf-term-const? and
\ lf-const-name; levelParams.length == fLvls.length -> lf-meta-arity?
\ (meta-spine.fs); instantiateValueLevelParams -> lf-unfold-value
\ (unfold.fs); betaRev -> lf-meta-beta-rev (instantiate.fs);
\ Core.transform -> lf-transform.
\ Untrusted: only the kernel's check of the finished term decides.
\ State: the record mdl (the definition, one expansion at a time, as
\ transform.fs runs one transform at a time) and the slab mdl-args (an
\ application's arguments, last first), in the checker context (ADR
\ 0009). Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../../lib/lib.fs
require ../../lib/slab.fs
require ../../lib/context.fs
require ../../core/terms.fs
require ../../core/let-terms.fs
require ../../core/name-equal.fs
require ../../core/constant-term-boundary.fs
require ../transform.fs
require ../meta-env.fs
require ../meta-spine.fs
require ../instantiate.fs
require ../unfold.fs
require ../meta-must.fs

begin-structure /mdl
  field: mdl-name        \ the definition's name
  field: mdl-decl        \ and declaration
end-structure
/mdl context-record: mdl
1 cells context-slab: mdl-args

\ ---- delta?'s test: the constant name with as many universe arguments
\ as the definition's parameters, at an application's head or alone.
: mdl-named? ( const -- flag )
  dup lf-const-name mdl mdl-name @ lf-name-same?
  if mdl mdl-decl @ swap lf-meta-arity? else drop false then ;
: mdl-head? ( t -- flag )
  lf-meta-app-head dup lf-term-const? if mdl-named? else drop false then ;

\ ---- delta?'s term: the value applied to the arguments, head beta.
\ betaRev's useZeta: a let between the value's lambdas, with arguments
\ left for the lambdas after it, would be zeta-reduced: not ported.
: mdl-zeta ( e -- e outcome )
  dup lf-meta-app? if dup lf-meta-app-head lf-let? if outcome-unsupported exit then then
  outcome-ok ;
: mdl-value ( head -- value outcome ) mdl mdl-decl @ swap lf-unfold-value ;
: mdl-beta ( value -- e outcome ) mdl-args lf-meta-beta-rev ['] mdl-zeta ok-apply ;
: mdl-delta ( e -- e' )
  mdl-args lf-meta-spine ['] mdl-value ok-apply ['] mdl-beta ok-apply lf-must ;
\ deltaExpand's pre: delta?'s term visited again, else the parts.
: mdl-pre ( e -- e' step )
  dup mdl-head? if mdl-delta lf-tf-visit else lf-tf-continue then ;

\ ---- deltaExpand: a definition's applications expanded; another kind's
\ name leaves e (no value), a theorem's is not ported.
: mdl-kind ( name -- kind )
  dup mdl mdl-name ! lf-menv-find lf-must dup mdl mdl-decl ! lf-menv-kind ;
: mdl-theorem ( kind -- kind ) dup lf-kind-theorem = if lf-unported then ;
: mdl-run ( e -- e' ) ['] mdl-pre ['] lf-tf-post-none lf-transform ;
: lf-delta-expand ( e name -- e' )
  mdl-kind mdl-theorem lf-kind-definition = if mdl-run then ;
base !   \ the BASE this file was loaded with
