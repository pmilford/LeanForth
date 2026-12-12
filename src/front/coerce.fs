\ Coercions where a type is not the one expected (batch 10, item 1b):
\ Lean's ensureHasType (Elab/Term/TermElabM.lean:1334-1340), isDefEq of
\ e's type and the expected type, else mkCoe (:1294-1322), and the search
\ for an instance of CoeT that mkCoe and binop%'s hasCoe (Elab/
\ Extra.lean:232-240) ask. Untrusted front end; LeanForth-specific. No
\ coercion is inserted (expandCoe is not ported: 131, plan FE4); the
\ search's answer none, which Lean turns into a type mismatch, is
\ answered as Lean's, rejected.
\
\ lf-coe-has ( from to -- code outcome ): hasCoe from to, with CoeT in
\   the environment (else lf-synth-none at once, as Lean): in a new local
\   x : from, trySynthInstance of CoeT.{u, v} from x to (Meta/
\   Coe.lean:78-90), u and v getLevel of from and to, made with mkConst
\   and mkAppN as Lean makes it (mkAppM would refuse the outer
\   metavariables; CoeT.{u, v} from, which holds no x, is made before the
\   local). Its answer, lf-synth-some, -none or -undef; a failed search
\   records its own code (elab-pending.fs's lf-elab-synth-failed), any
\   other failure on the way its outcome's.
\ lf-elab-ensure-as ( e expected code -- e outcome ): ensureHasType, code
\   its type mismatch. When e's type from is not defeq to expected,
\   mkCoe: Lean's coerce? (Meta/Coe.lean:259-278) is the CoeT search of
\   e itself when expected is a proposition (m α : Prop is no monad's, so
\   coerceMonadLift? gives none) whose whnfR is no pi (no
\   coerceToFunction?); its none is Lean's type mismatch, code (rejected).
\   Some (expandCoe), undef (a postponed coercion, .coe), another
\   expected type and an input without CoeT: 131, not supported yet; a
\   failure of the search: its own refusal. binop%'s applyCoe asks no
\   mkCoe here: a leaf of another type than the max type needs a coercion
\   analyze found, which elab-term.fs refuses there (131).
\   lf-elab-ensure ( e expected -- e outcome ) with
\   Lean's "Type mismatch" (an argument's is "Application type mismatch":
\   elab-app.fs's ensureArgType). expected -1: none, ok.
\
\ Example (tests/front/elab.fs): a Nat where a proposition is expected,
\ in Init: e's type Nat, expected True, no coercion: 221, rejected.
\
\ No state. Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../core/terms.fs
require ../author/errors.fs
require ./meta-env.fs
require ./whnf.fs
require ./infer.fs
require ./fun-info.fs
require ./telescope.fs
require ./synth.fs
require ./meta-must.fs
require ./app-builder.fs
require ./elab-pending.fs

\ ---- The CoeT search.
: lf-coe-t? ( -- flag ) s" CoeT" lfa-intern lf-menv-find nip ok? ;
: co-const ( u v -- c ) s" CoeT" 2swap 2 lf-mk-const ;
\ CoeT.{u, v} from, the levels by app-builder.fs's abl-levels ( α β -- u
\ v ), as congrArg's.
: co-head ( from to -- to c' from )
  swap 2dup swap abl-levels co-const over lf-mk-app swap ;
: co-synth ( to c' x -- inst code outcome ) lf-mk-app swap lf-mk-app lf-try-synth ;
: co-local ( from to -- inst code outcome )
  co-head s" x" lfa-intern lf-binder-default ['] co-synth lf-with-local-decl ;
: co-of ( e from to -- inst code outcome ) co-head drop rot co-synth ;
: co-searched ( inst code outcome -- code outcome )
  ok-then2? if nip outcome-ok else lf-elab-synth-failed no-result then ;
\ The search xt of n inputs, guarded (meta-must.fs's lf-meta-catch).
: co-asked ( i*x xt n -- code outcome )
  3 lf-meta-catch ok-then? if co-searched else nip nip lf-elab-meta no-result then ;
: lf-coe-has ( from to -- code outcome )
  lf-coe-t? if ['] co-local 2 co-asked else 2drop lf-synth-none outcome-ok then ;

\ ---- mkCoe.
: co-no-fun? ( to -- flag outcome )
  lf-meta-whnf-r ok-then? if lf-term-pi? 0= outcome-ok else false swap then ;
\ coerce? is the CoeT search alone: to a proposition, its whnfR no pi.
: co-simple? ( to -- flag outcome )
  dup lf-meta-is-prop ok-then? 0= if nip false swap exit then
  if co-no-fun? else drop false outcome-ok then ;
\ mkCoe's answer, ok for none (Lean's mismatch to come), else its failure.
: co-answer ( answer -- outcome )
  lf-synth-none = if outcome-ok else lfa-e-elab-coercion lf-elab-fail then ;
: co-search ( e from to -- outcome ) ['] co-of 3 co-asked ok-then? if co-answer then ;
\ An input without CoeT (a slice; Init's prelude has it) cannot search: 131.
: co-none ( e from to -- outcome )
  dup co-simple? lf-elab-meta ok-then? 0= if nip nip nip exit then
  lf-coe-t? and if co-search else 2drop drop lfa-e-elab-coercion lf-elab-fail then ;
\ None is the mismatch of code; a failure stays.
: co-mismatch ( outcome code -- outcome ) over ok? if nip lf-elab-fail else drop then ;

\ ---- ensureHasType.
: co-typed ( e expected -- e expected type outcome ) over lf-infer lf-elab-meta ;
: co-fits ( e to from -- e to from flag outcome ) 2dup swap lf-elab-defeq lf-elab-meta ;
\ e checked against expected: fits? true when its type is defeq; else
\ mkCoe's outcome (co-none's) or the failure on the way.
: co-checked ( e expected -- e outcome fits? )
  co-typed ok-then? 0= if nip false exit then
  co-fits ok-then? 0= if nip nip false exit then
  if 2drop outcome-ok true else swap 2>r dup 2r> co-none false then ;
\ The mismatch's code when e did not fit, else 0 (no code is 0).
: co-verdict ( outcome fits? code -- outcome ) swap 0= and ?dup if co-mismatch then ;
: lf-elab-ensure-as ( e expected code -- e outcome )
  over 0< if 2drop outcome-ok exit then >r co-checked r> co-verdict ;
: lf-elab-ensure ( e expected -- e outcome ) lfa-e-elab-mismatch lf-elab-ensure-as ;

base !   \ the BASE this file was loaded with
