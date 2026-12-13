\ Coercions where a type is not the one expected (batch 10, item 1b):
\ Lean's ensureHasType (Elab/Term/TermElabM.lean:1334-1340), isDefEq of
\ e's type and the expected type, else mkCoe (:1294-1322), and the search
\ for an instance of CoeT that mkCoe and binop%'s hasCoe (Elab/
\ Extra.lean:232-240) ask. Untrusted front end; LeanForth-specific. No
\ coercion is inserted (expandCoe is not ported: 131, plan FE4); the
\ search's answer none, which Lean turns into a type mismatch, is
\ answered as Lean's, rejected; its undef postpones the coercion as
\ Lean's does (batch 11), resumed with the pending instance problems.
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
\   Its undef (TermElabM.lean:1308-1311) is a postponed coercion: a new
\   synthetic opaque metavariable of the expected type, registered
\   pending with e and code (elab-pending.fs's lf-elab-coe-pend), is the
\   result in e's place. Some (expandCoe), another expected type and an
\   input without CoeT: 131, not supported yet; a failure of the search:
\   its own refusal. binop%'s applyCoe asks no
\   mkCoe here: a leaf of another type than the max type needs a coercion
\   analyze found, which elab-term.fs refuses there (131).
\   lf-elab-ensure ( e expected -- e outcome ) with
\   Lean's "Type mismatch" (an argument's is "Application type mismatch":
\   elab-app.fs's ensureArgType). expected -1: none, ok.
\ The resumption fills elab-pending.fs's hook lf-elab-coe-resume ( mvar e
\   -- filled? outcome ) (SyntheticMVars.lean:545-560), in the
\   metavariable's local context (withContext): when e's type is defeq to
\   the expected type at default transparency and e does not hold the
\   metavariable, it is assigned e (true); else mkCoe's search again, its
\   none or undef false (still pending), some 131. One still pending when
\   nothing may wait is reported there with its code (221, 222), as
\   Lean's reportStuckSyntheticMVar.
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
\ mkCoe's answer, ok for none (Lean's mismatch to come) and undef (the
\ coercion postponed); some is 131 (expandCoe not ported).
: co-answer ( answer -- answer outcome )
  dup lf-synth-some = if lfa-e-elab-coercion lf-elab-fail else outcome-ok then ;
: co-search ( e from to -- answer outcome )
  ['] co-of 3 co-asked ok-then? if co-answer else no-result then ;
\ An input without CoeT (a slice; Init's prelude has it) cannot search: 131.
: co-none ( e from to -- answer outcome )
  dup co-simple? lf-elab-meta ok-then? 0= if nip nip nip no-result exit then
  lf-coe-t? and if co-search exit then
  2drop drop lfa-e-elab-coercion lf-elab-fail no-result ;
\ mkCoe's undef (TermElabM.lean:1308-1311): a new synthetic opaque
\ metavariable of the expected type, pending as e's coercion with the
\ mismatch's code (elab-pending.fs's lf-elab-coe-pend), stands for e.
: co-postpone ( e expected code -- mvar outcome )
  swap mv-opaque lf-mvar-new lf-elab-meta ok-then? 0= if nip exit then
  dup 2swap lf-elab-coe-pend ok-or-none ;

\ ---- ensureHasType: the answer settled first (co-fit when isDefEq
\ holds, else mkCoe's none or undef), the mismatch's code applied once.
2 constant co-fit   \ beside synth.fs's lf-synth-some, -none and -undef
: co-typed ( e expected -- e expected type outcome ) over lf-infer lf-elab-meta ;
: co-fits ( e to from -- e to from flag outcome ) 2dup swap lf-elab-defeq lf-elab-meta ;
\ mkCoe of e from its type to the expected one: the search's answer.
: co-mk ( e to from -- e to answer outcome ) >r 2dup r> swap co-none ;
: co-fit? ( e to from flag -- e to answer outcome )
  if drop co-fit outcome-ok else co-mk then ;
\ A failure on the way leaves -1 in the answer's place.
: co-answer-of ( e to from -- e to answer outcome )
  co-fits ok-then? if co-fit? else nip no-result then ;
: co-settle ( e to -- e to answer outcome ) co-typed ['] co-answer-of ok-and ;
\ e as it is when it fit; none is the mismatch of code, undef the
\ coercion postponed, its metavariable in e's place.
: co-applied ( e to answer code -- e' outcome )
  swap dup co-fit = if 2drop drop outcome-ok exit then
  lf-synth-none = if nip lf-elab-fail else co-postpone then ;
\ A failure on the way stays, with e.
: co-verdict ( e to answer outcome code -- e' outcome )
  swap ok-then? if co-applied else nip nip then ;
: lf-elab-ensure-as ( e expected code -- e outcome )
  over 0< if 2drop outcome-ok exit then
  >r co-settle r> co-verdict ;
: lf-elab-ensure ( e expected -- e outcome ) lfa-e-elab-mismatch lf-elab-ensure-as ;

\ ---- The resumption of a postponed coercion (synthesizeSyntheticMVar's
\ .coe, SyntheticMVars.lean:545-560), in its metavariable's local
\ context: e's type defeq to the expected type at default transparency
\ assigns e, unless e holds the metavariable (occursCheck); else mkCoe's
\ search again, whose none and undef leave it pending (some: 131).
\ The resumption gave up: its work items dropped, not filled, the outcome
\ kept.
: co-unfilled ( mvar e to from outcome -- false outcome ) nip nip nip nip false swap ;
: co-again ( mvar e to from -- filled? outcome ) swap co-none nip nip false swap ;
: co-occurs? ( mvar e to from -- mvar e to from flag outcome )
  2over lf-mvar-occurs? lf-elab-meta ;
: co-assign ( mvar e to from -- filled? outcome )
  co-occurs? ok-then? 0= if co-unfilled exit then
  if co-again else 2drop lf-mvar-assign lf-elab-meta true swap then ;
: co-default-fits ( e to from -- e to from flag outcome )
  ['] co-fits lf-tr-default lf-meta-at ;
: co-retried ( mvar e to from -- filled? outcome )
  co-default-fits ok-then? 0= if co-unfilled exit then
  if co-assign else co-again then ;
\ The expected type, instantiated, and e's (-1 for each not found).
: co-types ( mvar e -- mvar e to from outcome )
  over lf-mvar-type-instantiated lf-elab-meta
  dup ok? if drop co-typed else no-result then ;
: co-resume ( mvar e -- filled? outcome )
  co-types dup ok? if drop co-retried else co-unfilled then ;
\ In ?c's local context (withContext); a term no live metavariable's
\ in the current one, where co-resume refuses it.
: co-resume-in ( mvar e -- filled? outcome )
  over ['] co-resume swap lf-mctx-view lf-with-mvar ;
' co-resume-in is lf-elab-coe-resume

base !   \ the BASE this file was loaded with
