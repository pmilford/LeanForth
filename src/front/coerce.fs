\ Coercions where a type is not the one expected (batch 10, item 1b;
\ batch 13): Lean's ensureHasType (Elab/Term/TermElabM.lean:1334-1340),
\ isDefEq of e's type and the expected type, else mkCoe (:1294-1322), the
\ search for an instance of CoeT that mkCoe and binop%'s hasCoe (Elab/
\ Extra.lean:232-240) ask, and expandCoe (Meta/Coe.lean:44-77), which
\ unfolds the instance found into the coerced term. Untrusted front end;
\ LeanForth-specific. The search's none, which Lean turns into a type
\ mismatch, is answered as Lean's, rejected; its undef postpones the
\ coercion as Lean's does (batch 11), resumed with the pending instance
\ problems; its some is expanded (batch 13) from elaboration data of
\ format 4.4, whose coe_decl tags name the declarations expandCoe
\ unfolds; older data has no tag: 131, not supported yet.
\
\ lf-coe-has ( from to -- flag outcome ): hasCoe from to, with CoeT in
\   the environment (else false at once, as Lean): in a new local x :
\   from, coerceSimple? x to (Meta/Coe.lean:78-90), the trySynthInstance
\   of CoeT.{u, v} from x to, u and v getLevel of from and to, made with
\   mkConst and mkAppN as Lean makes it (mkAppM would refuse the outer
\   metavariables; CoeT.{u, v} from, which holds no x, is made before the
\   local), its some expanded and checked: true for some, false for none
\   and undef. A failed search records its own code (elab-pending.fs's
\   lf-elab-synth-failed), any other failure on the way its outcome's.
\ expandCoe of @CoeT.coe.{u, v} from e to inst: under
\   withReducibleAndInstances, Meta.transform (transform.fs's
\   lf-meta-transform-all, instances visited too) whose pre unfolds a node
\   whose head constant has the coe_decl tag (unfoldDefinition?, whnf.fs's
\   lf-meta-unfold: a class field through its instance's field) and visits
\   its head beta again, any other node or one that does not unfold going
\   on to its parts (the names Lean records are module-use bookkeeping, not
\   ported); then coerceSimple?'s check, the result's type defeq to the
\   expected one, whose failure (Lean's "coerced expression has wrong
\   type") is 131 here, a cautious refusal.
\ lf-elab-ensure-as ( e expected code -- e' outcome ): ensureHasType, code
\   its type mismatch. When e's type from is not defeq to expected,
\   mkCoe: Lean's coerce? (Meta/Coe.lean:259-278) is the CoeT search of
\   e itself when expected's whnfR is neither a pi (no coerceToFunction?)
\   nor an application (isTypeApp? none, so no coerceMonadLift?), or is an
\   application when e's type's whnfR is no application (coerceMonadLift?'s
\   second isTypeApp? none: Nat to Option Nat, batch 14) or when the
\   expected type is a proposition (m α : Prop is no monad's); its some is
\   the expansion, e' in e's place; its none is Lean's type mismatch, code
\   (rejected). Its undef (TermElabM.lean:1308-1311) is a postponed
\   coercion: a new synthetic opaque metavariable of the expected type,
\   registered pending with e and code (elab-pending.fs's
\   lf-elab-coe-pend), is the result in e's place. Another expected type
\   and an input without CoeT: 131, not supported yet; a failure of the
\   search: its own refusal. Any failure leaves -1 in e''s place.
\   lf-elab-ensure ( e expected -- e' outcome ) with Lean's "Type
\   mismatch" (an argument's is "Application type mismatch": elab-app.fs's
\   ensureArgType). expected -1: none, ok. lf-elab-coe ( e expected -- e'
\   outcome ) is mkCoe alone (binop%'s applyCoe, Extra.lean:448-451, after
\   its own isDefEqGuarded), with "Type mismatch".
\ The resumption fills elab-pending.fs's hook lf-elab-coe-resume ( mvar e
\   -- filled? outcome ) (SyntheticMVars.lean:545-560), in the
\   metavariable's local context (withContext): when e's type is defeq to
\   the expected type at default transparency and e does not hold the
\   metavariable, it is assigned e (true); else mkCoe's search again: its
\   some, when the expansion does not hold the metavariable, assigned
\   (true); else false (still pending). One still pending when nothing may
\   wait is reported there with its code (221, 222), as Lean's
\   reportStuckSyntheticMVar.
\
\ Example (tests/front/elab.fs): a Nat where a proposition is expected,
\ in Init: e's type Nat, expected True, no coercion: 221, rejected; with
\ Init's 4.4 data `i n +` for i : Int and n : Nat is @HAdd.hAdd Int Int
\ Int (@instHAdd Int Int.instAdd) i (@Nat.cast Int instNatCastInt n).
\
\ No state. Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../core/terms.fs
require ../author/errors.fs
require ./meta-env.fs
require ./meta-spine.fs
require ./whnf.fs
require ./infer.fs
require ./fun-info.fs
require ./telescope.fs
require ./instantiate.fs
require ./transform.fs
require ./synth.fs
require ./meta-must.fs
require ./app-builder.fs
require ./elab-pending.fs

\ ---- expandCoe and coerceSimple?'s check (above).
: co-unported ( -- ) lfa-e-elab-coercion lf-elab-fail lf-must ;
: co-decl? ( e -- flag )
  lf-meta-app-head dup lf-term-const? 0= if drop false exit then
  lf-meta-const-decl lf-must lf-menv-coe-decl? lf-must ;
: co-unfolded ( e -- e' step )
  lf-meta-unfold lf-must 0= if lf-tf-continue exit then
  lf-meta-head-beta lf-must lf-tf-visit ;
: co-pre ( e -- e' step ) dup co-decl? if co-unfolded else lf-tf-continue then ;
: co-transform ( e -- e' ) ['] co-pre ['] lf-tf-post-none lf-meta-transform-all ;
: co-checked ( e' to -- e' ) over lf-infer! swap lf-defeq! 0= if co-unported then ;
\ The expansion of coe, @CoeT.coe from e to inst, to its type checked.
: co-expand ( coe -- e' )
  dup lf-meta-arg-2 swap ['] co-transform lf-tr-instances lf-meta-at
  swap co-checked ;

\ ---- The CoeT search.
: lf-coe-t? ( -- flag ) s" CoeT" lfa-intern lf-menv-find nip ok? ;
: co-named ( u v c-addr n -- c ) 2swap 2 lf-mk-const ;
: co-const ( u v -- c ) s" CoeT" co-named ;
\ CoeT.{u, v} from, the levels by app-builder.fs's abl-levels ( α β -- u
\ v ), as congrArg's.
: co-head ( from to -- to c' from )
  swap 2dup swap abl-levels co-const over lf-mk-app swap ;
\ @CoeT.coe.{u, v} from x to inst, of the problem P = @CoeT.{u, v} from x to.
: co-coe ( P inst -- coe )
  swap dup lf-meta-app-head lf-const-levels drop s" CoeT.coe" co-named
  swap lf-mk-app-args-of swap lf-mk-app ;
\ The search's some expanded (data older than 4.4: 131); none and undef
\ give P's x itself.
: co-some ( P inst code -- e' code )
  dup lf-synth-some <> if nip swap lf-meta-arg-2 swap exit then
  drop 4 elab-format-at? 0= if co-unported then co-coe co-expand lf-synth-some ;
: co-synth ( to c' x -- e' code outcome )
  lf-mk-app swap lf-mk-app dup lf-try-synth
  ok-then2? if co-some outcome-ok else nip no-result no-result then ;
: co-local ( from to -- e' code outcome )
  co-head s" x" lfa-intern lf-binder-default ['] co-synth lf-with-local-decl ;
: co-of ( e from to -- e' code outcome ) co-head drop rot co-synth ;
: co-searched ( e' code outcome -- e' code outcome )
  ok-then2? if outcome-ok else lf-elab-synth-failed no-result no-result then ;
\ The search xt of n inputs, guarded (meta-must.fs's lf-meta-catch).
: co-asked ( i*x xt n -- e' code outcome )
  3 lf-meta-catch ok-then? if co-searched else lf-elab-meta then ;
: co-has ( e' code outcome -- flag outcome )
  ok-then2? if nip lf-synth-some = outcome-ok else false swap then ;
: lf-coe-has ( from to -- flag outcome )
  lf-coe-t? if ['] co-local 2 co-asked co-has else 2drop false outcome-ok then ;

\ ---- mkCoe: coerce? is the CoeT search alone (above).
\ isTypeApp? (Meta/Coe.lean:128-132): t's whnfR an application.
: co-type-app? ( t -- flag outcome )
  lf-meta-whnf-r ok-then? if lf-meta-app? outcome-ok else false swap then ;
\ coerceMonadLift? of a type application to (:201-248): true when the CoeT
\ search alone is Lean's coerce?: from's whnfR no application (none at
\ once, :205), or else (the lift, not ported) to a proposition.
: co-unlifted? ( from to -- flag outcome )
  swap co-type-app? ok-then? 0= if nip false swap exit then
  if lf-meta-is-prop else drop true outcome-ok then ;
: co-simple? ( from to -- flag outcome )
  dup lf-meta-whnf-r ok-then? 0= if nip nip false swap exit then
  dup lf-term-pi? if 2drop drop false outcome-ok exit then
  lf-meta-app? if co-unlifted? else 2drop true outcome-ok then ;
\ mkCoe's answer and e' (some's expansion, else e itself).
: co-search ( e from to -- e' answer outcome ) ['] co-of 3 co-asked ;
\ An input without CoeT (a slice; Init's prelude has it) cannot search: 131.
: co-none ( e from to -- e' answer outcome )
  2dup co-simple? lf-elab-meta ok-then? 0= if nip nip nip no-result no-result exit then
  lf-coe-t? and if co-search exit then
  2drop drop lfa-e-elab-coercion lf-elab-fail no-result no-result ;
\ mkCoe's undef (TermElabM.lean:1308-1311): a new synthetic opaque
\ metavariable of the expected type, pending as e's coercion with the
\ mismatch's code (elab-pending.fs's lf-elab-coe-pend), stands for e.
: co-postpone ( expected e code -- mvar outcome )
  rot mv-opaque lf-mvar-new lf-elab-meta ok-then? 0= if nip nip no-result exit then
  dup 2swap lf-elab-coe-pend ok-or-none ;

\ ---- ensureHasType and mkCoe: the answer settled first (some with e
\ itself when isDefEq holds, else mkCoe's: some with its expansion, none
\ or undef), the mismatch's code applied once.
: co-typed ( e expected -- e expected type outcome ) over lf-infer lf-elab-meta ;
: co-fits ( e to from -- e to from flag outcome ) 2dup swap lf-elab-defeq lf-elab-meta ;
\ mkCoe of e from its type to the expected one: the search's answer.
: co-mk ( e to from -- to e' answer outcome ) >r tuck r> swap co-none ;
: co-fit? ( e to from flag -- to e' answer outcome )
  if drop swap lf-synth-some outcome-ok else co-mk then ;
\ A failure on the way leaves -1 in the answer's place.
: co-answer-of ( e to from -- to e' answer outcome )
  co-fits ok-then? if co-fit? else nip no-result then ;
: co-settle ( e to -- to e' answer outcome ) co-typed ['] co-answer-of ok-and ;
: co-coerce ( e to -- to e' answer outcome ) co-typed ['] co-mk ok-and ;
\ e' as it came when some; none is the mismatch of code, undef the
\ coercion postponed, its metavariable in e's place.
: co-applied ( to e' answer code -- e'' outcome )
  over lf-synth-some = if 2drop nip outcome-ok exit then
  swap lf-synth-none = if lf-elab-fail nip nip no-result else co-postpone then ;
\ xt's answer applied with code; a failure on the way stays, -1 in e''s
\ place.
: co-run ( e expected code xt -- e' outcome )
  swap >r execute ok-then? if r> co-applied else r> drop nip nip no-result then ;
: lf-elab-ensure-as ( e expected code -- e' outcome )
  over 0< if 2drop outcome-ok exit then ['] co-settle co-run ;
: lf-elab-ensure ( e expected -- e' outcome ) lfa-e-elab-mismatch lf-elab-ensure-as ;
: lf-elab-coe ( e expected -- e' outcome ) lfa-e-elab-mismatch ['] co-coerce co-run ;

\ ---- The resumption of a postponed coercion (synthesizeSyntheticMVar's
\ .coe, SyntheticMVars.lean:545-560), in its metavariable's local
\ context: e's type defeq to the expected type at default transparency
\ assigns e, unless e holds the metavariable (occursCheck); else mkCoe's
\ search again, whose some assigns its expansion under the same check and
\ whose none and undef leave it pending.
\ The resumption gave up: its work items dropped, not filled, the outcome
\ kept.
: co-unfilled ( mvar e to from outcome -- false outcome ) nip nip nip nip false swap ;
: co-fill ( mvar e' -- filled? outcome )
  2dup lf-mvar-occurs? lf-elab-meta ok-then? 0= if nip nip false swap exit then
  if 2drop false outcome-ok else lf-mvar-assign lf-elab-meta true swap then ;
: co-again ( mvar e to from -- filled? outcome )
  swap co-none ok-then2? 0= if nip false swap exit then
  lf-synth-some = if co-fill else 2drop false outcome-ok then ;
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
