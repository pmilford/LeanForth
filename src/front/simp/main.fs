\ Simp's main loop on a term and on a goal's target (plan row FE9, simp
\ slice SL1a-1 of docs/design/TACTIC_SIMP.md): Lean 4.35.0's simpImpl,
\ simpLoop, simpStep, congr, congrDefault and simpAppUsingCongr
\ (src/lean/Lean/Meta/Tactic/Simp/Main.lean:531-720, Types.lean:732-765)
\ with Lean's default methods (Rewrite.lean:536-547, below; the simprocs
\ through a hook), and simpTargetCore (Main.lean:781, Types.lean:1008).
\ - lf-simp ( e max -- e' h ): Simp.main of e with simp/theorems.fs's set
\   and maxSteps max (lf-simp-max-steps, Lean's default 100000), at
\   reducible transparency with the elaborator's flags (withSimpContext,
\   Types.lean:963). The result as simp/types.fs's.
\ - lf-simp-unfold ( e t -- e' h ): Simp.main of e with Meta.unfold's
\   context and methods (Meta/Tactic/Unfold.lean:14-29): Simp.neutralConfig
\   (meta-config.fs's lf-with-simp-neutral: beta, iota, zeta, proj, unfold?
\   off), letToHave (a let in e not supported yet), the set's congruence
\   lemmas; pre tryTheorem? of the theorem record t (rewrite.fs's
\   lf-simp-try-theorem?, withReducible), its result's matcher reduced
\   (whnf.fs's lf-reduce-matcher) and done, else continue; post done;
\   reduceStep a metavariable head and foldRawNatLit alone; dsimp the
\   identity (sm-dsimp). t must be in lf-simp-set-new's empty set.
\ - lf-simp-neutral-with ( e xt -- e' h ): Simp.main of e with the methods
\   of mkMethods #[] xt (Rewrite.lean:652; Main.lean:769, simp's call with
\   a discharger): Simp.neutralConfig with dsimp := false and letToHave
\   (SplitIf.lean:142-151, split's context; a let in e not supported
\   yet), the set's theorems and congruence lemmas, no simprocs, pre
\   rewritePre and post rewritePost (simpMatch is off: iota), dsimp the
\   identity (dsimpImpl's cfg.dsimp), reduceStep as Meta.unfold's, and
\   the discharger xt ( x type -- flag ) (lf-simp-discharger gives it,
\   simp/discharge.fs's hook calls it). Lean's wellBehavedDischarge false
\   opens a fresh cache at each binder: the results are the same, the
\   steps may differ (near maxSteps only).
\ - lf-goal-apply-simp-target ( goal target e' h -- goal' ):
\   applySimpResultToTarget (Main.lean:788): a proof replaces the target
\   (replaceTargetEq), a different term with none replaceTargetDefEq, else
\   goal itself.
\ - lf-simp-walking? ( -- flag ): whether a walk runs (lf-simp-nested's
\   condition; simp/discharge.fs refuses a discharge outside one).
\ - lf-with-simp-context ( i*x xt -- j*x ): withSimpContext (Types.lean:
\   963): xt with the elaborator's flags at reducible transparency.
\ - lf-simp-reduce ( e -- e' ): reduce (Main.lean:246-252), reduceStep
\   (below) until it gives its term back (dsimpReduce's, simp/dsimp.fs).
\ - lf-simp-steps ( -- n ): the steps the last lf-simp took (numSteps).
\ - lf-simp-lctx-init ( -- n ): the locals of the context the run began
\   in (Simp.Context.lctxInitIndices, Types.lean:117, set when the
\   context is made, :196): a binder visit's locals come after them
\   (simp/discharge.fs's dischargeUsingAssumption? passes those over).
\ - lf-with-simp-contextual ( i*x xt -- j*x ): xt's runs with +contextual
\   (Simp.Config.contextual, simp_all's ConfigCtx, Init/MetaTypes.lean:
\   421); lf-simp-contextual? ( -- flag ) whether it is on. Lean then adds
\   a binder's proof variable, and an arrow's premise, as a rule for the
\   body (withNewLemmas, simpArrow's implies_congr_ctx): not ported, so a
\   binder whose domain is a proposition and an arrow of two propositions
\   are unsupported. Every other binder visit gives Lean's result: Lean
\   opens a fresh cache there (withFreshCache) with the same rules, and
\   its discharger's dischargeUsingAssumption? may then use the binder's
\   variables, none of which is a proof. Lean may take more steps there,
\   so near maxSteps (100000) a run LeanForth ends Lean could stop.
\ - lf-simp-unfolding? ( -- flag ): whether the run is Meta.unfold's
\   (lf-simp-unfold), whose methods have no discharger (Methods.discharge?'s
\   default none, Types.lean:429).
\ - lf-simp-mode-off ( -- ): the last run's mode (lf-simp-unfold's,
\   lf-simp-neutral-with's) cleared, for a dsimp outside any run (simp/
\   dsimp.fs's lf-dsimp-main: dsimpGoal's default methods and config); a
\   run sets its own (sm-ready), so one that ended or threw leaves none.
\ - lf-simp-nested ( e -- e' h ): Simp.simp of e inside the walk running
\   (a simproc's or the discharger's nested simp, Lean's simp in SimpM):
\   its visits on the same frames, from the cells then in use (frame.fs's
\   frame-through), so they share the run's cache, steps, maximum and
\   depth, and leave the running visits' frames and activations as they
\   were. Outside a running walk invalid (a throw).
\ - lf-simp-preserved ( e -- e' h ): withPreservedCache (Types.lean:
\   373): lf-simp-nested, then the cache cut back to its entries before
\   (lib/memo.fs's memo-cut; a nested walk never writes over an entry it
\   finds, so the cut is exact); the steps stay spent.
\ - lf-goal-simp-target ( goal max -- goal' | 0 ): simpTargetCore in the
\   goal's context: a result True closes the goal with of_eq_true h
\   (mkOfEqTrue's shortcuts) or True.intro (0); a proof h replaces the
\   target (replaceTargetEq); a different term with none, replaceTargetDefEq;
\   else goal itself (the caller's "no progress").
\ The loop (simpLoop): the cache first, then the step check, numSteps >
\ maxSteps before the increment; pre (rewritePre); reduceStep; simpStep;
\ post (rewritePost); a changed result simplified again; each result
\ cached. The cache (lib/memo.fs) is keyed by the term's node, Lean's
\ ExprMap by structure: a hit here is one in Lean too, never the other
\ way (nodes are shared only with hash-consing on, which the authoring
\ words turn off, and keep binder names apart), so the results are
\ Lean's but LeanForth may take more steps: beyond maxSteps the answer is
\ unsupported, never Lean's error "`simp` failed: maximum number of steps
\ exceeded" (Main.lean:684), which it cannot tell apart.
\ reduceStep (Main.lean:213) instantiates a metavariable head and
\ beta-reduces a lambda head; reduces a projection node (reduceProj?)
\ and a structure's projection function (reduceProjFn?: unfolded, the
\ projection reduced, else none), a matcher's application (iota:
\ reduceRecMatcher?'s reduceMatcher?); folds a raw natural literal
\ (foldRawNatLit); what else it does is unsupported here, never skipped:
\ a let (zeta), a head that a recursor, a quotient's recursor or an
\ auxiliary recursor is (iota), a class projection the set unfolds or
\ whose structure argument is a constructor application, a lambda head
\ an annotation hides. Then
\ unfold? (189-206, autoUnfold off): a head the set unfolds (theorems.fs's
\ lf-simp-unfold?, isDeclToUnfold) and no projection function is
\ unfolded as unfoldDeclToUnfold? does: none for a partial application
\ of a definition without smart unfolding (#2042), none for an
\ irreducible one, else unfoldDefinition? with the head's transparency
\ ignored (whnf.fs's lf-meta-unfold-at at lf-tr-all), under
\ withSimpMetaConfig. Lean's methods (Rewrite.lean:536-546, mkMethods 652):
\ pre is rewritePre, simpMatch (a matcher's application reduceMatcher?
\ reduces visited again with no proof; unsupported where a matcher or
\ recursor head may still reduce), then the pre simprocs; post is rewritePost, then the
\ post simprocs; simpGround, simpArith and simpUsingDecide are off by
\ default (Simp.Config), so not asked. The simprocs are the hook
\ lf-simp-procs ( e post? -- e' h step ), simp/types.fs's Step, done,
\ visit or continue as simpLoop reads them (Main.lean:691-712);
\ simp/default-set.fs plugs it, none (continue) for simp only's set.
\ simpStep: an application by congr; a constant by reduce; a sort or
\ literal as it is; a metavariable instantiated; a free variable as it is
\ (a let one unsupported: reduceFVar's implementation-detail rule); a
\ lambda by simpLambda (funext); a pi by simpForall: an arrow by
\ simpArrow (implies_congr), a proposition's body under its variable
\ (forall_congr), no proposition dsimp'd (sm-dsimp below); a let,
\ projection or annotation unsupported. Without +contextual (simp only's
\ default) no binder adds a rule, so the cache is kept throughout.
\ congr: a head with @[congr] lemmas (simp-data.fs's simp-congr-lemmas)
\ or with a congruence kind other than fixed and eq (congr-thms.fs) is
\ unsupported (SL2); else simpAppUsingCongr: the head, then each argument
\ (getFunInfoNArgs): an instance one kept (mkCongrFun'), one with no
\ forward dependency simplified (mkCongr'), a dependent one simplified
\ when whnfD of its function's type is an arrow, else dsimp'd (mkCongrFun
\ of the dsimp'd argument). dsimp is simp/dsimp.fs's lf-dsimp, through the
\ hook lf-simp-dsimp (sm-dsimp below); a binder's domain is dsimp'd too
\ (lambdaTelescopeDSimp). isProof terms are not visited (simpImpl). Depth:
\ Lean's maxRecDepth counts from where the tactic runs, which LeanForth
\ does not know, so more than sm-depth-max visits in progress is
\ unsupported (never Lean's error).
\ Machine: visits on lib/frame.fs's frames (no host recursion), each
\ visit's results ( e h ) below them; a visit's own values in an
\ activation record of the slab sm-acts, the newest the visit running.
\ Throws as meta-must.fs's words do; a THROW resets the frames and the
\ activations. Untrusted: the kernel checks every proof at end NAME.
\ State: the frames sm-frames, the records sm (steps, maximum) and
\ sm-cache, the slabs sm-acts and sm-xs (the binder visits' variables);
\ one run at a time (lf-simp while a walk runs is unsupported; a nested
\ walk is lf-simp-nested's). The words that run a visit read the newest
\ activation (sa) and sm-xs by index, so a nested walk that grows them
\ moves nothing they hold. The binder visits' locals are dropped when the
\ walk ends, a throw included (lf-with-new-locals).
\ Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../../lib/lib.fs
require ../../lib/slab.fs
require ../../lib/memo.fs
require ../../lib/frame.fs
require ../../lib/context.fs
require ../../core/terms.fs
require ../meta-tactic/goal.fs
require ../congr-thms.fs
require ../telescope.fs
require ./types.fs
require ./theorems.fs
require ./rewrite.fs

100000 constant lf-simp-max-steps
384 constant sm-depth-max

begin-structure /sm
  field: sm-steps  field: sm-max
  field: sm-lctx0    \ the locals when the run began (lctxInitIndices)
  \ The run's mode, two cells side by side (lf-simp-mode-off erases both):
  field: sm-unfold   \ Meta.unfold's theorem record + 1 (lf-simp-unfold), else 0
  field: sm-dis      \ the run's own discharger (lf-simp-neutral-with), else 0
end-structure
/sm context-record: sm
/memo context-record: sm-cache
:noname ( -- ) sm-cache memo-free ; context-teardown
' frame-return context-frames: sm-frames   \ its visitor: frame-open never runs it
:noname ( -- ) sm-depth-max sm-frames frame-limit! ; context-setup
begin-structure /sa
  field: sa-e   \ the visit's term: simpLoop's e, or the application
  field: sa-h   \ a proof kept across a child's visit
  field: sa-n   \ the application's arguments
  field: sa-i   \ its next argument
  2 cells +field sa-r   \ the result so far ( e h ), a pair
  /lf-scope +field sa-scope   \ a binder visit's scope (mvars.fs) on sm-xs
end-structure
\ The scope's slab count (congr.fs's argument bases too).
: sa-xs ( sa -- addr ) sa-scope lf-scope-k ;
/sa context-slab: sm-acts
1 cells context-slab: sm-xs   \ the binder visits' free variables, oldest first
: sa ( -- addr ) sm-acts slab-last ;
: sm-push ( e -- ) 1 sm-acts slab-claim lf-must drop sa dup /sa erase sa-e ! ;
: sm-pop ( -- ) sm-acts slab-drop ;
: lf-simp-steps ( -- n ) sm sm-steps @ ;
: sm-unfolding? ( -- flag ) sm sm-unfold @ 0<> ;
synonym lf-simp-unfolding? sm-unfolding?   ( -- flag )
: lf-simp-discharger ( -- xt|0 ) sm sm-dis @ ;
\ Simp.neutralConfig's runs: Meta.unfold's and lf-simp-neutral-with's.
: sm-neutral? ( -- flag ) sm-unfolding? lf-simp-discharger 0<> or ;
: lf-simp-lctx-init ( -- n ) sm sm-lctx0 @ ;
\ Simp.Config.contextual, true in simp_all's ConfigCtx (Init/MetaTypes.lean:
\ 421): set for the runs of lf-with-simp-contextual's xt, false after.
1 cells context-record: sm-ctxl
: lf-simp-contextual? ( -- flag ) sm-ctxl @ ;
: lf-with-simp-contextual ( i*x xt -- j*x ) true sm-ctxl cell-with ;

\ ---- Visits: opened with their continuation (frame-open), refused as
\ the frames refuse (fuel, room) or with sm-depth-max in progress.
: sm-call ( x cont xt -- x frames xt ) sm-frames lf-frame-open ;
: sm-done ( e h -- e h frames 0 ) sm-frames 0 ;

\ ---- The cache and the steps (Main.lean:672-686).
: sm-cached ( e -- e' h true | e false )
  dup 0 sm-cache memo-at ?dup if nip 2@ true else false then ;
: sm-remember ( e' h e -- e' h ) >r 2dup r> 0 sm-cache memo-claim lf-must 2! ;
: sm-count ( -- ) sm sm-steps @ sm sm-max @ > if lf-unported then 1 sm sm-steps +! ;
: sm-act-e ( -- e ) sa sa-e @ ;
: sm-i ( -- i ) sa sa-i @ ;   : sm-n ( -- n ) sa sa-n @ ;
: sm-finish ( e' h -- e' h frames 0 ) sm-act-e sm-remember sm-pop sm-done ;

\ ---- isOfNatNatLit, isOfScientificLit, isCharLit (Main.lean:39-64);
\ isOfNatNatLit takes 3 or more arguments (a numeral of a function type
\ applied, :40).
: sm-raw? ( e -- flag ) lf-tag-lit lf-term-tag? ;
: sm-of-nat? ( e -- flag )
  dup lf-meta-head-args >r s" OfNat.ofNat" lf-meta-const-named? r@ 2 > and
  if 1 r> lf-meta-nth-arg sm-raw? else r> 2drop false then ;
: sm-char? ( e -- flag )
  dup 1 s" Char.ofNat" lf-meta-app-of? if lf-term-second@ sm-raw? else drop false then ;
: sm-scientific? ( e -- flag )
  dup 5 s" OfScientific.ofScientific" lf-meta-app-of? 0= if drop false exit then
  dup lf-term-second@ sm-raw? swap 2 5 lf-meta-nth-arg sm-raw? and ;
: sm-literal? ( e -- flag )
  dup sm-of-nat? if drop true exit then
  dup sm-char? if drop true exit then sm-scientific? ;

\ ---- reduceStep (Main.lean:213-244): the steps not ported refused.
: sm-head-decl ( e -- d true | false )
  lf-meta-head dup lf-term-const? if lf-const-name lf-menv-find? else drop false then ;
: sm-kind-iota? ( d -- flag )
  lf-menv-kind dup lf-kind-recursor = swap lf-kind-quotient = or ;
: sm-decl-iota? ( d -- flag )   \ reduceRecMatcher? may fire
  dup sm-kind-iota? if drop true exit then
  dup lf-menv-matcher? lf-must if drop true exit then lf-menv-aux-recursor? lf-must ;
: sm-iota-app? ( e -- flag )
  dup lf-term-app? 0= if drop false exit then
  sm-head-decl if sm-decl-iota? else false then ;
\ Argument i of e when e has more than i (getArg!'s bound).
: sm-arg? ( e i -- x true | false )
  2dup swap lf-meta-args# < if lf-meta-app-arg true else 2drop false then ;
\ projectCore? (WHNF.lean:537): r as a constructor (toCtorIfLit), its
\ argument numParams + i the field when it has that many.
: sm-ctor? ( e -- d true | false )
  sm-head-decl 0= if false exit then
  dup lf-menv-kind lf-kind-constructor = dup 0= if nip then ;
: sm-field ( r i -- x true | false )
  over sm-ctor? 0= if 2drop false exit then lf-menv-ctor-params lf-must + sm-arg? ;
\ reduceProj? (WHNF.lean:551): the structure's whnf projected.
: sm-proj-node ( p -- x true | false )
  dup lf-proj-struct lf-meta-whnf lf-must lf-meta-ctor-if-lit lf-must
  swap lf-proj-leaf lf-proj-idx sm-field ;
\ reduceProjFn? (Main.lean:76-138): a structure's projection function
\ unfolded (unfoldDefinition?) and the projection at the result's head
\ reduced (reduceProjCont?: the result's arguments put back), else none.
\ A class's projection: unfolded at instances transparency when the set
\ names it, and unfolded when its argument numParams (the projection's
\ parameters, meta-env.fs's lf-menv-proj-params) is a constructor application
\ (isConstructorApp; a raw literal is one, litToCtor): neither ported
\ (unsupported, for any constructor application: a superset); else none.
\ reduceProjCont?'s mkAppN f r.getAppArgs is app-builder.fs's
\ lf-mk-app-args-of.
: sm-proj-cont ( r -- e' true | false )
  dup lf-meta-head dup lf-proj? 0= if 2drop false exit then
  sm-proj-node if swap lf-mk-app-args-of true else drop false then ;
\ unfoldDefinition?'s none gives e back, whose head is no projection node.
: sm-struct-proj ( e -- e' true | false ) lf-meta-unfold lf-must drop sm-proj-cont ;
\ The projection's numParams: its record is there, proj-class? found it.
: sm-major ( e d -- x true | false )
  lf-menv-proj-params 0= outcome-unsupported and lf-must sm-arg? ;
: sm-ctor-like? ( x -- flag )   \ isConstructorApp: a raw literal is one
  dup sm-raw? if drop true else sm-ctor? dup if nip then then ;
: sm-class-proj ( e d -- false )
  dup lf-simp-unfold? if lf-unported then
  sm-major if sm-ctor-like? if lf-unported then then false ;
: sm-proj-fn ( e -- e' true | false )
  dup sm-head-decl 0= if drop false exit then
  dup lf-menv-proj-fn? lf-must 0= if 2drop false exit then
  dup lf-menv-proj-class? lf-must if sm-class-proj else drop sm-struct-proj then ;
\ iota: reduceRecMatcher? (WHNF.lean:957) of e, its metadata consumed: a
\ matcher's application by reduceMatcher? (whnf.fs's lf-reduce-matcher);
\ a recursor's, a quotient's or an auxiliary recursor's (reduceRec,
\ reduceQuotRec, deltaBetaDefinition) not ported. None gives e back.
: sm-matcher-of? ( e -- flag ) sm-head-decl if lf-menv-matcher? lf-must else false then ;
: sm-iota-of ( e e' -- e'' flag )
  dup sm-matcher-of? 0= if lf-unported then lf-reduce-matcher lf-must
  if nip true else drop false then ;
: sm-iota ( e -- e' flag )
  dup lf-meta-consume-annotations dup sm-iota-app? if sm-iota-of else drop false then ;
\ proj (reduceProj?, then reduceProjFn?), then iota, under
\ withSimpMetaConfig (reduceStep's, 218).
: sm-proj-step ( e -- e' true | false )   \ reduceProj?, then reduceProjFn?
  dup lf-proj? if sm-proj-node else sm-proj-fn then ;
: sm-meta-step ( e -- e' flag ) dup sm-proj-step if nip true else sm-iota then ;
\ beta of a lambda an annotation hides (isHeadBetaTargetFn) and zeta
\ (expandLet, consumeUnusedLet): not ported.
lf-tag-let lf-tag-let-nondep 2 lf-tags constant sm-let-tags
: sm-hidden-lam? ( h -- flag )
  dup lf-annot? if lf-annot-strip lf-term-lam? else drop false then ;
: sm-beta-check ( e -- e )
  dup lf-term-app? if dup lf-meta-head sm-hidden-lam? if lf-unported then then ;
: sm-zeta-check ( e -- e ) dup lf-term-tag@ sm-let-tags lf-tag-in? if lf-unported then ;
\ foldRawNatLit (Main.lean:46): a raw natural literal made OfNat.ofNat
\ Nat n (instOfNatNat n), mkNatLit, unless the set unfolds OfNat.ofNat
\ (#788; isDeclToUnfold by name: sm-unfold? of the constant c).
: sm-unfold? ( c -- flag ) lf-const-name lf-menv-find lf-must lf-simp-unfold? ;
: sm-ofnat-unfolds? ( -- flag ) s" OfNat.ofNat" lf-mk-const0 sm-unfold? ;
: sm-fold-lit ( e -- e' )
  dup sm-raw? 0= if exit then sm-ofnat-unfolds? if exit then lf-meta-nat-of-lit! ;
\ unfold? (Main.lean:189-206; autoUnfold off): a head the set unfolds
\ (simp/theorems.fs's lf-simp-unfold?: simp [f]'s names, the default
\ set's simp_unfold records) that is no projection function (unfold?'s
\ none for one, 197; reduceProjFn? came first):
\ unfoldDeclToUnfold? (172-187): when f has no smart unfolding, none for
\ a partial application (f's value's head lambdas more than e's
\ arguments, #2042); then unfoldDefinitionAny? (70): none for an
\ irreducible f, else unfoldDefinition? with f's transparency ignored
\ (lf-meta-unfold-at at lf-tr-all), under withSimpMetaConfig.
: sm-arity-ok? ( e d -- flag )   \ #2042
  dup lf-menv-smart? lf-must if 2drop true exit then
  lf-menv-value 0= if drop false exit then lf-head-lambdas swap lf-meta-args# > 0= ;
: sm-irreducible? ( d -- flag ) lf-menv-status lf-must elab-irreducible = ;
: sm-any ( e -- e' flag outcome ) lf-tr-all lf-meta-unfold-at ;
: sm-unfold-any ( e -- e' ) ['] sm-any lf-with-simp-meta lf-must drop ;
: sm-unfold-decl ( e d -- e' )
  2dup sm-arity-ok? 0= if drop exit then sm-irreducible? if exit then sm-unfold-any ;
: sm-unfold-step ( e -- e' )   \ none for a projection function (197)
  dup sm-head-decl 0= if exit then
  dup lf-menv-proj-fn? lf-must if drop exit then
  dup lf-simp-unfold? if sm-unfold-decl else drop then ;
: sm-unfold-or-fold ( e -- e' )
  dup sm-unfold-step 2dup = if drop sm-fold-lit else nip then ;
\ Simp.neutralConfig (Meta.unfold's run): beta, proj, iota and zeta off,
\ and its set names nothing to unfold, so only foldRawNatLit is left.
\ Past beta: proj and iota, else zeta, unfold? and foldRawNatLit.
: sm-step-rest ( e -- e' )
  sm-beta-check ['] sm-meta-step lf-with-simp-meta if exit then
  sm-zeta-check sm-unfold-or-fold ;
: sm-reduce-step ( e -- e' )
  dup lf-meta-head dup lf-mvar? if drop lf-instantiate! exit then
  sm-neutral? if drop sm-fold-lit exit then
  lf-term-lam? if lf-meta-head-beta lf-must exit then sm-step-rest ;
\ reduce (Main.lean:246): reduceStep until it gives its term back (==);
\ more than sm-depth-max steps unsupported (Lean's maxRecDepth error,
\ whose start LeanForth does not know).
: sm-reduce ( e -- e' )
  sm-depth-max 0 do dup sm-reduce-step tuck lf-eqv! if unloop exit then loop lf-unported ;
synonym lf-simp-reduce sm-reduce   ( e -- e' )

\ ---- The set's simprocs: lf-simp-procs ( e post? -- e' h step ), Lean's
\ userPreSimprocs and userPostSimprocs (Simproc.lean:325-331), and
\ lf-simp-dprocs ( e post? -- e' step ), userPreDSimprocs and
\ userPostDSimprocs (dsimprocArrayCore, 304: the dsimprocs alone, its
\ step a DStep in simp/types.fs's numbers, no proof); plugged by
\ simp/default-set.fs, none for a set without simprocs (simp only):
\ continue none.
: lf-simp-no-procs ( e post? -- e h step ) drop lf-simp-pass ;
: lf-simp-no-dprocs ( e post? -- e step ) drop lf-simp-continue ;
defer lf-simp-procs ( e post? -- e' h step )   ' lf-simp-no-procs is lf-simp-procs
defer lf-simp-dprocs ( e post? -- e' step )   ' lf-simp-no-dprocs is lf-simp-dprocs

\ ---- dsimp (dsimpImpl, Main.lean:517): simp/dsimp.fs's lf-dsimp through
\ the hook lf-simp-dsimp (simp/goal.fs loads it; unsupported before). In
\ Meta.unfold's run the term itself: its methods' dpre continues and its
\ dpost is .done (Types.lean:427-428), so no step of dsimp changes a node.
defer lf-simp-dsimp ( e -- e' )   ' lf-unported is lf-simp-dsimp
: sm-dsimp ( a -- a' ) sm-neutral? if exit then lf-simp-dsimp ;

\ ---- simpAppUsingCongr (Types.lean:732): the head, then each argument.
0 constant sm-way-simp   1 constant sm-way-inst   2 constant sm-way-dsimp
: sm-prefix ( -- p ) sm-act-e sm-n sm-i - 1- lf-term-fns ;
: sm-arg ( -- a ) sm-prefix lf-term-second@ ;
: sm-fr! ( e h -- ) sa sa-r 2! ;
: sm-fr@ ( -- e h ) sa sa-r 2@ ;
: sm-next ( e h -- ) sm-fr! 1 sa sa-i +! ;
: sm-arrow? ( -- flag ) sm-prefix lf-term-first@ lf-infer! lf-whnf-d! lf-arrow? ;
: sm-dep-way ( -- way ) sm-arrow? 0= sm-way-dsimp and ;   \ sm-way-simp is 0
: sm-info ( -- m ) sm-act-e lf-meta-head sm-n lf-meta-fun-deps lf-must ;
: sm-way ( -- way )
  sm-info sm-i > 0= if sm-dep-way exit then
  sm-i lf-param-instance? lf-must if sm-way-inst exit then
  sm-i lf-param-fwd-deps? if sm-dep-way else sm-way-simp then ;
: sm-fun-only ( a -- ) >r sm-prefix sm-fr@ r> lf-simp-congr-fun sm-next ;
: sm-more? ( -- flag ) sm-i sm-n < ;
defer sm-simp-arg ( a -- a frames xt )
: sm-kept ( way -- ) sm-arg swap sm-way-dsimp = if sm-dsimp then sm-fun-only ;
: sm-app-args ( -- ... frames next )
  begin sm-more? while sm-way dup sm-way-simp = if drop sm-arg sm-simp-arg exit then
  sm-kept repeat sm-fr@ sm-pop sm-done ;
: sm-app-simped ( ae ah frames -- ... )
  drop 2>r sm-prefix sm-fr@ 2r> lf-simp-congr sm-next sm-app-args ;
: sm-app-head ( fe fh frames -- ... ) drop sm-fr! sm-app-args ;

\ ---- The visits: simpImpl, simpLoop, simpStep.
defer sm-simp-call ( e cont -- e frames xt )
: sm-app-open ( e -- ... )
  dup sm-push dup lf-meta-args# sa sa-n ! lf-meta-head ['] sm-app-head sm-simp-call ;
\ congr (Main.lean:637): simp/congr.fs's (simp/goal.fs loads it), else
\ unsupported.
defer sm-congr ( e -- ... )
' lf-unported is sm-congr
: sm-app ( e -- ... ) dup sm-literal? if lf-simp-none sm-done exit then sm-congr ;
lf-tag-sort lf-tag-symbolic-sort lf-tag-lit lf-tag-str 4 lf-tags constant sm-plain-tags
: sm-fvar ( e -- e ) dup lf-fvar-let? if lf-unported then ;
: sm-leaf-of ( e tag -- e' )
  case lf-tag-constant of sm-reduce-step endof   lf-tag-mvar of lf-instantiate! endof
    lf-tag-fvar of sm-fvar endof   dup sm-plain-tags lf-tag-in? 0= if lf-unported then
  endcase ;
: sm-leaf ( e -- e h ) dup lf-term-tag@ sm-leaf-of lf-simp-none ;

\ ---- Binders (Main.lean:257-412): simpLambda, simpForall, simpArrow
\ without +contextual, where withNewLemmas runs its body as it is (simp
\ only's discharger is well behaved, Rewrite.lean:662). A binder visit
\ opens its variables on the view (lf-binder-local), keeps the view and
\ the term mark of its entry in its activation and puts them back when
\ it returns; a throw leaves them to lf-simp's lf-with-new-locals.
: sm-scope ( -- ) sa sa-scope sm-xs lf-scope-enter ;
: sm-unscope ( -- ) sa sa-scope lf-scope-leave ;
: sm-xs-n ( -- addr n ) sa sa-scope lf-scope-xs ;
\ withLocalDecl: a local of type dom on sm-xs, pi's body opened with it.
: sm-local ( pi dom -- body )
  over swap lf-binder-local dup sm-xs slab-push lf-must lf-meta-open lf-must ;
\ withNewLemmas under +contextual (268): a variable that is a proof (its
\ domain a proposition) would be a rule for the body: not ported yet.
: sm-proof-binder? ( dom -- flag )
  lf-simp-contextual? if lf-is-prop! else drop false then ;
: sm-bind ( pi -- body )   \ the domain dsimp'd
  dup lf-term-first@ sm-dsimp dup sm-proof-binder? if lf-unported then sm-local ;
: sm-binder-done ( e' h -- e' h frames 0 ) sm-unscope sm-pop sm-done ;
\ mkAppM c (fun x => h): funext, forall_congr.
: sm-under ( h addr c-addr u -- h' ) 2>r 1 lf-mk-lambda-fvars 2r> rot 1 lf-mk-app-m ;
\ simpLambda: lambdaTelescopeDSimp, the body, Result.addLambdas
\ (Types.lean:942: funext per variable, the newest first; a lambda opens
\ one at least).
: sm-funexts ( h -- h' )
  sa sa-xs @ sm-xs slab-count 1- do i sm-xs slab-at s" funext" sm-under -1 +loop ;
: sm-lam-done ( e' h frames -- ... )
  drop dup lf-simp-none? 0= if sm-funexts then
  swap sm-xs-n lf-mk-lambda-fvars swap sm-binder-done ;
: sm-lam ( e -- ... )
  dup sm-push sm-scope begin dup lf-term-lam? while sm-bind repeat
  ['] sm-lam-done sm-simp-call ;
\ simpForall's body under x (Main.lean:403), mkForallCongr. A domain
\ that is a proposition is simplified first (377); its proof would take
\ forall_prop_domain_congr, not ported (unsupported).
: sm-forall-done ( e' h frames -- ... )
  drop swap sm-xs-n lf-mk-forall-fvars swap
  dup lf-simp-none? 0= if sm-xs-n drop s" forall_congr" sm-under then sm-binder-done ;
: sm-forall-open ( e -- ... )
  dup sm-push sm-scope sm-bind ['] sm-forall-done sm-simp-call ;
: sm-domain ( e cont -- ... ) >r dup sm-push lf-term-first@ r> sm-simp-call ;
: sm-dom-done ( d' h frames -- ... )
  drop lf-simp-none? 0= if lf-unported then drop sm-act-e sm-pop sm-forall-open ;
: sm-prop-dom ( e -- ... ) ['] sm-dom-done sm-domain ;
\ simpArrow (333, 363): both sides, then mkImpCongr (Types.lean:616): the
\ pi updated (its binder kept), implies_congr when a side has a proof.
: sm-imp-e ( q' -- e' ) sm-fr@ drop swap sm-act-e lf-meta-rebuilt lf-must ;
: sm-imp-h ( q' hq -- h )
  lf-simp-proof >r s" implies_congr" sm-fr@ lf-simp-proof r> 2 lf-mk-app-m ;
: sm-imp-none? ( hq -- flag ) lf-simp-none? sm-fr@ nip lf-simp-none? and ;
: sm-arrow-done ( q' hq frames -- ... )
  drop over sm-imp-e -rot dup sm-imp-none? if 2drop lf-simp-none else sm-imp-h then
  sm-pop sm-done ;
: sm-arrow-dom ( p' hp frames -- ... )
  drop sm-fr! sm-act-e lf-term-second@ ['] sm-arrow-done sm-simp-call ;
\ Under +contextual an arrow of two propositions is simplified with its
\ premise a rule (339-357: implies_congr_ctx): not ported yet.
: sm-props? ( e -- flag )
  dup lf-term-first@ lf-is-prop! if lf-term-second@ lf-is-prop! else drop false then ;
: sm-ctx-arrow? ( e -- flag ) lf-simp-contextual? if sm-props? else drop false then ;
: sm-arrow ( e -- ... ) dup sm-ctx-arrow? if lf-unported then ['] sm-arrow-dom sm-domain ;
: sm-pi ( e -- ... )   \ simpForall; no proposition: dsimp e
  dup lf-arrow? if sm-arrow exit then
  dup lf-is-prop! 0= if sm-dsimp lf-simp-none sm-done exit then
  dup lf-term-first@ lf-is-prop! if sm-prop-dom exit then sm-forall-open ;
: sm-step ( e frames -- ... )
  drop dup lf-term-app? if sm-app exit then
  dup lf-term-lam? if sm-lam exit then
  dup lf-term-pi? if sm-pi exit then sm-leaf sm-done ;
defer sm-loop-call ( e cont -- e frames xt )
: sm-joined-h ( e2 h2 frames -- e h ) drop sa sa-h @ -rot lf-simp-trans ;
: sm-trans-cache ( e2 h2 frames -- ... ) sm-joined-h sm-finish ;
: sm-again ( e h -- ... ) sa sa-h ! ['] sm-trans-cache sm-loop-call ;
: sm-post-continue ( e3 h3 -- ... )
  over sm-act-e lf-eqv! if sm-finish else sm-again then ;
: sm-joined ( e2 h2 e3 h3 -- e3 h ) 2>r nip 2r> lf-simp-trans ;
\ visitPost (Main.lean:703): a done step cached as it is, any other
\ simplified again when it changed (visitPostContinue).
: sm-post-stepped ( e2 h2 e3 h3 step -- ... )
  lf-simp-done = if sm-joined sm-finish else sm-joined sm-post-continue then ;
\ postDefault (Rewrite.lean:542): rewritePost, then the post simprocs.
: sm-post ( e2 h2 -- ... )
  sm-unfolding? if sm-finish exit then
  over lf-simp-post false lf-simp-rewrite? if sm-joined sm-post-continue exit then
  over true lf-simp-procs sm-post-stepped ;
: sm-stepped ( e2 h2 frames -- ... ) sm-joined-h sm-post ;
: sm-step-call ( e -- e frames xt ) ['] sm-stepped ['] sm-step sm-call ;
: sm-pre-continue ( e1 h1 -- ... )
  sa sa-h ! dup sm-reduce-step 2dup lf-eqv!
  if drop sm-step-call else nip ['] sm-trans-cache sm-loop-call then ;
: sm-pre ( e -- e1 h1 true | e false )
  dup lf-simp-pre false lf-simp-rewrite? if rot drop true else false then ;
\ simpMatch (Rewrite.lean:376-387): a matcher's application that
\ reduceRecMatcher? reduces (reduceMatcher?, whnf.fs's lf-reduce-matcher,
\ under withSimpMetaConfig) is visited again, with no proof; any other
\ application whose head reduceRecMatcher? or a matcher's equations may
\ reduce is unsupported (simpMatchDiscrs?, simpMatchCore and the
\ recursors are not ported), before a pre simproc runs.
: sm-matcher-app? ( e -- flag ) dup lf-term-app? if sm-matcher-of? else drop false then ;
: sm-match? ( e -- e' true | e false )
  dup sm-matcher-app? 0= if false exit then
  ['] lf-reduce-matcher lf-with-simp-meta lf-must ;
: sm-match-check ( e -- e ) dup sm-iota-app? if lf-unported then ;
\ The pre simprocs' step (simpLoop, Main.lean:691): done cached as it is,
\ visit simplified again, continue on to reduceStep.
: sm-pre-stepped ( e1 h1 step -- ... )
  dup lf-simp-done = if drop sm-finish exit then
  lf-simp-visit = if sm-again else sm-pre-continue then ;
\ preDefault (Rewrite.lean:536): rewritePre, simpMatch, the pre simprocs.
\ Meta.unfold's pre (Meta/Tactic/Unfold.lean:21-29): tryTheorem? of its
\ theorem, the result's matcher reduced (reduceMatcher?), done; else
\ continue.
: sm-uf-reduced ( e' h -- e'' h ) >r lf-reduce-matcher lf-must drop r> ;
: sm-uf-pre ( e -- e' h true | e false )
  dup sm sm-unfold @ 1- lf-simp-try-theorem? 0= if false exit then
  rot drop sm-uf-reduced true ;
: sm-uf-loop ( e -- ... ) sm-uf-pre if sm-finish else lf-simp-none sm-pre-continue then ;
: sm-pre-procs ( e -- ... ) false lf-simp-procs sm-pre-stepped ;
: sm-pre-match ( e -- ... )
  sm-neutral? if sm-pre-procs exit then
  sm-match? if lf-simp-none sm-again exit then sm-match-check sm-pre-procs ;
: sm-loop ( e frames -- ... )
  drop sm-cached if sm-done exit then sm-count dup sm-push
  sm-unfolding? if sm-uf-loop exit then sm-pre if sm-again else sm-pre-match then ;
:noname ( e cont -- e frames xt ) ['] sm-loop sm-call ; is sm-loop-call
: sm-simp ( e frames -- ... )
  drop dup lf-is-proof! if lf-simp-none sm-done exit then ['] frame-return sm-loop-call ;
:noname ( e cont -- e frames xt ) ['] sm-simp sm-call ; is sm-simp-call
:noname ( a -- a frames xt ) ['] sm-app-simped sm-simp-call ; is sm-simp-arg

\ ---- Simp.main: the run.
\ The records a part loaded later keeps during a walk (congr.fs's lemma
\ attempts), emptied with the walk's own after a throw (sm-forget; a
\ walk that returns has popped them).
defer lf-simp-parts-reset ( -- )
' noop is lf-simp-parts-reset
: sm-cache-ready ( -- )
  1 2 sm-cache memo-ready lf-must ;
: lf-simp-mode-off ( -- ) sm sm-unfold 2 cells erase ;
: sm-counts ( max -- ) lf-simp-mode-off sm sm-max ! 0 sm sm-steps ! ;
: sm-ready ( max -- )
  sm-frames frame-busy? if lf-unported then
  sm-counts lf-mctx-view lf-view-count sm sm-lctx0 !
  sm-acts slab-clear sm-xs slab-clear sm-cache-ready
  lf-simp-rewrite-reset sm-frames frame-reset max-n sm-frames frame-budget drop ;
: sm-root ( e frames cont -- e frames xt ) nip sm-simp-call ;
: sm-walk ( e -- e' h ) sm-frames ['] sm-root frame-through drop ;
: lf-simp-walking? ( -- flag ) sm-frames frame-busy? ;
: lf-simp-nested ( e -- e' h )
  lf-simp-walking? 0= if outcome-invalid lf-must then sm-walk ;
: lf-simp-preserved ( e -- e' h )
  sm-cache memo-count >r lf-simp-nested r> sm-cache memo-cut ;
: sm-scoped ( e -- e' h true ) ['] sm-walk lf-with-new-locals true ;
\ A throw rolls back to the mark before the walk: the metavariable depths
\ its congruence lemmas opened (simp/congr.fs) close with it.
: sm-marked ( e -- e' h ) ['] sm-scoped lf-commit-when drop ;
: sm-forget ( -- )
  sm-frames frame-reset sm-acts slab-clear lf-simp-rewrite-reset lf-simp-parts-reset ;
: sm-guarded ( e -- e' h ) ['] sm-marked catch ?dup if sm-forget throw then ;
\ withSimpContext (Types.lean:963): the elaborator's flags, reducible.
: lf-with-simp-context ( i*x xt -- j*x )
  lf-defeq-flags lf-defeq-elab or lf-tr-reducible lf-meta-with ;
: sm-main ( e -- e' h ) ['] sm-guarded lf-with-simp-context ;
: lf-simp ( e max -- e' h ) sm-ready sm-main ;
\ Meta.unfold: letToHave (a let in e: not supported yet), then the run
\ with Simp.neutralConfig.
: sm-let-node? ( node -- flag ) lf-term-tag@ lf-tag-let = ;
: sm-no-let ( e -- e ) ['] sm-let-node? lf-unported-holding ;
: sm-unfold-main ( e -- e' h ) ['] sm-main lf-with-simp-neutral ;
: lf-simp-unfold ( e t -- e' h )
  swap sm-no-let swap lf-simp-max-steps sm-ready 1+ sm sm-unfold ! sm-unfold-main ;
: lf-simp-neutral-with ( e xt -- e' h )
  swap sm-no-let swap lf-simp-max-steps sm-ready sm sm-dis ! sm-unfold-main ;

\ ---- simpTargetCore (Main.lean:781) and applySimpResultToTarget.
: sm-close ( goal h -- 0 )
  dup lf-simp-none? if drop s" True.intro" lf-mk-const0 else lf-mk-of-eq-true then
  lf-mvar-assign lf-must 0 ;
: lf-goal-apply-simp-target ( goal target e' h -- goal' )
  dup lf-simp-none? 0= if rot drop lf-goal-replace-target-eq exit then
  drop tuck lf-eqv! if drop else lf-goal-replace-target-defeq then ;
: sm-target-done ( goal target e' h -- goal' | 0 )
  over lf-meta-true? if nip nip sm-close exit then lf-goal-apply-simp-target ;
: sm-target ( goal max -- goal' | 0 )
  >r dup lf-goal-type lf-instantiate! dup r> lf-simp sm-target-done ;
: lf-goal-simp-target ( goal max -- goal' | 0 ) over ['] sm-target lf-with-goal ;

base !   \ the BASE this file was loaded with
