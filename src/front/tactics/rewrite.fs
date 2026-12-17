\ by-rewrite[ r1 .. rn ] and by-rw[ r1 .. rn ], Lean's rewrite and rw
\ (plan S2, design docs/design/S2_INTERFACE.md 5; moved onto the tactic
\ library by plan 9.4.8l-I, commit C3), after Lean 4.35.0's Elab/Tactic/
\ Rewrite.lean (evalRewriteSeq, withRWRulesSeq, rewriteTarget,
\ elabRewrite, finishElabRewrite) and Init/Tactics.lean's rw macro.
\ - by-rewrite[: each rule in order on the main goal (a rule followed by
\   <- right to left: Lean's ← h, withRWRulesSeq's symm), in its own step
\   record and the goal's context, inside Term.withSynthesize
\   (tactic-core.fs's lf-tac-with-synth): a rule naming a definition
\   (foldRWRulesSeq's processId, Rewrite.lean:93-109) with equation
\   theorems (eqns.fs's lf-eqns-get, getEqnsFor?) is each of them in
\   turn, as an identifier at the rule's place, the first that rewrites
\   kept (<|>: lf-tac-try, a Lean error undone and forgotten); none
\   rewriting is 647 at the rule, Lean's "Failed to rewrite using
\   equation theorems for `f`", with the hint "Try rewriting with
\   `f.eq_def`" when there are several; a definition with none, or
\   another constant, is the rule itself; the rule elaborated with no
\   expected type, postponing allowed
\   (lf-tac-elab-term); the occurs check (220, the rule and the goal);
\   MVarId.rewrite of the target as stored (meta-tactic/rewrite.fs's
\   lf-goal-rewrite: errors 215-219, 99, its new goals tagged by
\   appendParentTag); Lean's otherMVarIds after them (the rule's open
\   metavariables made in the rule's step: one at most, else 99); after
\   withSynthesize (finishElabRewrite) those still unassigned, each of a
\   proposition made synthetic opaque; any older metavariable left open
\   in the proof not supported yet (99); replaceTargetEq (meta-tactic/
\   goal.fs) and the new goal in the main goal's place, the side goals
\   right after it (rewriteTarget's replaceMainGoal (mvarId' ::
\   mvarIds)), so a later rule's go before an earlier one's.
\   With a trailing at[ ] (plan row TB2 batch 3a), each rule runs at each
\   location in turn (withLocation, tactic-core.fs's lf-with-location):
\   a hypothesis named (getFVarId by its name, so one an earlier rule
\   replaced is found again) is rewritten as above with its local's type
\   as stored (rewriteLocalDeclCore), then replaceLocalDecl (meta-tactic/
\   assert.fs: the new hypothesis of the same name where its type allows,
\   the old one cleared unless something depends on it); then the goal
\   when |- is named. at[ * ] is not supported yet (99).
\ - by-rw[: the same, then try (with_reducible rfl): by-rfl's row
\   (lf-tac-rfl-reducible) at reducible transparency, a Lean error undone and
\   forgotten (lf-tac-try-lean), anything else thrown on.
\ Errors at the by-rw[ word with the rule's place second, as Lean gives
\ them at the rule: the refusals here and every error of
\ lf-goal-rewrite's own (a Meta failure is the runner's error, with no
\ second place, as an elaboration error is).
\ Lean call list: getEqnsFor? -> lf-eqns-get; mkCIdentFrom ->
\ trw-eqn-node (a constant's node, library.fs's lfa-library-new?); <|>
\ -> lf-tac-try, lf-tac-forget-lean; getArg -> lf-tac-arg, lf-tac-arg-at;
\ Term.withSynthesize
\ -> lf-tac-with-synth; elabTerm stx none true -> lf-tac-elab-term;
\ occursCheck -> lf-mvar-occurs?; the rule's symm flag ->
\ lf-tac-arg-symm?; MVarId.rewrite -> lf-goal-rewrite;
\ replaceTargetEq -> lf-goal-replace-target-eq; replaceMainGoal ->
\ lf-replace-main; try (with_reducible rfl) -> lf-tac-try-lean,
\ lf-tac-rfl-reducible; withLocation -> lf-with-location; getFVarId ->
\ lf-tac-loc-fvar; replaceLocalDecl -> lf-goal-replace-local-decl.
\ trw-local ( fvar k i -- fvar' ) is rewriteLocalDeclCore of rule k of
\ step i (tactics/rwa.fs's at h).
\ Untrusted: only the kernel's check of the finished term decides.
\ State: trw-frames, a frame per rule tried with equation theorems (the
\ rule, its step and the node in its place), in the checker context
\ (ADR 0009). Its kinds are the runner's tac-k-rewrite and
\ tac-k-rw (fixed kinds, scripts/check-tactic-plugins.py's ownership
\ table).

require ../tactic-api.fs
require ../meta-tactic/assert.fs
require ../eqns.fs
require ../new-goals.fs

\ ---- Errors at the rule k: its place second, unless one is set.
: trw-at ( k -- pos ) lf-tac-step swap lf-tac-arg-at ;
: trw-see ( k -- ) lfa-error lfa-err-see @ 0< if trw-at lfa-see! else drop then ;
: trw-stop ( k code -- ) swap trw-see lf-tac-stop ;
: trw-placed ( code k -- ) over lf-author-throw = if trw-see else drop then throw ;

\ ---- The rule (an equation theorem's node in its place while one is
\ tried), elaborated; occurs check.
begin-structure /trw
  field: trw-k           \ the rule
  field: trw-i           \ its step
  field: trw-eqn         \ the node in its place
end-structure
/trw context-slab: trw-frames
: trw ( -- frame ) trw-frames slab-last ;
: trw-tried? ( -- flag ) trw-frames slab-count 0<> ;
: trw-node ( k -- node )
  trw-tried? if drop trw trw-eqn @ exit then lf-tac-step swap lf-tac-arg ;
: trw-elaborated ( k -- heq ) trw-node -1 true lf-tac-elab-term ;
: trw-occurs-free ( k heq -- k heq )
  tb tb-goal @ over lf-mvar-occurs? lf-tac-must 0= if exit then
  dup ['] lf-tac-indented. lf-tac-detail over lfa-e-tac-occurs trw-stop ;

\ ---- MVarId.rewrite of the target, right to left for a rule written
\ with <- (Lean's ←, symm), its errors at the rule.
: trw-symm? ( k -- flag ) lf-tac-step swap lf-tac-arg-symm? ;
: trw-call ( e heq k -- new proof goals code )
  trw-symm? >r >r tb tb-goal @ swap r> r> ['] lf-goal-rewrite catch ;
: trw-rewrite ( e k heq -- new proof goals )
  over >r swap trw-call ?dup if >r 2drop 2drop r> r> trw-placed then r> drop ;
\ Rule k rewriting e: the goal's type (rewriteTarget) or a hypothesis's
\ (rewriteLocalDeclCore: its local's type as stored).
\ otherMVarIds (Rewrite.lean:84-86) as elabRewrite keeps them (:36): the
\ rule's open metavariables made since the rule's step began (new-goals.fs's
\ lf-other-mvars) after the new goals; two or more, whose order Lean takes
\ from the term (collectMVars), not supported yet (99).
: trw-others ( goals heq -- goals' )
  over swap tb tb-from @ lf-other-mvars
  dup run-count 1 > if lf-tac-unported then run-cat lf-tac-must ;
: trw-inner ( e k -- k new proof goals )
  tuck dup trw-elaborated trw-occurs-free dup >r trw-rewrite r> trw-others ;
\ finishElabRewrite (:63-68): the new goals still unassigned, a
\ proposition's made synthetic opaque. Another metavariable left open in
\ the proof (one older than the rule) is not supported yet (99).
: trw-goal-prop ( mvar -- flag ) lf-goal-type lf-is-prop! ;
: trw-opaque ( mvar -- outcome )
  dup dup ['] trw-goal-prop lf-with-goal 0= if drop outcome-ok exit then
  mv-opaque lf-mvar-kind! ;
: trw-finished ( goals -- goals' )
  ['] lf-meta-unassigned? run-filter lf-tac-must dup ['] trw-opaque run-each lf-tac-must ;
: trw-stray-leaf? ( goals leaf -- goals flag )
  dup lf-mvar-open? if over run-has? 0= else drop false then ;
: trw-stray? ( proof goals -- flag )
  swap lf-instantiate-mvars lf-tac-must swap ['] trw-stray-leaf? lf-term-holds-with?
  lf-tac-must ;
: trw-closed ( k new proof goals -- new proof goals' )
  trw-finished 2dup trw-stray? if 2drop drop lfa-e-tac-form trw-stop then
  >r rot drop r> ;
\ replaceMainGoal (mvarId' :: mvarIds): the new goals after the main goal.
: trw-main! ( goal' goals -- )
  swap lf-run1 swap run-cat lf-tac-must lf-replace-main lf-tac-must ;
: trw-replaced ( new proof goals -- )
  >r tb tb-goal @ -rot lf-goal-replace-target-eq r> trw-main! ;
: trw-target-run ( k i -- )
  drop tb tb-want @ swap ['] trw-inner lf-tac-with-synth trw-closed trw-replaced ;
\ rewriteLocalDeclCore: replaceLocalDecl outside withSynthesize, the new
\ goal in the main goal's place, the new goals after it; the new
\ hypothesis given (rwa's).
: trw-local-replaced ( fvar new proof goals -- fvar' )
  >r 2>r tb tb-goal @ swap 2r> lf-goal-replace-local-decl swap r> trw-main! ;
: trw-local-inner ( fvar k -- fvar new proof goals )
  over lf-fvar-type swap ['] trw-inner lf-tac-with-synth trw-closed ;
: trw-local-run ( fvar k i -- fvar' ) drop trw-local-inner trw-local-replaced ;
: trw-local ( fvar k i -- fvar' ) ['] trw-local-run lf-tac-step-run ;
\ withLocation per rule (evalRewriteSeq): each hypothesis named, then the
\ goal (named, or no at[ ]).
: trw-at-local ( k i fvar -- k i ) -rot 2dup 2>r trw-local drop 2r> ;
: trw-at-target ( k i -- k i ) 2dup ['] trw-target-run lf-tac-step-run ;
: trw-rule-plain ( k i -- )
  dup ['] trw-at-local ['] trw-at-target lf-with-location 2drop ;

\ ---- processId: a constant with equation theorems, each tried in turn.
647 lfa-lean s" Failed to rewrite using equation theorems for" lfa-code: lfa-e-rw-eqns
: trw-hint. ( name -- outcome )
  dup lf-tac-name-after. drop s\" \n\nHint: Try rewriting with `" lf-pp-emit lf-pp-name
  s" .eq_def`" lf-pp-emit outcome-ok ;
: trw-failed. ( run -- xt )
  run-count 1 = if ['] lf-tac-name-after. else ['] trw-hint. then ;
: trw-failed ( run d -- )
  lf-menv-name swap trw-failed. lf-tac-inline trw trw-k @ lfa-e-rw-eqns trw-stop ;
: trw-decl? ( node -- d true | false )
  dup syn-kind@ syn-k-const <> if drop false exit then
  syn-a@ lfa-decl-name lf-menv-find? ;
: trw-eqns ( k -- run d true | false )
  trw-node trw-decl? 0= if false exit then
  dup lf-eqns-get ?dup 0= if 2drop false exit then lf-run-cells swap true ;
\ mkCIdentFrom: the theorem's constant as the text names it, at the rule.
: trw-decl-of ( name -- i )
  dup lfa-decl-find if nip exit then lfa-library-new? lf-found ;
: trw-eqn-node ( d -- node )
  lf-menv-name trw-decl-of syn-k-const trw trw-k @ trw-at syn-new
  0= if outcome-full lf-must then
  swap syn-a! ;
: trw-attempt ( -- ) trw trw-k @ trw trw-i @ trw-rule-plain ;
: trw-try ( run j -- run flag )
  over swap run@ trw-eqn-node trw trw-eqn ! ['] trw-attempt lf-tac-try
  ?dup if lf-tac-forget-lean false else true then ;
: trw-go ( run d -- )
  over dup run-count ['] trw-try any? nip if 2drop else trw-failed then ;
: trw-framed ( run d k i -- ) trw trw-k cell-pair! trw-go ;
: trw-rule ( k i -- )
  over trw-eqns 0= if trw-rule-plain exit then
  2swap trw-frames ['] trw-framed lf-with-record ;
: trw-rule-of ( i k -- ) swap trw-rule ;
: trw-rules ( i -- ) ['] trw-rule-of lf-tac-args-each ;

\ ---- try (with_reducible rfl).
: trw-w-rw ( i -- ) trw-rules ['] lf-tac-rfl-reducible lf-tac-try-lean drop ;
' trw-rules tac-k-rewrite lf-tactic-action!
' trw-w-rw tac-k-rw lf-tactic-action!
