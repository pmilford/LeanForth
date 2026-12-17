\ MVarId.contradiction, the goal operation of the contradiction tactic
\ (plan row TB2, tactic batch 1), a port of Lean 4.35.0's
\ src/lean/Lean/Meta/Tactic/Contradiction.lean:142-229 (contradictionCore
\ with the default configuration: useDecide, emptyType, searchFuel 16,
\ genDiseq off) for the rules that need no case split:
\   lf-goal-contradiction ( goal -- )  in goal's context (checkNotAssigned
\       first), each local, the oldest first, implementation details passed
\       over, tried by Lean's tests in Lean's order; the first that closes
\       the goal assigns it, T goal's type as stored:
\       1. h : ¬p (app-builder.fs's lf-match-not?: Not p, or p -> False,
\          also after whnf) and a local h' : p (assumption.fs's
\          lf-local-index-with-type?, the newest, plain isDefEq):
\          False.elim.{u} T (h h') (mkFalseElim);
\       2. h : Nat.hasNotBit m i: not ported (99);
\       3. h : x ≠ x (lf-match-ne?: Ne, or ¬ an equation) with x and its
\          other side defeq: absurd.{u} (x = x) T (Eq.refl x) h (mkAbsurd);
\       4. h : a = b (lf-match-eq?), a and b both constructor
\          applications (ctor-app.fs's lf-match-ctor-app?,
\          matchConstructorApp?: on the term, then after whnf; a literal
\          through litToCtor) of different constructors (by name):
\          mkNoConfusion T h (ctor-app.fs's lf-mk-no-confusion); or HEq
\          α a β b (lf-match-heq?), the same of a and b with α and β
\          defeq: mkNoConfusion T (eq_of_heq h); the same constructor, or
\          a side that is none, passes on;
\       5. h : p, p with no free variable (as stored and instantiated)
\          and no metavariable: mkDecide p (app-builder.fs's lf-mk-decide)
\          put in whnf at default transparency; Bool.false closes the goal
\          with absurd.{u} p T h (of_decide_eq_false p I (Eq.refl d)), d
\          the decide term, I its instance; a Lean error there (no
\          instance, p no proposition: rejected) passes on, as Lean's
\          catch does; unsupported, no room or no fuel is thrown on;
\       6. unless h is an equation or HEq, h's type through whnfD an
\          inductive type with no constructor or with indices
\          (isElimEmptyInductiveCandidate, :45-48), elimEmptyInductive
\          (:57-87): with indices not ported (99, whatever it would find:
\          a ≤ b is one, Nat.le has an index; slice E4); with no
\          constructor and no index (False, Empty), under commitWhen
\          (meta-must.fs's lf-commit-when) the goal's exfalso (goal.fs),
\          then cases.fs's lf-goal-cases on h in it: no constructor, no
\          subgoal, the goal closed (False.casesOn and the like); a Lean
\          error of cases (rejected) is elim's catch, false, everything
\          undone, the next local tried; a case cases does not port is 99
\          (tactic-run.fs's lf-tac-ported). No input reaches that catch
\          today: on a type with no constructor and no index, cases throws
\          no Lean error in LeanForth (mkCasesContext?'s "not applicable",
\          an export without Eq, HEq or I.casesOn, is unsupported in
\          cases.fs; meta-induction.fs and revert.fs throw only
\          unsupported; the intro after the revert always meets a pi; Lean's
\          own induction errors need an index, slice E4), and no room or no
\          fuel is thrown on, the tactic undone by its runner. The
\          commitWhen stays as Lean's (:79-81) for the day cases rejects;
\          fault rule6-no-commit is equivalent. Lean's fuel (searchFuel 16)
\          is spent once there and otherwise only by the recursion into
\          the subgoals' fields, which needs a constructor, so an index.
\       Before the locals, nestedFalseElim (the goal's type holding
\       False.elim applied to a proof with no loose bound variable) is not
\       ported: a type that holds the constant False.elim answers 99. No
\       local closes the goal: error 449, Lean's throwTacticEx with no
\       message, "Tactic `contradiction` failed" and the goal.
\ Lean call list: withContext -> lf-with-goal (meta-must.fs);
\ checkNotAssigned -> lf-goal-not-assigned (goal.fs); matchNot?, matchNe?,
\ matchEq?, matchHEq? -> lf-match-not?, lf-match-ne?, lf-match-eq?,
\ lf-match-heq? (app-builder.fs); matchConstructorApp?, mkNoConfusion ->
\ lf-match-ctor-app?, lf-mk-no-confusion (ctor-app.fs); mkEqOfHEq ->
\ lf-mk-eq-of-heq; findLocalDeclWithType? ->
\ lf-local-index-with-type? (assumption.fs); mkFalseElim, mkAbsurd,
\ mkEqRefl, mkDecide -> lf-mk-false-elim, lf-mk-absurd, lf-mk-eq-refl,
\ lf-mk-decide (app-builder.fs); whnfD -> lf-whnf-d!; matchConstInduct ->
\ lf-match-const-induct (meta-must.fs); commitWhen -> lf-commit-when;
\ MVarId.exfalso -> lf-goal-exfalso; MVarId.cases -> lf-goal-cases
\ (cases.fs); throwTacticEx -> lf-tac-ex (tactic-msg.fs).
\ Untrusted: only the kernel's check of the finished term decides.
\ State: mcd-frames (a frame per call open, meta-must.fs's lf-with-record),
\ in the checker context (ADR 0009); no other. Loads in decimal whatever
\ BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../../lib/lib.fs
require ../../lib/slab.fs
require ../../lib/context.fs
require ../../author/errors.fs
require ../../core/input.fs
require ../../core/literals.fs
require ../../core/name-equal.fs
require ../../core/constant-term-boundary.fs
require ../mvars.fs
require ../lctx-views.fs
require ../meta-env.fs
require ../meta-spine.fs
require ../term-eqv.fs
require ../term-find.fs
require ../tactic-run.fs
require ../tactic-msg.fs
require ../meta-must.fs
require ../app-builder.fs
require ../ctor-app.fs
require ./goal.fs
require ./assumption.fs
require ./cases.fs

449 lfa-lean s" Tactic `contradiction` failed" lfa-code: lfa-e-contradiction

begin-structure /mcd
  field: mcd-goal        \ the goal
end-structure
/mcd context-slab: mcd-frames
: mcd ( -- frame ) mcd-frames slab-last ;
: mcd-target ( -- t ) mcd mcd-goal @ lf-goal-type ;
: mcd-close ( e -- true ) mcd mcd-goal @ swap lf-mvar-assign lf-must true ;
: mcd-fvar ( k -- fvar ) lf-mctx-fvar ;
: mcd-type ( k -- t ) mcd-fvar lf-fvar-type ;
\ A rule not ported: lf-tac-unported (99, with the goals).

\ ---- 1. h : ¬p and h' : p.
: mcd-partner ( k p -- k e true | k false )
  lf-local-index-with-type? 0= if false exit then
  over mcd-fvar swap mcd-fvar lf-mk-app true ;
: mcd-not-pair ( k -- k flag )
  dup mcd-type lf-match-not? 0= if false exit then mcd-partner 0= if false exit then
  mcd-target swap lf-mk-false-elim mcd-close ;

\ ---- 2. Nat.hasNotBit (refutableHasNotBit?): not ported.
: mcd-bit ( k -- k )
  dup mcd-type 2 s" Nat.hasNotBit" lf-meta-app-of? if lf-tac-unported then ;

\ ---- 3. h : x ≠ y, x and y defeq: absurd T (Eq.refl x) h.
: mcd-absurd ( hp hnp -- true ) mcd-target -rot lf-mk-absurd mcd-close ;
: mcd-refl ( k x -- k true ) lf-mk-eq-refl over mcd-fvar mcd-absurd ;
: mcd-ne ( k -- k flag )
  dup mcd-type lf-match-ne? 0= if false exit then
  rot drop over swap lf-defeq! if mcd-refl else drop false then ;

\ ---- 4. Two constructors that differ (matchConstructorApp?): Lean's
\ noConfusion. Each answers whether the local's type is an equation
\ (isEq, isHEq, for rule 6) and whether it closed the goal; an Eq is
\ never an HEq, so the HEq test runs only when no Eq.
: mcd-differ? ( a b -- flag )
  lf-match-ctor-app? 0= if drop false exit then
  swap lf-match-ctor-app? 0= if drop false exit then
  lf-menv-name swap lf-menv-name lf-name-same? 0= ;
: mcd-confusion ( k h -- k true true ) mcd-target swap lf-mk-no-confusion mcd-close true ;
: mcd-eq ( k -- k eq? closed? )
  dup mcd-type lf-match-eq? 0= if false false exit then rot drop mcd-differ? 0=
  if true false exit then dup mcd-fvar mcd-confusion ;
: mcd-heq-differ? ( α a β b -- flag )
  >r swap r> mcd-differ? if lf-defeq! else 2drop false then ;
: mcd-heq ( k -- k heq? closed? )
  dup mcd-type lf-match-heq? 0= if false false exit then mcd-heq-differ? 0=
  if true false exit then dup mcd-fvar lf-mk-eq-of-heq mcd-confusion ;
: mcd-equation ( k -- k equation? closed? )
  mcd-eq dup if exit then over if exit then 2drop mcd-heq ;

\ ---- 5. decide p reduces to false.
: mcd-closed? ( t -- flag )
  dup lf-meta-has-fvar? if drop false exit then
  lf-instantiate! dup lf-meta-has-fvar? swap lf-meta-has-mvar? lf-must or 0= ;
: mcd-dec ( t -- d r ) lf-mk-decide dup lf-whnf-d! ;
: mcd-try-decide ( t -- d r true | false ) ['] mcd-dec 1 2 lf-meta-try ;
: mcd-hn ( d -- hn )
  s" of_decide_eq_false" lf-mk-const0 swap dup lf-meta-args2 rot lf-mk-eq-refl
  3 lf-mk-app-n ;
: mcd-refuted ( k d -- k true ) mcd-hn over mcd-fvar swap mcd-absurd ;
: mcd-decide ( k -- k flag )
  dup mcd-type dup mcd-closed? 0= if drop false exit then
  mcd-try-decide 0= if false exit then
  s" Bool.false" lf-meta-const-named? 0= if drop false exit then mcd-refuted ;

\ ---- 6. elimEmptyInductive: an indexed family, not ported (E4); a type
\ with no constructor: exfalso, then cases on h under commitWhen.
: mcd-data ( d -- data ) lf-menv-data ?dup 0= if lf-tac-unported 0 then ;
: mcd-inductive ( t -- data true | false )
  lf-whnf-d! lf-meta-app-head lf-match-const-induct 0= if false exit then mcd-data true ;
: mcd-cases ( goal fvar -- ) 0 false lf-goal-cases drop ;
: mcd-split ( fvar -- flag )
  mcd mcd-goal @ lf-goal-exfalso swap ['] mcd-cases 2 0 lf-meta-try ;
: mcd-committed ( fvar -- flag ) ['] mcd-split lf-commit-when ;
: mcd-no-ctor ( k data -- k flag )
  lf-ity-ctors@ nip if false exit then dup mcd-fvar ['] mcd-committed lf-tac-ported ;
: mcd-empty ( k equation? -- k flag )
  if false exit then dup mcd-type mcd-inductive 0= if false exit then
  dup lf-ity-indices lf-more-field if lf-tac-unported then mcd-no-ctor ;

\ ---- The locals, oldest first; nestedFalseElim before them.
: mcd-last ( k equation? -- flag )
  swap mcd-decide if 2drop true exit then swap mcd-empty nip ;
: mcd-rules ( k -- flag )
  mcd-not-pair if drop true exit then mcd-bit mcd-ne if drop true exit then
  mcd-equation if 2drop true exit then mcd-last ;
: mcd-local? ( x k -- x flag ) dup lf-local-detail-at? if drop false else mcd-rules then ;
: mcd-locals ( -- flag )
  0 lf-mctx-view lf-view-count ['] mcd-local? any? nip ;
: mcd-elim? ( leaf -- flag ) s" False.elim" lf-meta-const-named? ;
: mcd-nested ( -- )
  mcd-target ['] mcd-elim? lf-term-holds? lf-must if lf-tac-unported then ;
: mcd-failed ( -- ) mcd mcd-goal @ lfa-e-contradiction lf-tac-ex ;
: mcd-run ( -- ) mcd-nested mcd-locals 0= if mcd-failed then ;
: mcd-framed ( goal -- ) dup mcd mcd-goal ! ['] mcd-run lf-with-goal ;
: lf-goal-contradiction ( goal -- )
  lf-goal-not-assigned mcd-frames ['] mcd-framed lf-with-record ;
base !   \ the BASE this file was loaded with
