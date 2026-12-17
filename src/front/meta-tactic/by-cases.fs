\ The dite of Lean's by_cases (plan row TB2, tactic batch 2b): the term
\ refine if h : p then ?pos else ?neg elaborates to (Init/ByCases.lean:
\ 25-28, the macro; the if-then-else notation's dite, Init/Prelude.lean),
\ for tactics/by-cases.fs. Each word throws on failure (meta-must.fs).
\ Public words:
\   lf-mk-decidable ( p -- t )  Decidable p
\   lf-decidable-instance ( p -- inst )  the instance of Decidable p, by
\       instance search (synth.fs's lf-synth-instance!: none is Lean's
\       "failed to synthesize", 122). Run inside synth.fs's
\       lf-with-classical (by_cases' open Classical in), the search has
\       Classical.propDecidable, the scoped instance of priority low, as
\       a candidate of the goal and of every subgoal in its priority's
\       place (Classical.propDecidable depends on the axioms propext,
\       Classical.choice and Quot.sound, which the checker's axiom report
\       then lists)
\   lf-goal-by-cases ( goal name p inst -- pos neg )  in goal's context
\       (checkNotAssigned first) two new synthetic opaque goals of goal's
\       target instantiated (refine's getMainTarget), pos in the context
\       with a new local name : p, tagged pos, neg with name : Not p,
\       tagged neg (Lean's named holes ?pos and ?neg); goal assigned
\       @dite.{u} T p inst (fun name : p => pos) (fun name : Not p =>
\       neg), T the target and u its level (getLevel), each fun made by
\       telescope.fs's lf-lambda-local (mkLambdaFVars' elimMVar: fun h =>
\       ?n h, ?n delayed-assigned the goal)
\   lf-goal-by-cases-dec ( goal p inst -- pos neg )  MVarId.byCasesDec
\       (Meta/Tactic/Cases.lean:376-384) with hName splitIfAt?'s fresh h
\       (SplitIf.lean:268, mkFreshUserName: an inaccessible h): the same
\       dite, the branches tagged goal's tag with isTrue and isFalse
\       appended (Name.append, meta-tactic/goal.fs's
\       lf-name-append-tag), the target goal's type as getMainTarget's
\       (the same term once instantiated)
\ Not ported: the macro scopes Lean's tags pos and neg carry (the macro's
\ hygiene; by-case: erases them, as Lean's case does, so only their
\ printing differs).
\ Lean call list: getMainTarget -> lf-goal-target (assert.fs);
\ withLocalDecl and mkLambdaFVars -> lf-lambda-local; mkFreshExprMVar
\ (syntheticOpaque, named) -> lf-goal-new; mkApp -> lf-mk-app-n;
\ getLevel -> lf-level!;
\ synthInstance -> lf-synth-instance!; assign -> lf-mvar-assign.
\ Untrusted: only the kernel's check of the finished term decides.
\ State: mbc-frames (a frame per call open, meta-must.fs's lf-with-record),
\ in the checker context (ADR 0009); no other. Loads in decimal whatever
\ BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../../lib/lib.fs
require ../../lib/slab.fs
require ../../lib/context.fs
require ../../core/terms.fs
require ../../present/binder-table.fs
require ../mvars.fs
require ../lctx-views.fs
require ../goals.fs
require ../meta-must.fs
require ../app-builder.fs
require ../telescope.fs
require ../synth.fs
require ./assert.fs

: lf-mk-decidable ( p -- t ) s" Decidable" lf-mk-const0 swap lf-mk-app ;
: lf-decidable-instance ( p -- inst ) lf-mk-decidable lf-synth-instance! ;

begin-structure /mbc
  field: mbc-goal        \ the goal
  field: mbc-name        \ the hypothesis' name
  field: mbc-p           \ the proposition
  field: mbc-inst        \ its Decidable instance
  field: mbc-dec         \ byCasesDec's tags and hidden name, else by_cases'
end-structure
/mbc context-slab: mbc-frames
: mbc ( -- frame ) mbc-frames slab-last ;

\ ---- A branch: fun name : type => ?g, ?g a new goal of the target
\ tagged tag, in goal's context with the new local, applied to e.
: mbc-target ( -- T ) mbc mbc-goal @ lf-goal-target drop ;
: mbc-bind ( tag fvar -- g g ) drop mbc-target swap lf-mctx-view lf-goal-new lf-must dup ;
: mbc-kind ( -- kind ) lf-binder-default mbc mbc-dec @ if lf-local-inaccessible or then ;
: mbc-tag ( c-addr u -- tag )
  lfa-intern mbc mbc-dec @ if mbc mbc-goal @ lf-goal-tag swap lf-name-append-tag then ;
: mbc-applied ( e g fun -- g e' ) rot swap lf-mk-app ;   \ e fun
: mbc-branch ( e type c-addr u -- g e' )
  mbc-tag ['] mbc-bind rot mbc mbc-name @ mbc-kind lf-lambda-local mbc-applied ;
: mbc-pos$ ( -- c-addr u ) mbc mbc-dec @ if s" isTrue" else s" pos" then ;
: mbc-neg$ ( -- c-addr u ) mbc mbc-dec @ if s" isFalse" else s" neg" then ;

\ ---- @dite.{u} T p inst (fun h => pos) (fun h => neg), applied a branch
\ at a time.
: mbc-dite ( T -- f ) >r s" dite" r> lf-level! lf-mk-const1 ;
: mbc-head ( -- e )
  mbc-target dup mbc-dite swap lf-mk-app mbc mbc-p @ lf-mk-app mbc mbc-inst @ lf-mk-app ;
: mbc-pos ( e -- pos e' ) mbc mbc-p @ mbc-pos$ mbc-branch ;
: mbc-neg ( pos e -- pos neg e' ) mbc mbc-p @ lf-mk-not mbc-neg$ mbc-branch ;
: mbc-run ( goal -- pos neg )
  lf-goal-not-assigned >r mbc-head mbc-pos mbc-neg r> swap lf-mvar-assign lf-must ;
: mbc-p-inst! ( p inst -- ) mbc mbc-inst ! mbc mbc-p ! ;
: mbc-go ( goal dec -- pos neg )
  mbc mbc-dec ! dup mbc mbc-goal ! dup ['] mbc-run lf-with-goal ;
: mbc-framed ( goal name p inst -- pos neg ) mbc-p-inst! mbc mbc-name ! false mbc-go ;
: mbc-framed-dec ( goal p inst -- pos neg )
  mbc-p-inst! s" h" lfa-intern mbc mbc-name ! true mbc-go ;
: lf-goal-by-cases ( goal name p inst -- pos neg )
  mbc-frames ['] mbc-framed lf-with-record ;
: lf-goal-by-cases-dec ( goal p inst -- pos neg )
  mbc-frames ['] mbc-framed-dec lf-with-record ;
base !   \ the BASE this file was loaded with
