\ The @[ext] lemmas and applyExtTheoremAt (prover batch B), ports of Lean
\ 4.35.0's src/lean/Lean/Meta/Tactic/Ext.lean (getExtTheorems :49-55) and
\ Elab/Tactic/Ext.lean (applyExtTheoremAt :219-240), the goal operation
\ under tactics/ext.fs's by-ext:
\   lf-ext-theorems ( ty -- a n )  getExtTheorems: the ext records
\       (front/eqn-data.fs, format 4.2) whose keys match ty (the data's
\       tree, data-index.fs's lf-dix-get-match: getMatch at reducible
\       transparency), stably sorted by priority, lowest first, n cells
\       from a, valid until the next call; Lean's order is theirs read from
\       the last (insertionSort then reverse). Data older than 4.2 is not
\       supported yet (93), never read as no lemma; Lean's erased set is the
\       data's (the export writes the tree as it stands)
\   lf-goal-apply-ext ( goal -- goals )  applyExtTheoremAt, in goal's
\       context: goal's type through whnf, instantiated (getType'), must be
\       Eq applied to three arguments (else error 670, Lean's "This
\       extensionality tactic only applies to equalities, not" and the
\       type); for each lemma of getExtTheorems of its type argument, in
\       Lean's order, from a state put back unless it applies (lf-commit-
\       when): withNewMCtxDepth, the lemma at new level metavariables, its
\       type's conclusion under forallMetaTelescopeReducing at default
\       transparency defeq the target (Lean's guard: the type of the
\       equality must not change, which stops funext looping), then
\       MVarId.apply of the lemma at new level metavariables with newGoals
\       .all (apply.fs's lf-goal-apply-all): the first that applies gives
\       the goals. A Lean error in a try is that lemma not applying (Lean's
\       catch _ => s.restore); anything else (not supported, no room, a
\       fault) is thrown on, never a silent skip. None applies: error 671,
\       Lean's "No applicable extensionality theorem found for type", the
\       type and its note.
\ Lean call list: getType' -> lf-goal-type' (goal.fs); isAppOfArity Eq 3
\ -> lf-eq?; getExtTheorems -> lf-ext-theorems (DiscrTree.getMatch ->
\ lf-dix-get-match, insertionSort -> lib/sort.fs's sort-records);
\ saveState/restore -> lf-commit-when; withNewMCtxDepth ->
\ lf-with-new-depth; mkConstWithFreshMVarLevels -> lf-meta-const-fresh;
\ withDefault forallMetaTelescopeReducing -> lf-forall-meta-telescope-
\ reducing at lf-tr-default; isDefEq -> lf-defeq!; MVarId.apply ->
\ lf-goal-apply-all; the catch -> CATCH and lf-tac-forget-lean.
\ Untrusted: a lemma only proposes a proof the kernel checks. State: the
\ context record mex-index (the data's index, made anew for each read of
\ the data) and mex-sorter, the slab mex-out (a query's lemmas) and the
\ frames mex-frames (a frame per call open, meta-must.fs's
\ lf-with-record), in the checker context (ADR 0009). Loads in decimal
\ whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../../lib/lib.fs
require ../../lib/slab.fs
require ../../lib/sort.fs
require ../../lib/find.fs
require ../../lib/context.fs
require ../../author/errors.fs
require ../elab-data.fs
require ../eqn-data.fs
require ../data-index.fs
require ../mvars.fs
require ../meta-config.fs
require ../tactic-run.fs
require ../tactic-msg.fs
require ../meta-must.fs
require ../app-builder.fs
require ../telescope.fs
require ./goal.fs
require ./apply.fs

670 lfa-lean s" This extensionality tactic only applies to equalities, not"
  lfa-code: lfa-e-ext-not-eq
671 lfa-lean s" No applicable extensionality theorem found for type"
  lfa-code: lfa-e-ext-none

\ ---- getExtTheorems: the data's tree (each record a value, the tree
\ holding its index), getMatch, a stable sort by priority.
: mex-count ( rix -- n ) drop lf-ext-count ;
: mex-nth ( k rix -- x ) drop ;
\ Every record was checked when read: outcome.fs's drop-ok checks nothing more.
' mex-count ' mex-nth ' lf-ext-count ' lf-ext-keys ' lf-ext-rank ' drop-ok ' outcome-ok
  rix-kind, constant mex-kind
/dix context-record: mex-index
:noname ( -- ) mex-index lf-rix-free ; context-teardown
1 cells context-slab: mex-out
/sorter context-record: mex-sorter
: mex-prio ( a-addr -- priority ) @ lf-ext@ nip ;
: mex-sorted ( -- )
  1 cells ['] sort-signed mex-sorter sorter-init lf-must
  ['] mex-prio mex-sorter sorter-key!
  mex-out slab-data mex-sorter sort-records lf-must ;
: lf-ext-theorems ( ty -- a n )
  2 elab-format-at? 0= if drop lf-unported then
  mex-kind mex-index mex-out lf-dix-get-match lf-must mex-sorted mex-out slab-data ;

\ ---- applyExtTheoremAt: a frame per call open.
begin-structure /mex
  field: mex-goal        \ the goal
  field: mex-tgt         \ its type, getType'
  field: mex-goals       \ the goals of the lemma that applied
end-structure
/mex context-slab: mex-frames
: mex ( -- frame ) mex-frames slab-last ;

\ The guard, one depth deeper: the lemma's conclusion defeq the target.
: mex-skip ( acc mvar kind -- acc ) 2drop ;
: mex-concl ( type d -- body )
  >r 0 swap r> ['] mex-skip lf-forall-meta-telescope-reducing nip ;
: mex-fits ( d -- flag )
  dup lf-meta-const-fresh lf-must lf-infer! swap ['] mex-concl lf-tr-default lf-meta-at
  mex mex-tgt @ swap lf-defeq! ;
: mex-guard ( d -- flag ) ['] mex-fits lf-with-new-depth ;
\ The lemma applied (newGoals .all), or a Lean error: false, forgotten.
: mex-apply ( d -- goals )
  lf-meta-const-fresh lf-must mex mex-goal @ swap lf-goal-apply-all ;
: mex-attempt ( d -- goals true | 0 false )
  dup mex-guard if mex-apply true else drop 0 false then ;
: mex-caught ( d -- goals true | 0 false )
  ['] mex-attempt catch ?dup if nip lf-tac-forget-lean 0 false then ;
\ Lemma k of the n cells at a (lf-ext-theorems's): the data's declaration
\ as the library's, decoded (lf-menv-of-data; a decoding that fails, full
\ or unsupported, is thrown, never tried as a lemma that did not apply).
: mex-decl ( a k -- a d ) cells over + @ lf-ext@ drop lf-menv-of-data lf-must ;
\ That lemma, tried.
: mex-applied? ( a k -- a flag )
  mex-decl ['] mex-caught lf-commit-when
  if mex mex-goals ! true else drop false then ;

\ Errors 670 and 671 (throwError: no goal printed).
: mex-not-eq ( -- )
  mex mex-tgt @ ['] lf-tac-indented. lf-tac-detail lfa-e-ext-not-eq lf-tac-stop ;
: mex-note. ( -- outcome )
  s\" \n\nNote: Extensionality theorems can be registered by marking them" lf-pp-emit
  s"  with the `[ext]` attribute" lf-pp-emit outcome-ok ;
: mex-none. ( ty -- outcome ) lf-tac-indented. ['] mex-note. ok-and ;
: mex-none ( ty -- ) ['] mex-none. lf-tac-detail lfa-e-ext-none lf-tac-stop ;
: mex-type ( -- ty ) mex mex-tgt @ lf-eq? 0= if mex-not-eq then 2drop ;
: mex-target! ( goal -- ) dup mex mex-goal ! lf-goal-type' mex mex-tgt ! ;
: mex-run ( goal -- goals )
  mex-target! mex-type dup lf-ext-theorems
  ['] mex-applied? find-last-index if 2drop mex mex-goals @ else mex-none 0 then ;
: lf-goal-apply-ext ( goal -- goals )
  dup ['] mex-run mex-frames ['] lf-with-goal lf-with-record ;
base !   \ the BASE this file was loaded with
