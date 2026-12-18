\ Throwing faces of the Meta layer (docs/design/TACTIC_PLUGINS.md 2.1;
\ plan slice a2-i): Lean's Meta functions throw on failure, LeanForth's
\ Meta core returns an outcome; this file is the one bridge between the
\ two styles, for the tactic library (app-builder.fs, telescope.fs) and
\ the code that calls it.
\ Public words (the Lean function each ports, where there is one):
\   lf-must ( outcome -- )            a failure thrown (Lean's throw): an
\                                     outcome word's throwing face is the
\                                     word followed by lf-must
\   lf-made! ( flag -- )              a term store's false thrown as full
\   lf-unported ( -- )                a case not ported yet thrown
\                                     unsupported (93 at a tactic)
\   lf-reject ( -- )                  a Lean error (throwError,
\                                     throwAppBuilderException) thrown
\                                     rejected
\   lf-run+ ( run x -- run' )         run-push's throwing face (lib/runs.fs)
\   lf-run+! ( x addr -- )            the run in the cell at addr made
\                                     that run, then x (a frame's list)
\   lf-run1 ( x -- run )              the run of x alone
\   lf-run2 ( x y -- run )            the run of x then y
\   lf-run-cells ( a n -- run )       the run of the n cells from a, in
\                                     order (a table's entries)
\   lf-frame-open ( x cont xt frames -- x frames xt )  a visit of a
\                                     pass on lib/frame.fs opened
\                                     (frame-open) once frame-admit-max
\                                     admits it: the record's refusal
\                                     thrown, and unsupported with its
\                                     limit (frame-limit!) of visits in
\                                     progress already (Lean's
\                                     maxRecDepth, whose start LeanForth
\                                     does not know: simp/main.fs,
\                                     transform.fs)
\   lf-with-new-depth ( i*x xt -- j*x )  withNewMCtxDepth: xt one
\                                     metavariable depth deeper, closed
\                                     on both paths (app-builder.fs's
\                                     mkAppM, simp's tryTheorem)
\   lf-menv-find? ( name -- d true | false ) Environment.find? (and
\                                     contains): false when no declaration
\                                     has the name, any other failure
\                                     (no room, a declaration not decoded)
\                                     thrown
\   lf-menv-contains? ( name -- flag )  Environment.contains, the same
\   lf-whnf! lf-whnf-r! lf-whnf-d! ( e -- e' )  whnf, whnfR, whnfD
\   lf-meta-nat-of-lit! ( lit -- e )  mkNatLit (nat-offset.fs's
\                                     lf-meta-nat-of-lit)
\   lf-infer! ( e -- type )           inferType
\   lf-level! ( type -- level )       getLevel
\   lf-menv-data! ( d -- data )       an inductive type's or a
\                                     constructor's data (meta-env.fs's
\                                     lf-menv-data); none is not
\                                     supported yet
\   lf-is-prop! ( e -- flag )         isProp (fun-info.fs's lf-meta-is-prop)
\   lf-is-proof! ( e -- flag )        isProof (InferType.lean:448):
\                                     isProofQuick, else isProp of e's type
\   lf-closed! ( e -- flag )          !e.hasLooseBVars (instantiate.fs's
\                                     lf-meta-loose)
\   lf-matcher-const? ( e -- flag )   e a constant that is a matcher
\                                     (isMatcher; every constant of a
\                                     term is declared)
\   lf-unported-holding ( e xt -- e ) e, or not supported yet when a
\                                     node of e satisfies xt ( node --
\                                     flag ) (term-find.fs's
\                                     lf-term-holds-node?)
\   lf-defeq! ( t s -- flag )         isDefEq (the configuration in force)
\   lf-defeq-instances! ( t s -- flag ) withTransparency .instances isDefEq
\                                     (the canonicalizer's and Nat.reduceOffset's)
\   lf-eqv! ( a b -- flag )           Lean's == (term-eqv.fs's lf-meta-eqv)
\   lf-defeq-approx! ( t s -- flag )  approxDefEq <| isDefEqGuarded
\                                     (Basic.lean:2125): foApprox, ctxApprox
\                                     and quasiPatternApprox added to the
\                                     configuration in force (meta-config.fs's
\                                     lf-with-approx); apply's and rfl's test
\   lf-instantiate! ( e -- e' )       instantiateMVars
\   lf-instantiate-run ( run -- run' )  each term of a run instantiated,
\                                     a new run (es.mapM instantiateMVars)
\   lf-meta-equal-inst? ( old new -- new' flag )  replaceTargetDefEq's and
\                                     replaceLocalDeclDefEq's no-change test
\                                     (Replace.lean:49-56, 116-123):
\                                     Expr.equal (term-eqv.fs's
\                                     lf-meta-equal?) as stored, new' new;
\                                     else both instantiated, new' new
\                                     instantiated; a pair that holds binders
\                                     answers unsupported, thrown
\   lf-open-mvar-free ( e -- e )      e, which holds no such metavariable,
\                                     else unsupported thrown (the goal
\                                     words' and tactics' holes LeanForth
\                                     does not port: new goals, Lean's
\                                     natural-hole errors)
\   lf-has-open-mvar? ( e -- flag )   whether e holds a metavariable
\                                     neither assigned nor delayed-assigned
\                                     (getMVarsNoDelayed e not empty;
\                                     mvars.fs's lf-mvar-open? on each leaf)
\   lf-meta-thrown? ( code -- flag )  whether a THROW code is a failure's
\   lf-meta-outcome ( code -- outcome ) the outcome a failure's code carries
\   lf-meta-fail ( term code -- )     a Lean error with a message of its
\                                     own (synthInstance's "failed to
\                                     synthesize"), thrown as rejected: its
\                                     authoring code and the term its message
\                                     shows kept for the runner
\   lf-meta-failed ( -- term code )   the error the last failure thrown
\                                     carried; code 0 when it carried none
\                                     (any lf-must failure clears it)
\   lf-meta-catch ( i*x xt in out -- j*x outcome ) xt ( i*x -- j*x ) run
\                                     from outcome code (Lean's try/catch)
\   lf-meta-try ( i*x xt in out -- j*x true | false ) the same, true
\                                     after xt, false (out cells dropped)
\                                     after a Lean error (rejected), any
\                                     other failure thrown (try ... catch
\                                     _ => a fallback)
\   lf-commit-when ( i*x xt -- j*x flag ) commitWhen (Util/MonadBacktrack
\                                     .lean:50)
\   lf-with-goal ( i*x goal xt -- j*x ) MVarId.withContext (Meta/Basic.lean)
\   lf-with-mvar ( i*x xt mvar view -- j*x ) the same, xt run in view
\                                     for a term no live metavariable's
\                                     (lf-with-goal throws it invalid)
\   lf-with-view ( i*x xt view -- j*x ) xt in that local context (withLCtx)
\   lf-with-record ( i*x slab xt -- j*x ) xt ( i*x -- j*x ) run with a
\                                     new frame, erased, on top of slab (a
\                                     call's working record), freed however
\                                     xt ends, with any frame left above it;
\                                     xt reads its frame as slab-last, again
\                                     after each word that may claim on slab
\                                     (rule below)
\   lf-defeq-elab-at ( t s mode -- flag outcome ) the tactics' isDefEq:
\                                     the elaborator's flags added to the
\                                     configuration in force, at
\                                     transparency mode, the stuck signal
\                                     made invalid (outcome-sane); no THROW
\   lf-tac-defeq ( t s -- flag outcome ) the same at the tactics'
\                                     transparency, lf-tac-transparency
\                                     ( -- mode ): the runner's top
\                                     frame's (default, or a with_reducible
\                                     block's), default outside a run
\   lf-tac-at ( i*x xt mode -- j*x )  xt run under Lean's withTransparency
\                                     mode as a tactic sees it (with_reducible
\                                     rfl, rw's closing): the transparency in
\                                     force and the tactics' (the top
\                                     frame's, through lf-tac-transparency-to
\                                     ( mode -- ), which tactic-run.fs sets)
\                                     both mode, both put back however xt
\                                     ends (CATCH, THROW); xt opens no block
\                                     that outlives it
\   lf-found ( x true | false -- x )  a lookup's answer, none thrown invalid
\                                     (a record LeanForth made is missing: a fault)
\   lf-match-const-induct ( f -- d true | false ) matchConstInduct
\                                     (MonadEnv.lean:64) of a head f: d
\                                     its declaration when f is the
\                                     constant of an inductive type; false
\                                     for any other term, a name no
\                                     declaration has (Lean's find? none)
\                                     or a declaration of another kind; a
\                                     lookup that cannot answer (no room, a
\                                     library declaration not decoded)
\                                     thrown. (Here, not in meta-env.fs,
\                                     which lies below this file and
\                                     throws only a failed decoding, by
\                                     its me-must: this file's lf-must.)
\   lf-with-cells ( i*x n slab xt -- j*x ) xt ( i*x addr -- j*x ) run
\                                     with n cells claimed on slab (units
\                                     of a cell; Lean's Array of n, such as
\                                     introN's free variables), addr the
\                                     first's, not erased, given back
\                                     however xt ends; addr is valid while
\                                     nothing else claims on slab
\                                     (slab.fs), so xt never nests a claim
\   lf-with-cut ( i*x slab xt -- j*x ) xt ( i*x -- j*x ) run, slab cut
\                                     back to its count before however xt
\                                     ends: the units xt claimed on slab
\                                     (simp_all's entries) given back
\                                     on the same slab
\   lf-goal-type lf-goal-tag lf-goal-view lf-goal-kind ( goal -- x )
\                                     MVarId.getType (as stored), getTag, the
\                                     goal's local context and kind (getDecl);
\                                     a goal with no record thrown invalid
\   lf-view-local-of ( view fvar -- local )  a free variable's local in a
\                                     view (getLocalDecl), none thrown invalid
\   lf-fvar-user-name ( fvar -- name )  its user name in the context in
\                                     force (FVarId.getUserName)
\ Fail-closed (the design's rule): a failure is thrown as the code
\ lf-meta-throw-base - outcome (-4201 to -4206), never for ok, so CATCH
\ gives 0 only when the code ran to its end; lf-meta-catch hands back
\ exactly the outcome thrown (unsupported never becomes rejected, never
\ ok) and passes every other code on untouched (an authoring error, an
\ internal fault); an outcome outside the vocabulary is thrown as
\ invalid. tactic-run.fs's lfr-meta-code stays the one mapping of a
\ failure to an authoring error. Every with- word puts its state back
\ on both paths.
\ Rule: no throwing word may run inside code that frees its state only
\ on a normal return: a dw-run walk (dag-walk.fs: its heap memo and
\ stack, so no lf-term-holds? predicate throws), defeq.fs's machine (its
\ saved frames around the synth hooks lf-meta-synth and
\ lf-meta-synth-pending), synth.fs's search between sy-enter and
\ sy-leave, and the elaborator's frames (elab-*.fs). Builders call
\ those, never the reverse; outcome code that calls a builder wraps it
\ in lf-meta-catch. Every word above but lf-meta-thrown?, lf-meta-outcome
\ and lf-meta-catch throws.
\ Untrusted: only the kernel's check of the finished term decides.
\ State: the record mmf (the Lean error the last failure carried), in the
\ checker context (ADR 0009). Loads in decimal whatever BASE is, then
\ restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/frame.fs   \ frame-admit-max, frame-open (lf-frame-open)
require ../lib/slab.fs
require ../lib/runs.fs
require ../core/input.fs
require ../core/constant-term-boundary.fs
require ./mvars.fs
require ./meta-config.fs
require ./meta-env.fs
require ./whnf.fs
require ./infer.fs
require ./defeq.fs
require ./term-find.fs

-4200 constant lf-meta-throw-base   \ a failure's code: base - outcome

\ ---- Throwing and catching an outcome.
: lf-meta-thrown? ( code -- flag )
  lf-meta-throw-base swap - outcome-invalid outcome-full 1+ within ;
: lf-meta-outcome ( code -- outcome ) lf-meta-throw-base swap - ;
\ The Lean error a failure carries: set by lf-meta-fail, cleared by every
\ other failure, so it always describes the last one thrown.
begin-structure /mmf
  field: mmf-code   \ its authoring code, or 0 (first: read and set with 2@ 2!)
  field: mmf-term   \ the term its message shows
end-structure
/mmf context-record: mmf
: lf-meta-failed ( -- term code ) mmf 2@ ;
: lf-meta-fail ( term code -- ) mmf 2! lf-meta-throw-base outcome-rejected - throw ;
: lf-must ( outcome -- )
  dup ok? if drop exit then 0 mmf mmf-code !
  outcome-sane lf-meta-throw-base swap - throw ;
' lf-must is me-must   \ meta-env.fs's reads of a library declaration
: lf-made! ( flag -- ) 0= if outcome-full lf-must then ;
: lf-unported ( -- ) outcome-unsupported lf-must ;
: lf-reject ( -- ) outcome-rejected lf-must ;
: lf-run+ ( run x -- run' ) run-push lf-must ;
: lf-run+! ( x addr -- ) tuck @ swap lf-run+ swap ! ;
: lf-run1 ( x -- run ) run-one lf-must ;
: lf-run2 ( x y -- run ) >r lf-run1 r> lf-run+ ;
: lf-run-cells ( a n -- run ) 0 swap 0 ?do over i cells + @ lf-run+ loop nip ;
: lf-frame-open ( x cont xt frames -- x frames xt )
  dup frame-admit-max lf-must -rot frame-open ;
\ A failure's outcome, any other code thrown on.
: lfm-caught ( code -- outcome ) dup lf-meta-thrown? 0= if throw then lf-meta-outcome ;
: lfm-drop-under ( i*x o out in -- o out ) 0 ?do rot drop loop ;
: lfm-nones ( o out -- -1 .. -1 o ) 0 ?do -1 swap loop ;
\ The depth xt must leave when it ends: the cells under xt, less in, plus
\ out; another depth is a wrong count, an internal fault (invalid thrown).
: lfm-want ( xt in out -- xt in out d ) 2dup - depth 4 - swap - ;
: lfm-left ( j*x d -- j*x outcome )
  depth 1- = if outcome-ok else outcome-invalid lf-must then ;
\ xt takes in cells and gives out; after a failure its in cells (as
\ CATCH leaves them) give way to out cells of -1, then the outcome.
: lf-meta-catch ( i*x xt in out -- j*x outcome )
  lfm-want >r 2>r catch ?dup 0= if 2r> 2drop r> lfm-left exit then
  lfm-caught 2r> swap lfm-drop-under lfm-nones r> drop ;
\ Lean's try xt catch _ => (a fallback): xt run as lf-meta-catch runs it;
\ true after it; false, its out cells dropped, after a Lean error
\ (rejected); any other failure thrown. Nothing undone on false, as in
\ Lean's MetaM try: wrap in lf-commit-when to undo xt's assignments.
: lf-meta-try ( i*x xt in out -- j*x true | false )
  dup >r lf-meta-catch dup outcome-rejected = if drop r> ndrop false exit then
  r> drop lf-must true ;

\ ---- The Meta core's throwing faces.
: lf-whnf! ( e -- e' ) lf-meta-whnf lf-must ;
: lf-meta-nat-of-lit! ( lit -- e ) lf-meta-nat-of-lit lf-must ;
: lf-whnf-r! ( e -- e' ) lf-meta-whnf-r lf-must ;
: lf-whnf-d! ( e -- e' ) ['] lf-whnf! lf-tr-default lf-meta-at ;
: lf-infer! ( e -- type ) lf-infer lf-must ;
: lf-level! ( type -- level ) lf-get-level lf-must ;
: lf-menv-data! ( d -- data ) lf-menv-data dup 0= if lf-unported then ;
: lf-is-prop! ( e -- flag ) lf-meta-is-prop lf-must ;
: lf-is-proof! ( e -- flag )
  dup lf-meta-proof-quick lf-must dup lf-lb-undef =
  if drop lf-infer! lf-is-prop! else nip lf-lb-true = then ;
: lf-closed! ( e -- flag ) lf-meta-loose lf-must 0= ;
: lf-matcher-const? ( e -- flag )
  dup lf-term-const? 0= if drop false exit then
  lf-const-name lf-menv-find lf-must lf-menv-matcher? lf-must ;
: lf-unported-holding ( e xt -- e )
  over swap lf-term-holds-node? lf-must if lf-unported then ;
: lf-defeq! ( t s -- flag ) lf-meta-defeq outcome-sane lf-must ;
: lf-defeq-instances! ( t s -- flag ) ['] lf-defeq! lf-tr-instances lf-meta-at ;
: lf-eqv! ( a b -- flag ) lf-meta-eqv lf-must ;
: lf-defeq-approx! ( t s -- flag )
  ['] lf-meta-defeq-guarded lf-with-approx outcome-sane lf-must ;
: lf-instantiate! ( e -- e' ) lf-instantiate-mvars lf-must ;
: lfm-inst+ ( acc run i -- acc' run )
  over swap run@ lf-instantiate! rot swap lf-run+ swap ;
: lf-instantiate-run ( run -- run' ) 0 swap dup run-count 0 ?do i lfm-inst+ loop drop ;
\ Expr.equal as stored, else both instantiated (Replace.lean:49-56, 116-123).
: lf-meta-equal-inst? ( old new -- new' flag )
  2dup lf-meta-equal? lf-must if nip true exit then
  lf-instantiate! swap lf-instantiate! over lf-meta-equal? lf-must ;
: lf-has-open-mvar? ( e -- flag ) ['] lf-mvar-open? lf-term-holds? lf-must ;
: lf-open-mvar-free ( e -- e ) dup lf-has-open-mvar? if lf-unported then ;
\ isDefEq with the elaborator's flags (TermElabM's setElabConfig: foApprox
\ and ctxApprox) added to the configuration in force, at transparency mode
\ (lf-meta-with: defeq's own configuration and mode put back however it
\ ends), an internal code such as the stuck signal made invalid. A bit a
\ caller's scope sets, as Lean's withAssignableSyntheticOpaque and
\ approxDefEq do (meta-config.fs), stays set (plan 9.4.8l, review
\ tactic-move M2: elabTermEnsuringType's, tactic-core.fs). Lean's
\ setElabConfig (Elab/Config.lean:61-62) also clears constApprox and
\ quasiPatternApprox, once, when TermElabM starts; OR-ing gives the same
\ configuration: no caller of this word holds those bits, and inside
\ TermElabM a scope's bits stay set in Lean too (review tactic-fidelity L5).
: lf-defeq-elab-at ( t s mode -- flag outcome )
  ['] lf-meta-defeq lf-defeq-flags lf-defeq-elab or rot lf-meta-with outcome-sane ;
\ A tactic's isDefEq at its block's transparency (plan row 9.4.8z12):
\ lf-tac-transparency ( -- mode ), which tactic-run.fs sets, is the
\ runner's top frame's (default, but reducible inside a with_reducible
\ block, as Lean's TacticM reads it), the one in force outside a tactic
\ run. A LeanForth scope inside a step (meta-config.fs's
\ lf-with-reducible) does not change it; a tactic Lean runs under
\ withTransparency (rw's closing with_reducible rfl) runs in lf-tac-at,
\ which sets both (review of small tactics 2, B2).
defer lf-tac-transparency ( -- mode )
defer lf-tac-transparency-to ( mode -- )
' lf-defeq-mode is lf-tac-transparency
' lf-defeq-mode! is lf-tac-transparency-to
: lf-tac-defeq ( t s -- flag outcome ) lf-tac-transparency lf-defeq-elab-at ;
: lf-tac-at ( i*x xt mode -- j*x )
  lf-tac-transparency >r dup lf-tac-transparency-to ['] lf-meta-at catch
  r> lf-tac-transparency-to throw ;

\ ---- commitWhen: the metavariable context marked, xt run; its changes
\ kept on true, rolled back on false and on a THROW (thrown on). A
\ rollback the context refuses is thrown as invalid, a LeanForth fault.
: lfm-undo ( mark -- ) lf-mctx-rollback-to lf-must ;
: lfm-settle ( flag mark -- flag )
  over if lf-mctx-commit else lfm-undo outcome-ok then lf-must ;
: lf-commit-when ( i*x xt -- j*x flag )
  lf-mctx-mark lf-must >r catch ?dup if r> lfm-undo throw then r> lfm-settle ;

\ ---- withNewMCtxDepth (Basic.lean:2011): xt run one metavariable depth
\ deeper, the depth closed however xt ends (a THROW thrown on after it);
\ a failure to open or close it thrown.
: lfm-closed ( j*x code scope -- j*x )
  }lf-mctx-depth swap ?dup if nip throw then lf-must ;
: lf-with-new-depth ( i*x xt -- j*x )
  false lf-mctx-depth{ lf-must >r catch r> lfm-closed ;

\ ---- withLCtx and withContext: xt run in a local context (a view) or a
\ metavariable's (a goal's: its record required, so its view is the
\ stand-in never used), the current one put back however xt ends.
: lf-with-view ( i*x xt view -- j*x )
  lf-mctx-view swap lf-mctx-view! >r catch r> lf-mctx-view! throw ;
: lf-found ( x true | false -- x ) 0= if outcome-invalid lf-must then ;
: lf-goal-type ( goal -- type ) lf-mvar-type lf-found ;
: lf-goal-tag ( goal -- tag ) lf-mvar-tag lf-found ;
: lf-goal-view ( goal -- view ) lf-mvar-view lf-found ;
: lf-view-local-of ( view fvar -- local ) over swap lf-view-find lf-found lf-view-local ;
: lf-fvar-user-name ( fvar -- name ) lf-mctx-view swap lf-view-local-of lf-local-name ;
: lf-goal-kind ( goal -- kind ) lf-mvar-kind lf-found ;
: lf-with-mvar ( i*x xt mvar view -- j*x ) lf-mvar-view-or lf-with-view ;
: lf-with-goal ( i*x goal xt -- j*x ) swap lf-goal-view lf-with-view ;

\ ---- matchConstInduct: a head's declaration, when it is an inductive type.
: mm-inductive ( d -- d true | false )
  dup lf-menv-kind lf-kind-inductive = dup 0= if nip then ;
: lf-menv-find? ( name -- d true | false )
  lf-menv-find dup outcome-invalid = if 2drop false exit then lf-must true ;
: lf-menv-contains? ( name -- flag ) lf-menv-find? dup if nip then ;
: lf-match-const-induct ( f -- d true | false )
  dup lf-term-const? 0= if drop false exit then
  lf-const-name lf-menv-find? dup if drop mm-inductive then ;

\ ---- A call's working record: a frame per call open on the slab, so
\ that a call inside another has its own (slice LA item 5), freed on both
\ paths. Rule (review tactic-move M1): xt is given no address. A claim on
\ the slab may move its block (slab.fs: an address is valid only until
\ the next claim), and a call nested in xt claims its own frame on the
\ same slab; so xt reads its frame afresh as the slab's last unit (its
\ caller's accessor, such as goal.fs's mti), never keeping the address
\ across a word that may nest a call. The frames are strictly nested,
\ so the last unit is always the innermost open call's.
: mm-frame ( slab -- )
  1 over slab-claim lf-must over slab-at swap slab-unit erase ;
\ xt run, then slab cut back to n, however xt ends (its throw passed on).
: mm-cut-catch ( i*x xt slab n -- j*x ) 2>r catch 2r> swap slab-cut throw ;
: lf-with-record ( i*x slab xt -- j*x ) swap dup slab-count over mm-frame mm-cut-catch ;
\ n cells claimed on top of slab, the first's address to xt, the slab cut
\ back to its count before however xt ends.
: mm-cells ( n slab -- addr ) tuck slab-claim lf-must swap slab-at ;
: lf-with-cells ( i*x n slab xt -- j*x )
  over dup slab-count 2>r -rot mm-cells swap 2r> mm-cut-catch ;
\ xt run, slab cut back to its count before however xt ends.
: lf-with-cut ( i*x slab xt -- j*x ) swap dup slab-count mm-cut-catch ;
base !   \ the BASE this file was loaded with
