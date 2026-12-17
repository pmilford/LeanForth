\ Which locals induction generalizes (prover batch A, design step 2):
\ Lean 4.35.0's src/lean/Lean/Meta/GeneralizeVars.lean, and
\ Meta/Basic.lean's sortFVarIds. Each word reads the current local
\ context (meta-must.fs's lf-with-goal's), as Lean's getLCtx, and throws
\ on failure (meta-must.fs). A set of free variables (Lean's FVarIdSet)
\ is a run (lib/runs.fs), its membership lib/runs.fs's run-has?.
\ Public words:
\   lf-forbidden-set ( targets -- fvars )  mkGeneralizationForbiddenSet
\       (GeneralizeVars.lean:18-49) from the empty set: for each target
\       that is no free variable, the locals the type of it
\       (instantiated) names, syntactically (collectFVars: a local in an
\       open metavariable's context is not named); then each
\       free-variable target in order that is not in the set yet, with
\       the locals its declaration names the same way (its type, and its
\       value when it is a let that is no have: LocalDecl.value?, each
\       instantiated). As Lean's loop, a local added for a target's
\       declaration is not visited in turn (visit adds it to the set and
\       to todo, and loop skips a member): the set holds the targets'
\       direct dependencies only.
\   lf-fvars-to-generalize ( targets forbidden -- fvars )
\       getFVarSetToGeneralize (:62-71, ignoreLetDecls false): each local
\       of the context in order that is not in forbidden, no auxiliary
\       declaration and no instance binder, and whose declaration
\       (findLocalDeclDependsOn: its type, and its value unless it is a
\       have) names a free-variable target or a local taken before it; in
\       the context's order.
\   lf-fvars-sorted ( fvars -- fvars' )  sortFVarIds: the locals of the
\       context that fvars holds, in the context's order (a free variable
\       not in the context, which Lean sorts first, is left out: no
\       caller has one).
\ Lean call list: instantiateMVars -> lf-instantiate!; collectFVars ->
\ term-find.fs's lf-term-has? of each local; LocalDecl.value? ->
\ lf-fvar-let?, lf-fvar-value; findLocalDeclDependsOn ->
\ lf-local-depends-on? (goals.fs); FVarIdSet.contains -> run-has?;
\ LocalDecl.isAuxDecl -> lf-local-aux?, binderInfo.isInstImplicit ->
\ lf-local-binder (lctx-views.fs).
\ Example (in a goal's context with n : Nat, h : n = 0, both targets'
\ dependents): n lf-run1 lf-forbidden-set gives n alone (its type Nat
\ names no local); n lf-run1 0 lf-fvars-to-generalize gives h.
\ Untrusted: the kernel checks the term induction builds.
\ State: one context record per call (mgv-frames), so a word may run
\ inside another's test.

require ../../lib/lib.fs
require ../../lib/runs.fs
require ../../lib/slab.fs
require ../../lib/context.fs
require ../mvars.fs
require ../lctx-views.fs
require ../goals.fs
require ../meta-spine.fs
require ../term-find.fs
require ../meta-must.fs

base @ decimal

begin-structure /mgv
  field: mgv-set       \ the set being built
  field: mgv-x         \ the test's value (a type, a target, a set)
  field: mgv-test      \ ( x fvar -- x flag ): a local to add
  field: mgv-forbid    \ the locals getFVarSetToGeneralize leaves
end-structure
/mgv context-slab: mgv-frames
: mgv ( -- frame ) mgv-frames slab-last ;
: mgv-has? ( fvar -- flag ) mgv mgv-set @ run-has? ;
: mgv+ ( fvar -- ) mgv mgv-set lf-run+! ;

\ Each local of the context that is not in the set and passes the test,
\ added in the context's order.
: mgv-test? ( fvar -- flag ) mgv mgv-x @ swap mgv mgv-test @ execute nip ;
: mgv-at ( k -- outcome )
  lf-mctx-fvar dup mgv-has? if drop outcome-ok exit then
  dup mgv-test? if mgv+ else drop then outcome-ok ;
: mgv-sweep ( x xt -- )
  mgv mgv-test ! mgv mgv-x ! lf-mctx-view lf-view-count ['] mgv-at ok-each lf-must ;

\ ---- mkGeneralizationForbiddenSet: collectFVars, which is syntactic (a
\ local in an open metavariable's context does not count, unlike
\ dependsOn's), of a target's type and of a visited declaration's type
\ and let value, each instantiated.
: mgv-names? ( e fvar -- e flag ) over swap lf-term-has? lf-must ;
: mgv-collect ( e -- ) lf-instantiate! ['] mgv-names? mgv-sweep ;
: mgv-type-locals ( e -- outcome )
  dup lf-meta-fvar? if drop outcome-ok exit then lf-infer! mgv-collect outcome-ok ;
: mgv-value ( fvar -- ) dup lf-fvar-let? if lf-fvar-value mgv-collect else drop then ;
: mgv-visit ( e -- outcome )
  dup lf-meta-fvar? 0= over mgv-has? or if drop outcome-ok exit then
  dup mgv+ dup lf-fvar-type mgv-collect mgv-value outcome-ok ;
: mgv-forbidden ( targets -- fvars )
  0 mgv mgv-set ! dup ['] mgv-type-locals run-each lf-must
  ['] mgv-visit run-each lf-must mgv mgv-set @ ;
: lf-forbidden-set ( targets -- fvars ) mgv-frames ['] mgv-forbidden lf-with-record ;

\ ---- getFVarSetToGeneralize: s, the free-variable targets and each local
\ taken, in mgv-x; the locals taken in mgv-set; findLocalDeclDependsOn,
\ dependsOn's "may" dependency included.
: mgv-decl-names? ( f fvar -- f flag ) over swap lf-local-depends-on? lf-must ;
: mgv-skip? ( local -- flag )
  dup lf-local-aux? swap lf-local-binder lf-binder-instance = or ;
: mgv-on-s? ( fvar -- flag ) mgv mgv-x @ ['] mgv-decl-names? run-any? nip ;
: mgv-take ( fvar -- ) dup mgv+ mgv mgv-x lf-run+! ;
: mgv-left? ( local -- flag )
  dup lf-local-fvar mgv mgv-forbid @ run-has? if drop true else mgv-skip? then ;
: mgv-gen-at ( k -- outcome )
  lf-mctx-view swap lf-view-local dup mgv-left? if drop outcome-ok exit then
  lf-local-fvar dup mgv-on-s? if mgv-take else drop then outcome-ok ;
: mgv-to-generalize ( targets forbidden -- fvars )
  mgv mgv-forbid ! ['] lf-meta-fvar? run-filter lf-must mgv mgv-x ! 0 mgv mgv-set !
  lf-mctx-view lf-view-count ['] mgv-gen-at ok-each lf-must mgv mgv-set @ ;
: lf-fvars-to-generalize ( targets forbidden -- fvars )
  mgv-frames ['] mgv-to-generalize lf-with-record ;

\ ---- sortFVarIds.
: mgv-in? ( fvars fvar -- fvars flag ) over run-has? ;
: mgv-sorted ( fvars -- fvars' ) 0 mgv mgv-set ! ['] mgv-in? mgv-sweep mgv mgv-set @ ;
: lf-fvars-sorted ( fvars -- fvars' ) mgv-frames ['] mgv-sorted lf-with-record ;

base !
