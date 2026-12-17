\ Eliminators of the tactic library (docs/design/TACTIC_PLUGINS.md 2.4;
\ plan 9.4.8l-I, commit C4): Lean 4.35.0's Meta/Tactic/ElimInfo.lean
\ (getElimExprInfo :57, getCustomEliminator? :276) and Elab/Tactic/
\ Induction.lean (getInductiveValFromMajor :770, mkElimApp :165,
\ setMotiveArg :249), the goal operations under induction (tactics/
\ induction.fs; cases later). Each failure throws (meta-must.fs), as
\ Lean's do.
\   lf-elim-for ( target induction? -- d )  the eliminator of the target
\       (a free variable; Lean's major premise): the elaboration data's
\       induction eliminator (induction? true; else its cases eliminator)
\       for the head constant of the target's type, instantiated and
\       head-beta reduced (getCustomEliminator?: Nat.recAux for Nat); else
\       the type put through whnf must be an inductive type (error 205,
\       Lean's text, its explanation naming the tactic, induction or
\       cases as the flag says, with its hints for a proposition or a type
\       universe, then the main goal), under induction neither mutual nor
\       nested (209, Lean's text and its hint; cases takes both, as
\       getElimNameInfo's `induction &&` tests say), and its recursor
\       C.rec (C.casesOn for induction? false) is the eliminator; cases'
\       header is 646's, "Tactic `cases` failed"
\   lf-elim-info ( d -- info )  getElimExprInfo, read from d's declared
\       type: past its pis, the motive applied to the targets, all bound
\       variables (a complex motive argument: 99); the alternatives are
\       the other explicit binders (their kinds from the declaration's
\       data, lf-menv-kind@: unknown 99), each named as its binder, with as
\       many fields as its domain has pis. info is a run (lib/runs.fs, a
\       value that never changes): d, the binders, the motive's position,
\       the targets' count and positions (the motive's argument order),
\       then name, position and fields per alternative
\   lf-elim-targets# ( info -- n ), lf-elim-target-pos ( info i -- k )
\       the targets (ElimInfo.targetsPos): an index target before the major
\   lf-elim-targets ( info target -- targets )  addImplicitTargets
\       (ElimInfo.lean:101-133) of the one explicit target: the
\       eliminator's type at new level metavariables walked binder by
\       binder (its declared binders: Lean's whnfD of each is the pi
\       itself), a target binder that is explicit the target (its type
\       defeq the binder's, else Lean's "Target ... has type": 99; a
\       second explicit one, Lean's "Insufficient number of targets":
\       99), an implicit one a new natural metavariable; the others new
\       metavariables; the target taken (else Lean's "Extra targets": 99)
\       and each implicit target assigned by the end (else Lean's "Failed
\       to infer implicit target": 99), the targets instantiated, a run in
\       binder order
\   lf-instantiate-run ( run -- run' )  each term of a run instantiated
\       (targets.mapM instantiateMVars)
\   lf-elim-decl ( info -- d ), lf-elim-alts# ( info -- n ),
\   lf-elim-alt-name lf-elim-alt-pos lf-elim-alt-fields ( info k -- x )
\       alternative k's name, binder position and number of fields (ElimAltInfo)
\   lf-elim-alt-kinds ( info k -- addr n )  the kinds of alternative k's
\       fields, from the eliminator's declared type (meta-env.fs's
\       lf-menv-kinds-in: valid until its next call)
\   lf-elim-alt-find ( info name -- k true | false )  the alternative of
\       that name (Lean's alts.findFinIdx?)
\   lf-elim-app ( info target tag -- f alts motive )  mkElimApp in the
\       current context: the eliminator at new level metavariables,
\       applied binder by binder (whnf where no pi is left: 93 when none
\       comes), the motive a new synthetic opaque metavariable; the target,
\       its type defeq the binder's (99 otherwise); lf-elim-app-n ( info
\       targets tag -- f alts motive ) the same with a run of targets, one
\       per target binder in order (fewer or more: 99); an alternative a new
\       goal of the binder's type named tag.NAME (goal.fs's
\       lf-name-append-tag, Lean's appendTag); an implicit binder a natural
\       metavariable (an instance binder: 99); alts the alternatives'
\       goals in order, a run
\   lf-elim-set-motive ( goal motive target -- )  setMotiveArg: fun x =>
\       goal's type with the target abstracted (telescope.fs's
\       lf-mk-lambda-fvars: x named and of the kind of the target's local),
\       its type defeq the motive's (else error 212 with the motive, its
\       type and the motive's, Lean's text), the motive assigned;
\       lf-elim-set-motive-n ( goal motive targets -- ) the same over a
\       run of targets (fun xs => goal's type, cases' new variables)
\   Shared with Meta induction and cases (meta-induction.fs, cases.fs):
\   lf-decl-telescope ( d -- info concl ) a run of d and its type's
\       binders, and the conclusion past them (forallTelescope);
\       lf-bvar-binder ( n bvar -- k ) the binder that a bound variable
\       of the conclusion names, of n; lf-decl-suffix ( d c-addr u -- d' )
\       the declaration named d's name then the part (C.rec, C.casesOn):
\       none, not supported (99), an environment that lacks it;
\       lf-decl-suffix? ( d c-addr u -- d' true | false ) the same, false
\       for none (cases.fs's Meta refusal)
\ Errors are thrown as authoring errors at the step running
\ (tactic-run.fs's lf-tac-stop and lf-tac-fail), Meta failures as
\ outcomes (meta-must.fs). Not ported: complex motive arguments and a
\ target's coercion (99).
\ Untrusted: only the kernel's check of the finished term decides.
\ State: mit-frames, mea-frames and mes-frames (addImplicitTargets',
\ mkElimApp's and setMotiveArg's frames, one per call open, meta-must.fs's
\ lf-with-record) and mes-cells (setMotiveArg's variables), in the
\ checker context (ADR 0009); no other. Loads in decimal whatever BASE
\ is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../../lib/lib.fs
require ../../lib/slab.fs
require ../../lib/runs.fs
require ../../lib/context.fs
require ../../core/terms.fs
require ../../core/input.fs
require ../../core/local-context.fs
require ../../present/binder-table.fs
require ../../author/errors.fs
require ../../author/declarations.fs
require ../mvars.fs
require ../goals.fs
require ../instantiate.fs
require ../meta-env.fs
require ../meta-spine.fs
require ../term-eqv.fs
require ../elab-data.fs
require ../whnf.fs
require ../infer.fs
require ../tactic-run.fs
require ../tactic-msg.fs
require ../meta-must.fs
require ../app-builder.fs
require ../telescope.fs
require ./goal.fs

\ ---- The information: a run of mel-head# cells, d, the binders, the
\ motive's position, the targets' count and positions, then mel-alt-cells
\ per alternative, its name, position and fields (review tactic-move-c4
\ M2: the layout named here, read only through these words).
3 constant mel-alt-cells    \ an alternative's name, position and fields
: lf-elim-decl ( info -- d ) 0 run@ ;
: mel-binders ( info -- n ) 1 run@ ;
: mel-motive-at ( info -- k ) 2 run@ ;
: lf-elim-targets# ( info -- n ) 3 run@ ;
: lf-elim-target-pos ( info i -- k ) 4 + run@ ;
: mel-head# ( info -- n ) lf-elim-targets# 4 + ;
: mel-pos= ( info k i -- info k flag ) 2 pick swap lf-elim-target-pos over = ;
: mel-target? ( info k -- flag ) over lf-elim-targets# ['] mel-pos= any? nip nip ;
: lf-elim-alts# ( info -- n ) dup run-count swap mel-head# - mel-alt-cells / ;
: mel-alt@ ( info k field -- x ) swap mel-alt-cells * + over mel-head# + run@ ;
: lf-elim-alt-name ( info k -- name ) 0 mel-alt@ ;
: lf-elim-alt-pos ( info k -- pos ) 1 mel-alt@ ;
: lf-elim-alt-fields ( info k -- n ) 2 mel-alt@ ;
: lf-elim-alt-kinds ( info k -- addr n )
  over lf-elim-decl -rot lf-elim-alt-pos lf-menv-kinds-in ;
: lf-elim-alt-find ( info name -- k true | false )
  over lf-elim-alts# 0 ?do over i lf-elim-alt-name over = if 2drop i true unloop exit then
  loop 2drop false ;

\ ---- getCustomEliminator?: the data's eliminator for the head constant.
: mel-custom ( name induction? -- d true | false )
  swap lf-menv-data-decl 0= if drop false exit then
  swap if elab-induction else elab-cases then elab-eliminator-for 0= if false exit then
  elab-eliminator@ nip lf-menv-of-data lf-must true ;
: mel-custom? ( target induction? -- d true | false )
  swap lf-infer! lf-instantiate! lf-meta-head-beta lf-must lf-meta-head-name
  if swap mel-custom else drop false then ;

\ ---- getInductiveValFromMajor: not an inductive type (205): Lean's text
\ with its hints (majorType.isProp and .isType: Sort 0; a Sort of a succ
\ level), then the main goal. The explanation names the tactic (Lean's
\ tacticName, Induction.lean:776): induction, or cases for induction?
\ false.
: mel-succ-sort? ( t -- flag )
  dup lf-tag-symbolic-sort lf-term-tag? 0= if lf-sort? exit then
  lf-term-first@ lf-level-tag@ lf-level-tag-succ = ;
: mel-prop-hint. ( -- )
  s\" \n\nConsider using the 'by_cases' tactic, which does true/false " lf-pp-emit
  s" reasoning for propositions." lf-pp-emit ;
: mel-type-hint. ( -- )
  s\" \n\nType universes are not inductive types, and type-constructor-based " lf-pp-emit
  s" reasoning is not possible. This is a strong limitation. " lf-pp-emit
  s" According to Lean's underlying theory, the only provable " lf-pp-emit
  s" distinguishing feature of types is their cardinalities." lf-pp-emit ;
: mel-sort-hint. ( t -- )
  dup lf-prop? if drop mel-prop-hint. exit then mel-succ-sort? if mel-type-hint. then ;
: mel-tactic ( induction? -- c-addr u ) if s" induction" else s" cases" then ;
: mel-tactic. ( c-addr u -- c-addr u ) 2dup lf-pp-emit ;
: mel-custom. ( c-addr u -- )
  s" for applying custom " lf-pp-emit mel-tactic. s"  principles with a " lf-pp-emit
  s" 'using' clause or a registered '@[" lf-pp-emit lf-pp-emit
  s" _eliminator]' theorem. " lf-pp-emit ;
: mel-explanation. ( induction? -- )
  mel-tactic s\" \n\nExplanation: the `" lf-pp-emit mel-tactic.
  s" ` tactic is for constructor-based reasoning as well as " lf-pp-emit mel-custom. ;
: mel-unregistered. ( -- )
  s" The above type neither is an inductive type " lf-pp-emit
  s" nor has a registered theorem." lf-pp-emit ;
: mel-explain. ( t induction? -- outcome )
  mel-explanation. mel-unregistered. mel-sort-hint. outcome-ok ;
: mel-goal. ( -- outcome ) lf-main-goal ok-then? if lf-tac-goal-below. then ;
: mel-major. ( t induction? -- outcome )
  over lf-tac-indented. dup ok? 0= if nip nip exit then
  drop mel-explain. ['] mel-goal. ok-and ;
646 lfa-lean s" Tactic `cases` failed: major premise type is not an inductive type"
  lfa-code: lfa-e-cases-not-inductive
: mel-not-ind-code ( induction? -- code )
  if lfa-e-tac-not-inductive else lfa-e-cases-not-inductive then ;
: mel-not-inductive ( t induction? -- )
  dup >r 2 ['] mel-major. lf-tac-detail-n r> mel-not-ind-code lf-tac-stop ;
: mel-inductive ( t -- d true | false ) lf-meta-head lf-match-const-induct ;
\ Mutual or nested (209): Lean's text and its hint, under induction only
\ (Induction.lean:833-836: cases takes C.casesOn of any inductive type).
: mel-kind. ( t c-addr u -- outcome )
  s"  `" lf-pp-emit rot lf-meta-head-args drop lf-const-name lf-pp-name
  s" ` because it is " lf-pp-emit lf-pp-emit outcome-ok ;
: mel-mutual. ( t -- outcome ) s" mutually inductive" mel-kind. ;
: mel-nested. ( t -- outcome ) s" a nested inductive type" mel-kind. ;
: mel-hint. ( x -- outcome )
  drop s\" \nHint: Consider using the `cases` tactic instead" lf-pp-emit outcome-ok ;
: mel-unsupported ( t xt -- )
  lf-tac-inline 0 ['] mel-hint. lf-tac-detail lfa-e-tac-mutual lf-tac-stop ;
: mel-simple ( t d -- t d )
  dup lf-menv-data ?dup 0= if lfa-e-tac-meta lf-tac-fail then
  dup lf-ity-all@ nip 1 <> if drop over ['] mel-mutual. mel-unsupported then
  lf-ity-nested lf-more-field if over ['] mel-nested. mel-unsupported then ;
\ The declaration named d's name then part: none, not supported (99).
: lf-decl-suffix? ( d c-addr u -- d' true | false )
  rot lf-menv-name -rot lfa-intern-part lf-menv-find? ;
: lf-decl-suffix ( d c-addr u -- d' ) lf-decl-suffix? 0= if lf-tac-unported then ;
: mel-rec ( d induction? -- d' ) if s" rec" else s" casesOn" then lf-decl-suffix ;
: mel-checked ( t d induction? -- t d ) if mel-simple then ;
\ The inductive type of the target's type, its refusals checked (205
\ throws with the flag's tactic named).
: mel-inductive-of ( target induction? -- d )
  swap lf-infer! lf-whnf! dup mel-inductive 0= if swap mel-not-inductive then
  rot mel-checked nip ;
: mel-recursor ( target induction? -- d ) tuck mel-inductive-of swap mel-rec ;
: lf-elim-for ( target induction? -- d )
  2dup mel-custom? if nip nip exit then mel-recursor ;

\ ---- getElimExprInfo, from d's declared type: the motive (a bound
\ variable) applied to bound variables only, the targets.
: mel-bvar-at? ( t i -- t flag ) over swap lf-meta-app-arg lf-term-bvar? ;
: mel-shape? ( concl -- flag )
  dup lf-meta-head-args 0> swap lf-term-bvar? and 0= if drop false exit then
  dup lf-meta-args# ['] mel-bvar-at? all? nip ;
: lf-bvar-binder ( n bvar -- k ) lf-term-first@ - 1- ;
: mel-at ( info bvar -- info k ) over mel-binders swap lf-bvar-binder ;
: mel-target+ ( info concl i -- info' concl )
  over swap lf-meta-app-arg swap >r mel-at lf-run+ r> ;
: mel-ends ( info concl -- info' )
  dup mel-shape? 0= if lf-tac-unported then
  tuck lf-meta-head mel-at lf-run+ over lf-meta-args# lf-run+ swap
  dup lf-meta-args# 0 ?do i mel-target+ loop drop ;
: mel-special? ( info k -- flag )   \ the motive's binder or a target's
  2dup swap mel-motive-at = if 2drop true else mel-target? then ;
: mel-kind ( info k -- kind )
  swap lf-elim-decl swap lf-menv-kind@ 0= if lf-tac-unported then ;
: mel-alt? ( info k -- flag )   \ explicit, neither the motive nor the target
  2dup mel-special? if 2drop false exit then mel-kind lf-binder-default = ;
: mel-alt+ ( info pi k -- info' )
  >r tuck lf-binder-name lf-run+ r> lf-run+ swap lf-term-first@ lf-meta-forall-body# nip
  lf-run+ ;
: mel-binder ( info pi k -- info' )
  >r over r@ mel-alt? r> swap if mel-alt+ else 2drop then ;
: mel-alts ( info -- info' )
  dup lf-elim-decl lf-menv-type over mel-binders 0 ?do
    tuck i mel-binder swap lf-term-second@ loop drop ;
: lf-decl-telescope ( d -- info concl )   \ d and how many binders, and the conclusion
  0 over lf-run+ swap lf-menv-type lf-meta-forall-body# rot swap lf-run+ swap ;
: lf-elim-info ( d -- info ) lf-decl-telescope mel-ends mel-alts ;

\ ---- addImplicitTargets of one explicit target: a frame per call open.
begin-structure /mit
  field: mit-info        \ the eliminator's information
  field: mit-target      \ the explicit target
  field: mit-taken       \ whether it was taken
  field: mit-type        \ the eliminator's type so far
  field: mit-out         \ the targets so far, a run
  field: mit-mvars       \ the implicit targets' metavariables, a run
end-structure
/mit context-slab: mit-frames
: mit ( -- frame ) mit-frames slab-last ;
: mit-info@ ( -- info ) mit mit-info @ ;
: mit-out+ ( x -- x ) dup mit mit-out lf-run+! ;
: mit-mvar ( pi -- mvar ) lf-term-first@ mv-natural lf-mvar-new lf-must ;
\ The explicit target, its type defeq the binder's (Lean's "Invalid
\ target" and "Insufficient number of targets": 99).
: mit-explicit ( pi -- x )
  mit mit-taken @ if lf-tac-unported then true mit mit-taken !
  lf-term-first@ mit mit-target @ dup >r lf-infer! lf-defeq! 0= if lf-tac-unported then
  r> ;
: mit-implicit ( pi -- x ) mit-mvar dup mit mit-mvars lf-run+! ;
: mit-target-arg ( pi k -- x )
  mit-info@ swap mel-kind lf-binder-default = if mit-explicit else mit-implicit then
  mit-out+ ;
: mit-arg ( pi k -- x )
  mit-info@ over mel-target? if mit-target-arg else drop mit-mvar then ;
\ (A binder of the declared type, counted by mel-binders: a pi already.)
: mit-pi ( -- pi ) mit mit-type @ ;
: mit-step ( k -- ) mit-pi tuck swap mit-arg lf-meta-open lf-must mit mit-type ! ;
\ The target taken (Lean's "Extra targets") and every implicit one
\ assigned (Lean's "Failed to infer implicit target"): else 99.
: mit-check ( -- )
  mit mit-taken @ 0= if lf-tac-unported then
  mit mit-mvars @ ['] lf-goal-unassigned? run-any? if lf-tac-unported then ;
: mit-inst+ ( acc run i -- acc' run )
  over swap run@ lf-instantiate! rot swap lf-run+ swap ;
: lf-instantiate-run ( run -- run' ) 0 swap dup run-count 0 ?do i mit-inst+ loop drop ;
: mit-instantiated ( -- targets ) mit mit-out @ lf-instantiate-run ;
: mit-run ( -- targets )
  mit-info@ lf-elim-decl lf-meta-const-fresh lf-must lf-infer! mit mit-type !
  mit-info@ mel-binders 0 ?do i mit-step loop mit-check mit-instantiated ;
: mit-framed ( info target -- targets ) mit mit-info cell-pair! mit-run ;
: lf-elim-targets ( info target -- targets ) mit-frames ['] mit-framed lf-with-record ;

\ ---- mkElimApp: a frame per call (lf-with-record), in the current context.
begin-structure /mea
  field: mea-info        \ the eliminator's information
  field: mea-targets     \ the targets, a run
  field: mea-taken       \ how many were taken
  field: mea-tag         \ the goal's tag, the alternatives' tags' parent
  field: mea-f           \ the eliminator applied so far
  field: mea-ftype       \ and its type
  field: mea-alts        \ the alternatives' goals so far, a run
  field: mea-motive      \ the motive's metavariable
end-structure
/mea context-slab: mea-frames
: mea ( -- frame ) mea-frames slab-last ;
: mea-info@ ( -- info ) mea mea-info @ ;
: mea-motive-arg ( pi -- arg )
  lf-term-first@ mv-opaque lf-mvar-new lf-must dup mea mea-motive ! ;
: mea-targets# ( -- n ) mea mea-targets @ run-count ;
: mea-take ( -- t )
  mea mea-taken @ dup mea-targets# < 0= if lf-tac-unported then
  mea mea-targets @ swap run@ 1 mea mea-taken +! ;
: mea-target-arg ( pi -- arg )
  mea-take tuck lf-infer! >r lf-term-first@ r> lf-tac-defeq lf-must
  0= if lf-tac-unported then ;
: mea-implicit ( pi k -- arg )
  mea-info@ swap mel-kind lf-binder-instance = if lf-tac-unported then
  lf-term-first@ mv-natural lf-mvar-new lf-must ;
\ The next alternative (one per explicit binder, in order) is at k.
: mea-next ( -- k ) mea mea-alts @ run-count ;
: mea-alt? ( k -- flag )
  mea-next dup mea-info@ lf-elim-alts# < if mea-info@ swap lf-elim-alt-pos = exit then
  2drop false ;
: mea-alt-tag ( -- tag )
  mea mea-tag @ mea-info@ mea-next lf-elim-alt-name lf-name-append-tag ;
: mea-alt ( pi -- arg )
  lf-term-first@ mea-alt-tag lf-mctx-view lf-goal-new lf-must dup mea mea-alts lf-run+! ;
: mea-arg ( pi k -- arg )
  dup mea-info@ mel-motive-at = if drop mea-motive-arg exit then
  dup mea-info@ swap mel-target? if drop mea-target-arg exit then
  dup mea-alt? if drop mea-alt else mea-implicit then ;
: mea-pi ( -- pi )
  mea mea-ftype @ lf-meta-whnf-forall lf-must dup lf-term-pi? 0= if
    lfa-e-tac-meta lf-tac-fail then ;
: mea-applied ( pi arg -- )
  dup mea mea-f @ swap lf-mk-app mea mea-f ! lf-meta-open lf-must mea mea-ftype ! ;
: mea-start ( -- )
  mea-info@ lf-elim-decl lf-meta-const-fresh lf-must dup mea mea-f ! lf-infer!
  mea mea-ftype ! ;
: mea-all-taken ( -- ) mea mea-taken @ mea-targets# <> if lf-tac-unported then ;
: mea-run ( -- f alts motive )
  mea-start mea-info@ mel-binders 0 ?do mea-pi dup i mea-arg mea-applied loop
  mea-all-taken mea mea-f @ mea mea-alts @ mea mea-motive @ ;
: mea-framed ( info targets tag -- f alts motive )
  mea mea-tag ! mea mea-targets ! mea mea-info ! mea-run ;
: lf-elim-app-n ( info targets tag -- f alts motive )
  mea-frames ['] mea-framed lf-with-record ;
: lf-elim-app ( info target tag -- f alts motive ) >r lf-run1 r> lf-elim-app-n ;

\ ---- setMotiveArg: fun x => the goal's type over the target (Lean's
\ mkLambdaFVars targets type: the target outside the current context is
\ invalid), a frame per call holding the target as mkLambdaFVars' xs.
begin-structure /mes
  field: mes-targets     \ the targets (the xs), a run
end-structure
/mes context-slab: mes-frames
1 cells context-slab: mes-cells
: mes ( -- frame ) mes-frames slab-last ;
: mes-n ( -- n ) mes mes-targets @ run-count ;
: mes-fill ( addr -- addr ) mes-n 0 ?do mes mes-targets @ i run@ over i cells + ! loop ;
: mes-abstract ( type addr -- lam ) mes-fill mes-n lf-mk-lambda-fvars ;
: mes-lam ( goal -- lam ) lf-goal-type mes-n mes-cells ['] mes-abstract lf-with-cells ;
\ The motive's inferred type against the motive metavariable's: unequal
\ is error 212 with the motive and Lean's mkHasTypeButIsExpectedMsg
\ (Induction.lean:271-273; tactic-msg.fs's lf-tac-type-mismatch).
: mes-types ( motive lam -- motive lam inferred expected )
  over lf-goal-type over lf-infer! swap ;
: mes-fits ( motive lam -- motive lam )
  mes-types 2dup lf-tac-defeq lf-must if 2drop exit then
  2>r dup 2r> lfa-e-tac-elim-motive lf-tac-type-mismatch ;
: mes-framed ( goal motive targets -- )
  mes mes-targets ! swap mes-lam mes-fits lf-mvar-assign lf-must ;
: lf-elim-set-motive-n ( goal motive targets -- )
  mes-frames ['] mes-framed lf-with-record ;
: lf-elim-set-motive ( goal motive target -- ) lf-run1 lf-elim-set-motive-n ;
base !   \ the BASE this file was loaded with
