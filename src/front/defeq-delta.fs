\ Lazy delta reduction of the front end's unification (plan S2, merge A;
\ docs/design/S2_INTERFACE.md §2): a port of Lean 4.35.0's isDefEqDelta
\ and its helpers (Lean/Meta/ExprDefEq.lean:1544-1849), at Lean's place in
\ isExprDefEqExpensive (2410-2421: after whnfCore, isDefEqNat and
\ isDefEqOffset, before structure eta and isDefEqApp), as an activation of
\ front/defeq.fs's machine: it sets defeq.fs's de-delta-x, uses that
\ machine's registers and steps (de-*), and runs under its checkpoints,
\ fuel and the --elab-fuel budget. Every comparison it makes is a call of
\ isExprDefEqAux on the machine's heap stack (no host recursion, plan
\ 6.2.0 (b)); unfolding one side is front/whnf.fs's lf-meta-unfold
\ (unfoldDefinition?), whnfCore lf-whnf-core, both at the activation's
\ transparency. The answer is an LBool:
\ - candidates (isDeltaCandidate?): a side whose head is a constant that
\   getUnfoldableConst? gives (meta-env.fs's lf-menv-unfoldable); none:
\   undef; one: that side unfolded and compared with the other
\   (isDefEqLeft, isDefEqRight), undef when it does not unfold;
\ - two of one name (unfoldBothDefEq, 1697): two constants equal when
\   their universe levels are, else both unfolded; two applications by
\   tryHeuristic (1632: when the head is a non-trivial regular definition
\   (isNonTrivialRegular: height above 2, or a value that is not simple
\   after its lambdas), a matcher, or either side holds a metavariable:
\   arguments then levels under a checkpoint, defeq.fs's isDefEqApp
\   activation), else each side that unfolds; anything else false;
\ - two names (unfoldNonProjFnDefEq, 1807): a class projection unfolded
\   and whnfCore'd until its head is the other side's constant
\   (packedInstanceOf?), first on the left, then on the right; else a
\   projection function on one side only unfolds the other side; else
\   unfoldReducibleDefEq (1769: above reducible transparency a reducible
\   side alone unfolds first), then unfoldDefEq (1748: without
\   metavariables the side of greater definitional height unfolds first,
\   ReducibilityHints.lt), then unfoldComparingHeadsDefEq (1726: a side
\   whose unfolding has the other's head symbol alone, else both).
\ Each fallback runs where Lean's does when a side does not unfold.
\ lf-delta-unfolded ( e -- ) is called with each term a step of this
\ file unfolds, before it unfolds (Meta's delta trace, for the
\ elaborator's tests: front/elab-pending.fs's trace sets it); by default
\ it does nothing.
\ Untrusted and fail-closed: a fact meta-env.fs does not have
\ (reducibility, projection, matcher, a text declaration's height) or a
\ step whnf.fs answers unsupported aborts the comparison unsupported,
\ never a guess. Outcomes are defeq.fs's.
\ Reuse: defeq.fs's machine for every comparison and checkpoint, whnf.fs
\ for unfolding and whnfCore, meta-env.fs for every fact, lib/walk.fs for
\ isSimple's walk.
\ State: the walk dd-walker (isSimple's pending terms; lib/walk.fs), in
\ the checker context (ADR 0009); the registers x and y of the activation
\ hold the two candidates' declarations (-1: none). Loads in decimal
\ whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../core/terms.fs
require ../core/projections.fs
require ../core/literals.fs
require ../core/string-literals.fs
require ../core/local-context.fs
require ../core/mvar-leaves.fs
require ../core/tagged-sort-boundary.fs
require ../core/constant-term-boundary.fs
require ../core/input.fs
require ./meta-config.fs
require ./meta-env.fs
require ./meta-spine.fs
require ./whnf.fs
require ./defeq.fs

lf-walk-room context-walk: dd-walker

\ ---- Unfolding and comparing.
defer lf-delta-unfolded ( e -- )   \ a trace's hook; nothing by default
' drop is lf-delta-unfolded
: dd-noted ( e e' flag -- e' flag ) rot over if lf-delta-unfolded else drop then ;
: dd-unfold ( e -- e' flag )
  dup ['] lf-meta-unfold de-mode-at c" unfoldDefinition?" de-as de-must and dd-noted ;
: dd-compare ( t s -- ) ['] de-pass de-solve ;
: dd-undef ( -- ) lf-lb-undef de-return ;
: dd-flag ( flag outcome -- flag ) c" lazy delta: declaration facts" de-as de-must and ;
: dd-same-head? ( a b -- flag ) lf-meta-head swap lf-meta-head de-same-const? ;

\ ---- Candidates in x and y.
: dd-candidate ( t -- d flag )
  lf-meta-head dup lf-term-const? 0= if drop -1 false exit then
  lf-const-name df df-mode @ lf-menv-unfoldable dd-flag ;
: dd-cand! ( t addr -- ) swap dd-candidate 0= if drop -1 then swap ! ;
: dd-t? ( -- flag ) de-x 0< 0= ;
: dd-s? ( -- flag ) de-y 0< 0= ;

\ ---- One side unfolds and is compared with the other; when it does not
\ unfold, the step xt (Lean's fallback at that place).
: dd-t-or ( xt -- ) de-t dd-unfold if nip de-s dd-compare else drop execute then ;
: dd-s-or ( xt -- ) de-s dd-unfold if nip de-t swap dd-compare else drop execute then ;
: dd-left ( -- ) ['] dd-undef dd-t-or ;
: dd-right ( -- ) ['] dd-undef dd-s-or ;

\ ---- unfoldComparingHeadsDefEq.
: dd-heads-both ( tNew sNew -- )
  de-t over dd-same-head? if nip de-t swap then dd-compare ;
: dd-heads-new ( tNew -- )
  dup de-s dd-same-head? if de-s dd-compare exit then
  de-s dd-unfold if dd-heads-both else drop de-s dd-compare then ;
: dd-heads ( -- ) de-t dd-unfold if dd-heads-new else drop dd-right then ;

\ ---- unfoldDefEq: without metavariables, ReducibilityHints.lt (abbrev
\ below everything, a greater height below a smaller, regular below
\ opaque) as one key: abbrev max-n, regular its height, opaque -1; the
\ side of the greater key unfolds first.
: dd-rank ( hint height -- key )
  over lf-hint-regular = if nip exit then drop lf-hint-abbrev = if max-n else -1 then ;
: dd-key ( d -- key )
  dup lf-menv-hint-known? if lf-menv-hint dd-rank exit then
  drop c" lazy delta: a text declaration's hints" de-refuse 0 ;
: dd-first-t ( -- ) ['] dd-heads dd-t-or ;
: dd-first-s ( -- ) ['] dd-heads dd-s-or ;
: dd-mvars? ( -- flag ) de-t lf-meta-mvar-free? de-s lf-meta-mvar-free? and 0= ;
: dd-by-keys ( kt ks -- )
  2dup > if 2drop dd-first-t exit then < if dd-first-s else dd-heads then ;
: dd-defeq ( -- )
  dd-mvars? if dd-heads exit then
  de-x dd-key de-y dd-key de-aborted? if 2drop else dd-by-keys then ;

\ ---- unfoldReducibleDefEq: above reducible transparency a reducible side
\ alone unfolds first.
: dd-unfold-t ( -- ) ['] dd-defeq dd-t-or ;
: dd-unfold-s ( -- ) ['] dd-defeq dd-s-or ;
: dd-red? ( d -- flag ) lf-menv-reducible? dd-flag ;
: dd-one-of ( t? s? -- )
  de-aborted? if 2drop exit then
  2dup = if 2drop dd-defeq exit then drop if dd-unfold-t else dd-unfold-s then ;
: dd-reducible ( -- )
  df df-mode @ lf-tr-reducible = if dd-defeq exit then
  de-x dd-red? de-y dd-red? dd-one-of ;

\ ---- unfoldNonProjFnDefEq.
\ packedInstanceOf?: while e's head is a class projection function, e
\ unfolded and whnfCore'd, until its head is the constant other.
: dd-class-head? ( e -- flag )
  lf-meta-head dup lf-term-const? 0= if drop false exit then
  de-decl if lf-menv-proj-class? dd-flag else false then ;
: dd-packed-step ( e -- e' flag ) dd-unfold if de-whnf-c else false then ;
: dd-class-more? ( e -- flag ) dd-class-head? dup if drop de-spend? then ;
: dd-packed ( e other -- e' true | false )
  begin over dd-class-more? while
    swap dd-packed-step 0= if 2drop false exit then
    swap 2dup dd-same-head? if drop true exit then
  repeat 2drop false ;
: dd-proj? ( d -- flag ) lf-menv-proj-fn? dd-flag ;
: dd-proj-cases ( -- )
  de-x dd-proj? de-y dd-proj? de-aborted? if 2drop exit then
  2dup = if 2drop dd-reducible exit then drop if dd-unfold-s else dd-unfold-t then ;
: dd-non-proj ( -- )
  de-t de-s dd-packed if de-s dd-compare exit then de-aborted? if exit then
  de-s de-t dd-packed if de-t swap dd-compare exit then de-aborted? if exit then
  dd-proj-cases ;

\ ---- tryHeuristic's test: isNonTrivialRegular, a matcher, or a
\ metavariable on either side.
\ isSimple of the value after its lambdas (consumeDefnPreamble): only
\ applications and projections over bound and free variables,
\ metavariables, sorts and literals.
\ A walk of lib/walk.fs: a visit pushes an application's or projection's
\ parts; a simple leaf is ok; a binder, let or constant is rejected (not
\ simple); any other tag (an unsupported form) unsupported. The walk
\ spends the call's fuel.
lf-tag-bvar lf-tag-fvar lf-tag-mvar lf-tag-sort lf-tag-symbolic-sort lf-tag-lit
  lf-tag-str 7 lf-tags constant dd-simple-tags   \ isSimple's leaves
: dd-leaf? ( tag -- flag ) dd-simple-tags lf-tag-in? ;
lf-tag-lam lf-tag-pi lf-tag-let lf-tag-let-nondep lf-tag-constant 5 lf-tags
constant dd-false-tags
: dd-false? ( tag -- flag ) dd-false-tags lf-tag-in? ;
: dd-other ( tag -- outcome )
  dup dd-leaf? if drop outcome-ok exit then
  dd-false? if outcome-rejected else outcome-unsupported then ;
: dd-visit ( walk -- outcome )
  walk-node @ dup lf-term-tag@ case
    lf-tag-app of dup lf-term-first@ swap lf-term-second@ dd-walker walk-push2 endof
    lf-tag-projection of lf-proj-struct dd-walker walk-push-outcome endof
    >r drop r@ dd-other r> endcase ;
: dd-verdict ( outcome -- flag )
  dup outcome-rejected = if drop false exit then
  c" lazy delta: isSimple" de-as dup ok? if drop true else de-abort false then ;
: dd-simple? ( e -- flag )
  df df-fuel @ dd-walker walk-budget drop ['] dd-visit dd-walker walk-run
  dd-walker walk-fuel @ df df-fuel ! dd-verdict ;
: dd-preamble ( v -- e ) lf-meta-lambda-body ;
: dd-regular ( d height -- flag )
  2 > if drop true exit then
  lf-menv-value if dd-preamble dd-simple? 0= else outcome-invalid de-abort false then ;
\ An abbreviation: a class's projection function at reducible
\ transparency (backward.whnf.reducibleClassField, default true).
: dd-abbrev ( d -- flag )
  dup lf-menv-proj-fn? dd-flag 0= if drop false exit then
  lf-menv-proj-class? dd-flag df df-mode @ lf-tr-reducible = and ;
: dd-nontrivial? ( d -- flag )
  dup lf-menv-hint-known? 0= if drop c" lazy delta: a text declaration's hints" de-refuse
  false exit then
  dup lf-menv-hint over lf-hint-regular = if nip dd-regular exit then
  drop lf-hint-abbrev = if dd-abbrev else drop false then ;
: dd-heuristic-of? ( d -- flag )   \ d: the head's declaration
  dd-mvars? if drop true exit then dup dd-nontrivial? dup de-aborted? or if nip exit then
  drop lf-menv-matcher? dd-flag ;
: dd-heuristic? ( -- flag ) de-x dd-heuristic-of? ;

\ ---- unfoldBothDefEq. unfoldBoth: each side unfolded, or itself; true
\ when one of them unfolded, else neither is left.
: dd-unfold-both ( -- t' s' true | false )
  de-t dd-unfold drop de-s dd-unfold drop 2dup de-s = swap de-t = and
  if 2drop false else true then ;
: dd-pair ( -- ) dd-unfold-both if dd-compare else dd-undef then ;
\ tryHeuristic (isDefEqApp under a checkpoint) when flag, its answer to
\ k; else xt.
: dd-heur-or ( k xt flag -- )
  de-aborted? if drop 2drop exit then if drop ['] de-app de-call else nip execute then ;
: dd-heur-k ( r -- ) ['] dd-pair de-true-or ;
: dd-apps ( -- ) ['] dd-heur-k ['] dd-pair dd-heuristic? dd-heur-or ;
: dd-consts ( -- )
  de-t de-s de-levels lf-lb-true = if lf-lb-true de-return exit then
  de-t dd-unfold if de-s dd-unfold if dd-compare else 2drop dd-undef then
  else drop dd-undef then ;
: dd-same ( -- )
  de-t lf-term-const? de-s lf-term-const? and if dd-consts exit then
  de-t lf-meta-app? de-s lf-meta-app? and if dd-apps else lf-lb-false de-return then ;

\ ---- isDefEqDelta.
: dd-both ( -- ) de-t de-s dd-same-head? if dd-same else dd-non-proj then ;
: dd-delta ( -- )
  de-t df df-x dd-cand! de-s df df-y dd-cand! de-aborted? if exit then
  dd-t? dd-s? 2dup and if 2drop dd-both exit then
  if drop dd-right exit then if dd-left else dd-undef then ;
' dd-delta is de-delta-x

\ ---- isDefEqProjDelta (ExprDefEq.lean:2244-2261) on isDefEqDeltaStep
\ (2206-2240), one activation, defeq.fs's de-proj-delta-x: entered with
\ two projections of one structure and field (isDefEqProj checked it), it
\ runs on their structures, in t and s, the field's index in x. Both
\ whnfCore'd, then isDefEqQuick: true answers true, else the loop. A step
\ (isDefEqDeltaStep) takes both sides' candidates (isDeltaCandidate?,
\ dd-candidate; on the stack, -1 for none): none on either side is
\ unknown; one, that side unfolds; two, the side whose hints compare lower
\ (ReducibilityHints.compare: dd-key's greater key) unfolds, or, of one
\ rank, one name and both applications, tryHeuristic (dd-heuristic-of?,
\ defeq.fs's isDefEqApp under a checkpoint) answers true (eq), else both
\ unfold (unfoldBoth); a side that does not unfold, unknown (unfoldBoth:
\ the other side's alone). Each unfolding goes on with k: both whnfCore'd
\ and isDefEqQuick, true eq, false diff, undef cont (the next step, one of
\ the call's fuel). eq answers true; unknown and diff tryReduceProjs: both
\ sides projected (defeq.fs's projectCore?) and compared when both reduce,
\ else the two sides themselves (isExprDefEqAux), the answer passed on.
: dd-pd-reduce ( -- )   \ tryReduceProjs
  de-t de-x de-project if de-s de-x de-project if dd-compare exit then drop then
  de-t de-s dd-compare ;
: dd-pd-cores ( t s -- flag )   \ t and s whnfCore'd into the registers
  de-aborted? if 2drop false exit then
  swap de-whnf-c 0= if 2drop false exit then de-t! de-whnf-c 0= if drop false exit then
  de-s! true ;
defer dd-pd-step ( -- )
: dd-pd-k-k ( r -- )
  dup lf-lb-true = if de-return exit then
  lf-lb-false = if dd-pd-reduce else dd-pd-step then ;
: dd-pd-k ( t s -- ) dd-pd-cores if ['] dd-pd-k-k ['] de-quick-x de-call then ;
: dd-pd-t ( -- ) de-t dd-unfold if de-s dd-pd-k else drop dd-pd-reduce then ;
: dd-pd-s ( -- ) de-s dd-unfold if de-t swap dd-pd-k else drop dd-pd-reduce then ;
: dd-pd-both ( -- ) dd-unfold-both if dd-pd-k else dd-pd-reduce then ;
: dd-pd-heur-k ( r -- ) ['] dd-pd-both de-true-or ;
: dd-pd-heur ( -- )   \ y: t's head's declaration
  ['] dd-pd-heur-k ['] dd-pd-both de-y dd-heuristic-of? dd-heur-or ;
: dd-same-name? ( d d' -- flag ) lf-menv-name swap lf-menv-name lf-name-same? ;
: dd-apps? ( -- flag ) de-t lf-meta-app? de-s lf-meta-app? and ;
: dd-pd-same ( dt ds -- )
  over swap dd-same-name? dd-apps? and if df df-y ! dd-pd-heur else drop dd-pd-both then ;
: dd-pd-ranked ( dt ds -- )
  over dd-key over dd-key de-aborted? if 2drop 2drop exit then
  2dup > if 2drop 2drop dd-pd-t exit then < if 2drop dd-pd-s else dd-pd-same then ;
: dd-cand ( t -- d|-1 ) dd-candidate 0= if drop -1 then ;
:noname ( -- )
  de-spend? 0= if exit then de-t dd-cand de-s dd-cand de-aborted? if 2drop exit then
  over 0< over 0< and if 2drop dd-pd-reduce exit then
  over 0< if 2drop dd-pd-s exit then dup 0< if 2drop dd-pd-t else dd-pd-ranked then ;
is dd-pd-step
: dd-pd-first-k ( r -- ) ['] dd-pd-step de-true-or ;
: dd-proj-delta ( -- )
  de-t lf-proj-leaf lf-proj-idx df df-x ! de-t lf-proj-struct de-s lf-proj-struct
  dd-pd-cores if ['] dd-pd-first-k ['] de-quick-x de-call then ;
' dd-proj-delta is de-proj-delta-x

base !   \ the BASE this file was loaded with
