\ Application spines, constants' declarations and universe-argument lists
\ for the front end's Meta files (plan FE1c; front/whnf.fs, infer.fs,
\ beta-inst.fs), one copy of what each needed (Forth review of fe1c-2,
\ S2). Untrusted.
\ - lf-meta-app? ( term -- flag ): an application.
\ - lf-meta-app2? ( term -- flag ): an application of two arguments or
\   more (f .. a b; a relation's or an Eq's shape).
\ - lf-meta-args2 ( term -- a b ): the last two arguments of such an
\   application, unchecked (the caller has tested lf-meta-app2? or a
\   head of known arity): an equation's sides, a sum's summands.
\   lf-meta-arg-2 ( f·a·b -- a ): the first of them alone, the argument
\   before the last (Lean's appFn!.appArg!): CoeT.coe's coerced term, an
\   offset's base, a calc step's left side.
\ - lf-meta-spine ( term slab -- head outcome ): the arguments of
\   f a1 .. an into the slab, emptied first, an first; the head f. A
\   refused cell gives -1 and full.
\ - lf-meta-arg ( i slab -- term ): argument i, a0 the first, of a spine;
\   lf-meta-arg-at ( i slab -- addr ): its cell (a(i+1)'s the cell below).
\ - lf-meta-const-decl ( const -- d outcome ): the declaration of a
\   constant's name (Lean's find?), through front/meta-env.fs in either
\   mode: ok; invalid when no declaration has the name (an unknown
\   constant); full or unsupported, passed on, when a library
\   declaration could not be decoded (never read as an unknown constant,
\   plan S2); -1 for d when not ok.
\ - lf-meta-const-known ( const -- d true outcome | false outcome ): the
\   same with an unknown constant as false and ok (Lean's find? giving
\   none); every other failure passed on with false (review F8 of
\   2026-11-18: the one "unknown constant" test of whnf, defeq, infer,
\   fun-info).
\ - lf-meta-kind-or ( const kind -- kind' outcome ): the constant's
\   declaration kind (meta-env.fs's lf-menv-kind); kind itself for an
\   unknown constant, and with a failure's outcome.
\ - lf-meta-firm-const? ( const -- flag outcome ): neither a definition nor
\   an unknown constant, so whnf cannot unfold it (false with a failure's
\   outcome): infer's firm head and fun-info's final one.
\ - (Tag sets: core/terms.fs's lf-tags, lf-tag-in? and lf-term-in?, once
\   lf-meta-tags, lf-meta-tag-of? and lf-meta-tag-in? here; plan 9.4.8n (3).)
\ - lf-meta-under ( e tag -- e' true | e false ): a let's body (Lean's
\   letE passed with its body instantiated: core/let-terms.fs keeps it as
\   a binder) or, for a binder of the tag (lambda or pi), its body; e and
\   false for any other term (review F7 of 2026-11-18).
\ - lf-meta-levels-fill ( const slab -- outcome ): a constant's universe
\   arguments, as levels, into the slab, emptied first.
\ - lf-meta-arity? ( d const -- flag ): the constant has as many universe
\   arguments as the declaration d has universe parameters (the test of
\   Lean's deltaDefinition, inferConstant and reduceRec).
\ - lf-meta-named ( new old -- new outcome ): a rebuilt binder gets the
\   old one's name and kind (present/binder-table.fs), when it has them,
\   still the export's when old's were (lf-pres-binder-copy: never read
\   as the binder's own); full when the table has no room for them (a
\   rebuilt node that is an input node keeps its record's: ok).
\ - lf-meta-mvar-free? ( term -- flag ): no metavariable in the term, as
\   far as the term store tells: a binary node's data word is known only
\   then (core/terms.fs), a leaf is no metavariable (Lean's !hasExprMVar;
\   a node whose word is unknown is taken to hold one).
\ - lf-meta-fvar-free? ( term -- flag ): the term's data word shows no
\   free variable (false when the store keeps no word for it);
\   lf-meta-has-fvar? ( term -- flag ): it certainly holds one (a free
\   variable leaf, or a data word that shows one).
\ - lf-meta-tag? ( term tag -- flag ): the term's tag is tag;
\   lf-meta-fvar? ( term -- flag ): a free variable;
\   lf-meta-let-fvar? ( term -- flag ): a let variable (a free variable
\   with a value; core/local-context.fs's lf-fvar-let?).
\ - lf-meta-head-args ( term -- head n ): the head of its spine and the number
\   of its arguments (Lean's getAppFn and getAppNumArgs);
\   lf-meta-args# ( term -- n ): that number alone.
\ - lf-meta-lambda-body ( e -- body ): what is under its leading lambdas
\   (Lean's Expr.getLambdaBody: e itself when it is no lambda; defeq-delta's
\   value preamble, specialize's head).
\ - lf-meta-forall-body ( term -- body ): what is under its leading pis
\   (the term itself when it is no pi), its loose bound variables those
\   binders' (Lean's getForallBody of each, unreduced);
\   lf-meta-forall-body# ( term -- body n ): the same and how many pis it
\   passed (Lean's getForallArity of a term with no let in its telescope;
\   review tactic-move-c4 B3: one walk for the eliminator's arity and the
\   elaborator's output-type test).
\ - lf-meta-app ( f a -- f' outcome ): the application f a (Lean's
\   mkApp); full, with -1, when the term store has no room.
\ - lf-meta-apply-all ( f slab -- f' outcome ): f applied to a spine's
\   arguments, a0 first (Lean's mkAppN f args); full as above.
\   lf-meta-apply-from ( f n from slab -- f' outcome ): f applied to the
\   n arguments from from on (Lean's mkAppRange f from (from+n); none
\   when n <= 0).
\ - lf-meta-app-args-of ( f e slab -- f' outcome ): f applied to e's
\   arguments, taken into the slab (Lean's mkAppN f e.getAppArgs; f itself
\   when e is no application); full, with -1, when the slab or the term
\   store has no room. Example: f and g a b give f a b.
\ Unchecked: the terms are live, the constant is one, the slab is a cell
\ slab, from .. from+n-1 within it. State: none of its own; every word takes
\ its slab. Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/slab.fs
require ../core/terms.fs
require ../core/constant-references.fs
require ../core/constant-term-boundary.fs
require ./meta-env.fs
require ../core/local-context.fs
require ../core/mvar-leaves.fs
require ../present/binder-table.fs
require ../core/let-terms.fs

: lf-meta-app? ( term -- flag ) lf-term-tag@ lf-tag-app = ;
: lf-meta-app2? ( term -- flag )
  dup lf-meta-app? if lf-term-first@ lf-meta-app? else drop false then ;
: lf-meta-arg-2 ( f·a·b -- a ) lf-term-first@ lf-term-second@ ;
: lf-meta-args2 ( term -- a b ) dup lf-meta-arg-2 swap lf-term-second@ ;
\ The head of an application spine, down the first parts (Lean's
\ Expr.getAppFn); a term that is no application is its own head.
: lf-meta-app-head ( term -- head ) begin dup lf-meta-app? while lf-term-first@ repeat ;
: ms-peel ( term slab -- f outcome )
  over lf-term-second@ swap slab-push swap lf-term-first@ swap ;
: lf-meta-spine ( term slab -- head outcome )
  dup slab-clear swap begin dup lf-meta-app? while
    over ms-peel ok-then? 0= if nip -1 swap exit then
  repeat nip outcome-ok ;
: lf-meta-arg-at ( i slab -- addr ) tuck slab-count 1- swap - swap slab-at ;
: lf-meta-arg ( i slab -- term ) lf-meta-arg-at @ ;
: lf-meta-const-decl ( const -- d outcome )
  lf-const-name lf-menv-find ;
: ms-unknown-ok ( outcome -- outcome' ) dup outcome-invalid = if drop outcome-ok then ;
: lf-meta-const-known ( const -- d true outcome | false outcome )
  lf-meta-const-decl dup ok? if true swap exit then nip ms-unknown-ok false swap ;
: lf-meta-kind-or ( const kind -- kind' outcome )
  swap lf-meta-const-known ok-then? 0= if exit then if nip lf-menv-kind then outcome-ok ;
: lf-meta-firm-const? ( const -- flag outcome )
  lf-kind-definition lf-meta-kind-or swap lf-kind-definition <> swap ;
: lf-meta-arity? ( d const -- flag ) lf-const-levels# swap lf-menv-params nip = ;
: lf-meta-levels-fill ( const slab -- outcome )
  dup slab-clear swap dup lf-const-levels# 0 ?do
    2dup i lf-const-level@ swap slab-push dup ok? 0= if nip nip unloop exit then drop
  loop 2drop outcome-ok ;
: ms-full ( outcome -- outcome' ) outcome-full = if outcome-full else outcome-ok then ;
: lf-meta-named ( new old -- new outcome ) over swap lf-pres-binder-copy ms-full ;
\ The data word of a term that holds no term metavariable, or false
\ (also for a term without data): the word as the readers below and
\ instantiate.fs's and level-params.fs's read it while a metavariable
\ left every node above it without data (before ADR 0022), so that their
\ answers stay as they were; hasmvar slice A2 gives them Lean's readers.
: lf-meta-data@ ( term -- data true | false )
  lf-term-data@ 0= if false exit then
  dup lf-data-expr-mvar? if drop false else true then ;
\ Whether a term holds no term metavariable (a binary node by its word).
: lf-meta-mvar-free? ( term -- flag )
  dup lf-term-binary? if lf-term-expr-mvar-free? exit then
  lf-term-tag@ lf-tag-mvar <> ;
: lf-meta-fvar-free? ( term -- flag ) lf-meta-data@ if lf-data-fvar? 0= else false then ;
: lf-meta-has-fvar? ( term -- flag )
  dup lf-term-binary? if lf-meta-data@ if lf-data-fvar? else false then exit then
  lf-term-tag@ lf-tag-fvar = ;
: lf-meta-tag? ( term tag -- flag ) swap lf-term-tag@ = ;
: lf-meta-under ( e tag -- e' true | e false )
  over lf-let? if drop lf-let-body true exit then
  over swap lf-meta-tag? if lf-term-second@ true else false then ;
: lf-meta-fvar? ( term -- flag ) lf-tag-fvar lf-meta-tag? ;
: lf-meta-let-fvar? ( term -- flag )
  dup lf-meta-fvar? if lf-fvar-let? else drop false then ;
: lf-meta-head-args ( term -- head n )
  0 swap begin dup lf-meta-app? while lf-term-first@ swap 1+ swap repeat swap ;
: lf-meta-args# ( term -- n ) lf-meta-head-args nip ;
: lf-meta-forall-body# ( term -- body n )
  0 swap begin dup lf-term-pi? while lf-term-second@ swap 1+ swap repeat swap ;
: lf-meta-forall-body ( term -- body ) lf-meta-forall-body# drop ;
: lf-meta-app ( f a -- f' outcome ) lf-term-app room-result ;
: ms-app-down ( f k addr -- f' outcome ) swap cells - @ lf-meta-app ;
: lf-meta-apply-from ( f n from slab -- f' outcome )
  lf-meta-arg-at ['] ms-app-down ok-fold ;
: lf-meta-apply-all ( f slab -- f' outcome )
  dup slab-count swap 0 swap lf-meta-apply-from ;
: lf-meta-app-args-of ( f e slab -- f' outcome )
  tuck lf-meta-spine nip ['] lf-meta-apply-all ok-apply2 ;

\ getLambdaBody (defeq-delta.fs's and specialize's; check-duplicates.py --extract).
: lf-meta-lambda-body ( e -- body ) begin dup lf-term-lam? while lf-term-second@ repeat ;
base !   \ the BASE this file was loaded with
