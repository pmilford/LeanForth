\ Equation theorems in the user's file (simp family slice 2, plan row
\ 9.4.8z19; .claude/work/briefs/simp-family-plan.md recommendation 6 with
\ its review's B1 "Bump 2", B4 and SHOULD FIX 13): Lean 4.35.0's
\ getEqnsFor? (src/lean/Lean/Meta/Eqns.lean:255-264 with Elab/
\ PreDefinition/Eqns.lean:384-396) and getUnfoldEqnFor? (Meta/Eqns.lean:
\ 312-332), over the equation data of format 4.2 (eqn-data.fs) and
\ aux-lemma.fs's realizations.
\ - lf-eqns-get ( d -- a n ): declaration d's equation theorems, n cells
\   at a (n = 0: none; valid until the next call of this file's words).
\   None for a declaration that is no definition, a matcher, or whose type
\   is a proposition (shouldGenerateEqnThms, Meta/Eqns.lean:144-151). A
\   library definition: the data's (eqn-data.fs's lf-eqns-for); where
\   Lean realizes them in the user's file (on_demand) each moves the
\   counter as realizeConst does (aux-lemma.fs's lf-aux-realized), after
\   the eq_def of a recursive definition when that is realized too
\   (mkEqns' unfoldThmType, Elab/PreDefinition/Eqns.lean:30-39, 352). A
\   definition of the text: its one equation name.eq_1 : ∀ xs, f xs =
\   body, proved by fun xs => Eq.refl (f xs) (mkEqns of a definition with
\   no recursion: mkEqnTypes keeps the goal whole, mkEqnProof closes it by
\   tryURefl, Elab/PreDefinition/Eqns.lean:58-71, 293-310, 350-372),
\   realized in the file (lf-aux-realize; its kernel check comes before
\   the theorem's) and moving the counter; a body mkEqnTypes would split
\   or expand (a matcher's application anywhere, a let or annotation at
\   its top: splitMatch?, expandRHS?) is not supported yet. Data older
\   than format 4.2, or a definition the export left out: unsupported,
\   never none.
\ - lf-unfold-eqn-get ( d -- thm true | false ): getUnfoldEqnFor? d with
\   nonRec false: the data's eq_def, its realization moving the counter;
\   unsupported when the data names none for a recursive definition or
\   while the library holds name.eq_def; none for a definition of the
\   text (LeanForth's text names no eq_def and makes no recursive
\   definition).
\ Match.getEquationsFor (a matcher's equations under the text's private
\ prefix, from the data's templates) waits for its caller, simpMatchCore
\ (not ported): its port, with moduleNameOfFileName, is in commit
\ 1ab2ab64's eqns.fs.
\ Lean call list: getEqnsFor? -> lf-eqns-get; getUnfoldEqnFor? ->
\ lf-unfold-eqn-get; realizeConst -> lf-aux-realized, lf-aux-realize.
\ Throws as meta-must.fs's words do. Untrusted: every declaration made
\ here goes to the kernel, which checks it like any theorem.
\ State: the context slabs eqs-out (the answer) and eqs-xs (the
\ generator's variables).
\ Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/slab.fs
require ../lib/context.fs
require ./eqn-data.fs
require ./aux-lemma.fs
require ./telescope.fs
require ./app-builder.fs

1 cells context-slab: eqs-out   \ the declarations answered
1 cells context-slab: eqs-xs    \ the generator's variables, in order

: eqs-push ( d -- ) eqs-out slab-push lf-must ;
: eqs-answer ( -- a n ) eqs-out slab-data ;
: eqs-of-data ( d' -- d ) lf-menv-of-data lf-must ;
\ realizeConst's counter: d's name on the theorem's branch.
: eqs-realized ( d -- d ) dup lf-menv-name lf-aux-realized drop ;

\ ---- A library definition: the data's theorems.
: eqs-data-thm ( demand? d' -- demand? ) eqs-of-data over if eqs-realized then eqs-push ;
\ A recursive definition's eq_def first, when realized on demand (an
\ unfold_on_demand record always names it: eqn-data.fs refuses another).
: eqs-unfold-first ( d' -- d' )
  dup lf-recursive? lf-must over lf-unfold-on-demand? and 0= if exit then
  dup lf-unfold-eqn-for lf-must drop eqs-of-data eqs-realized drop ;
: eqs-demand ( d' -- flag )
  dup lf-eqns-on-demand? 0= if drop false exit then eqs-unfold-first drop true ;
: eqs-thms ( demand? a n -- ) cells bounds ?do i @ eqs-data-thm cell +loop drop ;
: eqs-library ( d' -- ) dup eqs-demand swap lf-eqns-for lf-must eqs-thms ;

\ ---- A definition of the text: name.eq_1, its one equation.
: eqs-matcher-leaf? ( leaf -- flag )   \ the text's constants are all declared
  dup lf-term-const? 0= if drop false exit then
  lf-const-name lf-menv-find lf-must lf-menv-matcher? lf-must ;
lf-tag-let lf-tag-let-nondep lf-tag-annotation 3 lf-tags constant eqs-expand-tags
: eqs-whole? ( body -- flag )
  dup lf-term-tag@ eqs-expand-tags lf-tag-in? 0=
  swap ['] eqs-matcher-leaf? lf-term-holds? lf-must 0= and ;
: eqs-open ( lam -- body )
  dup dup lf-term-first@ lf-binder-local dup eqs-xs slab-push lf-must
  lf-meta-open lf-must ;
: eqs-telescope ( value -- body )
  eqs-xs slab-clear begin dup lf-term-lam? while eqs-open repeat ;
: eqs-xs-n ( -- addr n ) 0 eqs-xs slab-at eqs-xs slab-count ;
: eqs-lhs ( d -- lhs ) lf-meta-const-own lf-must eqs-xs-n lf-mk-app-cells ;
: eqs-type ( lhs body -- type ) lf-mk-eq eqs-xs-n lf-mk-forall-fvars ;
: eqs-value ( lhs -- value ) lf-mk-eq-refl eqs-xs-n lf-mk-lambda-fvars ;
: eqs-eq1 ( d -- name ) lf-menv-name s" eq_1" lf-name-str lf-made! ;
: eqs-made ( d body -- d' )
  over eqs-lhs tuck swap eqs-type swap eqs-value rot dup eqs-eq1 lf-aux-realize ;
: eqs-gen-open ( d -- d' )
  dup lf-menv-value 0= outcome-unsupported and lf-must eqs-telescope
  dup eqs-whole? 0= outcome-unsupported and lf-must eqs-made ;
: eqs-generated ( d -- ) ['] eqs-gen-open lf-with-new-locals eqs-realized eqs-push ;

\ shouldGenerateEqnThms: a definition, no matcher, its type no proposition.
: eqs-generates? ( d -- flag )
  dup lf-menv-kind lf-kind-definition = 0= if drop false exit then
  dup lf-menv-matcher? lf-must if drop false exit then
  lf-menv-type lf-is-prop! 0= ;
: lf-eqns-get ( d -- a n )
  eqs-out slab-clear dup eqs-generates? 0= if drop 0 0 exit then
  dup lf-menv-elab if nip eqs-library else eqs-generated then eqs-answer ;
\ getUnfoldEqnFor? takes the environment's d.eq_def first, recursive d or
\ not (Meta/Eqns.lean:316-318), and realizes one for a recursive d: data
\ that names none for a recursive d, or while the library holds d.eq_def,
\ is unsupported, never delta (review simp-family-2 B1).
: eqs-eq-def ( d' -- name ) eqs-of-data lf-menv-name s" eq_def" lf-name-str lf-made! ;
: eqs-eq-def-held? ( d' -- flag ) eqs-eq-def lf-menv-find? dup if nip then ;
: eqs-unnamed ( d' thm -- false )
  drop dup lf-recursive? lf-must swap eqs-eq-def-held? or
  outcome-unsupported and lf-must false ;
: lf-unfold-eqn-get ( d -- thm true | false )
  lf-menv-elab 0= if false exit then
  dup lf-unfold-eqn-for lf-must 0= if eqs-unnamed exit then
  eqs-of-data swap lf-unfold-on-demand? if eqs-realized then true ;

base !   \ the BASE this file was loaded with
