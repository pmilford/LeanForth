\ Equation theorems in the user's file (simp family slice 2, plan row
\ 9.4.8z19; .claude/work/briefs/simp-family-plan.md recommendation 6 with
\ its review's B1 "Bump 2", B4 and SHOULD FIX 13): Lean 4.35.0's
\ getEqnsFor? (src/lean/Lean/Meta/Eqns.lean:255-264 with Elab/
\ PreDefinition/Eqns.lean:384-396), getUnfoldEqnFor? (Meta/Eqns.lean:
\ 312-332) and Match.getEquationsFor (Meta/Match/MatchEqs.lean:143-151),
\ over the equation data of format 4.2 (eqn-data.fs) and aux-lemma.fs's
\ realizations.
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
\   nonRec false: the data's eq_def (written for a recursive definition
\   alone), its realization moving the counter; none for a definition of
\   the text (LeanForth's text names no eq_def and makes no recursive
\   definition).
\ - lf-match-eqns-get ( m -- a n ): matcher m's equations as Lean
\   realizes them in the user's file, under its private prefix
\   (_private.<module>.0.<matcher>.eq_k, mkPrivateName): each the data's
\   template (eqn-data.fs's lf-match-eqns-for, made under module
\   LeanForthEqns) renamed and declared in the file (lf-aux-realize: the
\   kernel checks it there); the counter moved once a matcher, by the
\   splitter's name (realizeConst's key). Not supported yet: a text whose
\   module is unknown (lf-file-module!), a template whose statement or
\   proof names a private declaration, a matcher with no record or of the
\   text, data older than 4.2.
\ - lf-file-module! ( c-addr u -- ): the path of the text being checked
\   (the string kept, not copied: it must live while the text runs);
\   lf-file-module ( -- name ): its module as Lean's moduleNameOfFileName
\   gives it from the current folder (Lean/Util/Path.lean:146-160: the
\   path's parts, its extension dropped; tests/x.lf is tests.x), 0
\   (unknown) for no path, an absolute one or one with a .. part.
\ Lean call list: getEqnsFor? -> lf-eqns-get; getUnfoldEqnFor? ->
\ lf-unfold-eqn-get; Match.getEquationsFor -> lf-match-eqns-get;
\ realizeConst -> lf-aux-realized, lf-aux-realize; mkPrivateName ->
\ eqs-private.
\ Throws as meta-must.fs's words do. Untrusted: every declaration made
\ here goes to the kernel, which checks it like any theorem.
\ State: the record eqs (the text's path) and the context slabs eqs-out
\ (the answer) and eqs-xs (the generator's variables).
\ Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/slab.fs
require ../lib/context.fs
require ./eqn-data.fs
require ./aux-lemma.fs
require ./telescope.fs
require ./app-builder.fs

begin-structure /eqs  2 cells +field eqs-path  end-structure
/eqs context-record: eqs
1 cells context-slab: eqs-out   \ the declarations answered
1 cells context-slab: eqs-xs    \ the generator's variables, in order

: eqs-push ( d -- ) eqs-out slab-push lf-must ;
: eqs-answer ( -- a n ) eqs-out slab-count dup if 0 eqs-out slab-at swap else 0 swap then ;
: eqs-of-data ( d' -- d ) lf-menv-of-data lf-must ;
: eqs-named ( name flag -- name ) 0= if outcome-full lf-must then ;
\ realizeConst's counter: d's name on the theorem's branch.
: eqs-realized ( d -- d ) dup lf-menv-name lf-aux-realized drop ;

\ ---- A library definition: the data's theorems.
: eqs-data-thm ( demand? d' -- demand? ) eqs-of-data over if eqs-realized then eqs-push ;
: eqs-unfold-first ( d' -- d' )
  dup lf-recursive? lf-must 0= if exit then
  dup lf-unfold-on-demand? 0= if exit then
  dup lf-unfold-eqn-for lf-must if eqs-of-data eqs-realized drop else drop then ;
: eqs-demand ( d' -- flag )
  dup lf-eqns-on-demand? 0= if drop false exit then eqs-unfold-first drop true ;
: eqs-thms ( a n demand? -- ) -rot cells bounds ?do i @ eqs-data-thm cell +loop drop ;
: eqs-library ( d' -- ) dup lf-eqns-for lf-must rot eqs-demand eqs-thms ;

\ ---- A definition of the text: name.eq_1, its one equation.
: eqs-matcher-leaf? ( leaf -- flag )
  dup lf-term-const? 0= if drop false exit then
  lf-const-name lf-menv-find? if lf-menv-matcher? lf-must else false then ;
lf-tag-let lf-tag-let-nondep lf-tag-annotation 3 lf-tags constant eqs-expand-tags
: eqs-whole? ( body -- flag )
  dup lf-term-tag@ eqs-expand-tags lf-tag-in? if drop false exit then
  ['] eqs-matcher-leaf? lf-term-holds? lf-must 0= ;
: eqs-open ( lam -- body )
  dup dup lf-term-first@ lf-binder-local dup eqs-xs slab-push lf-must lf-meta-open lf-must ;
: eqs-telescope ( value -- body )
  eqs-xs slab-clear begin dup lf-term-lam? while eqs-open repeat ;
: eqs-xs-n ( -- addr n ) 0 eqs-xs slab-at eqs-xs slab-count ;
: eqs-lhs ( d -- lhs ) lf-meta-const-own lf-must eqs-xs-n lf-mk-app-cells ;
: eqs-type ( lhs body -- type ) lf-mk-eq eqs-xs-n lf-mk-forall-fvars ;
: eqs-value ( lhs -- value ) lf-mk-eq-refl eqs-xs-n lf-mk-lambda-fvars ;
: eqs-eq1 ( d -- name ) lf-menv-name s" eq_1" lf-name-str eqs-named ;
: eqs-made ( d body -- d' )
  over eqs-lhs tuck swap eqs-type swap eqs-value rot dup eqs-eq1 lf-aux-realize ;
: eqs-gen-open ( d -- d' )
  dup lf-menv-value 0= if lf-unported then eqs-telescope
  dup eqs-whole? 0= if lf-unported then eqs-made ;
: eqs-generated ( d -- ) ['] eqs-gen-open lf-with-new-locals eqs-realized eqs-push ;

\ shouldGenerateEqnThms: a definition, no matcher, its type no proposition.
: eqs-generates? ( d -- flag )
  dup lf-menv-kind lf-kind-definition = 0= if drop false exit then
  dup lf-menv-matcher? lf-must if drop false exit then
  lf-menv-type lf-is-prop! 0= ;
: lf-eqns-get ( d -- a n )
  eqs-out slab-clear dup eqs-generates? 0= if drop 0 0 exit then
  dup lf-menv-elab if nip eqs-library else eqs-generated then eqs-answer ;
: lf-unfold-eqn-get ( d -- thm true | false )
  lf-menv-elab 0= if false exit then
  dup lf-unfold-eqn-for lf-must 0= if 2drop false exit then
  eqs-of-data swap lf-unfold-on-demand? if eqs-realized then true ;

\ ---- The text's module (moduleNameOfFileName): its path's parts.
: lf-file-module! ( c-addr u -- ) eqs eqs-path 2! ;
\ The path cut at its first /: the rest after it (empty with none) and
\ the part before it.
: eqs-cut ( c-addr u -- rest-a rest-u part-a part-u )
  2dup s" /" search 0= if 2drop 0 0 2swap exit then
  2swap 2over nip - 2swap 1 /string 2swap ;
\ FilePath.withExtension "": the last part less its last . and after.
: eqs-stem ( c-addr u -- c-addr u' )
  dup begin dup while 1- 2 pick over + c@ [char] . = until nip exit then drop ;
: eqs-up? ( c-addr u -- flag ) s" .." compare 0= ;
: eqs-skip? ( c-addr u -- flag ) dup 0= if 2drop true exit then s" ." compare 0= ;
: eqs-add ( prefix c-addr u -- prefix' )
  2dup eqs-skip? if 2drop exit then lf-name-str eqs-named ;
: eqs-step ( prefix rest-a rest-u -- prefix' rest-a' rest-u' flag )
  eqs-cut 2 pick 0= if eqs-stem then 2dup eqs-up? if 2drop 2drop drop 0 0 0 false exit then
  2>r rot 2r> eqs-add -rot dup 0<> ;
: eqs-relative? ( c-addr u -- flag ) dup 0= if 2drop false exit then drop c@ [char] / <> ;
: lf-file-module ( -- name )
  eqs eqs-path 2@ 2dup eqs-relative? 0= if 2drop 0 exit then
  0 -rot begin eqs-step 0= until 2drop ;

\ ---- A matcher's equations, under the text's private prefix.
: eqs-private ( -- prefix )
  0 s" _private" lf-name-str eqs-named
  lf-file-module dup lf-name-depth rot lf-name-graft eqs-named 0 lf-name-num eqs-named ;
\ A template's name _private.LeanForthEqns.0.<matcher>.<part>, its last
\ parts put on the text's prefix.
: eqs-renamed ( t -- name ) dup lf-name-depth 3 - eqs-private lf-name-graft eqs-named ;
: eqs-private-leaf? ( leaf -- flag )
  dup lf-term-const? if lf-const-name lf-name-root s" _private" lf-name-str-is?
  else drop false then ;
: eqs-private? ( e -- flag ) ['] eqs-private-leaf? lf-term-holds? lf-must ;
: eqs-copied ( d type value -- d' )
  over eqs-private? over eqs-private? or if lf-unported then
  rot dup lf-menv-name eqs-renamed lf-aux-realize ;
: eqs-template ( t' -- d )
  eqs-of-data dup lf-menv-type over lf-menv-value 0= if lf-unported then eqs-copied ;
: eqs-splitter-realized ( r -- )
  lf-match-splitter eqs-of-data lf-menv-name eqs-renamed lf-aux-realized drop ;
: eqs-record ( m -- r )
  lf-menv-elab 0= if lf-unported then lf-match-eqns-for lf-must 0= if lf-unported then ;
: lf-match-eqns-get ( m -- a n )
  eqs-out slab-clear lf-file-module 0= if lf-unported then
  eqs-record dup lf-match-eqns@ cells bounds ?do i @ eqs-template eqs-push cell +loop
  eqs-splitter-realized eqs-answer ;

base !   \ the BASE this file was loaded with
