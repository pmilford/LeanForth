\ omega's atoms and linear combinations: Lean 4.35.0's OmegaM (src/lean/
\ Lean/Elab/Tactic/Omega/OmegaM.lean: atoms, lookup, analyzeAtom, the
\ ground evaluators) and asLinearCombo (Frontend.lean:71-331), with
\ LinearCombo's arithmetic (Init/Omega/LinearCombo.lean) on
\ lib/intlist.fs's lists. For by-omega (omega/facts.fs, problem.fs,
\ omega.fs).
\ - lf-omega-run ( i*x fail why xt -- j*x ): OmegaM.run: xt with a fresh
\   state (no atoms, an empty cache and canonicalizer) and an arena of its
\   own for the run's integers, lists and records, all gone after; the
\   caller's fail ( -- ) runs where omega finds no usable constraint, why
\   ( c-addr u -- ) is given a named stop's reason (om-stop).
\ - om-save ( -- s1 s2 ), om-restore ( s1 s2 -- ): the atoms and the
\   cache (OmegaM's State and Cache, which commitWhen and
\   withoutModifyingState put back; the canonicalizer's state is kept).
\ - om-lc ( e -- res ): asLinearCombo: res a record of the linear
\   combination (om-res-lc), the delayed proof that it evaluates at the
\   atoms to e (om-res-prf, a recipe) and the new facts (om-res-facts, a
\   run, the list's head first).
\ - Recipes (Lean's OmegaM Expr): om-recipe ( x1..xk k xt -- r ), run by
\   om-eval ( r -- e ) with the atoms of that time; om-proof ( r -- e )
\   starts an evaluation (a recipe's term is kept for the evaluation's
\   length: the atoms do not change within it).
\ - ToExpr: om-int>e ( i -- e ), om-list>e ( l -- e ), om-iv>e ( iv -- e ),
\   om-lc>e ( lc -- e ); om-v ( -- e ) atomsCoeffs.
\ - Tables: om-row: and om-rw-row: lay a row (arity, word, lemma and
\   argument spec) keyed by a head's name; om-row ( e table -- e row|0 )
\   finds e's; om-row-app ( t x h row -- e ) applies the row's lemma to
\   its spec's arguments, read from t, x and h.
\ - Specs, one language for rows and recipes: om-spec ( ctx c-addr u
\   spec u' -- e ) the constant c-addr u applied to the arguments spec
\   names, read from ctx (a term or a recipe; the spec section below).
\ The hazard (brief O1): Lean keys the atoms, the cache and the processed
\ facts by Expr's BEq (Expr.eqv) through hashes; here each is a run
\ searched with lf-eqv!, which finds the same entry, since no two eqv
\ terms are told apart and only membership is asked (none is folded).
\ Instances reached through abbreviations are the canonicalizer's
\ (canonicalizer.fs, defeq at instances transparency), as in Lean.
\ Throws as meta-must.fs's words do; an arena or store with no room is
\ full. Untrusted: the kernel checks omega's proof. State: the frame
\ slab om-frames (a frame per run).

require ../meta-must.fs
require ../meta-config.fs
require ../app-builder.fs
require ../term-eqv.fs
require ../canonicalizer.fs
require ../num/lit-values.fs
require ../../core/local-context.fs
require ../../lib/intlist.fs
require ../../lib/runs.fs
require ../../lib/find.fs
require ../../lib/name-table.fs
require ../../lib/bytes.fs
require ../../lib/texts.fs
require ../../lib/context.fs

\ ---- The run: its frame and arena.
begin-structure /om
  field: om-arena   \ the arena of the run's integers, lists and records
  field: om-atoms   \ the atoms, a run in index order
  field: om-cache   \ asLinearCombo's cache: a run of (term, result) pairs
  field: om-seen    \ the canonicalizer's terms
  field: om-gen     \ the proof evaluation running
  field: om-av      \ atomsCoeffs's term, made in evaluation om-av-gen
  field: om-av-gen
  field: om-done    \ the facts read, for facts.fs's filter (run-filter's
                    \ test is given the cell alone, no context)
  field: om-h       \ a row's proof and value while its spec is read (sp-char,
  field: om-x       \ one per character inside om-sp-call's loop; sp-xh's 2!)
  field: om-fail-xt   \ the caller's fail and why (lf-omega-run)
  field: om-why-xt
end-structure
/om context-slab: om-frames
: om ( -- addr ) om-frames slab-last ;
: om-ar ( -- arena ) om om-arena @ ;
1 20 lshift constant om-cells   \ a run's arena: 8 MiB
: om-in ( i*x fail why xt arena -- j*x )
  om om-arena !  1 om om-gen !  -rot om om-why-xt !  om om-fail-xt !  execute ;
: om-armed ( i*x fail why xt -- j*x ) ['] om-in om-cells lf-lit-with-arena ;
: lf-omega-run ( i*x fail why xt -- j*x ) om-frames ['] om-armed lf-with-record ;
: om-save ( -- s1 s2 ) om om-atoms @ om om-cache @ ;
: om-restore ( s1 s2 -- ) om om-cache ! om om-atoms ! ;

\ ---- Records in the arena: a count cell, then fields 1, 2, ...
: om-claim ( n -- addr ) om-ar arena-claim lf-made! ;
: om-do ( i*x xt -- x ) om-ar swap execute lf-must ;   \ xt ( i*x ar -- x o )
: om-put ( x r i -- r ) over swap cells + >r swap r> ! ;
: om-rec2 ( a b -- r ) 2 om-claim 2 om-put 1 om-put ;
: om-rec3 ( a b c -- r ) 3 om-claim 3 om-put 2 om-put 1 om-put ;
: om-rec4 ( a b c d -- r ) 4 om-claim 4 om-put 3 om-put 2 om-put 1 om-put ;
: om-1@ ( r -- x ) cell+ @ ;
: om-2@ ( r -- x ) 2 cells + @ ;
: om-3@ ( r -- x ) 3 cells + @ ;
: om-4@ ( r -- x ) 4 cells + @ ;
: >big ( n -- i ) ['] n>bigint om-do ;
\ A named stop: a case this port does not cover yet, thrown unsupported,
\ its reason given to the run's why first (tactics/omega.fs prints it).
: om-stop ( c-addr u -- ) om om-why-xt @ execute lf-unported ;

\ ---- Recipes: the word ( r -- e ), the evaluation and the term of its
\ last run (fields 1-3), then its own fields (om-rc@ 0, 1, ...).
: om-rc@ ( r i -- x ) 4 + cells + @ ;
: rc-fields ( x1..xk r k -- r ) begin ?dup while 1- dup >r 4 + om-put r> repeat ;
: om-recipe ( x1..xk k xt -- r ) over 3 + om-claim 1 om-put 0 swap 2 om-put swap
  rc-fields ;
: rc-keep ( r e -- e ) swap over swap 3 om-put om om-gen @ swap 2 om-put drop ;
: om-eval ( r -- e ) dup om-2@ om om-gen @ = if om-3@ exit then dup dup om-1@ execute
  rc-keep ;
: om-proof ( r -- e ) 1 om om-gen +! om-eval ;

\ ---- ToExpr (Lean's instances for Int, Nat, List Int, Option Int,
\ Constraint, LinearCombo) and mkApp of constants.
s" Int" lf-lit-type constant om-int
: om-int-t ( -- e ) s" Int" lf-mk-const0 ;
: int-t? ( e -- flag ) om-int-t lf-eqv! ;
: om-call ( a1..an n c-addr u -- e ) lf-mk-const0 lf-mk-apply ;
: om-call0 ( a1..an n c-addr u -- e ) lv-const lf-mk-apply ;   \ the constant at level 0
: om-int-call ( a1..an n c-addr u -- e ) lv-const om-int-t lf-mk-app lf-mk-apply ;
: om-app1 ( a c-addr u -- e ) lf-mk-const0 swap lf-mk-app ;
: om-app2 ( a b c-addr u -- e ) lf-mk-const0 2 swap lf-mk-apply ;
: om-app3 ( a b c c-addr u -- e ) lf-mk-const0 3 swap lf-mk-apply ;
: om-app-m1 ( a c-addr u -- e ) rot 1 lf-mk-app-m ;   \ mkAppM name #[a]
: om-int>e ( i -- e ) om-int om-ar lf-lit-to-expr ;
: om-nat>e ( n -- e ) >big lf-lit-nat-expr ;
: om-int0 ( -- e ) 0 >big om-int>e ;
: om-nil ( -- e ) 0 s" List.nil" om-int-call ;
: om-cons ( x tail -- e ) 2 s" List.cons" om-int-call ;
: list-from ( l i -- e )
  2dup swap il-len = if 2drop om-nil exit then 2dup il@ om-int>e -rot 1+ recurse om-cons ;
: om-list>e ( l -- e ) 0 list-from ;
: om-opt>e ( i|0 -- e )
  ?dup if om-int>e 1 s" Option.some" om-int-call exit then 0 s" Option.none" om-int-call ;
: om-iv>e ( iv -- e )
  dup iv-lo om-opt>e swap iv-hi om-opt>e 2 s" Lean.Omega.Constraint.mk" om-call ;
: impossible-h ( iv -- h )   \ decide (iv.isImpossible = true)
  om-iv>e s" Lean.Omega.Constraint.isImpossible" om-app1 s" Bool.true" lf-mk-const0
  lf-mk-eq lf-mk-decide-proof ;
: lc-c ( lc -- c ) om-1@ ;
: lc-l ( lc -- l ) om-2@ ;
: om-lc>e ( lc -- e )
  dup lc-c om-int>e swap lc-l om-list>e 2 s" Lean.Omega.LinearCombo.mk" om-call ;
\ mkEqReflWithExpectedType a b.
: om-refl-as ( a b -- h ) 2dup lf-mk-eq nip swap lf-mk-eq-refl swap
  lf-mk-expected-prop-hint ;

\ ---- The atoms; atomsCoeffs, made once in an evaluation.
: #atoms ( -- n ) om om-atoms @ run-count ;
: atom@ ( i -- e ) om om-atoms @ swap run@ ;
: atoms-from ( k -- e )   \ the list literal of the atoms from k on
  dup #atoms < 0= if drop om-nil exit then dup atom@ swap 1+ recurse om-cons ;
: av-make ( -- )
  0 atoms-from s" Lean.Omega.Coeffs.ofList" om-app1 om om-av !  om om-gen @ om
  om-av-gen ! ;
: om-v ( -- e ) om om-av-gen @ om om-gen @ <> if av-make then om om-av @ ;

\ ---- LinearCombo: its constant and coefficients.
: lc-new ( c l -- lc ) om-rec2 ;
: lc-of ( c -- lc ) 0 ['] il-cells om-do lc-new ;
: lc-unit ( n -- lc ) 0 >big swap ['] il-unit om-do lc-new ;   \ coordinate n
: lc2 ( a b xtc xtl -- lc )
  2>r 2dup ['] lc-l 2each r> om-do -rot ['] lc-c 2each r> om-do swap lc-new ;
: lc+ ( a b -- c ) ['] bigint+ ['] il+ lc2 ;
: lc- ( a b -- c ) ['] bigint- ['] il- lc2 ;
: lc-neg ( a -- b ) dup lc-c ['] bigint-negate om-do swap lc-l ['] il-negate om-do
  lc-new ;
: lc-smul ( lc k -- lc' )
  2dup swap lc-c ['] bigint* om-do -rot swap lc-l swap ['] il-smul om-do lc-new ;
\ l2.const * l1 + l1.const * l2 - {const := l1.const * l2.const}.
: lc-mul ( a b -- c ) 2dup lc-c lc-smul >r 2dup swap lc-c lc-smul >r
  ['] lc-c 2each ['] bigint* om-do lc-of r> r> swap lc+ swap lc- ;

\ ---- Results (lc, proof, facts) and fact lists (runs, the head first).
: om-res ( lc prf facts -- res ) om-rec3 ;
: om-res-lc ( res -- lc ) om-1@ ;
: om-res-prf ( res -- r ) om-2@ ;
: om-res-facts ( res -- facts ) om-3@ ;
: res-new ( res lc prf -- res' ) rot om-res-facts om-res ;   \ res's facts kept
: res-prf! ( res prf -- res' ) over om-res-lc swap res-new ;
: om-eqv-at? ( h x -- h flag ) over lf-eqv! ;
: om-insert ( facts h -- facts' )   \ List.insert: h first, unless there
  over ['] om-eqv-at? run-any? if drop else lf-run1 swap run-cat lf-must then ;
: om-cat ( f1 f2 -- f ) run-cat lf-must ;   \ f1 ++ f2
: om-facts2 ( f1 f2 -- facts ) lf-run2 ;   \ [f1, f2]

\ ---- Rows: a head's arity, its word, then (rewrite rows) a lemma and a
\ spec of its arguments; om-row finds e's row, its arity checked.
: om-word ( "name" -- c-addr u )   \ the next name, on a later line if need be
  parse-name-across dup 0= abort" omega: a row ends" ;
: om-row: ( n xt table "head" -- ) >r om-word r> name-entry swap , , ;
: om-lemma-row: ( n xt table "head" "lemma" -- ) om-row: om-word counted, ;
: om-rw-row: ( n xt table "head" "lemma" "spec" -- ) om-lemma-row: om-word counted, ;
: om-row-data ( row -- addr ) name-entry-data 2 cells + ;
: om-row-lemma ( row -- c-addr u ) om-row-data count ;
: om-row-spec ( row -- c-addr u ) om-row-data counted-next count ;
: om-row-run ( i*x row -- j*x ) dup name-entry-data om-1@ execute ;
: row-named? ( name entry -- name flag ) over swap name-entry-name lf-name-dotted? ;
: row-of ( e table -- row|0 )
  swap lf-meta-head-name 0= if drop 0 exit then swap ['] row-named? name-table-seek nip ;
: arity-ok ( e row -- row|0 )
  dup 0= if nip exit then tuck name-entry-data @ swap lf-meta-args# <> if drop 0 then ;
: om-row ( e table -- e row|0 ) over swap row-of over swap arity-ok ;
\ A spec names a lemma's arguments, read from a context ctx: a term t
\ (a row's), one character each: a digit i t's argument i, a letter a-j
\ Classical.propDecidable of argument 0-9, h the proof h and n the value
\ x (sp-xh's), x and y the arguments 2 and 3 of t's argument 2 (a
\ Prod.mk), v atomsCoeffs; or a recipe r, each argument an upper-case
\ kind and the digit d of r's field x (om-rc@): C, I, E x a list, an
\ integer or a linear combination as a term, P x's proof (om-eval); S,
\ L, J x a fact (problem.fs's om-fact: list, interval, justification)
\ and its interval, list or justification's proof, D the decide proof
\ that its interval is impossible. A recipe's spec may evaluate others
\ inside its loop: ctx stays on the stack, never in the frame.
: sp-xh ( x h -- ) om om-h 2! ;
: sp-dec ( t i -- a ) lf-meta-app-arg s" Classical.propDecidable" om-app1 ;
: sp-pair ( t c -- a ) [char] x - 2 + swap 2 lf-meta-app-arg swap lf-meta-app-arg ;
: sp-char ( t c -- a )
  dup [char] h = if 2drop om om-h @ exit then  dup [char] n = if 2drop om om-x @ exit then
  dup [char] v = if 2drop om-v exit then  dup [char] x < 0= if sp-pair exit then
  dup [char] a < if [char] 0 - lf-meta-app-arg else [char] a - sp-dec then ;
: sp-field ( x k -- e ) case
    [char] C of om-list>e endof  [char] I of om-int>e endof  [char] E of om-lc>e endof
    [char] P of om-eval endof  [char] S of om-2@ om-iv>e endof
    [char] L of om-1@ om-list>e endof  [char] J of om-3@ om-eval endof
    [char] D of om-2@ impossible-h endof  endcase ;
: sp-kind ( r a -- e ) dup c@ >r 1+ c@ [char] 0 - om-rc@ r> sp-field ;
: sp-arg ( ctx a -- x n )   \ the argument at a, n its characters
  dup c@ [char] A - 26 u< if sp-kind 2 exit then c@ sp-char 1 ;
: om-sp-call ( ctx f c-addr u -- e )
  over + swap ?do over i sp-arg >r lf-mk-app r> +loop nip ;
: om-spec ( ctx c-addr u spec u' -- e ) 2>r lf-mk-const0 2r> om-sp-call ;
: om-spec-app ( t x h addr -- e )   \ addr: the counted lemma, then the counted spec
  >r sp-xh r> dup count rot counted-next count om-spec ;
: om-row-app ( t x h row -- e ) om-row-data om-spec-app ;
: by-row ( t row -- rw ) >r 0 0 r> om-row-app ;
: spec-lv ( t row f -- e ) 0 0 sp-xh swap om-row-spec om-sp-call ;

\ ---- Expr.nat?, Expr.int?, natCast?, groundNat?, groundInt?.
: ofnat? ( e -- e' flag ) lf-meta-cleanup-annotations dup 3 s" OfNat.ofNat"
  lf-meta-app-of? ;
: raw-arg ( e -- r true | false ) 1 3 lf-meta-nth-arg dup lf-lit-leaf? dup 0= if nip
  then ;
: om-nat? ( e -- i true | false )
  ofnat? 0= if drop false exit then raw-arg if om-ar lf-lit-int true else false then ;
: neg? ( e -- e' flag ) lf-meta-cleanup-annotations dup 3 s" Neg.neg" lf-meta-app-of? ;
: int-neg ( i -- i' true | false )
  dup bigint-sign 0= if drop false exit then ['] bigint-negate om-do true ;
: om-int? ( e -- i true | false )
  neg? 0= if om-nat? exit then 2 3 lf-meta-nth-arg om-nat? if int-neg else false then ;
: cast? ( e -- e flag ) dup 3 s" Nat.cast" lf-meta-app-of? ;
: om-cast-arg ( e -- e' ) cast? if 2 3 lf-meta-nth-arg then ;
: om-nat-cast? ( e -- i true | false ) om-cast-arg om-nat? ;
: om-int-cast? ( e -- flag ) cast? if 0 3 lf-meta-nth-arg int-t? else drop false then ;
defer om-gn ( e -- i true | false )
defer om-gi ( e -- i true | false )
: om-xy ( e -- x y ) dup 4 6 lf-meta-nth-arg swap 5 6 lf-meta-nth-arg ;
: g-two ( e xtx xty -- x y true | false )
  >r >r om-xy swap r> execute 0= if drop r> drop false exit then
  swap r> execute if true else drop false then ;
: clamp0 ( z ar -- z' )   \ max z 0
  over bigint-sign 0< if nip 0 swap n>bigint lf-must else drop then ;
: nat- ( x y ar -- z o ) dup >r bigint- lf-must r> clamp0 outcome-ok ;   \ truncated
name-table, constant om-grounds   \ data: arity 6, Nat's, Int's op, the exponent's
: ground: ( nat int y "head" -- ) om-word om-grounds name-entry 6 , >r >r , r> , r> , ;
' bigint+ ' bigint+ ' om-gi ground: HAdd.hAdd
' bigint* ' bigint* ' om-gi ground: HMul.hMul
' nat- ' bigint- ' om-gi ground: HSub.hSub
' bigint-ediv ' bigint-ediv ' om-gi ground: HDiv.hDiv
' lf-int-pow ' lf-int-pow ' om-gn ground: HPow.hPow
: g-op ( e xtx xty op -- z true | false ) >r g-two if r> om-do true else r> drop false
  then ;
: g-nat ( e row -- z true | false ) name-entry-data om-1@ >r ['] om-gn dup r> g-op ;
: g-int ( e row -- z true | false ) name-entry-data >r ['] om-gi r@ om-3@ r> om-2@ g-op ;
\ A cast's argument by groundNat?, a row's operation by g ( e row -- i
\ true | false ), else a literal by lit ( e -- i true | false ).
: om-ground ( e g lit -- i true | false )
  2>r cast? if 2r> 2drop 2 3 lf-meta-nth-arg om-gn exit then
  om-grounds om-row ?dup if 2r> drop execute exit then 2r> nip execute ;
: om-ground-nat? ( e -- i true | false ) ['] g-nat ['] om-nat? om-ground ;
: om-ground-int? ( e -- i true | false ) ['] g-int ['] om-int? om-ground ;
' om-ground-nat? is om-gn
' om-ground-int? is om-gi

\ ---- analyzeAtom (OmegaM.lean:166-232): facts about a new atom.
name-table, constant om-ans    \ analyzeAtom's heads
name-table, constant om-subs   \ the heads under an atom ((x : Nat) : Int)
: an-ins ( r e' row -- r' ) by-row om-insert ;
: ins-app1 ( r x c-addr u -- r' x ) 2>r tuck 2r> om-app1 om-insert swap ;
: an-abs ( r e' row -- r' ) drop 0 1 lf-meta-nth-arg s" Int.le_natAbs" ins-app1
  s" Lean.Omega.Int.neg_le_natAbs" ins-app1 drop ;
6 ' an-ins om-subs om-rw-row: HSub.hSub Lean.Omega.Int.ofNat_sub_dichotomy 45
1 ' an-abs om-subs om-row: Int.natAbs
2 ' an-ins om-subs om-rw-row: Fin.val Fin.isLt 01
2 ' an-ins om-subs om-rw-row: BitVec.toNat BitVec.isLt 01
: an-sub ( r e' -- r' ) om-subs om-row ?dup if om-row-run else drop then ;
: an-cast ( e row -- facts )
  drop dup om-int-cast? 0= if drop 0 exit then 2 3 lf-meta-nth-arg
  dup s" Int.natCast_nonneg" om-app1 lf-run1 swap an-sub ;
: nat-t ( -- e ) s" Nat" lf-mk-const0 ;
: int-pos ( k -- p ) >r om-int-t s" Int.instLTInt" lf-mk-const0 om-int0 r> 4 s" LT.lt"
  om-call0 ;
: nat-pos ( k -- p ) >r nat-t s" instLTNat" lf-mk-const0 0 om-nat>e r> 4 s" LT.lt"
  om-call0 ;
: lvl1 ( -- l ) lf-level-zero-node lf-level-succ lf-made! ;
: int-ne0 ( k -- p ) om-int-t swap om-int0 3 s" Ne" lvl1 lf-mk-const1 lf-mk-apply ;
: ok-pos? ( k -- flag ) om-nat-cast? if bigint-sign 0<> else false then ;
: div-le ( x k -- f ) dup int-ne0 lf-mk-decide-proof s" Int.mul_ediv_self_le" om-app3 ;
: div-lt ( x k -- f ) dup int-pos lf-mk-decide-proof s" Int.lt_mul_ediv_self_add"
  om-app3 ;
: an-div ( e row -- facts )
  drop om-xy dup ok-pos? 0= if 2drop 0 exit then 2dup div-le -rot div-lt om-facts2 ;
: mod-lt ( x k pos -- f ) s" Int.emod_lt_of_pos" om-app3 ;
: mod-nn ( x k pos -- f ) >r dup om-int0 r> s" Int.ne_of_gt" om-app3
  s" Int.emod_nonneg" om-app3 ;
: pos-facts ( x k pos -- facts ) >r 2dup r@ mod-nn -rot r> mod-lt om-facts2 ;
: mod-pow ( x k -- facts ) dup om-xy over ok-pos? 0= if 2drop 2drop 0 exit then
  over int-pos lf-mk-decide-proof s" Lean.Omega.Int.pos_pow_of_pos" om-app3 pos-facts ;
: cast-pos ( k' b exp -- p ) over nat-pos lf-mk-decide-proof s" Nat.pow_pos" om-app3
  s" Lean.Omega.Int.ofNat_pos_of_pos" om-app2 ;
: mod-cast-pow ( x k k' -- facts )
  dup om-xy over ok-pos? 0= if 2drop 2drop drop 0 exit then cast-pos pos-facts ;
: mod-cast ( x k -- facts ) over om-int-cast? 0= if 2drop 0 exit then
  swap 2 3 lf-meta-nth-arg swap s" Lean.Omega.Int.emod_ofNat_nonneg" om-app2 lf-run1 ;
: pow? ( e -- flag ) 6 s" HPow.hPow" lf-meta-app-of? ;
: an-cast-mod ( x k -- facts )
  dup 2 3 lf-meta-nth-arg dup pow? if mod-cast-pow exit then drop mod-cast ;
: an-mod ( e row -- facts )
  drop om-xy dup pow? if mod-pow exit then dup om-int-cast? if an-cast-mod else 2drop 0
  then ;
\ min and max: the row's lemma, then the second lemma in its spec's place.
: an-two ( e row -- facts )
  >r dup 2 4 lf-meta-nth-arg swap 3 4 lf-meta-nth-arg 2dup r@ om-row-spec om-app2 -rot
  r> om-row-lemma om-app2 swap om-facts2 ;
: an-ite ( e row -- facts ) drop dup 0 5 lf-meta-nth-arg int-t? 0= if drop 0 exit then
  s" Lean.Omega.ite_disjunction" lv-const swap lf-mk-app-args-of lf-run1 ;
3 ' an-cast om-ans om-row: Nat.cast
6 ' an-div om-ans om-row: HDiv.hDiv
6 ' an-mod om-ans om-row: HMod.hMod
4 ' an-two om-ans om-rw-row: Min.min Int.min_le_left Int.min_le_right
4 ' an-two om-ans om-rw-row: Max.max Int.le_max_left Int.le_max_right
5 ' an-ite om-ans om-row: ite
: om-analyze ( e -- facts ) om-ans om-row ?dup if om-row-run else drop 0 then ;

\ ---- lookup (OmegaM.lean:240-256): the canonical term's index, and the
\ new atom's facts (-1 for an atom seen before).
: atom-at? ( e k -- e flag ) atom@ over lf-eqv! ;
: atom-index ( e -- i true | false ) #atoms ['] atom-at? find-index ;
: atom+ ( e -- ) om om-atoms lf-run+! ;
: om-lookup ( e -- i facts|-1 )
  om om-seen @ lf-canon om om-seen !  dup atom-index if nip -1 exit then
  dup om-analyze swap #atoms swap atom+ swap ;

\ ---- The proofs' recipes (Frontend.lean:72-89, 147-188, 252).
: lc-eval ( lc -- e ) om-lc>e om-v 2 s" Lean.Omega.LinearCombo.eval" om-call ;
: rk-rfl ( r -- h ) dup 0 om-rc@ swap 1 om-rc@ lc-eval om-refl-as ;   \ mkEvalRflProof
texts-begin
  texts+ Lean.Omega.LinearCombo.coordinate_eval_0 Lean.Omega.LinearCombo.coordinate_eval_1
  texts+ Lean.Omega.LinearCombo.coordinate_eval_2 Lean.Omega.LinearCombo.coordinate_eval_3
  texts+ Lean.Omega.LinearCombo.coordinate_eval_4 Lean.Omega.LinearCombo.coordinate_eval_5
  texts+ Lean.Omega.LinearCombo.coordinate_eval_6 Lean.Omega.LinearCombo.coordinate_eval_7
  texts+ Lean.Omega.LinearCombo.coordinate_eval_8 Lean.Omega.LinearCombo.coordinate_eval_9
texts-end constant om-coords
: coord-const ( n -- f ) om-coords texts-at lf-mk-const0 ;
: coord-small ( e n -- h )
  nip dup coord-const over 1+ 0 ?do i atom@ lf-mk-app loop swap 1+ atoms-from lf-mk-app
  lf-mk-eq-symm ;
: rk-sym ( e h -- h' ) lf-mk-eq-symm lf-mk-eq-trans ;   \ mkEqTrans e (mkEqSymm h)
: coord-big ( e n -- h )
  om-nat>e >r om-v r@ 2 s" Lean.Omega.Coeffs.get" om-call om-refl-as
  r> om-v 2 s" Lean.Omega.LinearCombo.coordinate_eval" om-call rk-sym ;
: rk-coord ( r -- h )
  dup 0 om-rc@ swap 1 om-rc@ dup 10 < if coord-small else coord-big then ;
: rk-prfs ( r -- p1 p2 ) dup 2 om-rc@ om-eval swap 3 om-rc@ om-eval ;
: rk-congr ( r c-addr u -- e ) rot rk-prfs 2 lf-mk-app-m ;   \ mkAppM name #[p1, p2]
: rk-eval ( r c-addr u -- e ) s" E0E1v" om-spec ;   \ name l1 l2 atomsCoeffs
: rk-op ( r c-addr u c-addr' u' -- h )   \ the congruence, then the eval lemma
  2>r 2>r dup 2r> rk-congr swap 2r> rk-eval rk-sym ;
: rk-add ( r -- h )
  s" Lean.Omega.Int.add_congr" s" Lean.Omega.LinearCombo.add_eval" rk-op ;
: rk-sub ( r -- h )
  s" Lean.Omega.Int.sub_congr" s" Lean.Omega.LinearCombo.sub_eval" rk-op ;
\ mul's decide proof of isZero xl \/ isZero yl (Frontend.lean:181).
\ synthInstance answers Decidable (isZero l), an abbrev of forall x, x in
\ l -> x = 0, with Init's List.decidableBAll, its DecidablePred subgoal
\ fun a => Int.instDecidableEq a 0. synth.fs does not yet solve a
\ pi-typed subgoal (its 117), so this instance is made here as the
\ search makes it: the subgoal's answer synthesized under its binder
\ and abstracted. A replay difference shows if another instance wins.
: zero-p ( x -- p ) om-int0 lf-mk-eq ;
: dec-zero ( x -- d ) zero-p s" Decidable" om-app1 lf-synth-instance! ;
: om-under ( xt c-addr u -- e )   \ fun (name : Int) => xt's body, its local scoped
  lfa-intern om-int-t swap lf-binder-default ['] lf-lambda-local lf-with-new-locals ;
: zero-dec ( l -- d ) >r ['] zero-p s" x" om-under ['] dec-zero s" a" om-under r> 3
  s" List.decidableBAll" om-int-call ;
: zero-e ( lc -- p d )
  lc-l om-list>e dup s" Lean.Omega.Coeffs.isZero" om-app1 swap zero-dec ;
: or-dec ( p d q e -- p|q i )
  rot swap 2over 2 s" Or" om-call >r 4 s" instDecidableOr" om-call r> swap ;
: om-decide ( p i -- h ) over swap 2 s" Decidable.decide" om-call lf-mk-decide-proof-of ;
: mul-h ( r -- h ) dup 0 om-rc@ zero-e rot 1 om-rc@ zero-e or-dec om-decide ;
: rk-mul ( r -- h )
  dup s" Lean.Omega.Int.mul_congr" rk-congr over s" Lean.Omega.LinearCombo.mul_eval"
  rk-eval rot mul-h lf-mk-app rk-sym ;
: rk-neg ( r -- h ) dup 1 om-rc@ om-eval s" Lean.Omega.Int.neg_congr" om-app-m1
  swap s" Lean.Omega.LinearCombo.neg_eval" s" E0v" om-spec rk-sym ;
: rk-rw ( r -- h ) dup 0 om-rc@ swap 1 om-rc@ om-eval lf-mk-eq-trans ;

\ ---- asLinearCombo (Frontend.lean:105-253).
defer om-lc ( e -- res )
: om-atom ( e -- res )   \ mkAtomLinearCombo
  dup om-lookup dup -1 = if drop 0 then >r
  tuck 2 ['] rk-coord om-recipe swap lc-unit swap r> om-res ;
: rw-rhs ( rw -- b ) lf-infer! lf-eq? 0= if outcome-invalid lf-must then nip nip ;
: om-rewrite ( rw -- res ) dup rw-rhs om-lc tuck om-res-prf 2 ['] rk-rw om-recipe
  res-prf! ;
: let-rewrite ( e v -- res ) om-refl-as om-rewrite ;
: res-lc ( r1 r2 op -- r1 r2 lc ) >r 2dup ['] om-res-lc 2each r> execute ;
: res-rec ( r1 r2 rk -- prf )
  >r 2dup ['] om-res-lc 2each 2swap ['] om-res-prf 2each 4 r> om-recipe ;
: res-facts ( r1 r2 -- facts ) ['] om-res-facts 2each om-cat ;
: res2 ( r1 r2 rk op -- res )   \ op on the combinations, rk the proof's recipe
  swap >r res-lc -rot 2dup r> res-rec -rot res-facts om-res ;
: lc-arg ( e i -- res ) 6 lf-meta-nth-arg om-lc ;
: lc-args ( e -- r1 r2 ) dup 4 lc-arg swap 5 lc-arg ;
: lc-add ( e row -- res ) drop lc-args ['] rk-add ['] lc+ res2 ;
: lc-sub ( e row -- res ) drop lc-args ['] rk-sub ['] lc- res2 ;
: neg-rec ( res -- r ) dup om-res-lc swap om-res-prf 2 ['] rk-neg om-recipe ;
: lc-negate ( e row -- res )
  drop 2 3 lf-meta-nth-arg om-lc dup neg-rec over om-res-lc lc-neg swap res-new ;
: lc-zero? ( res -- flag ) om-res-lc lc-l il-zero? ;
: lc-times ( e row -- res )   \ under commitWhen: expanded when a factor is a constant
  drop om-save 2>r dup lc-args 2dup lc-zero? swap lc-zero? or
  if ['] rk-mul ['] lc-mul res2 nip 2r> 2drop exit then 2drop 2r> om-restore om-atom ;
: mod-rw ( e i -- res )
  om-int>e swap 4 6 lf-meta-nth-arg swap s" Int.emod_def" om-app2 om-rewrite ;
: lc-mod ( e row -- res ) drop dup 5 6 lf-meta-nth-arg om-ground-nat? if mod-rw else
  om-atom then ;
: div-atom ( x i -- res ) om-int>e s" HDiv.hDiv" 2swap 2 lf-mk-app-m om-atom ;
: div-neg ( x i -- res ) ['] bigint-negate om-do om-int>e s" Int.ediv_neg" om-app2
  om-rewrite ;
: div-by ( x i -- res )
  dup bigint-sign 0> if div-atom exit then dup bigint-sign 0< if div-neg exit then
  drop s" Int.ediv_zero" om-app1 om-rewrite ;
: lc-div ( e row -- res )
  drop dup 5 6 lf-meta-nth-arg om-ground-int? 0= if om-atom exit then
  swap 4 6 lf-meta-nth-arg swap div-by ;
: one? ( e -- flag ) 1 om-nat>e lf-eqv! ;
: om-succ? ( k -- k' true | false )
  dup 1 s" Nat.succ" lf-meta-app-of? if 0 1 lf-meta-nth-arg true exit then
  dup 6 s" HAdd.hAdd" lf-meta-app-of? 0= if drop false exit then
  dup 5 6 lf-meta-nth-arg one? if 4 6 lf-meta-nth-arg true else drop false then ;
: lc-pow ( e row -- res ) drop dup 5 6 lf-meta-nth-arg om-succ? 0= if om-atom exit then
  over 4 6 lf-meta-nth-arg dup om-ground-int? 0= if 2drop om-atom exit then drop
  swap s" Int.pow_succ" om-app2 nip om-rewrite ;
: prod-mk? ( p -- p true | false ) dup 4 s" Prod.mk" lf-meta-app-of? dup 0= if nip then ;
: mk-level ( p i -- l ) swap lf-meta-head swap lf-const-level@ ;
: lemma-lv ( row l -- f ) >r om-row-lemma r> lf-mk-const1 ;
: lemma-lv2 ( row l0 l1 -- f ) 2>r om-row-lemma 2r> 2 lf-mk-const ;
: lc-proj ( e row -- res )   \ Prod.fst_mk, Prod.snd_mk
  over 2 3 lf-meta-nth-arg prod-mk? 0= if drop om-atom exit then
  dup 0 mk-level swap 1 mk-level >r >r dup r> r> lemma-lv2 spec-lv om-rewrite ;
: lc-by-row ( e row -- res ) by-row om-rewrite ;
name-table, constant om-lcs   \ asLinearCombo's heads
6 ' lc-add om-lcs om-row: HAdd.hAdd
6 ' lc-sub om-lcs om-row: HSub.hSub
3 ' lc-negate om-lcs om-row: Neg.neg
6 ' lc-times om-lcs om-row: HMul.hMul
6 ' lc-mod om-lcs om-row: HMod.hMod
6 ' lc-div om-lcs om-row: HDiv.hDiv
4 ' lc-by-row om-lcs om-rw-row: Min.min Int.min_def 23
4 ' lc-by-row om-lcs om-rw-row: Max.max Int.max_def 23
6 ' lc-pow om-lcs om-row: HPow.hPow
3 ' lc-proj om-lcs om-rw-row: Prod.fst Lean.Omega.Prod.fst_mk 0x1y
3 ' lc-proj om-lcs om-rw-row: Prod.snd Lean.Omega.Prod.snd_mk 0x1y
1 ' lc-by-row om-lcs om-rw-row: Int.negSucc Int.negSucc_eq 0

\ ---- handleNatCast and handleFinVal: ((n : Nat) : Int) by n's head.
: om-fvar-let? ( e -- flag ) dup lf-term-tag@ lf-tag-fvar = if lf-fvar-let? else drop
  false then ;
: cast-of ( e t -- e c ) over 1 3 lf-meta-nth-arg swap om-int-t -rot 3 s" Nat.cast"
  om-call0 ;
: cast-by-row ( e n row -- res ) by-row nip om-rewrite ;
: res-fact+ ( res f -- res' ) over om-res-facts swap om-insert >r dup om-res-lc swap
  om-res-prf r> om-res ;
: cast-mul ( e n row -- res )   \ the rewrite, and the product's 0 <= fact
  over >r cast-by-row r> om-xy s" Lean.Omega.Int.ofNat_mul_nonneg" om-app2 res-fact+ ;
: sub-sub ( n x -- rw )   \ Int.ofNat_sub_sub a b c: n = x - c, x = a - b
  s" Lean.Omega.Int.ofNat_sub_sub" lf-mk-const0 swap om-xy >r lf-mk-app r> lf-mk-app
  swap 5 6 lf-meta-nth-arg lf-mk-app ;
: cast-sub ( e n row -- res )
  drop dup 4 6 lf-meta-nth-arg dup 6 s" HSub.hSub" lf-meta-app-of? 0= if 2drop om-atom
  exit then sub-sub nip om-rewrite ;
: cast-pow ( e n row -- res )
  over 4 6 lf-meta-nth-arg om-ground-nat? if drop cast-by-row exit then 2drop om-atom ;
: zero-level? ( p k -- flag ) 1 swap - mk-level lf-level-zero-node = ;
: proj-mk ( n k -- p true | false )   \ n's Prod.mk argument, its level 1-k zero
  swap 2 3 lf-meta-nth-arg prod-mk? 0= if drop false exit then
  tuck swap zero-level? if true else drop false then ;
: cast-proj ( e n row k -- res )   \ k: the level kept (fst 1, snd 0)
  >r over r@ proj-mk 0= if r> 2drop drop om-atom exit then
  r> mk-level over swap lemma-lv spec-lv nip om-rewrite ;
: cast-fst ( e n row -- res ) 1 cast-proj ;
: cast-snd ( e n row -- res ) 0 cast-proj ;
defer om-fin-val ( e n x -- res )
: cast-fin ( e n row -- res ) drop dup 0 2 lf-meta-nth-arg swap 1 2 lf-meta-nth-arg
  om-fin-val ;
name-table, constant om-casts
1 ' cast-by-row om-casts om-rw-row: Nat.succ Int.natCast_succ 0
6 ' cast-by-row om-casts om-rw-row: HAdd.hAdd Int.natCast_add 45
6 ' cast-mul om-casts om-rw-row: HMul.hMul Int.natCast_mul 45
6 ' cast-by-row om-casts om-rw-row: HDiv.hDiv Int.natCast_ediv 45
3 ' cast-by-row om-casts om-rw-row: OfNat.ofNat Lean.Omega.Int.natCast_ofNat 1
6 ' cast-by-row om-casts om-rw-row: HMod.hMod Int.natCast_emod 45
6 ' cast-sub om-casts om-row: HSub.hSub
6 ' cast-pow om-casts om-rw-row: HPow.hPow Lean.Omega.Int.ofNat_pow 45
3 ' cast-fst om-casts om-rw-row: Prod.fst Lean.Omega.Int.ofNat_fst_mk 1xy
3 ' cast-snd om-casts om-rw-row: Prod.snd Lean.Omega.Int.ofNat_snd_mk 0xy
4 ' cast-by-row om-casts om-rw-row: Min.min Lean.Omega.Int.ofNat_min 23
4 ' cast-by-row om-casts om-rw-row: Max.max Lean.Omega.Int.ofNat_max 23
1 ' cast-by-row om-casts om-rw-row: Int.toNat Int.toNat_eq_max 0
6 ' cast-by-row om-casts om-rw-row: HShiftLeft.hShiftLeft
  Lean.Omega.Int.ofNat_shiftLeft_eq 45
6 ' cast-by-row om-casts om-rw-row: HShiftRight.hShiftRight
  Lean.Omega.Int.ofNat_shiftRight_eq_div_pow 45
1 ' cast-by-row om-casts om-rw-row: Int.natAbs Lean.Omega.Int.ofNat_natAbs 0
2 ' cast-fin om-casts om-row: Fin.val
: om-nat-cast ( e n -- res )
  dup om-fvar-let? if lf-fvar-value cast-of let-rewrite exit then
  om-casts om-row ?dup if om-row-run exit then drop om-atom ;
: lc-cast ( e row -- res )
  drop dup om-int-cast? 0= if om-atom exit then dup 2 3 lf-meta-nth-arg om-nat-cast ;
3 ' lc-cast om-lcs om-row: Nat.cast
: fin-by-row ( e n x row -- res ) >r swap 0 r> om-row-app nip om-rewrite ;
: fin-sub ( e n x row -- res )
  >r over om-nat? if drop r> fin-by-row else r> drop 2drop om-atom then ;
: fin-lit-rw ( m y -- rw )   \ Fin.ofNat_val_natCast (m-1) y (y % m) rfl
  2dup swap ['] bigint-emod om-do >r swap 1 >big ['] bigint- om-do lf-lit-nat-expr
  swap lf-lit-nat-expr r@ lf-lit-raw r> lf-lit-nat-expr lf-mk-eq-refl
  4 s" Lean.Omega.Fin.ofNat_val_natCast" om-call ;
: fin-m ( n -- m true | false )
  om-nat? 0= if false exit then dup bigint-sign if true else drop false then ;
: fin-y ( x -- y true | false )
  1 3 lf-meta-nth-arg dup lf-lit-leaf? if om-ar lf-lit-int true else drop false then ;
: fin-lit ( e n x row -- res ) drop swap fin-m 0= if drop om-atom exit then
  swap fin-y 0= if drop om-atom exit then fin-lit-rw nip om-rewrite ;
name-table, constant om-fins
6 ' fin-by-row om-fins om-rw-row: HAdd.hAdd Lean.Omega.Fin.ofNat_val_add n45
6 ' fin-by-row om-fins om-rw-row: HMul.hMul Lean.Omega.Fin.ofNat_val_mul n45
6 ' fin-sub om-fins om-rw-row: HSub.hSub Lean.Omega.Fin.ofNat_val_sub n45
3 ' fin-lit om-fins om-row: OfNat.ofNat
: fin-let ( e n x -- res ) lf-fvar-value s" Fin.val" om-app2 cast-of let-rewrite ;
:noname ( e n x -- res ) dup om-fvar-let? if fin-let exit then
  om-fins om-row ?dup if om-row-run exit then 2drop om-atom ; is om-fin-val

\ ---- The cache (Frontend.lean:105-115): a term's combination and proof.
: om-lc-impl ( e -- res )
  dup om-ground-int? if lc-of tuck 2 ['] rk-rfl om-recipe 0 om-res exit then
  dup om-fvar-let? if dup lf-fvar-value let-rewrite exit then
  om-lcs om-row ?dup if om-row-run exit then om-atom ;
: cache@ ( k -- pair ) om om-cache @ swap run@ ;
: cache-at? ( e k -- e flag ) cache@ om-1@ over lf-eqv! ;
: cache-find ( e -- res true | false )
  om om-cache @ run-count ['] cache-at? find-index if cache@ om-2@ true else false then ;
: cache+ ( e res -- )
  dup om-res-lc swap om-res-prf 0 om-res om-rec2 om om-cache @ swap lf-run+ om om-cache
  ! ;
:noname ( e -- res ) dup cache-find if nip exit then dup om-lc-impl tuck cache+ ; is om-lc
