\ omega's facts: Lean 4.35.0's MetaProblem (src/lean/Lean/Elab/Tactic/
\ Omega/Frontend.lean:55-70, 346-526): the hypotheses' types read into
\ the problem, by two tables (addFact's and pushNot's heads) with one
\ interpreter (omega/linear.fs's om-row-app). For by-omega (omega.fs).
\ - om-mp ( pb facts disj done -- m ): a MetaProblem: its problem, the
\   facts still to read and the disjunctions (runs, the list's head
\   first), and the facts read (a run, Lean's HashSet Expr, asked only for
\   membership, by Expr.eqv: linear.fs's hazard note); om-mp! ( m x i --
\   m' ) m with field i (1-4) replaced.
\ - om-add-fact ( m h -- m' n ): addFact: h's type through whnfR, n the
\   new facts it gave.
\ - om-process ( m -- m' n ): processFacts.
\ Each type class row gives Int's, Nat's and Fin n's lemma (- for none):
\ match_expr's α, its annotations cleaned. Lemma names are the Init
\ export's (tests/front/omega/lean-names.txt).
\ Throws as meta-must.fs's words do. Untrusted. State: none of its own.

require ../../lib/name-table.fs
require ./linear.fs
require ./problem.fs

\ ---- MetaProblem records.
: om-mp ( pb facts disj done -- m ) om-rec4 ;
: mp-pb ( m -- pb ) om-1@ ;
: mp-facts ( m -- facts ) om-2@ ;
: mp-disj ( m -- disj ) om-3@ ;
: mp-done ( m -- done ) om-4@ ;
: mp-copy ( m -- m' ) 4 om-claim tuck swap cell+ swap cell+ 4 cells move ;
: om-mp! ( m x i -- m' ) rot mp-copy swap om-put ;

\ ---- Type classes: Int 0, Nat 1, Fin n 2 (n given), else 3; a typed
\ row's lemma and spec of each class.
: om-class ( a -- x k )
  lf-meta-cleanup-annotations dup s" Int" lf-meta-const-named? if drop 0 0 exit then
  dup s" Nat" lf-meta-const-named? if drop 0 1 exit then
  dup 1 s" Fin" lf-meta-app-of? if 0 1 lf-meta-nth-arg 2 exit then drop 0 3 ;
: typed-addr ( row k -- addr ) swap om-row-data swap 2* counted-nth ;
: typed-at ( t row -- x addr|0 )   \ the class's value and lemma, 0 for none
  swap 0 lf-meta-app-arg om-class dup 3 = if 2drop drop 0 0 exit then
  rot swap typed-addr dup count s" -" compare 0= if drop 0 then ;
: om-typed ( t h row -- e true | false )
  2 pick swap typed-at ?dup 0= if drop 2drop false exit then >r swap r> om-spec-app true ;
: typed: ( n xt table "head" 6*"lemma or spec" -- ) om-row: 6 0 do om-word counted, loop ;

\ ---- pushNot (Frontend.lean:372-420).
: pi-app ( f t -- f' )   \ f x y (Classical.propDecidable x), t = x -> y
  tuck lf-term-first@ lf-mk-app over lf-term-second@ lf-mk-app
  swap lf-term-first@ s" Classical.propDecidable" om-app1 lf-mk-app ;
: pi-fact ( h t c-addr u -- h' ) lf-mk-const0 swap pi-app swap lf-mk-app ;
: not-pi ( h P -- h' true | false )
  dup lf-term-first@ lf-is-prop! 0= if 2drop false exit then
  dup lf-term-second@ lf-is-prop! 0= if 2drop false exit then
  s" Lean.Omega.Decidable.and_not_of_not_imp" pi-fact true ;
: not-typed ( h P row -- h' true | false ) >r swap r> om-typed ;
: not-row ( h P row -- h' true ) >r swap 0 swap r> om-row-app true ;
: not-lex ( h P row -- h' true ) 2drop s" Lean.Omega.Prod.of_not_lex" om-app-m1 true ;
name-table, constant om-nots
4 ' not-typed om-nots typed: LT.lt Lean.Omega.Int.le_of_not_lt 23h Nat.le_of_not_lt 23h
  Lean.Omega.Fin.le_of_not_lt n23h
4 ' not-typed om-nots typed: LE.le Lean.Omega.Int.lt_of_not_le 23h Nat.lt_of_not_le 23h
  Lean.Omega.Fin.lt_of_not_le n23h
3 ' not-typed om-nots typed: Eq Int.lt_or_gt_of_ne 12h Nat.lt_or_gt_of_ne 12h
  Lean.Omega.Fin.lt_or_gt_of_ne n12h
4 ' not-typed om-nots typed: Dvd.dvd Int.emod_pos_of_not_dvd 23h
  Nat.emod_pos_of_not_dvd 23h - -
6 ' not-lex om-nots om-row: Prod.Lex
1 ' not-row om-nots om-rw-row: Not Decidable.of_not_not 0ah
2 ' not-row om-nots om-rw-row: And Lean.Omega.Decidable.or_not_not_of_not_and 01abh
2 ' not-row om-nots om-rw-row: Or Lean.Omega.and_not_not_of_not_or 01h
2 ' not-row om-nots om-rw-row: Iff Lean.Omega.Decidable.and_not_or_not_and_of_not_iff
  01abh
: om-push-not ( h P -- h' true | false ) lf-whnf-r! dup lf-term-pi? if not-pi exit then
  dup lf-term-app? 0= if 2drop false exit then
  lf-meta-cleanup-annotations om-nots om-row ?dup if om-row-run exit then 2drop false ;

\ ---- addIntEquality, addIntInequality (Frontend.lean:346-369): the
\ combination's new facts first (those not read yet), then m's.
: not-done? ( x -- flag ) om om-done @ ['] om-eqv-at? run-any? nip 0= ;
: add-new ( m facts -- m' )
  over mp-done om om-done ! ['] not-done? run-filter lf-must over mp-facts om-cat
  2 om-mp! ;
: rk-eq-h ( r -- h ) dup 0 om-rc@ om-eval lf-mk-eq-symm swap 1 om-rc@ lf-mk-eq-trans ;
: rk-le-h ( r -- h )   \ mkAppM le_of_le_of_eq #[h, prf]
  s" le_of_le_of_eq" rot dup 1 om-rc@ swap 0 om-rc@ om-eval 2 lf-mk-app-m ;
: int-rec ( h res rk -- res r ) >r tuck om-res-prf swap 2 r> om-recipe ;
: res-cl ( pb res -- pb c l ) om-res-lc dup lc-c swap lc-l ;
: int-new ( m res pb -- m' ) pb-solve rot swap 1 om-mp! swap om-res-facts add-new ;
: om-add-int-eq ( m h x -- m' )
  om-lc ['] rk-eq-h int-rec >r over mp-pb over res-cl r> pb-add-eq int-new ;
: om-add-int-le ( m h y -- m' )
  om-lc ['] rk-le-h int-rec >r over mp-pb over res-cl r> pb-add-ineq int-new ;

\ ---- addFact (Frontend.lean:425-508).
defer om-add-fact ( m h -- m' n )
: fact-arrow? ( t -- flag )   \ isArrow, both sides propositions
  dup lf-term-second@ lf-meta-loose lf-must if drop false exit then
  dup lf-term-first@ lf-is-prop! if lf-term-second@ lf-is-prop! else drop false then ;
: fact-pi ( m h t -- m' n )
  dup fact-arrow? 0= if 2drop 0 exit then s" Decidable.not_or_of_imp" pi-fact
  om-add-fact ;
: fact-typed ( m h t row -- m' n ) rot swap om-typed if om-add-fact else 0 then ;
: int-zero? ( e -- flag ) om-int? if bigint-sign 0= else false then ;
: int-at? ( t i -- flag )   \ t's type Int and its argument i the numeral 0
  over 0 lf-meta-app-arg lf-meta-cleanup-annotations s" Int" lf-meta-const-named?
  -rot lf-meta-app-arg int-zero? and ;
: fact-eq ( m h t row -- m' n )
  over 2 int-at? if drop 1 lf-meta-app-arg om-add-int-eq 1 exit then fact-typed ;
: fact-le ( m h t row -- m' n )
  over 2 int-at? if drop 3 lf-meta-app-arg om-add-int-le 1 exit then fact-typed ;
: fact-not ( m h t row -- m' n )
  drop 0 lf-meta-app-arg om-push-not if om-add-fact else 0 then ;
: fact-lex ( m h t row -- m' n ) 2drop s" Lean.Omega.Prod.of_lex" om-app-m1 om-add-fact ;
: and-part ( h t c-addr u -- h' ) lf-mk-const0 swap lf-mk-app-args-of swap lf-mk-app ;
: fact-and ( m h t row -- m' n )
  drop 2dup s" And.right" and-part >r s" And.left" and-part om-add-fact
  r> swap >r om-add-fact r> + ;
: lv-lemma ( t row -- t f ) over 0 lf-meta-app-arg lf-level! >r om-row-lemma r>
  lf-mk-const1 ;
: fact-exists ( m h t row -- m' n )   \ Exists.choose_spec, Subtype.property: getLevel α
  lv-lemma swap lf-mk-app-args-of swap lf-mk-app om-add-fact ;
: fact-row ( m h t row -- m' n ) >r swap 0 swap r> om-row-app om-add-fact ;
: fact-or ( m h t row -- m' n ) 2drop over mp-disj swap om-insert 3 om-mp! 1 ;
name-table, constant om-facts
3 ' fact-eq om-facts typed: Eq Int.sub_eq_zero_of_eq 12h Lean.Omega.Int.ofNat_congr 12h
  Fin.val_congr n12h
4 ' fact-le om-facts typed: LE.le Int.sub_nonneg_of_le 32h
  Lean.Omega.Int.ofNat_le_of_le 23h Fin.val_le_of_le n23h
4 ' fact-typed om-facts typed: LT.lt Int.add_one_le_of_lt 23h
  Lean.Omega.Int.ofNat_lt_of_lt 23h Fin.val_add_one_le_of_lt n23h
4 ' fact-typed om-facts typed: GT.gt Lean.Omega.Int.lt_of_gt 23h
  Lean.Omega.Nat.lt_of_gt 23h Fin.val_add_one_le_of_gt n23h
4 ' fact-typed om-facts typed: GE.ge Lean.Omega.Int.le_of_ge 23h
  Lean.Omega.Nat.le_of_ge 23h Fin.val_le_of_ge n23h
3 ' fact-typed om-facts typed: Ne Int.lt_or_gt_of_ne 12h Nat.lt_or_gt_of_ne 12h - -
4 ' fact-typed om-facts typed: Dvd.dvd Int.emod_eq_zero_of_dvd 23h
  Nat.mod_eq_zero_of_dvd 23h - -
1 ' fact-not om-facts om-row: Not
6 ' fact-lex om-facts om-row: Prod.Lex
2 ' fact-and om-facts om-row: And
2 ' fact-exists om-facts om-lemma-row: Exists Exists.choose_spec
2 ' fact-exists om-facts om-lemma-row: Subtype Subtype.property
2 ' fact-row om-facts om-rw-row: Iff Lean.Omega.Decidable.and_or_not_and_not_of_iff 01bh
2 ' fact-or om-facts om-row: Or
: fact-app ( m h t -- m' n )
  lf-meta-cleanup-annotations om-facts om-row ?dup if om-row-run exit then 2drop 0 ;
:noname ( m h -- m' n ) over mp-pb pb-ok @ 0= if drop 0 exit then
  dup lf-infer! lf-whnf-r! lf-instantiate! dup lf-term-pi? if fact-pi exit then
  dup lf-term-app? if fact-app exit then 2drop 0 ; is om-add-fact

\ ---- processFacts (Frontend.lean:515-526).
: pop-fact ( m -- m' h ) dup mp-facts dup 0 run@ >r 1 run-after lf-must 2 om-mp! r> ;
: done? ( m h -- m h flag ) over mp-done ['] om-eqv-at? run-any? ;
: mark-done ( m h -- m' h ) tuck over mp-done swap lf-run+ 4 om-mp! swap ;
: process-one ( m -- m' n ) pop-fact done? if drop 0 exit then mark-done om-add-fact ;
: om-process ( m -- m' n ) 0 begin over mp-facts run-count while >r process-one r> +
  repeat ;
