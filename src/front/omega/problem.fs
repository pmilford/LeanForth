\ omega's problems: Lean 4.35.0's Problem (src/lean/Lean/Elab/Tactic/
\ Omega/Core.lean): facts and their justifications, insertConstraint,
\ addConstraint, the equalities solved, Fourier-Motzkin elimination and
\ proveFalse, on lib/intlist.fs's lists and front/std-hashmap.fs's maps
\ (Lean's Std.HashMap order, which decides which equality is solved and
\ which variable eliminated first). For by-omega (omega/facts.fs).
\ - Facts: om-fact ( l iv j -- f ) coefficients, interval (a Constraint)
\   and justification (a recipe whose proof is s.sat' x v);
\   om-fact-tidy ( f -- f' ) Fact.tidy; om-fact-combo ( a f b g -- h ).
\ - Problems: pb-new ( elims -- p ) the trivial problem (Problem's
\   defaults) with eliminations elims; pb-copy ( p -- p' ) a problem of
\   its own (Lean's problems are values; here a problem changes in place,
\   so a caller that keeps the old one copies it first); pb-ok ( p --
\   addr ) possible, pb-false ( p -- addr ) proveFalse?'s recipe.
\ - pb-add-ineq, pb-add-eq ( p c l prf -- p ): addInequality and
\   addEquality of c + l . atoms >= 0 (= 0), prf a recipe of that;
\   pb-solve ( p -- p ) solveEqualities; pb-eliminate ( p -- p )
\   elimination (Fourier-Motzkin and the equalities, until the problem is
\   empty or impossible).
\ Not supported yet (unsupported, a named stop): an equality with no
\ coefficient +-1 (dealWithHardEquality's bmod; none of Init's 3,268
\ omega proofs needs one), and a problem with no variable to eliminate
\ (Lean reads data[0]! of an empty array there).
\ Throws as meta-must.fs's words do. Untrusted. State: none of its own
\ (the run's arena, omega/linear.fs).

require ./linear.fs
require ../std-hashmap.fs

\ ---- Facts and their justifications: recipes whose spec reads their
\ fields in pairs, a field's digit and a kind: l, n its list or integer
\ as a term, p its proof; S, L, D, J the field fact's
\ interval, list, isImpossible's decide proof and justification's proof;
\ "-v" is atomsCoeffs.
: om-fact ( l iv j -- f ) om-rec3 ;
: fact-l ( f -- l ) om-1@ ;
: fact-iv ( f -- iv ) om-2@ ;
: fact-j ( f -- j ) om-3@ ;
: impossible-h ( iv -- h )
  om-iv>e s" Lean.Omega.Constraint.isImpossible" om-app1 s" Bool.true" lf-mk-const0
  lf-mk-eq lf-mk-decide-proof ;
: rj-fact ( f c -- e ) dup [char] S = if drop fact-iv om-iv>e exit then
  dup [char] L = if drop fact-l om-list>e exit then
  [char] D = if fact-iv impossible-h else fact-j om-eval then ;
: rj-conv ( x c -- e ) dup [char] Z > 0= if rj-fact exit then
  dup [char] l = if drop om-list>e exit then  [char] n = if om-int>e else om-eval then ;
: rj-arg ( r d k -- e )
  over [char] - = if 2drop drop om-v exit then >r [char] 0 - om-rc@ r> rj-conv ;
: rj-apply ( r c-addr u spec u' -- e )
  2>r lf-mk-const0 2r> over + swap ?do over i c@ i 1+ c@ rj-arg lf-mk-app 2 +loop nip ;
: rj-tidy ( r -- e ) s" Lean.Omega.tidy_sat" s" 0S0L-v0J" rj-apply ;
: rj-combine ( r -- e ) s" Lean.Omega.Constraint.combine_sat'" s" 0S1S0L-v0J1J" rj-apply ;
: rj-combo ( r -- e ) s" Lean.Omega.combo_sat'" s" 1S3S0n1L2n3L-v1J3J" rj-apply ;
: rj-ineq ( r -- e ) s" Lean.Omega.Constraint.addInequality_sat" s" 0n1l-v2p" rj-apply ;
: rj-eq ( r -- e ) s" Lean.Omega.Constraint.addEquality_sat" s" 0n1l-v2p" rj-apply ;
: rj-false ( r -- e )
  s" Lean.Omega.Constraint.not_sat'_of_isImpossible" s" 0S0D0L-v0J" rj-apply ;

\ ---- Fact.tidy and Fact.combo.
: om-fact-tidy ( f -- f' ) dup fact-iv over fact-l ['] il-tidy om-do 0= if 2drop exit then
  swap rot 1 ['] rj-tidy om-recipe om-fact ;
: rc-pair ( r i -- x l ) 2dup om-rc@ -rot 1+ om-rc@ fact-l ;   \ a weight, its fact's list
: combo-l ( r -- l ) dup 0 rc-pair rot 2 rc-pair ['] il-combo om-do ;
: rc-scaled ( r i -- iv ) 2dup 1+ om-rc@ fact-iv -rot om-rc@ ['] iv-scale om-do ;
: combo-iv ( r -- iv ) dup 0 rc-scaled swap 2 rc-scaled ['] iv-add om-do ;
: om-fact-combo ( a f b g -- h )
  4 ['] rj-combo om-recipe dup combo-l over combo-iv rot om-fact ;
: combo-1 ( g k f -- h ) rot 1 >big swap om-fact-combo ;   \ Fact.combo k f 1 g

\ ---- Problems: numVars, constraints, equalities, eliminations, possible,
\ proveFalse?'s recipe (the assumptions live in their facts' recipes).
begin-structure /pb  cell+   \ after the record's count cell (om-claim)
  field: pb-vars
  field: pb-map
  field: pb-eqs
  field: pb-elims
  field: pb-ok
  field: pb-false
end-structure
\ Lean's hashes need 64-bit cells (std-hashmap.fs): a narrower host's
\ maps are not supported yet.
lhm-64? [if] : om-map ( -- m ) ['] lhm-intlists om-do ;
[else] : om-map ( -- m ) s" Lean's hash map order needs 64-bit cells" om-stop ; [then]
: pb-new ( elims -- p )
  6 om-claim tuck pb-elims !  0 over pb-vars !  om-map over pb-map !  om-map over pb-eqs !
  true over pb-ok !  0 over pb-false ! ;
: map-copy ( addr -- ) dup @ lhm-copy lf-must swap ! ;
: pb-copy ( p -- p' )
  6 om-claim 2dup /pb move nip dup pb-map map-copy dup pb-eqs map-copy ;
: pb-empty? ( p -- flag ) pb-map @ lhm-size 0= ;
: map+ ( m key value -- ) lhm-insert lf-must drop ;

\ ---- insertConstraint and addConstraint (Core.lean:231-278).
: vars-max ( n p -- ) pb-vars tuck @ max swap ! ;
: pb-widen ( p f -- p f ) 2dup fact-l il-len swap vars-max ;
: pb-exact ( p f -- p f ) dup fact-iv iv-exact? if over pb-eqs @ over fact-l 0 map+ then ;
: pb-insert ( p f -- )
  dup fact-iv iv-impossible? if 1 ['] rj-false om-recipe over pb-false ! false swap
  pb-ok ! exit then  pb-widen pb-exact >r pb-map @ r@ fact-l r> map+ ;
: merge-made ( f g r -- h )   \ (f's list, r, Justification.combine)
  >r 2dup 2 ['] rj-combine om-recipe >r drop fact-l r> r> swap om-fact ;
: merge-fact ( f g -- h|0 )   \ the fact addConstraint inserts, 0 for none
  2dup ['] fact-iv 2each ['] iv-combine om-do
  over fact-iv over iv= if drop 2drop 0 exit then
  2 pick fact-iv over iv= if 2drop exit then merge-made ;
: pb-add ( p f -- ) over pb-ok @ 0= if 2drop exit then
  over pb-map @ over fact-l lhm-find if merge-fact ?dup 0= if drop exit then then
  dup fact-iv iv-trivial? if 2drop else pb-insert then ;

\ ---- selectEquality, replayEliminations, solveEasyEquality,
\ solveEqualities (Core.lean:289-374).
: il@0 ( l i -- x|0 ) il@ dup if dup bigint-sign 0= if drop 0 then then ;
: sel-new ( c -- pair ) dup ['] il-min-abs om-do om-rec2 ;
: max-abs ( l -- i ) ['] il-max-abs om-do ;
: sel-better? ( best cand -- flag )   \ m' < m, or m' = m and the smaller maxNatAbs
  2dup ['] om-2@ 2each swap bigint-compare dup if nip nip 0< exit then
  drop ['] om-1@ 2each ['] max-abs 2each swap bigint-compare 0< ;
: sel-step ( best c v -- best' ) drop over 0= if nip sel-new exit then
  over om-2@ 2 >big bigint-compare 0< if drop exit then
  sel-new 2dup sel-better? if nip else drop then ;
: pb-select ( p -- c m true | false )
  0 swap pb-eqs @ ['] sel-step lhm-fold dup 0= if exit then dup om-1@ swap om-2@ true ;
: elim-k ( e y -- e k ) over om-3@ ['] bigint* om-do ['] bigint-negate om-do ;   \ -1*s*y
: elim-y ( g e -- g e y|0 ) 2dup om-2@ swap fact-l swap il@0 ;
: replay-one ( g e -- g' ) elim-y ?dup 0= if drop exit then elim-k swap om-1@ combo-1 ;
: pb-replay ( p f -- f' )
  swap pb-elims @ dup run-count 0 ?do dup i run@ swap >r replay-one r> loop drop ;
: easy-step ( p coeffs g -- p )
  nip over pb-elims @ run-last elim-y ?dup 0= if drop over swap pb-add exit then
  elim-k swap om-1@ combo-1 om-fact-tidy over swap pb-add ;
: pb-easy ( p c -- p' ) over pb-map @ over lhm-find 0= if drop exit then
  swap dup il-unit-index 0 max tuck il@ bigint-sign >big om-rec3
  over pb-elims @ swap lf-run+ pb-new swap pb-map @ ['] easy-step lhm-fold ;
: pb-solve ( p -- p' ) begin dup pb-ok @ while dup pb-select while
    1 >big bigint-compare if s" a hard equality (bmod, slice O2)" om-stop then pb-easy
  repeat then ;

\ ---- addInequality, addEquality (Core.lean:396-424).
: neg-iv ( c eq? -- iv ) >r ['] bigint-negate om-do r> over and ['] iv-new om-do ;
: assumed ( c l prf eq? rk -- f )
  swap >r 3 swap om-recipe dup 1 om-rc@ over 0 om-rc@ r> neg-iv rot om-fact ;
: pb-assume ( p f -- ) over swap pb-replay om-fact-tidy pb-add ;
: pb-add-ineq ( p c l prf -- p ) false ['] rj-ineq assumed over swap pb-assume ;
: pb-add-eq ( p c l prf -- p ) true ['] rj-eq assumed over swap pb-assume ;

\ ---- Fourier-Motzkin (Core.lean:435-572): a variable's data (its index,
\ the irrelevant facts, the lower and upper bounds as (fact, x) pairs,
\ both exact flags, the new problem), its selection, the elimination.
begin-structure /fm  cell+   \ after the record's count cell (om-claim)
  field: fm-i
  field: fm-irr
  field: fm-low
  field: fm-up
  field: fm-low-x   \ the lower bounds all exact
  field: fm-up-x
  field: fm-r
end-structure
: fm-new ( i -- d )
  7 om-claim dup cell+ 7 cells erase tuck fm-i !  true over fm-low-x !
  true over fm-up-x ! ;
: unit? ( x -- flag ) dup 1 >big bigint-compare 0= swap -1 >big bigint-compare 0= or ;
: fm-list+ ( d pair xt -- d pair ) >r 2dup swap r> execute lf-run+! ;   \ xt: a field
\ A side's exact flag (the field xt gives) kept true while each x is a unit.
: fm-exact! ( d pair xt -- d pair )
  >r over r> execute over om-2@ unit? over @ and swap ! ;
\ A bound into one side: its list and its exact flag, as two fields' xts.
: fm-add ( d pair list exact -- d pair ) >r fm-list+ r> fm-exact! ;
: fm-x ( d f -- d f x|0 ) over fm-i @ over fact-l swap il@0 ;
: fm-step ( d coeffs f -- d ) nip fm-x ?dup 0= if over fm-irr lf-run+! exit then
  2dup swap fact-iv swap ['] iv-scale om-do >r om-rec2
  r@ iv-lo if ['] fm-low ['] fm-low-x fm-add then
  r> iv-hi if ['] fm-up ['] fm-up-x fm-add then drop ;
: fm-data ( p i -- d ) fm-new swap pb-map @ ['] fm-step lhm-fold ;
: fm-size ( d -- n ) dup fm-low @ run-count swap fm-up @ run-count * ;
: fm-exact ( d -- flag ) dup fm-low-x @ swap fm-up-x @ or ;
: fm-empty? ( d -- flag ) dup fm-low @ run-count swap fm-up @ run-count or 0= ;
: fm-better? ( best d -- flag ) dup fm-size 0= if 2drop true exit then
  over fm-exact 0= over fm-exact and if 2drop true exit then
  2dup fm-exact swap fm-exact = >r fm-size swap fm-size < r> and ;
: fm-pick ( best d -- best' ) over 0= if nip exit then 2dup fm-better? if nip else drop
  then ;
: fm-consider ( best d -- best' done? )
  dup fm-empty? if drop false exit then fm-pick dup fm-size 0= ;
: fm-select ( p -- d|0 )
  0 over pb-vars @ 0 ?do over i fm-data fm-consider if nip unloop exit then loop nip ;
: fm-nth ( run j -- x ) over run-count 1- swap - run@ ;   \ the list's j-th, head first
: fm-combo ( fb ga -- h )   \ Fact.combo a f (-b) g, tidied
  dup om-2@ swap om-1@ >r swap dup om-1@ swap om-2@ ['] bigint-negate om-do r>
  om-fact-combo om-fact-tidy ;
: fm-pair ( d k -- fb ga )   \ product k: lower bound k / #upper, upper k mod #upper
  over fm-up @ run-count /mod swap >r over fm-low @ swap fm-nth swap fm-up @ r> fm-nth ;
: fm-cross ( d k -- d ) over swap fm-pair fm-combo over fm-r @ swap pb-add ;
: fm-irr-in ( d -- d )
  dup fm-irr @ run-count 0 ?do dup fm-r @ over fm-irr @ i fm-nth pb-insert loop ;
: pb-fm ( p -- r )
  dup fm-select dup 0= if lf-unported then swap pb-elims @ pb-new over fm-r !
  fm-irr-in dup fm-size 0 ?do i fm-cross loop fm-r @ ;
: pb-eliminate ( p -- p' )
  begin dup pb-ok @ over pb-empty? 0= and while pb-fm dup pb-ok @ if pb-solve then
  repeat ;
