\ The base of the kernel's session for the tests of the bridge (session.fs, recheck.fs): Eq's
\ inductive block and the quotient's four constants, as Lean's Init.Prelude and Init.Core have
\ them, and the makers of such ConstantInfos. Included after env-double.fs.
\ ---- Makers of ConstantInfos, Eq's block and the quotient's four.
: byte ( o off u -- o ) >r over swap r> ctor-set-uint8 ;
: list2 ( x y -- list ) 0 box list-cons list-cons ;
: u ( -- l ) s" u" param ;
: v ( -- l ) s" v" param ;
: u-v ( -- list ) s" u" nm s" v" nm list2 ;
: cst1 ( n l -- e ) 0 box list-cons expr-mk-const ;
: 2app ( f a b -- e ) >r app r> app ;
: Eq.refl ( -- n ) s" Eq" nm s" refl" nm. ;
: eq-of ( type a b l -- e ) {: t a b l :} s" Eq" nm l cst1 t app a app b app ;
: induct ( name params type parameters indices ctors -- cinfo ) {: n ps t p i cs :}
  n ps t cval p box i box n dup inc 0 box list-cons cs 0 box 0 6 3 alloc-ctor
  5 field! 4 field! 3 field! 2 field! 1 field! 0 field!
  6 cells 0 byte 6 cells 1+ 0 byte 6 cells 2 + 0 byte 5 cinfo-new ;
: ctor ( name params type induct parameters fields -- cinfo ) {: n ps t i p f :}
  n ps t cval i 0 box p box f box 0 5 1 alloc-ctor 4 field! 3 field! 2 field! 1 field!
  0 field! 5 cells 0 byte 6 cinfo-new ;
: rule ( ctor fields rhs -- rule ) >r box r> 0 3 0 alloc-ctor 2 field! 1 field! 0 field! ;
: recursor ( name params type induct parameters indices rule k -- cinfo )
  {: n ps t i p x r k :}
  n ps t cval i 0 box list-cons p box x box 1 box 1 box r 0 box list-cons
  0 7 2 alloc-ctor 6 field! 5 field! 4 field! 3 field! 2 field! 1 field! 0 field!
  7 cells k byte 7 cells 1+ 0 byte 7 cinfo-new ;
\ Eq.{u} : {a : Sort u} -> a -> a -> Prop, refl and rec.{u_1, u} (Lean's kernel names the
\ level a recursor eliminates into u, or u_1 when the type has a u).
: eq-ind ( -- cinfo )
  s" Eq" nm s" u" one u sort 0 bv 1 bv prop all all all 2 1 Eq.refl 0 box list-cons induct ;
: eq-refl ( -- cinfo )
  Eq.refl s" u" one u sort 0 bv 1 bv 0 bv 0 bv u eq-of all all s" Eq" nm 2 0 ctor ;
: refl-of ( type a -- e ) >r Eq.refl u cst1 swap app r> app ;
: u_1 ( -- l ) s" u_1" param ;
\ motive : (b : A) -> a = b -> Sort u_1, under A and a.
: eq-motive ( -- e ) 1 bv 2 bv 1 bv 0 bv u eq-of u_1 sort all all ;
: eq-minor ( -- e ) 0 bv 1 bv 2 bv 1 bv refl-of 2app ;      \ motive a (refl a)
: eq-rec-type ( -- e )
  u sort 0 bv eq-motive eq-minor 3 bv 4 bv 3 bv 0 bv u eq-of 3 bv 1 bv 0 bv 2app
  all all all all all all ;
: eq-rec ( -- cinfo )
  s" Eq" nm s" rec" nm. s" u_1" nm s" u" nm list2 eq-rec-type s" Eq" nm 2 1
  Eq.refl 0 u sort 0 bv eq-motive eq-minor 0 bv lam lam lam lam rule 1 recursor ;
\ Quot.{u}, mk, lift.{u, v} and ind.
: quot ( name params type kind -- cinfo )
  >r cval 0 1 1 alloc-ctor 0 field! 1 cells r> byte 4 cinfo-new ;
: rel ( -- e ) 0 bv 1 bv prop all all ;                     \ A -> A -> Prop, under A
: Quot. ( c-addr u -- n ) s" Quot" nm -rot nm. ;
: quot-of ( type r -- e ) >r s" Quot" nm u cst1 swap app r> app ;
: mk-of ( type r a -- e ) >r >r s" mk" Quot. u cst1 swap app r> app r> app ;
: quot-type ( -- cinfo ) s" Quot" nm s" u" one u sort rel u sort all all 0 quot ;
: quot-mk ( -- cinfo )
  s" mk" Quot. s" u" one u sort rel 1 bv 2 bv 1 bv quot-of all all all 1 quot ;
\ forall a b, r a b -> f a = f b, under A, r, B and f.
: respects ( -- e )
  3 bv 4 bv 4 bv 1 bv 0 bv 2app
  4 bv 3 bv 2 bv app 3 bv 1 bv app v eq-of all all all ;
: quot-lift ( -- cinfo )
  s" lift" Quot. u-v u sort rel v sort 2 bv 1 bv all respects 4 bv 3 bv quot-of 3 bv
  all all all all all all 2 quot ;
: quot-ind ( -- cinfo )
  s" ind" Quot. s" u" one u sort rel 1 bv 0 bv quot-of prop all
  2 bv 1 bv 3 bv 2 bv 0 bv mk-of app all 3 bv 2 bv quot-of 2 bv 0 bv app
  all all all all all 3 quot ;
: with ( kenv cinfo -- kenv' ) swap list-cons ;
: quotient ( kenv -- kenv' )
  eq-ind with eq-refl with eq-rec with quot-type with quot-mk with quot-lift with quot-ind with ;
