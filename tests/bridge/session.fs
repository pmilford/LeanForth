\ Unit tests of the add path's session (src/bridge/session.fs) over an Environment with Eq and
\ the quotient: the base checked from the Environment's own objects, an inductive block checked
\ as one library step when a declaration needs it, the names of a block's recursors, and what
\ no real Environment gives: a quotient met after the session opened over the small base, a
\ constant found under another's name or of another shape. (add-decl.fs tests the rest of the
\ session through the add itself.)
include support.fs
include env-double.fs

lf-bridge-private order+
wordlist dup order+ set-current   \ the test's own names first
\ ---- Eq, the quotient and an inductive block, as Lean's Init.Prelude and Init.Core have them.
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
\ inductive unit : Prop | mk
: unit ( -- e ) s" U" cst ;
: unit.mk ( -- n ) s" U" nm s" mk" nm. ;
: unit-ind ( -- cinfo ) s" U" nm none prop 0 0 unit.mk 0 box list-cons induct ;
: unit-mk ( -- cinfo ) unit.mk none unit s" U" nm 0 0 ctor ;
: unit-motive ( -- e ) unit u sort all ;
: unit-minor ( -- e ) 0 bv unit.mk none expr-mk-const app ;
: unit-rec ( -- cinfo )
  s" U" nm s" rec" nm. s" u" one unit-motive unit-minor unit 2 bv 0 bv app all all all s" U" nm 0 0
  unit.mk 0 unit-motive unit-minor 0 bv lam lam rule 1 recursor ;
: with ( kenv cinfo -- kenv' ) swap list-cons ;
: quotient ( kenv -- kenv' )
  eq-ind with eq-refl with eq-rec with quot-type with quot-mk with quot-lift with quot-ind with ;
: unit-block ( kenv -- kenv' ) unit-ind with unit-mk with unit-rec with ;

\ ---- The add on an Environment (borrowed), and what it says.
: added? ( kenv decl -- flag ) >r dup inc 0 0 r> 0 box add-decl obj-tag 1 = ;
: thm-unit ( -- decl ) s" t" unit unit.mk none expr-mk-const thm ;

none quotient unit-block constant full
\ The base: Eq's block and the quotient's four, all accepted, no slot of it with an owner.
: all-accepted? ( -- flag )
  lf-env-view drop true lf-input-count 0 ?do i lf-env-accepted nip ok? and loop ;
T{ full ks-enter kss-base# ks-leave -> outcome-ok 7 }T
T{ all-accepted? -> true }T
T{ 0 ks-library? 6 ks-library? 0 ks-owner -> true true 0 }T
\ A theorem over the block of U: its type, constructor and recursor in one step, library
\ slots that name no single ConstantInfo; the theorem after them.
T{ full thm-unit added? lf-input-count -> true 11 }T
T{ 7 ks-library? 9 ks-library? 7 ks-owner 10 ks-library? 10 ks-owner 0<> -> true true 0 false true }T
\ The base's constants are there for a declaration; a false theorem over the quotient is not
\ one: Quot.mk's own name for a proposition.
T{ full s" e" prop s" Eq" cst thm added? -> false }T

\ ---- The recursors' names of a block: T.rec, then T.rec_1 .. for its nested types.
: names= ( list1 list2 -- flag )
  begin over scalar? 0= while dup scalar? if 2drop false exit then
    2dup hd swap hd name-eq 0= if 2drop false exit then tl swap tl swap
  repeat scalar? nip ;
: nested-ind ( nested -- cinfo )
  s" N" nm none prop 0 0 none induct dup 0 ctor-get 5 3 pick ctor-set nip ;
: N. ( c-addr u -- n ) s" N" nm -rot nm. ;
: recs-of ( kenv name -- list | 0 ) swap ks-enter drop block-recs ks-leave ;
T{ full unit-block s" U" nm recs-of s" U" nm s" rec" nm. 0 box list-cons names= -> true }T
T{ full 2 box nested-ind with s" N" nm recs-of
   s" rec_2" N. s" rec_1" N. s" rec" N. 0 box list-cons list-cons list-cons names= -> true }T
\ No recursors of an unknown name, or of a constant that is no inductive type; a count past a
\ cell is none.
T{ full s" none" nm recs-of full unit.mk recs-of -> 0 0 }T
T{ full -1 cell-to-nat nested-ind with s" N" nm recs-of list-length -> 1 }T
\ An "all" that is no list of names: refused, by its reason.
: odd-all ( -- cinfo ) none nested-ind dup 0 ctor-get 3 3 box ctor-set ;
T{ full odd-all with s" N" nm recs-of cl-outcome cl-reason string-text
   s" malformed list of names" compare cl-again -> 0 outcome-invalid 0 }T

\ ---- What the Environment gives under a name is that name's constant, of a known shape.
T{ unit-mk unit.mk sound nip unit-mk s" U" nm sound -> true false }T
T{ 7 box s" U" nm sound -> false }T

\ A block the kernel refuses (U's recursor without the K rule) counts as nothing checked: what
\ uses it is refused, and refused again.
: odd-unit-rec ( -- cinfo ) unit-rec dup 0 ctor-get 7 cells 0 ctor-set-uint8 ;
none quotient unit-ind with unit-mk with odd-unit-rec with constant odd-unit
ks-close
T{ odd-unit thm-unit added? odd-unit thm-unit added? cl-done lf-input-count
   -> false false 7 10 }T
ks-close

\ ---- An Environment without the quotient: the small base. The quotient met later is not
\ checked: unsupported, never ok.
T{ none ax-A added? kss-base# -> true 1 }T
T{ full s" q" unit s" mk" Quot. zero cst1 thm added? -> false }T
T{ refusals 1- refusal@ dup refusal-code @ swap refusal-lean? -> exit-undecided false }T
ks-close

\ ---- An Environment whose Eq is not Lean's (its recursor without the K rule): its base is
\ not used, the small one is; a declaration that reaches the Eq or the quotient is refused by
\ that name, as rejected, no refusal of Lean's; another goes on.
: odd-rec ( -- cinfo ) eq-rec dup 0 ctor-get 7 cells 0 ctor-set-uint8 ;
none eq-ind with eq-refl with odd-rec with
quot-type with quot-mk with quot-lift with quot-ind with constant odd
: refused-for ( c-addr u -- code lean? flag )
  refusals 1- refusal@ {: r :} r refusal-text @ string-text 2swap search nip nip >r
  r refusal-code @ r refusal-lean? r> ;
T{ odd ks-enter kss-base# ks-leave -> outcome-ok 1 }T
T{ odd ax-A added? -> true }T
T{ odd s" e" prop s" Eq" nm zero cst1 thm added? s" it uses the imported 'Eq'" refused-for
   -> false exit-rejected false true }T
T{ odd s" q" prop s" mk" Quot. zero cst1 thm added? s" it uses the imported 'Eq'" refused-for
   -> false exit-rejected false true }T
ks-close
\ The true Eq, and a Quot.mk that is a proof of anything.
none eq-ind with eq-refl with eq-rec with quot-type with
s" mk" Quot. s" u" one prop 0 bv all 1 quot with quot-lift with quot-ind with constant forged
T{ forged ax-A added? kss-base# -> true 1 }T
T{ forged s" f" prop 0 bv all s" mk" Quot. zero cst1 thm added? s" it uses the imported 'Quot.mk'"
   refused-for -> false exit-rejected false true }T
ks-close

\ ---- A block the kernel accepts with a warning is not the one the Environment has (its flag
\ isRec is wrong here): refused by its name, in the base and as a library step alike.
: rec-flagged ( cinfo -- cinfo ) dup 0 ctor-get 6 cells 1 ctor-set-uint8 ;
none eq-ind rec-flagged with eq-refl with eq-rec with
quot-type with quot-mk with quot-lift with quot-ind with constant flagged-base
T{ flagged-base ax-A added? kss-base# -> true 1 }T
T{ flagged-base s" e" prop s" Eq" nm zero cst1 thm added? s" it uses the imported 'Eq'" refused-for
   -> false exit-rejected false true }T
ks-close
none quotient unit-ind rec-flagged with unit-mk with unit-rec with constant flagged
T{ flagged thm-unit added? s" it uses the imported 'U" refused-for
   -> false exit-rejected false true }T
T{ flagged thm-unit added? -> false }T
ks-close
\ A base whose check ran out of fuel or room is not a wrong one: the limit is the answer.
T{ outcome-ok wrong-base? outcome-exhausted wrong-base? outcome-full wrong-base?
   -> false false false }T
T{ outcome-rejected wrong-base? outcome-invalid wrong-base? -> true true }T

\ ---- The small base's own name is a number, which no file writes: a text is free. Taken, it
\ is LeanForth's refusal, not one of Lean's.
T{ none s" _leanforth_base" type0 prop 1 def added? -> true }T
: numbered-def ( n -- decl ) {: n :}
  n none type0 cval prop 1 regular n dup inc 0 box list-cons 1 defn-val 1 decl ;
T{ none 0 box 0 box name-mk-num numbered-def added? s" LeanForth's kernel refused it" refused-for
   -> false exit-rejected false true }T
T{ none 0 box 1 box name-mk-num numbered-def added? -> true }T
ks-close
." session: done" cr bye
