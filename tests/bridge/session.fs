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
include base-double.fs
\ inductive unit : Prop | mk   (or with a constructor of another name)
: unit ( -- e ) s" U" cst ;
: unit.mk ( -- n ) s" U" nm s" mk" nm. ;
: ind-of ( n -- cinfo ) {: mk :} s" U" nm none prop 0 0 mk 0 box list-cons induct ;
: con-of ( n -- cinfo ) none unit s" U" nm 0 0 ctor ;
: unit-motive ( -- e ) unit u sort all ;
: minor-of ( n -- e ) none expr-mk-const 0 bv swap app ;
: rec-of ( n -- cinfo ) {: mk :}
  s" U" nm s" rec" nm. s" u" one unit-motive mk dup inc minor-of unit 2 bv 0 bv app all all all
  s" U" nm 0 0 mk dup inc 0 unit-motive mk minor-of 0 bv lam lam rule 1 recursor ;
: unit-ind ( -- cinfo ) unit.mk ind-of ;
: unit-mk ( -- cinfo ) unit.mk con-of ;
: unit-rec ( -- cinfo ) unit.mk rec-of ;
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
\ The same block, quotient and Eq as objects of another environment: nothing is checked again.
none quotient unit-block constant full2
: needed ( kenv e -- outcome n )   \ and how many slots there are
  swap ks-enter drop ks-need cl-outcome cl-again lf-input-count ks-leave ;
T{ full2 unit needed  full2 s" Quot.mk" dotted none expr-mk-const needed  full2 thm-unit added?
   -> outcome-ok 11 outcome-ok 11 true }T
\ Every member of a block is known by its name, and the base's constants are.
: known? ( name -- flag ) dup ks-library-of 0<> swap dec ;
T{ s" U" nm known? unit.mk known? s" U" nm s" rec" nm. known? s" Eq" nm known? s" W" nm known?
   -> true true true true false }T
\ A block of that name with a constructor that was not met: another one, no verdict on it.
: unit.two ( -- n ) s" U" nm s" two" nm. ;
none quotient unit.two ind-of with unit.two con-of with unit.two rec-of with constant other-block
T{ other-block s" t2" unit unit.two none expr-mk-const thm added?  unit.two known?
   -> false false }T
T{ refusals 1- refusal@ dup refusal-code @ swap refusal-lean? -> exit-undecided false }T
\ Not the known constant: a member never met, and a known name that the Environment at hand
\ does not have.
: same-there? ( kenv cinfo -- flag ) swap ks-enter drop cinfo-val known-same? ks-leave ;
T{ other-block unit.two con-of same-there?  none quotient unit-ind same-there?
   full unit-ind same-there? -> false false true }T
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
\ After the right block, one with that recursor is another: not supported, by that reason, also
\ where the file sees its imports without their hidden parts.
: another? ( -- flag )
  need drop string-text s" 'U': LeanForth has checked another constant" search nip nip ;
: odd-need ( -- outcome flag flag )
  odd-unit ks-enter drop unit.mk none expr-mk-const ks-need cl-outcome another?
  true exported-view! another? false exported-view!  cl-again ks-leave ;
T{ full thm-unit added? odd-need -> true outcome-unsupported true true }T
ks-close

\ An import that needs more expressions than the session has numbers for says that, with
\ both numbers, not that memory ran out; it is remembered, and nothing of it was checked.
: with-room ( xt -- )   \ xt ( -- ) run while no expression more has a number
  lf-term-view lf-tview-base dup @ >r  lf-term-live over !  >r execute r> r> swap ! ;
: roomless-need ( -- ) full ks-enter drop  [: unit ks-need ;] with-room  ks-leave ;
: reason-has? ( c-addr u -- flag )
  cl-reason ?dup if string-text 2swap search nip nip else 2drop false then ;
T{ roomless-need cl-outcome s" with it this run would hold " reason-has?
   s"  expressions, and LeanForth's kernel numbers at most " reason-has?
   -> outcome-full true true }T
: at-most ( -- c-addr u ) s"  at most " msg-new ks-numbers nip msg-u+ string-text ;
T{ ks-numbers u> at-most reason-has? -> true true }T   \ the room is the smaller, and named last
T{ need nip cl-again -> exit-limit }T
T{ full thm-unit added? lf-input-count kss-base# = -> false true }T
\ A unit refused before its check for another cause, here a constant nobody declares, is
\ not given that reason, though it was the last diagnostic.
: stray ( -- cinfo ) s" S" s" Nowhere" cst 0 ax decl-val counted 0 ctor-1 ;
: strayed ( -- outcome ) full ks-enter drop stray 1 ['] bx-cinfo library-step ks-leave ;
T{ ks-code lf-diag-session-room = strayed ks-code ks-roomless cl-reason
   -> true outcome-invalid 0 0 0 }T
ks-close
\ A declaration of the file's own past the room says the same; status 3, and it can be
\ added when there is room.
T{ full ks-enter unit ks-need cl-ok? ks-leave -> outcome-ok true }T
: detail-has? ( c-addr u -- flag )
  refusals 1- refusal@ refusal-text @ string-text 2swap search nip nip ;
: thm-id ( -- decl ) s" i" unit unit all unit 0 bv lam thm ;   \ i : U -> U
: roomless-own ( -- ) [: full thm-id added? drop ;] with-room ;
T{ roomless-own refusals 1- refusal@ refusal-code @
   s" with it this run would hold " detail-has? -> exit-limit true }T
T{ full thm-id added? -> true }T
ks-close
\ The next session starts without that reason, also one whose base is refused before its
\ check: here a Quot whose type names a constant nobody declares.
: stray-quot ( -- cinfo ) s" Quot" s" Nowhere" cst 0 ax decl-val counted 0 ctor-1 ;
none stray-quot with constant quotless
T{ roomless-need ks-code lf-diag-session-room = quotless 0 opened-on ok? ks-code
   -> true false 0 }T
ks-close

\ ---- An Environment without the quotient: the small base. The quotient met later is checked
\ as library steps, after Eq (quot-decl.fs has the rest).
T{ none ax-A added? kss-base# -> true 1 }T
T{ full s" Quot.mk" dotted none expr-mk-const needed -> outcome-ok 9 }T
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
T{ s" Quot" nm known? -> false }T   \ met by the small base, which does not use it
T{ forged s" f" prop 0 bv all s" mk" Quot. zero cst1 thm added? s" it uses the imported 'Quot.mk'"
   refused-for -> false exit-rejected false true }T
\ The whole base was refused, so Quot is too, for the base's reason, though nothing is wrong
\ with it alone.
T{ forged s" g" prop s" Quot" nm zero cst1 thm added? s" it uses the imported 'Quot.mk'"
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
\ ---- An import's check has the one limit of steps, whatever a check before it was given, and
\ that is enough for Mathlib's dearest theorem (instIsIsoIndCoimageImageComparison).
: import-budget ( -- outcome fuel )
  full ks-enter drop  1 lf-check-budget  unit ks-need cl-outcome
  lf-check-state lf-chk-budget @  ks-leave ks-close ;
T{ import-budget default-fuel = 226013339 default-fuel u< -> outcome-ok true true }T

\ ---- Imports assumed (ks-assumes!): taken after the audit alone, whatever the kernel would say.
\ w as each kind of one constant over the block of U; the outcome of asking for it, and how many
\ are assumed: the block as one, and w.
: w ( -- e ) s" w" cst ;
: asked-of ( kenv flag marked? -- outcome n )
  {: h m :} ks-close  h ks-assumes!  ks-enter drop
  w m ks-need-for cl-outcome ks-assumed#  cl-again ks-leave ;
: with-w ( decl -- kenv ) ci full ref swap with ;
: over-import ( decl flag -- outcome n ) {: h :} with-w h false asked-of ;
: wrong-def ( -- decl ) s" w" unit prop 1 def ;
: w-axiom ( -- decl ) s" w" unit.mk none expr-mk-const 0 ax ;
T{ wrong-def false over-import  w-axiom false over-import -> outcome-rejected 0 outcome-rejected 0 }T
T{ wrong-def true over-import  s" w" unit prop thm true over-import
   s" w" unit prop 0 opq true over-import  w-axiom true over-import
   -> outcome-ok 2 outcome-ok 2 outcome-ok 2 outcome-ok 2 }T
\ A right one is no other: the rule asks nothing of the kernel. One that names itself is taken too.
T{ s" w" unit unit.mk none expr-mk-const 1 def true over-import -> outcome-ok 2 }T
T{ s" w" unit w 1 def true over-import  s" w" w prop 1 def true over-import -> outcome-ok 2 outcome-ok 1 }T
\ What the audit finds is refused: a metavariable, a loose variable, a universe parameter twice; and
\ a name that the session has (the small base's).
: with-u-u ( -- decl )
  s" w" nm s" u" nm s" u" nm list2 type0 cval prop 1 regular none 1 defn-val 1 decl ;
T{ s" w" unit s" m" mv 1 def true over-import -> outcome-unsupported 1 }T
T{ with-u-u true over-import -> outcome-rejected 0 }T
T{ s" w" unit 0 bv 1 def true over-import -> outcome-invalid 1 }T
: base-named ( -- outcome n )   \ rejected, as its name is the small base's
  none 0 box 0 box name-mk-num numbered-def ci with
  ks-close  true ks-assumes!  ks-enter drop
  0 box 0 box name-mk-num none expr-mk-const ks-need cl-outcome ks-assumed#  cl-again ks-leave ;
T{ base-named -> outcome-rejected 0 }T
\ A block is taken whole, a wrong one too, with the shape that its own record gives; an unsafe
\ constant for an unsafe user.
: taken-U ( kenv flag -- outcome n )
  ks-close ks-assumes! ks-enter drop  unit ks-need cl-outcome ks-assumed#  cl-again ks-leave ;
: shape-at ( d -- shape ) lf-env lf-env-slot lf-slot-shape @ ;
: shape-of-U ( -- shape ) kss-base# shape-at ;
T{ odd-unit false taken-U  odd-unit true taken-U -> outcome-rejected 0 outcome-ok 1 }T
T{ full true taken-U shape-of-U  full false taken-U shape-of-U
   -> outcome-ok 1 0 0 lf-shape outcome-ok 0 0 0 lf-shape }T
T{ flagged true taken-U shape-of-U -> outcome-ok 1 0 true lf-shape }T
T{ s" w" unit prop 0 def with-w true true asked-of -> outcome-ok 2 }T
\ Each type of a block has its own: T0 : Prop | mk and T1 : Prop -> Prop | mk p : T1 p, together;
\ the shapes are those the kernel's check records.
: T0 ( -- e ) s" T0" cst ;                  : T1 ( -- e ) s" T1" cst ;
: T0.mk ( -- n ) s" T0" nm s" mk" nm. ;     : T1.mk ( -- n ) s" T1" nm s" mk" nm. ;
: T-names ( -- list ) s" T0" nm s" T1" nm list2 ;
: listed-both ( cinfo k -- cinfo ) over 0 ctor-get swap T-names ctor-set ;
: T-inds ( kenv -- kenv' )
  s" T0" nm none prop 0 0 T0.mk 0 box list-cons induct 3 listed-both with
  s" T1" nm none prop prop all 0 1 T1.mk 0 box list-cons induct 3 listed-both with ;
: T-mks ( kenv -- kenv' )
  T0.mk none T0 s" T0" nm 0 0 ctor with
  T1.mk none prop T1 0 bv app all s" T1" nm 0 1 ctor with ;
: T-motives ( -- m0 m1 ) T0 prop all  prop T1 0 bv app prop all all ;
: T-minors ( -- h0 h1 )
  1 bv T0.mk none expr-mk-const app
  prop  2 bv 0 bv app T1.mk none expr-mk-const 0 bv app app  all ;
: under-all ( m0 m1 h0 h1 e -- e' ) all all all all ;
: under-lam ( m0 m1 h0 h1 e -- e' ) lam lam lam lam ;
: with-two ( cinfo -- cinfo ) dup 0 ctor-get  dup 4 2 box ctor-set  5 2 box ctor-set  1 listed-both ;
: T0-rec ( -- cinfo )
  s" T0" nm s" rec" nm. none  T-motives T-minors T0 4 bv 0 bv app all under-all  s" T0" nm 0 0
  T0.mk 0 T-motives T-minors 1 bv under-lam rule  0 recursor with-two ;
: T1-rec ( -- cinfo )
  s" T1" nm s" rec" nm. none
  T-motives T-minors  prop T1 0 bv app 4 bv 1 bv app 0 bv app all all  under-all  s" T1" nm 0 1
  T1.mk 1 T-motives T-minors prop 1 bv 0 bv app lam under-lam rule  0 recursor with-two ;
: two-types ( -- kenv ) none quotient T-inds T-mks T0-rec with T1-rec with ;
: taken-T ( flag -- outcome shape0 shape1 )
  ks-close ks-assumes!  two-types ks-enter drop  T0 ks-need cl-outcome cl-again ks-leave
  kss-base# shape-at  kss-base# 1+ shape-at ;
T{ true taken-T  false taken-T
   -> outcome-ok 0 0 lf-shape 1 0 lf-shape  outcome-ok 0 0 lf-shape 1 0 lf-shape }T
\ Its audit is that of any block: a constructor whose type is a loose variable is not taken.
: loose-mk ( -- cinfo ) unit.mk none 0 bv s" U" nm 0 0 ctor ;
T{ none quotient unit-ind with loose-mk with unit-rec with true taken-U -> outcome-invalid 0 }T
\ A block without a type in its own list is refused by the closure, which would read the first.
: typeless ( -- cinfo ) unit-ind dup 0 ctor-get 3 0 box ctor-set ;
T{ none quotient typeless with unit-mk with unit-rec with true taken-U -> outcome-invalid 0 }T

\ What is said of one refused there: its form is its own fault; but a member that the file does not see is
\ a limit of LeanForth's, by its name.
: said-of ( kenv -- code flag )
  ks-close  true ks-assumes!  true exported-view!  dup kd kd-kenv !  ks-enter drop  unit ks-need
  need swap string-text s" cannot check without the hidden parts" search nip nip
  false exported-view!  0 kd kd-kenv !  cl-again ks-leave ;
T{ none quotient typeless with unit-mk with unit-rec with said-of
   none quotient unit-ind with unit-rec with said-of  none quotient unit-ind with unit-mk with said-of
   -> exit-malformed false exit-undecided true exit-undecided true }T

\ ---- The mark on a slot, on a block's first; its owner stays.
: slot-w ( -- d ) lf-input-count 1- ;
\ Two unsafe ones that use each other are one step of two slots, both relaxed, as when they are
\ checked; each member is audited. The kernel then lets no safe one use them, whoever asks.
: paired ( c-addr u e -- cinfo )   \ ... : U := e, of the group w, w2
  {: a u e :}  a u nm none unit cval e 1 regular s" w" nm s" w2" nm list2 0 defn-val 1 decl ci ;
: group-with ( e -- kenv )   \ w := w2, w2 := e
  full ref s" w" s" w2" cst paired with  s" w2" 3 roll paired with ;
T{ w group-with true true asked-of  lf-env-view drop
   slot-w 1- lf-env-relaxed slot-w lf-env-relaxed  slot-w 1- ks-assumed?
   -> outcome-ok 2 lf-safety-unsafe lf-safety-unsafe true }T
T{ s" m" mv group-with true true asked-of  0 bv group-with true true asked-of
   -> outcome-unsupported 1 outcome-invalid 1 }T
: over-w ( safety -- outcome relaxed? )   \ x : U := w, given to the kernel unasked
  {: safety :}  w group-with dup ref true true asked-of 2drop {: kenv :}
  mk-empty-array s" x" unit w safety def ci array-push {: cinfos :}
  kenv ks-enter drop  cinfos default-fuel ks-run ks-relaxed?  ks-leave ;
T{ 1 over-w  0 over-w -> outcome-rejected false outcome-rejected true }T
\ A record that is no group is not taken as one: an unsafe opaque constant in a mutual group.
: odd-group ( -- outcome code )
  ks-close  true ks-assumes!  full ks-enter drop  unit ks-need
  mk-empty-array s" o" unit unit.mk none expr-mk-const 1 opq ci array-push
  true ks ks-assuming !  default-fuel ks-run-mutual  false ks ks-assuming !  ks-code  ks-leave ;
T{ odd-group -> outcome-invalid lf-diag-bad-argument }T
T{ wrong-def true over-import 2drop
   slot-w ks-assumed? slot-w ks-library? slot-w ks-owner 0<> kss-base# ks-assumed? 0 ks-assumed?
   -> true true true true false }T
: owner-named? ( d c-addr u -- flag ) nm swap ks-owner info-name name-eq 0<> ;
T{ slot-w s" w" owner-named?  kss-base# ks-owner -> true 0 }T   \ (a block's members have none)
T{ s" w" unit unit.mk none expr-mk-const 1 def false over-import 2drop
   slot-w ks-assumed? slot-w ks-library? kss-base# ks-assumed? -> false true false }T
\ An axiom assumed is marked as one that is not Lean's own.
T{ wrong-def true over-import 2drop  lf-env-view drop slot-w lf-env-axioms
   w-axiom true over-import 2drop  lf-env-view drop slot-w lf-env-axioms
   -> 0 outcome-ok lf-axiom-unlisted outcome-ok }T
\ (A memory limit ends with the step: no use of the stores after it is refused. The audit makes
\ nothing that the limit counts, so it is never full, whatever the limit.)
: assumed-within ( decl bytes -- outcome limit n )
  {: bytes :}  ks-close  false ks-assumes!  full ks-enter drop  unit ks-need  ci 1 ['] bx-cinfo unit!
  default-fuel lf-check-budget  bytes lf-meter-limit!  assumed-step nip nip
  lf-meter lf-meter-limit @  ks-assumed#  0 lf-meter-limit!  ks-leave ;
T{ wrong-def 1 30 lshift assumed-within  wrong-def 1 assumed-within  w-axiom 1 assumed-within
   -> outcome-ok 0 1 outcome-ok 0 1 outcome-ok 0 1 }T
\ Nor one of a name that the session has, were it asked again.
: assumed-twice ( decl -- outcome n )
  ci dup full ref swap with  ks-close  true ks-assumes!  ks-enter drop  w ks-need
  1 ['] bx-cinfo unit!  default-fuel lf-check-budget  assumed-step nip nip  ks-assumed#  cl-again ks-leave ;
T{ wrong-def assumed-twice -> outcome-rejected 2 }T
\ It serves what comes after as any slot does, its body too: w : Prop := (fun _ : U => U) Prop.
: w-is-U ( -- decl ) s" w" prop unit unit lam prop app 1 def ;
: by-w ( -- decl ) s" t" w unit.mk none expr-mk-const thm ;
T{ ks-close false ks-assumes!  w-is-U with-w by-w added? -> false }T
T{ ks-close true ks-assumes!  w-is-U with-w by-w added? ks-assumed# -> true 2 }T
\ What is judged itself is not assumed, in the same session.
T{ w-is-U with-w dup ref s" f" unit prop thm added?  swap thm-unit added?  slot-w ks-assumed?
   -> false true false }T
\ The count goes with the session, and ks-over! takes the rule back.
T{ ks-close ks-assumed# ks-assumes? -> 0 true }T
T{ 0 0 0 ks-over! ks-assumes? -> false }T
\ A THROW while one is being assumed leaves no later check without the kernel.
: assumed-odd ( -- code )   \ 7 is no ConstantInfo
  ks-close  full ks-enter drop  7 1 ['] bx-cinfo unit!  ['] assumed-step catch ;
T{ assumed-odd 0<>  ks ks-assuming @  ks-assumed# -> true false 0 }T

\ ---- A name that the Environment lacks stays a name there: what an import writes with it is
\ taken, the name has one refused slot, and what asks the kernel for it is refused.
: gone ( -- e ) s" gone" cst ;
: w-gone ( -- decl ) s" w" prop gone 1 def ;
T{ w-gone false over-import -> outcome-invalid 0 }T
T{ w-gone true over-import -> outcome-ok 1 }T
: slots-named ( -- n )   \ of that name
  0 lf-input-count 0 ?do i lf-input-name lean-name dup s" gone" nm name-eq 0<> swap dec - loop ;
: w-w2 ( -- kenv ) s" w2" prop gone 1 def ci w-gone with-w swap with ;
T{ w-w2 true false asked-of slots-named -> outcome-ok 1 1 }T
T{ w-w2 ks-enter  s" w2" cst ks-need cl-outcome slots-named ks-assumed# ks-leave
   -> outcome-ok outcome-ok 1 2 }T
T{ ks-close true ks-assumes!  w-gone with-w s" t" w unit.mk none expr-mk-const thm added?
   ks-code lf-diag-unknown-constant = -> false true }T
\ The Environment has it after all: no bare name, nor when it is another's object there.
T{ full ks-enter unit.mk unseen? s" gone" nm unseen? ks-leave -> outcome-ok false true }T
\ One that no line can name is refused as it is, and asked for again it is asked for anew. No
\ question is left set, also after a THROW.
: w-nameless ( -- decl ) s" w" prop 0 box none expr-mk-const 1 def ;
T{ w-nameless true over-import  ks ks-question @  0 box has-slot? -> outcome-invalid 0 0 false }T
: bare-odd ( -- code ) full ks-enter drop  0 ['] bare-stepped catch nip  ks-leave ;   \ (no object)
T{ bare-odd 0<> ks ks-question @ ks-close -> true 0 }T
\ One without room for its slot: that is what is said.
: roomless-name ( -- ) w-gone with-w ks-enter drop  [: w ks-need ;] with-room  ks-leave ;
T{ ks-close true ks-assumes!  roomless-name cl-outcome s"  expressions, and " reason-has?
   -> outcome-full true }T
cl-again

\ ---- The same name in two Environments of the file's code: `both` has gone := U, `one` lacks it, and
\ in each w := gone. In whatever order they come, over `one` the kernel's answer counts only when it
\ did not look gone up: Lean's kernel would not find it there.
: gone-U ( -- cinfo ) s" gone" prop unit 1 def ci ;
: one ( -- kenv ) w-gone with-w ;
: both ( -- kenv ) one gone-U with ;
: strayed? ( -- flag )   \ what is said of the last refusal, as no refusal of Lean's
  refusals 1- refusal@ dup refusal-code @ exit-undecided = swap refusal-lean? 0= and
  s" used the constant 'gone' of another environment" detail-has? and ;
T{ ks-close true ks-assumes!  both by-w added?  one by-w added? strayed? -> true false true }T
T{ ks-close  one by-w added? strayed?  both by-w added?  one by-w added? strayed?
   -> false false true false true }T
T{ both by-w added?  one thm-unit added? -> true true }T   \ (none looked up)
\ The name alone is not enough, when w is one object in both and so known: `shown` has a gone too,
\ an axiom. An equal one in another object is enough.
w-gone ci constant the-w
: shares-w ( cinfo -- kenv ) full ref the-w ref with swap with ;
: bodied ( -- kenv ) gone-U shares-w ;
: shown ( -- kenv ) s" gone" prop 0 ax ci shares-w ;
T{ ks-close  bodied by-w added?  shown by-w added? strayed?  bodied by-w added? -> true false true true }T
T{ ks-close  shown by-w added? strayed?  bodied by-w added? strayed? -> false false false true }T
the-w dec
: s-over-w ( -- decl ) s" s" type0 prop 1 def ;
T{ ks-close  both ks-enter  gone ks-need  cl-ok?  ks-leave  one s-over-w added?  one by-w added? strayed?
   -> outcome-ok true true false true }T
\ A session that went on has the library's slots without their names: no other Environment's either.
T{ ks-close  full thm-unit added?  ks-go-on  full ks-enter  0 ks-library?  0 stray?  ks-leave
   -> true outcome-ok true false }T
\ Without an Environment, as where ks-over!'s find serves the imports, none lacks one.
variable far   : from-far ( name -- cinfo | 0 ) far @ found-in ;
: over-far ( kenv -- ) far !  ['] from-far ['] ks-library? 0 ks-over!  true ks-assumes! ;
: nowhere ( -- outcome )
  0 ks-enter drop  mk-empty-array  s" n" w unit.mk none expr-mk-const thm ci array-push
  default-fuel ks-run  ks-leave ;
T{ ks-close  w-is-U with-w dup ref over-far by-w added?  nowhere  ks ks-stray @
   -> true outcome-ok 0 }T
0 0 0 ks-over!  far @ dec  true ks-assumes!
\ Neither its own refused slot nor an import that the Environment has is one of them, and the next
\ check begins without.
T{ ks-close  one by-w added?  ks ks-stray @  both by-w added?  ks ks-stray @ -> false 0 true 0 }T
T{ one by-w added?  ks-strayed dup s" gone" nm name-eq swap dec  one thm-unit added?  ks ks-stray @
   -> false 1 true 0 }T

\ ---- The limit: each of the file's own has its full number of steps, until one has run out of more
\ than late-fuel over an assumed import; the later ones have that many, or their own less.
: budget ( -- n ) lf-check-state lf-chk-budget @ ;
: added-with ( kenv hb decl -- r ) >r 0 r> 0 box add-decl ;
: added-budget ( kenv hb -- n ) by-w added-with drop budget ;
: late? ( -- flag ) ks ks-late @ ;
T{ ks-close true ks-assumes!  w-is-U with-w 0 added-budget late?
   -> default-fuel false }T
\ (The budget of the last check is set by hand: to run out of so many steps takes minutes.)
: ended ( outcome budget -- ) lf-check-budget  ks-ended drop ;
: over-w-ended ( outcome budget -- n n )   \ the next two's budgets
  2>r ks-close true ks-assumes!  w-is-U with-w dup ref 0 added-budget drop  2r> ended
  dup ref 0 added-budget swap 1000 added-budget ;
T{ outcome-exhausted late-fuel 1+ over-w-ended late? -> late-fuel 1000 heartbeat-steps * true }T
T{ outcome-exhausted late-fuel over-w-ended late? -> default-fuel 1000 heartbeat-steps * false }T
T{ outcome-rejected default-fuel over-w-ended late? -> default-fuel 1000 heartbeat-steps * false }T
T{ outcome-exhausted ks-ended outcome-ok ks-ended -> outcome-exhausted outcome-ok }T
\ Without an assumed import nothing is late, however it ended; and the next session begins anew.
T{ ks-close false ks-assumes!  full ref thm-unit added?  outcome-exhausted default-fuel ended late?
   -> true false }T
T{ outcome-exhausted default-fuel over-w-ended 2drop  ks-close late? -> false }T
\ A question has the same, and an import always its full number.
: asked-budget ( -- n )
  full ref ks-enter drop  s" q" prop unit thm ci default-fuel ['] noop ks-ask  ks-leave budget ;
T{ ks-close asked-budget  true ks ks-late ! asked-budget -> default-fuel late-fuel }T
T{ wrong-def true over-import 2drop budget -> default-fuel }T
\ One whose body reduces without end stops what rests on it by the limit: status 3, never accepted.
: w-loops ( -- decl ) s" w" prop  prop 0 bv 0 bv app lam dup inc dup app  1 def ;
T{ ks-close true ks-assumes!  w-loops with-w 2000 by-w added-with obj-tag
   refusals 1- refusal@ refusal-code @  late? -> 0 exit-limit false }T
ks-close  false ks-assumes!
\ A step's names, levels and expressions go to the stage itself, or as text after ks-text!
\ (--final); no taker stays behind after a THROW (ADR 0030).
variable took
: thrower ( -- outcome ) step-start  bx bx-taker @ took !  -4000 throw ;
: taker-of ( text? -- ior in-step after stage )
  ks-text!  full ks-enter drop  ['] thrower ['] library-set ['] stepped catch nip nip
  took @  bx bx-taker @  bx bx-stage @  ks-leave ;
T{ false taker-of -> -4000 stage-taker line-taker 0 }T
T{ true taker-of -> -4000 line-taker line-taker 0 }T
false ks-text!
T{ full thm-unit added? -> true }T
\ A THROW of the word that is run after each step (ks-after!), at any step of a closure of
\ two units, leaves the session whole: what was taken stays, the rest is forgotten, and asked
\ for again it ends as without the stop. Lean's heartbeats are as before in each case.
variable steps-made   variable stop-at
: stepper ( -- ) 1 steps-made +!  steps-made @ stop-at @ = if -4138 throw then ;
: with-t ( kenv -- kenv' ) thm-unit decl-val counted 2 ctor-1 with ;
none quotient unit-block with-t constant two-units
mk-empty-array s" t" nm array-push constant names-needed
: need-by ( n -- ior )   \ stopped after n steps; 0: not at all
  stop-at !  steps-made off  ['] stepper ks-after!
  names-needed ['] ks-need-names catch dup if nip then  0 ks-after! ;
: whole? ( -- flag ) cl-ok? ks-broken? 0= and ;
: stopped-at ( n -- ior steps flag same-slots? beats )   \ then whole asked again
  ks-close  two-units ks-enter drop  heartbeats@ {: before :}
  need-by steps-made @  cl-forget whole?
  0 need-by drop  lf-input-count  heartbeats@ before - ks-leave ;
T{ 0 stopped-at -> 0 2 true lf-input-count 0 }T
lf-input-count constant all-slots
T{ 1 stopped-at -> -4138 1 true all-slots 0 }T
T{ 2 stopped-at -> -4138 2 true all-slots 0 }T
T{ 3 stopped-at -> 0 2 true all-slots 0 }T
ks-close
\ Nor do the constants that a declaration needs count, which are asked for by its expressions.
: one-need ( -- slots? beats )
  two-units ks-enter drop  lf-input-count heartbeats@
  s" t" nm 0 box expr-mk-const ks-need
  heartbeats@ swap -  lf-input-count rot > swap  ks-leave ks-close ;
: naming ( -- beats )   \ of the expression alone
  heartbeats@  s" t" nm 0 box expr-mk-const drop  heartbeats@ swap - ;
T{ one-need naming - -> true 0 }T
." session: done" cr bye
