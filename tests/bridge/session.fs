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
T{ s" Quot" nm known? -> false }T   \ met by the small base, which does not use it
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
\ ---- An import's check has the one limit of steps, whatever a check before it was given, and
\ that is enough for Mathlib's dearest theorem (instIsIsoIndCoimageImageComparison).
: import-budget ( -- outcome fuel )
  full ks-enter drop  1 lf-check-budget  unit ks-need cl-outcome
  lf-check-state lf-chk-budget @  ks-leave ks-close ;
T{ import-budget default-fuel = 226013339 default-fuel u< -> outcome-ok true true }T
." session: done" cr bye
