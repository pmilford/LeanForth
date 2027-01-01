\ Unit tests of src/text/arms.fs and patterns.fs, without Lean: definitions by cases, fun[ and
\ match[, where and its fields, var: with a pattern, and every refusal.
include ../support/tester.fs
include ../support/checks.fs
require ../../src/text/rows.fs
lf-text order+

\ ---- The double: names and the values they take, signs and how they bind.
: is= ( c-addr u c-addr2 u2 -- flag ) compare 0= ;
: takes-double ( c-addr u -- n )
  2dup s" double" is= >r s" h1" is= r> or if 1 else takes-unknown then ;
' takes-double is takes-of
: sign-double ( c-addr u -- level left right true | false )
  2dup sign-row? if 2>r >r 2drop r> 2r> true exit then
  2dup s" <|" is= if 2drop 10 11 10 true exit then
  s" =" is= if 50 51 51 true else false then ;
' sign-double is sign-of

\ A ~ in the texts below is a line end of Lean's text; a block's lines begin a column further in.
create made 4000 allot   variable made#
: kept ( c-addr u -- )
  dup made# ! made swap move  made made# @ bounds ?do i c@ 10 = if [char] ~ i c! then loop ;
: result ( c-addr u -- n )
  0 command-read dup text-command = if command-text kept else
  dup text-refused = if refusal drop kept then then ;
: reads ( c-addr u c-addr2 u2 -- flag )
  2>r result text-command = made made# @ 2r> is= and  dup 0= if cr made made# @ type cr then ;
: refused-with ( c-addr u c-addr2 u2 -- from flag )
  2>r result text-refused = refusal nip nip swap
  made made# @ 2r@ nip min 2r> is= and  dup 0= if cr made made# @ type cr then ;

\ ---- Definitions by cases.
\ A name in a pattern is a variable of its alternative; double takes a value outside.
:noname ( c-addr u -- flag ) s" double" is= ; is pattern-variable?
T{ s" def f a a → | double => double 5 $ | n => 5 double end f" s" def f : a → a~ | double => double 5~ | n => double 5" reads
   s" def f := fun[ | double h => double 5 $ ] end f" s" def f := fun~ | double , h => double 5" reads
   s" def f := match[ x | 0 | double => double 5 $ ] end f" s" def f := match x with~ | 0 | double => double 5" reads
   s" def f a a → | double => 5 double end f" s" this value is left over: one value stands behind '=>'" refused-with
   s" theorem t a := by x by-match-with | double => 5 double by-exact | n => 5 double by-exact by-end end t"
   s" this value is left over: a step takes one value" refused-with
   -> true true true 26 true 46 true }T
:noname ( c-addr u -- false ) 2drop false ; is pattern-variable?
T{ s" def f a a → | 0 => 1 | n => n end f" s" def f : a → a~ | 0 => 1~ | n => n" reads -> true }T
T{ s" def f a explicit: x a a → | 0 b | c 1 => 1 end f"
   s" def f ( x : a ) : a → a~ | 0 , b | c , 1 => 1" reads -> true }T
T{ s" def f a | << x y >> => x end f" s" def f : a~ | ⟨ x , y ⟩ => x" reads -> true }T
T{ s" theorem t a | 0 => by by-rfl by-end | n => by by-simp by-rfl end t"
   s" theorem t : a~ | 0 => by~  rfl~ | n => by~  simp~  rfl" reads -> true }T
T{ s" example a | 0 => 1 end example" s" example : a~ | 0 => 1" reads -> true }T

\ ---- fun[ and match[; the value goes on around them.
T{ s" def f := fun[ | 0 => 1 | n => n ] end f" s" def f := fun~ | 0 => 1~ | n => n" reads -> true }T
T{ s" def f := fun[ | a => a ] double end f" s" def f := double fun~ | a => a" reads -> true }T
T{ s" def f := match[ a b | 0 1 => 2 | _ _ => 3 ] end f"
   s" def f := match a , b with~ | 0 , 1 => 2~ | _ , _ => 3" reads -> true }T
T{ s" def f := match[ a | 0 => 1 ] double end f"
   s" def f := double ( match a with | 0 => 1 )" reads -> true }T
T{ s" def f := fun[ | a => fun[ | b => a ] | c => [ c ] ] end f"
   s" def f := fun~ | a => fun~  | b => a~ | c => [ c ]" reads -> true }T

\ ---- where.
T{ s" instance i a where field x := 1 field f var: y b explicit: z a := y end i"
   s" instance i : a where~ x := 1~ f y ( z : b ) : a := y" reads -> true }T
T{ s" def d a where end d" s" def d : a where" reads -> true }T
T{ s" def d a where field f | 0 => 1 | n => n field g a := by by-rfl field h := by by-rfl end d"
   s" def d : a where~ f~  | 0 => 1~  | n => n~ g : a := by~  rfl~ h := by~  rfl" reads -> true }T

\ ---- struct[
T{ s" def f := struct[ field a := 1 field b ] end f" s" def f := {~ a := 1 ,~ b }" reads -> true }T
T{ s" def f := struct[ a b field a := 1 ] double end f" s" def f := double { a , b with~ a := 1 }" reads -> true }T
T{ s" def f := struct[ ] end f" s" def f := { }" reads  s" def f := struct[ field f var: x := x ] end f" s" def f := {~ f x := x }" reads -> true true }T
T{ s" def f := struct[ field f var: x field a := 1 ] end f" s" ':=' and a value are missing" refused-with -> 32 true }T
T{ s" def f := struct[ field a := 1 b ] end f" s" this value is left over: one value stands behind a field" refused-with -> 28 true }T
T{ s" def f := struct[ field a := 1 end f" s" a bracket is not closed" refused-with nip -> true }T

\ ---- if:, let:, have:, show; the name is known behind them, and no more after the closing word.
T{ s" def f := struct[ field a := by by-rfl ] end f" s" def f := {~ a := by~  rfl }" reads -> true }T
\ (A ] with one thing open: no field is around it.)
T{ s" theorem t a := by a ]" s" what is open here is not closed" refused-with nip -> true }T
T{ s" def f := a if: h h b then-else end f" s" def f := if h : a then h else b" reads -> true }T
T{ s" def f := a if: h1 h1 b then-else 1 = end f" s" def f := ( if h1 : a then h1 else b ) = 1" reads -> true }T
T{ s" def f := 1 let:= h1 h1 in a h1 = end f" s" def f := ( let h1 := 1 ; h1 ) = h1 a" reads -> true }T
T{ s" def f := a 1 let: x x b = in end f" s" def f := let x : a := 1 ; x = b" reads
   s" def f := 1 let:= << h1 y >> h1 in end f" s" def f := let ⟨ h1 , y ⟩ := 1 ; h1" reads -> true true }T
T{ s" def f := a 1 letI: x b in end f" s" def f := letI x : a := 1 ; b" reads  s" def f := a 1 haveI: x b in end f" s" def f := haveI x : a := 1 ; b" reads
   s" def f := 1 letI:= x b in end f" s" def f := letI x := 1 ; b" reads  s" def f := 1 haveI:= x b in end f" s" def f := haveI x := 1 ; b" reads -> true true true true }T
T{ s" def f := a 1 have: _ b in end f" s" def f := have : a := 1 ; b" reads  s" def f := 1 have:= x x in end f" s" def f := have x := 1 ; x" reads -> true true }T
T{ s" def f := 1 a show end f" s" def f := show a from 1" reads
   s" def f := 1 have:= _ b in end f" s" def f := have := 1 ; b" reads
   s" def f := by by-rfl by-end a show end f" s" def f := show a by~ rfl" reads -> true true true }T
T{ s" def f := 1 2 let: << x y >> x in end f" s" def f := let ⟨ x , y ⟩ : 1 := 2 ; x" reads -> true }T
T{ s" def f := x a |>.b[ 1 ] <| end f" s" def f := x <| a |>.b 1" reads
   s" def f := x a <| |>.b end f" s" def f := ( x <| a ) |>.b" reads
   s" def f := a |>.b[ var: x x fun 1 ] end f" s" def f := a |>.b ( fun x => x ) 1" reads
   s" def f := a |>.b[ 1 var: x x fun ] end f" s" def f := a |>.b 1 fun x => x" reads
   s" def f := a |>.b[ var: x x fun ] |>.c end f" s" def f := ( a |>.b fun x => x ) |>.c" reads -> true true true true true }T
\ A value that is still to be used can stand below a have.
T{ s" def f := 2 1 a have: h h in = end f" s" def f := 2 = have h : 1 := a ; h" reads -> true }T
\ |>. takes all that stands before it, but what would read on; · keeps no parentheses of a field.
T{ s" def f := a |>.b end f" s" def f := a |>.b" reads  s" def f := a |>.b[ 1 a double ] end f" s" def f := a |>.b 1 ( double a )" reads
   s" def f := var: x x fun |>.b |>.c end f" s" def f := ( fun x => x ) |>.b |>.c" reads
   s" def f := a |>.b double end f" s" def f := double ( a |>.b )" reads -> true true true true }T
T{ s" def f := · .a parens end f" s" def f := ( ·.a )" reads -> true }T
T{ s" def f := |>.b end f" s" a value is missing" refused-with  s" def f := a |>.b[ ] end f" s" an argument is missing" refused-with -> 9 true 17 true }T
T{ s" def f := a if: h b then-else end f" s" a value is missing" refused-with -> 19 true }T
T{ s" def f := a if: h b c d then-else end f" s" this value is left over: two values stand" refused-with -> 17 true }T
T{ s" def f := 1 let: x x in end f" s" a value is missing" refused-with -> 11 true }T
T{ s" def f := 1 let:= x x x in end f" s" this value is left over: one value stands" refused-with -> 19 true }T
T{ s" def f := 1 in end f" s" what is open here" refused-with  s" def f := 1 2 then-else end f" s" what is open here" refused-with -> 11 true 13 true }T
T{ s" def f := 1 let:= x x end f" s" a bracket is not closed" refused-with nip -> true }T

\ ---- A fact by cases; and the alternatives of steps are what they were.
T{ s" theorem t a := by by-fact h a a → | 0 => 1 end h h by-exact end t"
   s" theorem t : a := by~ have h : a → a~  | 0 => 1~ exact h" reads -> true }T
T{ s" theorem t a := by a by-cases-with | inl b => by-rfl by-end end t"
   s" theorem t : a := by~ cases a with~  | inl b =>~   rfl" reads -> true }T

\ ---- var: with a pattern; its names take nothing from there on.
T{ s" def f := var: << h1 _ >> h1 fun end f" s" def f := fun ⟨ h1 , _ ⟩ => h1" reads -> true }T
T{ s" def f := var:[ x << y << z rfl >> >> ] z fun end f"
   s" def f := fun x ⟨ y , ⟨ z , rfl ⟩ ⟩ => z" reads -> true }T
T{ s" def f := var:[ ] a fun end f" s" a name must stand between the brackets" refused-with -> 15 true }T
T{ s" def f := var: = a fun end f" s" a name must stand here" refused-with -> 14 true }T

\ ---- Refusals.
T{ s" def f | => 1 end f" s" a pattern is missing before this word" refused-with -> 8 true }T
T{ s" def f | a | => 1 end f" s" a pattern is missing before this word" refused-with -> 12 true }T
T{ s" def f | a => end f" s" a value is missing" refused-with -> 13 true }T
T{ s" def f | a => 1 2 end f" s" this value is left over: one value stands behind '=>'" refused-with -> 13 true }T
T{ s" def f | a 1 end f" s" '=>' and a value are missing" refused-with -> 12 true }T
T{ s" def f | a => 1 => 2 end f" s" '=>' stands behind the patterns" refused-with -> 15 true }T
T{ s" def f a => 1 end f" s" '=>' stands behind the patterns" refused-with -> 8 true }T
T{ s" def f a b | 0 => 1 end f" s" this value is left over: one statement at most" refused-with -> 6 true }T
T{ s" def f := | a => 1 end f" s" no alternatives are open here" refused-with -> 9 true }T
T{ s" def f := fun[ a | b => 1 ] end f" s" this value is left over: no word behind it takes it" refused-with -> 14 true }T
T{ s" def f := fun[ ] end f" s" what is open here is not closed by this word" refused-with -> 14 true }T
T{ s" def f := match[ | a => 1 ] end f" s" a value to match is missing before '|'" refused-with -> 16 true }T
T{ s" def f := fun[ | a => 1 end f" s" a bracket is not closed before this word" refused-with -> 23 true }T
T{ s" def f := fun[ | a => by-rfl ] end f" s" a step stands in a block" refused-with -> 21 true }T
T{ s" def f | a => 1 ] end f" s" what is open here" refused-with -> 15 true }T
T{ s" def f where field a := private 1 field b := private by by-rfl by-end end f" s" def f where~ a := private 1~ b := private by~  rfl" reads -> true }T
T{ s" def f where field a := 1 private end f" s" 'f' is not closed" refused-with -> 25 true }T
T{ s" def f where field a 1 field b := 1 end f" s" ':=' and a value are missing" refused-with nip -> true }T
T{ s" def f where field a := end f" s" a value is missing" refused-with -> 23 true }T
T{ s" def f where field a := 1 2 end f" s" this value is left over: one value stands behind a field" refused-with -> 23 true }T
T{ s" def f where 1 field a := 1 end f" s" this value is left over: no word behind it takes it" refused-with -> 12 true }T
T{ s" def f where 1 end f" s" this value is left over: no word behind it takes it" refused-with -> 12 true }T
T{ s" def f := field a := 1 end f" s" a field stands behind where or in struct[" refused-with -> 9 true }T
T{ s" def f where by-rfl end f" s" a step stands in a block" refused-with -> 12 true }T
T{ s" def f where where end f" s" ':=' stands once" refused-with -> 12 true }T
T{ s" def f where field 1 := 1 end f" s" a name must stand here" refused-with -> 18 true }T

\ ---- Small words of terms.
T{ s" def f := a inferInstanceAs end f" s" def f := inferInstanceAs <| a" reads -> true }T
T{ s" def f := a double inferInstanceAs a $ end f" s" def f := ( inferInstanceAs <| double a ) a" reads -> true }T
T{ s" def f := inferInstanceAs end f" s" a value is missing" refused-with -> 9 true }T
T{ s" def f := $h double end f" s" def f := double $h" reads -> true }T
T{ s" def f := $1 end f" result -> text-refused }T

\ ---- Variables with a value for calls that leave them out: they count for none.
\ (f alone is f with that value, so y is not given to x.)
T{ s" def f a a default: x a explicit: y a := f y $ end f" s" def f ( x : a := a ) ( y : a ) : a := ( f ) y" reads
   s" def f a explicit: y a a default: x a := y f end f" s" def f ( y : a ) ( x : a := a ) : a := f y" reads -> true true }T
T{ s" def f a by by-rfl by-end default:[ x y ] a := x end f" s" def f ( x y : a := by~ rfl ) : a := x" reads -> true }T
T{ s" def f _ a default: x a := x end f" s" def f ( x := a ) : a := x" reads -> true }T
T{ s" def f a default: x a := x end f" s" default: takes a type and a value" refused-with -> 8 true }T
T{ s" def f a a default:[ ] a := x end f" s" a name must stand between the brackets" refused-with -> 20 true }T

\ ---- Structures and classes: the header, what is extended, the fields with their types.
T{ s" structure C a explicit: x where field one x field y a explicit: n one n = := x end C"
   s" structure C ( x : a ) where~ one : x~ y ( n : a ) : one = n := x" reads -> true }T
T{ s" class C a explicit: x a extends[ x a ] where end C"
   s" class C ( x : a ) : a extends x , a where" reads -> true }T
T{ s" class C a explicit: x extends[ x ] Prop end C"
   s" class C ( x : a ) extends x : Prop" reads -> true }T
T{ s" class C end C" s" class C" reads  s" class C a end C" s" class C : a" reads -> true true }T
T{ s" structure C where field x a implicit: y y field f a a → | 0 => 1 end C"
   s" structure C where~ x { y : a } : y~ f : a → a~  | 0 => 1" reads -> true }T
T{ s" class C where field f a explicit: x a end C" s" class C where~ f ( x : a ) : a" reads -> true }T
T{ s" class C where /-- one -/ field x a := by by-rfl /-- two -/ field y a end C"
   s" class C where~ /-- one -/~  ~ x : a := by~  rfl~ /-- two -/~  ~ y : a" reads -> true }T
\ A field is a name for those behind it, not for the next command: double takes one value.
T{ s" class C where field double a field y double end C"
   s" class C where~ double : a~ y : double" reads -> true }T
T{ s" class C where field double a end C" result drop
   s" def f := double end f" s" a value is missing" refused-with -> 9 true }T
T{ s" class C where field a a end C" result drop  s" /-- d -/ def g := 1 end g" s" ~/-- d -/~ def g := 1" reads -> true }T 
\ What stands behind the steps of a have begins a line, no further left than the have.
T{ s" def C a := a by by-rfl by-end have: h a by by-rfl by-end have: k h in in end C"
   s" def C : a :=~ have h : a := by~  rfl~ have k : a := by~  rfl~ h" reads -> true }T

\ ---- inductive, its constructors, and deriving[ ].
T{ s" inductive C constructor a constructor b end C" s" inductive C~ | a~ | b" reads -> true }T
T{ s" inductive C a where /-- d -/ constructor a constructor b a explicit: x C x $ deriving[ a b ] end C"
   s" inductive C : a where~ /-- d -/~  ~ | a~ | b ( x : a ) : C x deriving a , b" reads -> true }T
T{ s" inductive C a /-- d -/ constructor a a constructor b deriving[ a ] end C"
   s" inductive C : a~ /-- d -/~  ~ | a : a~ | b deriving a" reads -> true }T
T{ s" structure C a deriving[ a ] end C" s" structure C : a deriving a" reads
   s" structure C a where field b c deriving[ a ] end C" s" structure C : a where~ b : c deriving a" reads
   s" def C := a deriving[ a ] end C" s" def C := a deriving a" reads -> true true true }T
T{ s" inductive C constructor h1 constructor b a explicit: x x h1 end C" s" inductive C~ | h1~ | b ( x : a ) : h1 x" reads -> true }T
T{ s" inductive C extends[ a ] end C" s" only a structure or a class" refused-with -> 12 true }T
T{ s" inductive C a field x a end C" s" an inductive type has constructors" refused-with -> 14 true }T
\ In a structure it names what makes one, before the fields.
T{ s" structure C a explicit: k where constructor m field b a end C" s" structure C ( k : a ) where~ m ::~ b : a" reads
   s" structure C where /-- d -/ constructor m field b a end C" s" structure C where~ /-- d -/~  ~ m ::~ b : a" reads -> true true }T
T{ s" def f := constructor x a end f" s" a constructor stands in an inductive type or a structure" refused-with -> 9 true }T
T{ s" structure C where constructor 1 field b a end C" s" a name must stand here" refused-with -> 30 true }T
T{ s" inductive C constructor a b c end C" s" this value is left over: one statement" refused-with -> 26 true }T
T{ s" def C := a deriving[ a ] b end C" s" this value is left over: only 'end'" refused-with -> 25 true }T
T{ s" def C := a deriving[ a ] := end C" s" ':=' stands once" refused-with -> 25 true }T
T{ s" def C := a deriving[ ] end C" s" a name must stand between" refused-with -> 21 true }T
T{ s" def C := a deriving[ a ] deriving[ a ] end C" s" only 'end' stands here" refused-with -> 25 true }T
T{ s" deriving[ a ]" s" 'deriving[' stands before the 'end'" refused-with -> 0 true }T

T{ s" class C extends[ ] end C" s" what is extended is missing" refused-with -> 17 true }T
T{ s" def f extends[ a ] := 1 end f" s" only a structure or a class" refused-with -> 6 true }T
T{ s" class C a b end C" s" this value is left over: one statement at most" refused-with -> 8 true }T
T{ s" class C extends[ a ] a b where end C" s" this value is left over: one statement at most" refused-with -> 21 true }T
T{ s" class C where field x a b end C" s" this value is left over: one statement at most" refused-with -> 22 true }T
T{ s" class C where field x a := end C" s" a value is missing" refused-with -> 27 true }T
T{ s" class C where a end C" s" this value is left over: no word behind it takes it" refused-with -> 14 true }T
T{ s" class C := 1 end C" s" the fields of a structure stand behind where" refused-with -> 8 true }T
T{ s" class C where field x a end D" s" this must be 'C'" refused-with -> 28 true }T
T{ s" class C where field x a extends[ a ] end C" s" ':=' stands once" refused-with -> 24 true }T
T{ s" class C extends[ a where" s" a bracket is not closed" refused-with -> 19 true }T
T{ s" instance _ a where /-- d -/ field x := 1 end instance"
   s" 'instance' is not closed" refused-with -> 19 true }T

order-
\ ---- struct[ ... .. ]: the rest is left to Lean.
T{ s" def f := struct[ field a := 1 .. ] end f" s" def f := {~ a := 1 ,~ .. }" reads
   s" def f := struct[ a field b .. ] end f" s" def f := { a with~ b ,~ .. }" reads
   s" def f := struct[ .. ] end f" s" def f := {~ .. }" reads
   s" def f := struct[ field a := by by-rfl .. ] end f" s" def f := {~ a := by~  rfl ,~ .. }" reads
   s" def f := struct[ field a := h .. $ ] end f" s" def f := {~ a := h .. }" reads -> true true true true true }T
T{ s" def f := struct[ field a := .. ] end f" s" a value is missing" refused-with nip -> true }T
T{ s" def f := struct[ field a := 1 .. field b ] end f" s" this value is left over" refused-with nip -> true }T
T{ s" def f := [ a .. ] end f" s" def f := [ a , .. ]" reads -> true }T
\ In an alternative each field says its pattern too; behind => it is a value again.
T{ s" def f := match[ x | struct[ field a := a field b := 1 ] => struct[ field a ] ] end f" s" def f := match x with~ | {~  a := a ,~  b := 1 } => {~  a }" reads
   s" def f := match[ x | struct[ field a ] => 1 ] end f" s" def f := match x with~ | {~  a } => 1" reads
   s" def f := match[ x | << struct[ field a .. ] b >> => 1 ] end f" s" def f := match x with~ | ⟨ {~  a ,~  .. } , b ⟩ => 1" reads
   s" def f := fun[ | struct[ field a .. ] some => 1 ] end f" s" def f := fun~ | {~  a ,~  .. } , some => 1" reads
   s" def f := match[ struct[ field a ] | 0 => 1 ] end f" s" def f := match {~ a } with~ | 0 => 1" reads -> true true true true true }T

\ ---- A field in brackets, with the words of a header.
T{ s" structure C where a explicit: x a implicit:[ y z ] x double instance: h a 1 default: d end C"
   s" structure C where~ ( x : a )~ { y z : a }~ [ h : double x ]~ ( d : a := 1 )" reads -> true }T
\ Behind a field with a type, with a value, with steps; and before another one.
T{ s" structure C where field x a explicit: n a n = a explicit: y field z a := y b explicit: w field v a := by by-rfl a explicit: u end C"
   s" structure C where~ x ( n : a ) : a = n~ ( y : a )~ z : a := y~ ( w : b )~ v : a := by~  rfl~ ( u : a )" reads -> true }T
\ Its own comment, a value that has variables itself, and deriving behind it.
T{ s" structure C where /-- one -/ a explicit: x field f a := a explicit: y y fun a explicit: z deriving[ A ] end C"
   s" structure C where~ /-- one -/~  ~ ( x : a )~ f : a := fun ( y : a ) => y~ ( z : a ) deriving A" reads -> true }T
\ Those behind it can name it, and no more the variables of the field before it.
T{ s" structure C where field f a explicit: double a double = a explicit: x field z x double end C"
   s" structure C where~ f ( double : a ) : a = double~ ( x : a )~ z : double x" reads -> true }T
T{ s" structure C where a explicit: double field z double 1 = end C" s" structure C where~ ( double : a )~ z : double = 1" reads -> true }T
\ A field without a type keeps its variables; no field of an instance has brackets.
T{ s" structure C where field x a a explicit: double field z double 1 = end C"
   s" structure C where~ x : a~ ( double : a )~ z : double = 1" reads -> true }T
T{ s" structure C where field x a explicit: n field y a end C" s" structure C where~ x ( n : a )~ y : a" reads -> true }T
T{ s" def f where field x := 1 a explicit: y field z := 1 end f" s" ':=' and a value are missing" refused-with nip -> true }T
T{ s" structure C where field x a := a explicit: y y end C" s" a variable is open" refused-with nip -> true }T

\ ---- A field alone behind where: the value of that name.
T{ s" def f where field a c explicit: b end f" s" a variable is open" refused-with nip -> true }T
T{ s" def f where field a field b := 1 field c end f" s" def f where~ a~ b := 1~ c" reads -> true }T
T{ s" def f where field a var: x field b := 1 end f" s" ':=' and a value are missing" refused-with nip -> true }T

\ ---- .. in a bracket that stands in a struct[ is the bracket's.
T{ s" def f := struct[ [ a .. ] field b := 1 ] end f" s" def f := { [ a , .. ] with~ b := 1 }" reads
   s" def f := struct[ tuple[ s .. ] field b := 1 ] end f" s" def f := { ( s , .. ) with~ b := 1 }" reads
   s" def f := struct[ field b := [ a .. ] ] end f" s" def f := {~ b := [ a , .. ] }" reads -> true true true }T
T{ s" structure C where 2 default: x end C" s" default: takes a type and a value" refused-with nip -> true }T
\ One field alone behind fun and let is no pattern for Lean, but a variable that is not written.
T{ s" def f := var: struct[ field a ] 1 fun end f" s" one field alone says its pattern here: field NAME := NAME" refused-with nip
   s" def f := 1 let:= struct[ field a ] 1 in end f" s" one field alone says its pattern here" refused-with nip
   s" def f := var: struct[ field a := a ] 1 fun end f" s" def f := fun { a := a } => 1" reads
   s" def f := var: struct[ field a .. ] 1 fun end f" s" def f := fun { a , .. } => 1" reads -> true true true true }T
.( tests/text/arms.fs: all tests passed) cr bye
