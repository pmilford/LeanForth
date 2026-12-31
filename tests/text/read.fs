\ Unit tests of src/text/read.fs and rows.fs, without Lean: the names and signs are a double's.
\ Every word of a LeanForth text and what it makes; every refusal with its text and place;
\ where reading goes on after one; malformed text (each closer missing, bytes that are no
\ character, a text cut at every byte); state between commands; memory that runs out.
include ../support/tester.fs
include ../support/checks.fs
hex require ../../src/text/rows.fs base @ decimal constant base-after-load
T{ base-after-load -> 16 }T
T{ [defined] command-read [defined] sign-row -> false false }T
lf-text order+

\ ---- Without Lean every name is unknown and no sign binds.
T{ s" Nat.add" takes-of -> takes-unknown }T
T{ s" +" sign-of  s" ‖_‖" levels-of -> false false }T

\ ---- The double: names and the values they take, signs and how they bind.
: is= ( c-addr u c-addr2 u2 -- flag ) compare 0= ;
: takes-double ( c-addr u -- n ) {: a u :}
  a u s" Nat" is= a u s" rfl'" is= or if 0 exit then
  a u s" double" is= a u s" «odd name»" is= or if 1 exit then
  a u s" add_comm" is= a u s" max" is= or if 2 exit then
  a u s" two" is= if takes-two exit then  takes-unknown ;
' takes-double is takes-of
: sign-double ( c-addr u -- level left right true | false ) {: a u :}
  a u sign-row? if true exit then
  a u s" +" is= if 65 65 66 true exit then   a u s" *" is= if 70 70 71 true exit then
  a u s" =" is= a u s" <" is= or if 50 51 51 true exit then  false ;
' sign-double is sign-of
\ The double of levels-of: what it is asked is in the table's own words.
lf-text-private order+
: levels-double ( c-addr u -- level true | false ) {: a u :}
  levels-none
  a u s" term¬_" is= if s" ¬" sign+ 40 level+ 1024 true exit then
  a u s" ‖_‖" is= if s" ‖" sign+ 0 level+ s" ‖" sign+ 1024 true exit then
  a u s" -_" is= if s" -" sign+ 75 level+ 75 true exit then
  a u s" !" is= if 1000 level+ s" !" sign+ 1000 true exit then
  a u s" ⁻¹" is= if 1024 level+ s" ⁻¹" sign+ 1024 true exit then
  a u s" ∅" is= if s" ∅" sign+ 1024 true exit then
  a u s" term_On_" is= if 2 level+ s" on" sign+ 2 level+ 2 true exit then
  a u s" _≡_[MOD_]" is= if 51 level+ s" ≡" sign+ 51 level+ s" [MOD" sign+ 0 level+ s" ]" sign+ 50 true exit then
  a u s" ℤ_[_]" is= if s" ℤ_[" sign+ 0 level+ s" ]" sign+ 1024 true exit then
  a u s" ⨆" is= if s" ⨆" sign+ slot+ s" ," sign+ 60 level+ 60 true exit then
  a u s" ∫in_∂_" is= if s" ∫" sign+ slot+ s" in" sign+ 0 level+ s" ," sign+ 60 level+ s" ∂" sign+ 70 level+ 60 true exit then
  a u s" ∫in_.._" is= if s" ∫" sign+ slot+ s" in" sign+ 0 level+ s" .." sign+ 0 level+ s" ," sign+ 60 level+ 60 true exit then
  a u s" MDiff_" is= if s" MDiff" sign+ 1023 level+ 1024 true exit then
  a u s" ∮in_" is= if s" ∮" sign+ slot+ s" inC(" sign+ 0 level+ s" ," sign+ 0 level+ s" )," sign+ 60 level+ 60 true exit then
  a u s" term__⟦_⟧" is= if 0 level+ s\" \x02⟦" sign+ 0 level+ s" ⟧" sign+ 1024 true exit then
  a u s" term|___|" is= if s\" |\x02" sign+ 0 level+ s\" \x02|" sign+ 1024 true exit then
  a u s" [X]" is= if 0 level+ s" [X]" sign+ 9000 true exit then
  a u s" #_" is= if s" #" sign+ 1023 level+ 1023 true exit then
  a u s" ⟪_,_⟫__" is= if s" ⟪" sign+ 0 level+ s" ," sign+ 0 level+ s" ⟫_" sign+ 1024 level+ 1024 true exit then  false ;
' levels-double is levels-of
order-
T{ s" ->" sign-row? s" →" sign-row? -> 25 0 25 true 25 0 25 true }T
T{ s" ▸" sign-row? s" +" sign-row? -> 75 0 75 true false }T

\ ---- What a text gives: its first command, or its refusal and the place of it.
create made 4000 allot   variable made#
: kept ( c-addr u -- ) dup made# ! made swap move ;
: result ( c-addr u -- n )   \ the made text or the refusal is in made
  0 command-read dup text-command = if command-text kept else
  dup text-refused = if refusal drop kept then then ;
: gives ( c-addr u c-addr2 u2 -- flag )
  2>r result text-command = made made# @ 2r> is= and dup 0= if made made# @ type cr then ;
: told-at ( -- from ) refusal nip nip ;
: refuses ( c-addr u c-addr2 u2 -- from flag )   \ the refusal begins so
  2>r result text-refused = told-at swap  made made# @ 2r@ nip min 2r> is= and
  dup 0= if made made# @ type cr then ;

\ ---- Declarations.
T{ s" def f Nat explicit: n Nat := n n + end f"
   s" def f ( n : Nat ) : Nat := n + n" gives -> true }T
T{ s" theorem t Nat explicit:[ a b ] a b = := _ end t"
   s" theorem t ( a b : Nat ) : a = b := _" gives -> true }T
T{ s" def f := 1 end f" s" def f := 1" gives -> true }T
T{ s" def f var: x x := 1 end f" s" def f x : x := 1" gives -> true }T
T{ s" def f var:[ x y ] := 1 end f" s" def f x y := 1" gives -> true }T
T{ s" def f _ explicit: x := 1 end f" s" def f ( x ) := 1" gives -> true }T
T{ s" def f Prop explicit: p Type explicit: q p := 1 end f"
   s" def f ( p : Prop ) ( q : Type ) : p := 1" gives -> true }T
T{ s" def f" 1- 0 command-read s" def f := 1 end f" 0 command-read -> text-refused text-command }T
T{ command-name s" f" is= -> true }T

\ ---- Values: names, own names, variables and their fields, ticks, numbers, `$`, signs.
create body 400 allot   variable body#
: body+ ( c-addr u -- ) tuck body body# @ + swap move body# +! ;
: body-of ( c-addr u -- c-addr' u' )   \ that value in a declaration with a variable x
  0 body# !  s" def f Nat explicit: x := " body+ body+ s"  end f" body+ body body# @ ;
: valued ( c-addr u c-addr2 u2 -- flag )   \ the value alone of what is made
  2>r body-of result text-command =  made made# @ s" def f ( x : Nat ) := " nip /string
  2r> is= and dup 0= if made made# @ type cr then ;
T{ s" x double" s" double x" valued -> true }T
T{ s" x double double" s" double ( double x )" valued -> true }T
T{ s" x 2 add_comm" s" add_comm x 2" valued -> true }T
T{ s" x x + x double add_comm" s" add_comm ( x + x ) ( double x )" valued -> true }T
T{ s" ' double" s" double" valued s" ' double x $" s" double x" valued -> true true }T
T{ s" x.symm" s" x.symm" valued s" rfl'" s" rfl'" valued s" stranger" s" stranger" valued
   -> true true true }T
\ A universe is a name of nothing else, a number, or max and + 1 of such.
\ 2.5; MDiff_, whose word looks as a name does; Π.
T{ s" x 1 + :) double" s" double ( x + 1 : )" valued -> true }T
T{ s" 2.5 1 +" s" 2.5 + 1" valued  s" x double MDiff_" s" MDiff ( double x )" valued  s" x_" s" x_" valued
   s" Nat explicit: i x Π" s" Π ( i : Nat ) , x" valued -> true true true true }T
T{ s" def f := 2.x end f" s" '2.x' is no word" refuses -> 9 true }T
T{ s" u v max Type" s" Type max u v" valued  s" u 1 + Type" s" Type ( u + 1 )" valued
   s" u v max parens Type" s" Type ( max u v )" valued  s" u 1 + v max Sort" s" Sort max ( u + 1 ) v" valued
   s" x 1 + Type =" s" x + 1 = Type" valued  s" u x max Type =" s" max u x = Type" valued
   -> true true true true true true }T
T{ s" x double $(_)" s" $( double x )" valued  s" x $(_) 1 +" s" $( x ) + 1" valued -> true true }T
T{ s" x.{u} .g" s" x.{u}.g" valued -> true }T
T{ s" x 1 $ 2 named: n $ .g" s" x 1 ( n := 2 ).g" valued  s" x 1 $ .g" s" ( x 1 ).g" valued -> true true }T
T{ s" x f" s" f x" valued -> true }T   \ in its own body f takes its header's variable
T{ s" x 1 $ 2 $" s" x 1 2" valued s" x x 1 $ $" s" x ( x 1 )" valued -> true true }T
T{ s" x x + 1 $" s" ( x + x ) 1" valued -> true }T
T{ s" x «odd name»" s" «odd name» x" valued -> true }T
T{ s" «a b.c»" s" «a b.c»" valued s" p.«a b».q" s" p.«a b».q" valued -> true true }T
T{ s" x 1 + 2 *" s" ( x + 1 ) * 2" valued s" 1 2 * x +" s" 1 * 2 + x" valued -> true true }T
T{ s" x 1 -> 2 ->" s" ( x -> 1 ) -> 2" valued s" x 1 2 → →" s" x → 1 → 2" valued -> true true }T
T{ s" 007" s" 007" valued -> true }T

\ ---- Variables, and the words that close them.
T{ s" Nat explicit: y y y + fun" s" fun ( y : Nat ) => y + y" valued -> true }T
T{ s" var: y y fun" s" fun y => y" valued  s" var: _ 1 fun" s" fun _ => 1" valued -> true true }T
T{ s" Nat implicit: y y fun" s" fun { y : Nat } => y" valued  s" _ implicit:[ y z ] y fun" s" fun { y z } => y" valued
   s" Nat strict-implicit: y 1 ∀" s" ∀ ⦃ y : Nat ⦄ , 1" valued
   s" Nat strict-implicit:[ y z ] 1 ∀" s" ∀ ⦃ y z : Nat ⦄ , 1" valued -> true true true true }T
T{ s" Nat double instance: _ 1 fun" s" fun [ double Nat ] => 1" valued
   s" Nat double instance: i i fun" s" fun [ i : double Nat ] => i" valued -> true true }T
\ Words that close stand together: one Lean sign takes all, unless `apart` parts them.
T{ s" var: y Nat explicit: z y z = fun fun" s" fun y ( z : Nat ) => y = z" valued
   s" var: y Nat explicit: z y z = fun apart fun" s" fun y => fun ( z : Nat ) => y = z" valued -> true true }T
T{ s" var: y var: z y z = fun ∀" s" ∀ y , fun z => y = z" valued -> true }T
\ (After ∃ all have parentheses or none.)
T{ s" var: y var: z y z = ∃ ∃" s" ∃ y z , y = z" valued
   s" Nat explicit: y Nat explicit: z y z = ∃ ∃" s" ∃ ( y : Nat ) ( z : Nat ) , y = z" valued
   s" var: y Nat explicit: z y z = ∃ ∃" s" ∃ y , ∃ ( z : Nat ) , y = z" valued
   s" Nat explicit: y var: z y z = ∃ ∃" s" ∃ ( y : Nat ) , ∃ z , y = z" valued -> true true true true }T
\ A variable in a set stands alone, and never joins another.
T{ s" x ∈: y y ∀" s" ∀ y ∈ x , y" valued  s" 0 <: y var: z y ∀ ∀" s" ∀ y < 0 , ∀ z , y" valued
   s" var: y 0 <: z y ∀ ∀" s" ∀ y , ∀ z < 0 , y" valued -> true true true }T
\ A function as the last argument stands bare, as Lean takes it; a ∀ there and a function
\ with something behind it do not.
T{ s" x var: y y fun $ x $" s" x ( fun y => y ) x" valued  s" x var: y y fun $ x =" s" x ( fun y => y ) = x" valued
   s" x x var: y y fun $ =" s" x = x fun y => y" valued  s" x x var: y y fun $ = parens" s" ( x = x fun y => y )" valued
   s" x var: y y ∀ $" s" x ( ∀ y , y )" valued  s" x var: y y fun parens $" s" x ( fun y => y )" valued
   s" x var: y y ¬ fun $ x =" s" x ( fun y => ¬ y ) = x" valued  s" x x ¬ $ x $" s" x ( ¬ x ) x" valued
   -> true true true true true true true true }T
\ A · makes a function of the parentheses around it: parens, `:` and tuple[ ] give them. None
\ are put in around it before that.
T{ s" · x + parens" s" ( · + x )" valued  s" x · x + parens $ x $" s" x ( · + x ) x" valued
   s" · x + parens x + x *" s" ( ( · + x ) + x ) * x" valued  s" · x · + parens =" s" · = ( x + · )" valued
   s" · x + Nat :" s" ( · + x : Nat )" valued  s" tuple[ · x ] x $" s" ( · , x ) x" valued
   -> true true true true true true }T
T{ s" def f := · x + x $ end f" s" a sign or an argument goes around this, which has a · that no parentheses close: write parens" refuses
   s" def f := x · x + $ end f" s" a sign or an argument goes around this" refuses -> 9 true 11 true }T
\ The variable hides a library name until it is closed.
T{ s" var: double double fun" s" fun double => double" valued
   s" var: double double fun x double $" s" ( fun double => double ) ( double x )" valued -> true true }T
\ What is open to the right goes in parentheses wherever something may follow it.
T{ s" var: y y fun x $" s" ( fun y => y ) x" valued  s" var: y y fun double" s" double fun y => y" valued
   s" var: y y ∀ x =" s" ( ∀ y , y ) = x" valued  s" x var: y y ∀ =" s" x = ∀ y , y" valued -> true true true true }T
\ A sign with one value alone before it closes the variable: (a : A) → B a.
T{ s" Nat explicit: y y x = ->" s" ( y : Nat ) -> y = x" valued  s" Nat implicit: y x x -> -> double" s" double ( { y : Nat } -> x -> x )" valued
   s" x Nat explicit: x x double -> ->" s" x -> ( x : Nat ) -> double x" valued  s" Nat explicit: y y 1 -> fun" s" fun ( y : Nat ) => y -> 1" valued
   -> true true true true }T
\ With each value of a sign in parentheses: the variable (y : Nat) is none, a sign's operand is
\ (one that had them already too).
: closed-as ( c-addr u c-addr2 u2 -- flag )
  2swap body-of 0 command-read drop  true operands-closed command-text
  s" def f ( x : Nat ) := " nip /string 2over 2over str= dup 0= if >r 2dup type cr r> then >r 2drop 2drop r> ;
T{ s" Nat explicit: y y x = ->" s" ( ( y : Nat ) -> ( y = x ) )" closed-as  s" x x + ‖_‖" s" ( ‖ ( x + x )‖ )" closed-as
   s" x x + -_ double" s" double ( ( - ( ( ( x + x ) ) ) ) )" closed-as  s" x double x =" s" ( ( double x ) = x )" closed-as -> true true true true }T
\ Every sign knows the value that it makes: infix, prefix, postfix, two signs, a binder's.
: owned ( c-addr u -- n )   \ how many tokens of the value do
  body-of 0 command-read drop  command-text 2drop  0 [: place-owner @ 0<> - ;] places-each ;
T{ s" x x +" owned  s" x -_" owned  s" x ⁻¹" owned  s" x ‖_‖" owned  s" x x _on_" owned  s" Nat explicit: y x ->" owned
   s" x double" owned -> 1 1 1 2 1 1 0 }T
T{ s" def f := << 1 + >> end f" s" a value is missing: '+' takes 2" refuses -> 14 true }T
\ In a statement: those that no word has closed are the declaration's.
T{ s" def f Nat explicit: a var: b a b = ∀ := x f end f" s" def f ( a : Nat ) : ∀ b , a = b := f x" gives -> true }T
T{ s" def f _ explicit: a _ implicit: b 1 := x f end f" s" def f ( a ) { b } : 1 := f x" gives -> true }T

\ ---- Notations by their pattern: `_` for each operand, none for a sign behind its one.
T{ s" x ‖_‖" s" ‖ x‖" valued  s" x x + ‖_‖ double" s" double ‖ x + x‖" valued  s" ∅" s" ∅" valued -> true true true }T
T{ s" x -_" s" - x" valued  s" x x * -_" s" - ( x * x )" valued  s" x -_ x *" s" - x * x" valued
   s" x x + -_ -_" s" - - ( x + x )" valued  s" 1 x -_ *" s" 1 * - x" valued -> true true true true true }T
T{ s" x ⁻¹" s" x⁻¹" valued  s" x double ⁻¹" s" ( double x )⁻¹" valued  s" x ⁻¹ double" s" double x⁻¹" valued
   -> true true true }T
T{ s" x ¬" s" ¬ x" valued  s" x x = ¬" s" ¬ x = x" valued  s" x x _on_" s" x on x" valued -> true true true }T
T{ s" x x 3 _≡_[MOD_]" s" x ≡ x [MOD 3]" valued  s" x x = x 1 -> 3 _≡_[MOD_]" s" ( x = x ) ≡ ( x -> 1 ) [MOD 3]" valued
   -> true true }T
\ The signs are Lean's own: an _ in one is no operand.
T{ s" x ℤ_[_]" s" ℤ_[ x]" valued  s" x ℤ_[_] double" s" double ℤ_[ x]" valued  s" x x 3 ⟪_,_⟫__" s" ⟪ x , x ⟫_ 3" valued -> true true true }T
T{ s" x [X]" s" x[X]" valued  s" x double [X]" s" ( double x )[X]" valued -> true true }T
\ Those that bind a variable: it stands behind the other operands, and the body behind it.
T{ s" var: i i double ⨆" s" ⨆ i , double i" valued  s" Nat explicit: i i ⨆" s" ⨆ i : Nat , i" valued
   s" 3 ∈: i i ⨆" s" ⨆ i ∈ 3 , i" valued  s" var: i var: j i j + ⨆ ⨆" s" ⨆ i , ⨆ j , i + j" valued
   s" var: << a b >> a ⨆" s" ⨆ ⟨ a , b ⟩ , a" valued -> true true true true true }T
T{ s" x 3 var: i i ∫in_.._" s" ∫ i in x.. 3 , i" valued -> true }T
T{ s" x 3 var: i i ∫in_∂_" s" ∫ i in x , i ∂ 3" valued  s" x x + 3 = 1 2 + 4 <: i i i = ∫in_∂_" s" ∫ i < 4 in x + x = 3 , ( i = i ) ∂ ( 1 + 2 )" valued
   s" x var: i i ⨆ + double" s" double ( x + ( ⨆ i , i ) )" valued  s" 1 2 var: i i ∮in_" s" ∮ i inC( 1 , 2 ), i" valued -> true true true true }T
T{ s" ∅ var: i i ‖_‖ ⨆ =" s" ∅ = ⨆ i , ‖ i‖" valued -> true }T
\ Several variables behind one sign, each in parentheses; ∀ takes them too.
T{ s" Nat explicit: i var: j together i j + ⨆" s" ⨆ ( i : Nat ) ( j ) , i + j" valued
   s" Nat explicit: i 3 <: j together 4 ∈: k together k ⨆" s" ⨆ ( i : Nat ) ( j < 3 ) ( k ∈ 4 ) , k" valued
   s" x 3 var: i var: j together j ∫in_∂_" s" ∫ ( i ) ( j ) in x , j ∂ 3" valued -> true true true }T
T{ s" def f := var: i together i fun end f" s" two variables stand before this word" refuses
   s" def f := Nat implicit: i var: j together i fun end f" s" two variables stand before this word" refuses
   s" def f := << var: j together end f" s" two variables stand before this word" refuses
   s" def f := var: i var: j 1 together i fun end f" s" this value is left over: no variable takes it" refuses
   -> 16 true 32 true 19 true 23 true }T
T{ s" def f := 1 ⨆ end f" s" no variable is open here" refuses  s" def f := var: i ⨆ end f" s" a value is missing: '⨆' takes 1, and 0" refuses
   s" def f := 1 var: i i ∫in_∂_ end f" s" a value is missing: '∫in_∂_' takes 2, and 1" refuses
   s" def f := var: i i i ⨆ end f" s" this value is left over: one value stands behind a variable" refuses -> 11 true 16 true 20 true 16 true }T
lf-text-private order+
\ A sign that binds a variable knows it from its values, with a condition behind it too.
: has-variable? ( c-addr u -- flag )
  body-of 0 command-read drop  command-text 2drop
  false [: place-owner @ dup if [: piece piece-variable @ ;] part-that then 0<> or ;] places-each ;
T{ s" 3 ∈: i i ⨆" has-variable?  s" 3 ∈: i i 2 = with i ⨆" has-variable?  s" x x +" has-variable? -> true true false }T
\ Each sign that a word writes knows where what is before it begins, back to the sign before.
create befores$ 400 allot   variable befores#
: befores+ ( c-addr u -- ) tuck befores$ befores# @ + swap move befores# +! ;
: token-text ( place -- c-addr u ) dup place-made @ pc pc-made slab-data drop + swap place-size @ ;
: before-text ( place -- c-addr u )   \ - for nothing, = for a word of the text itself
  place-before @ dup none-before = if drop s" -" exit then  dup in-text = if drop s" =" else place-nth token-text then ;
: sign-noted+ ( place -- )
  dup place-sign @ if dup token-text befores+ s" <" befores+ before-text befores+ s"  " befores+ else drop then ;
: befores ( c-addr u -- c-addr' u' )   \ of a whole command
  0 befores# !  0 command-read drop command-text 2drop  ['] sign-noted+ places-each  befores$ befores# @ ;
: value-befores ( c-addr u -- c-addr' u' ) body-of befores s" (<- :<x )<Nat :=<def " nip /string ;   \ without def f's own
T{ s" 3 ∈: i i 2 = with i ⨆" value-befores s" ∈<i with<i " str= -> true }T
T{ s" Nat explicit: y y x = ∃" value-befores s" ∃<- (<- :<y )<Nat ,<( " str= -> true }T
T{ s" tuple[ x 2 ]" value-befores s" (<- ,<x )<2 " str=  s" x var: y y fun $" value-befores s" fun<- =><y " str= -> true true }T
T{ s" x 1 = if: _ x 2 then-else" value-befores s" if<- :<_ then<x else<x " str= -> true }T
T{ s" x 1 + 2 *" value-befores s" (<- )<x " str= -> true }T
\ A word that stands in the text itself is none, unless it is a sign of Lean's: := => | by.
T{ s" def f 1 := by by-simp[ a b ] at[ h ] by-rfl by-end end f" befores s" :<def :=<1 by<- [<- ,<a ]<b at<[ " str= -> true }T
T{ s" def f 1 := by by-rfl <;> by-rfl by-end end f" befores s" :<def :=<1 by<- <;><rfl " str= -> true }T
T{ s" def f 1 := by n by-cases-with | zero => by-rfl | succ m => by-rfl by-end end f" befores
   s" :<def :=<1 by<- with<n |<- =><zero |<| =><succ " str= -> true }T
T{ s" def f Nat Nat → | 0 => 1 | n => n end f" befores s" :<def |<- =><0 |<| =><n " str= -> true }T
T{ s" def f 1 := by by-first | by-rfl | by-rfl by-end end f" befores s" :<def :=<1 by<- first<- |<- |<| " str= -> true }T
\ Lean has no condition behind the variable of ∀, ∃, fun and { x | p }: refused, for a notation may have a `with`.
: unconditioned ( c-addr u -- flag ) body-of s" no condition stands behind this variable" refuses nip ;
T{ s" 3 ∈: i i 2 = with i 1 = ∃" unconditioned  s" 3 ∈: i i 2 = with i 1 = ∀" unconditioned
   s" var: i i 2 = with i fun" unconditioned  s" var: i i 2 = with i 1 = {_|_}" unconditioned -> true true true true }T
\ The names that are values, those that a word binds or looks up, and the words that stand for themselves.
: name-noted+ ( place -- ) dup place-name @ if token-text befores+ s"  " befores+ else drop then ;
: values-named ( c-addr u -- c-addr' u' )
  0 befores# !  0 command-read drop command-text 2drop  ['] name-noted+ places-each  befores$ befores# @ ;
T{ s" def f Prop explicit: x := ' double x $ _ + x double + end f" values-named s" x Prop double x _ double x " str= -> true }T
T{ s" def f Nat explicit:[ a b ] := a .succ end f" values-named s" a b Nat a .succ " str= -> true }T
T{ s" def f 1 := by by-intro[ h k ] h by-exact by-end end f" values-named s" 1 h k h " str= -> true }T
\ No sign: nothing stands glued to it, and it ends in no operand.
T{ 0 s" " tight-behind nip  s" " ends-in-operand? -> 0 0 0 }T
levels-none T{ binds? -> false }T
levels-none s" ∫" sign+ slot+ s" in" sign+ 0 level+ T{ binds? -> false }T   \ no comma: no body
levels-none s" ∫" sign+ slot+ s" in" sign+ 0 level+ s" ," sign+ 60 level+ s" ∂" sign+ 70 level+
T{ binds? body-place binding-word s" ∫in_∂_" is= -> true 2 true }T
levels-none 0 level+ s" ," sign+ 0 level+  T{ binds? -> false }T   \ no variable
order-
\ No blank on either side of what |x| holds, nor before a parenthesis in it.
T{ s" x |_|" s" |x|" valued  s" x 1 + |_|" s" |x + 1|" valued  s" x x + ‖_‖ |_|" s" |‖ x + x‖|" valued
   -> true true true }T
\ Its last operand binds as a name does and reads nothing on: no parentheses, f ↑x ↑y.
\ Lean's `arg`, which a function applied does not meet: f #x, but #(f x) and (#f) x.
T{ s" x x #_ $ x $" s" x # x x" valued  s" x x $ #_" s" # ( x x )" valued  s" x #_ x $ x $" s" ( # x ) x x" valued -> true true true }T
T{ s" 1 2 x ⟪_,_⟫__ x add_comm" s" add_comm ⟪ 1 , 2 ⟫_ x x" valued -> true }T
T{ s" x 1 2 x ⟪_,_⟫__ $ x $" s" x ⟪ 1 , 2 ⟫_ x x" valued -> true }T
T{ s" x 1 _⟦_⟧" s" x⟦ 1⟧" valued  s" x x + 1 2 + _⟦_⟧ x _⟦_⟧" s" ( x + x )⟦ 1 + 2⟧⟦ x⟧" valued -> true true }T
\ Several notations in one text, each with its own signs.
\ ! stands close behind a parenthesis, where it would begin an argument, and apart from a name.
T{ s" x 1 + !" s" ( x + 1 )!" valued  s" x !" s" x !" valued  s" x ⁻¹ !" s" x⁻¹ !" valued -> true true true }T
T{ s" ∅ x ‖_‖ = x ℤ_[_] =" s" ( ∅ = ‖ x‖ ) = ℤ_[ x]" valued -> true }T
\ An operand that is open to the right ends only where the notation does.
T{ s" x var: y y fun ‖_‖ +" s" x + ‖ fun y => y‖" valued  s" var: y y fun ⁻¹" s" ( fun y => y )⁻¹" valued
   s" var: y y ∀ ¬ x =" s" ( ¬ ∀ y , y ) = x" valued -> true true true }T
T{ s" def f := 1 -_bad end f" s" '-_bad' is no word" refuses  s" def f := ℤ_[_] end f" s" a value is missing: 'ℤ_[_]' takes 1, and 0" refuses  s" def f := ‖_‖ end f" s" a value is missing: '‖_‖' takes 1, and 0" refuses
   s" def f := 1 _+_+_ end f" s" this is not one name" refuses -> 11 true 9 true 9 true 11 true }T
T{ s" term_⁻¹" word-of s" ⁻¹" is=  s" term‖_‖" word-of s" ‖_‖" is=  s" term¬_" word-of s" ¬" is=  s" term_+_" word-of s" _+_" is=
   s" coeNotation" word-of s" ↑_" is=  s" app" word-of nip  s" " word-of nip -> true true true true true 0 0 }T
\ @NAME takes nothing: `$` gives it all its arguments.
T{ s" @double x $ 1 $" s" @double x 1" valued  s" @x.y" s" @x.y" valued -> true true }T
T{ s" def f := @ end f" s" '@' is no word" refuses  s" def f := @+ end f" s" '@+' is no word" refuses -> 9 true 9 true }T

\ ---- Brackets, and other words around values.
T{ s" << >>" s" ⟨ ⟩" valued  s" << 1 >>" s" ⟨ 1 ⟩" valued  s" << 1 x x + 3 >>" s" ⟨ 1 , x + x , 3 ⟩" valued
   s" [ 1 [ 2 3 ] ] double" s" double [ 1 , [ 2 , 3 ] ]" valued -> true true true true }T
T{ s" << var: y y fun 2 >>" s" ⟨ fun y => y , 2 ⟩" valued -> true }T
T{ s" def f := << 1 ] end f" s" what is open here is not closed by this word" refuses
   s" def f := 1 >> end f" s" what is open here" refuses  s" def f << 1 := 2 end f" s" a bracket is not closed" refuses
   s" def f := << 1 end f" s" a bracket is not closed" refuses -> 14 true 11 true 11 true 14 true }T
T{ s" def f := 1 << + >> end f" s" a value is missing: '+' takes 2, and 0" refuses -> 14 true }T
T{ s" x Nat :" s" ( x : Nat )" valued  s" x x + _ :" s" ( x + x : _ )" valued -> true true }T
T{ s" x 1 named: n $" s" x ( n := 1 )" valued -> true }T
T{ s" x parens" s" ( x )" valued  s" x 1 $ parens 2 $" s" ( x 1 ) 2" valued  s" x 1 + 2 * parens" s" ( ( x + 1 ) * 2 )" valued
   -> true true true }T
T{ s" x .1" s" x.1" valued  s" x double .symm" s" ( double x ).symm" valued  s" x .symm" s" ( x ).symm" valued
   s" x .1 .2 1 $" s" x.1.2 1" valued -> true true true true }T
T{ s" def f := .symm end f" s" a value is missing" refuses  s" def f := x .+ end f" s" '.+' is no word" refuses
   -> 9 true 11 true }T
\ A universe is a name that nothing else has.
T{ s" x ⟮ x double ⟯" s" x ⟮ double x ⟯" valued  s" x double ⟮ 1 x ⟯ double" s" double ( double x ) ⟮ 1 , x ⟯" valued
   s" ![ 1 x ] double" s" double ![ 1 , x ]" valued -> true true true }T
T{ s" Type Type ->" s" Type -> Type" valued  s" Prop Type ->" s" Prop -> Type" valued -> true true }T
T{ s" _ Type" s" Type _" valued -> true }T
\ Neither a number with a point nor a Lean text is a universe.
T{ s" 2.5 Type add_comm" s" add_comm 2.5 Type" valued
   s" lean[ x ]lean Type add_comm" s\" add_comm\n                               x\n Type" valued -> true true }T
T{ s" u Type" s" Type u" valued  s" Type" s" Type" valued  s" u Sort double" s" double ( Sort u )" valued -> true true true }T
T{ s" x Type $" s" x Type" valued  s" x x + Type $" s" ( x + x ) Type" valued
   s" x 1 Type $" s" x ( Type 1 )" valued  s" Nat Type ->" s" Nat -> Type" valued -> true true true true }T

\ ---- What stands before a declaration, and the other commands.
: made-of ( c-addr u c-addr2 u2 -- flag ) gives command-name nip 0= and ;
T{ s" @[ simp ] protected theorem t 0 := 1 end t" s" @[ simp ] protected theorem t : 0 := 1" gives -> true }T
T{ s" @[ a lean[ simp high ]lean c ] def f := 1 end f" s\" @[ a ,\n           simp high\n , c ] def f := 1" gives
   s" @[ ] def f := 1 end f" s" @[ ] def f := 1" gives  s" /-- d -/ private def f := 1 end f"
   s\" \n/-- d -/\n private def f := 1" gives -> true true true }T
T{ s" instance _ Nat := 1 end instance" s" instance : Nat := 1" made-of  s" example 1 := 2 end example" s" example : 1 := 2" made-of
   s" instance i Nat := 1 end i" s" instance i : Nat := 1" gives command-name s" i" is= -> true true true true }T
T{ s" variable Nat implicit:[ a b ] a double instance: _ end variable" s" variable { a b : Nat } [ double a ]" made-of -> true }T
T{ s" namespace A.B" s" namespace A.B" made-of  s" section _" s" section" made-of  s" noncomputable section s"
   s" noncomputable section s" made-of  s" end A.B" s" end A.B" made-of  s" end _" s" end" made-of -> true true true true true }T
T{ s" open A" s" open A" made-of  s" open[ A B.C ]" s" open A B.C" made-of  s" universe[ u v ] x" s" universe u v" made-of
   read-to -> true true true 15 }T
T{ s" @[ simp" s" no ] ends this list" refuses nip  s" @[ + ] def f := 1 end f" s" this is not one name" refuses
   s" open[ ]" s" a name must stand" refuses nip  s" variable 1 end variable" s" this value is left over: only variables" refuses
   -> true 3 true true 9 true }T
T{ s" variable Nat explicit: x := 1 end variable" s" ':=' stands once" refuses nip  s" def f := 1 protected" s" 'f' is not closed"
   refuses nip  s" def f := 1 open A" s" 'f' is not closed" refuses nip  s" protected" s" the text ends inside" refuses nip
   -> true true true true }T

\ ---- Comments and Lean text.
T{ s\" \\ a line\ndef f := \\ one\n1 /- 2 /- 3 -/ end f -/ end f" s" def f := 1" gives -> true }T
T{ s" /-- a doc -/ def f := 1 end f" s\" \n/-- a doc -/\n def f := 1" gives -> true }T
T{ s" /-! a /- b -/ -/ def" s\" \n/-! a /- b -/ -/\n" gives read-to -> true 16 }T
T{ s" lean[ open Nat ]lean x" s\" \n      open Nat\n" gives read-to -> true 20 }T
T{ s" def f := lean[ a -- b ]lean 1 + end f"
   s\" def f :=\n               a -- b\n + 1" gives -> true }T
T{ s" def f := lean[ a ]lean end f" s\" def f :=\n               a\n" gives -> true }T

\ ---- The end of a text.
T{ s" " result s"  " result s" /- x -/ \ y" result -> text-ended text-ended text-ended }T
T{ s" def f := 1 end f " 2dup 0 command-read drop read-to command-read -> text-ended }T

\ ---- What is told of a command: its name's place, its header's variables in order (one twice
\ too), how many Lean texts it has, and whether its header has one.
create listed 40 allot   variable listed#
: listed+ ( a-addr -- ) 2@ tuck listed listed# @ + swap move listed# +! ;
: variables$ ( c-addr u -- c-addr' u' )
  result drop 0 listed# !  ['] listed+ variables-each listed listed# @ ;
T{ s" def f Nat explicit:[ b a ] Nat explicit: h Nat explicit: a mm := other end f" variables$ s" baha" is=
   -> true }T
T{ s" def f mm := other end f" variables$ nip -> 0 }T
T{ s" theorem t Nat explicit: a var: b b ∀ := 1 end t" variables$ s" a" is= -> true }T
T{ s"  /- c -/ def f := 1 end f" result drop command-place s" lean[ open Nat ]lean" result drop lean-parts
   -> 13 1 }T
: leans ( c-addr u -- n flag ) result drop lean-parts header-lean? ;
T{ s" def f lean[ a ]lean := lean[ b ]lean end f" leans s" def f 1 := lean[ b ]lean end f" leans
   s" def f 1 := 2 end f" leans s" lean[ a ]lean" leans -> 2 true 1 false 0 false 1 false }T
\ Its own name takes its variables' values, unless one of them has that name.
T{ s" def f Nat explicit: f := f end f" s" def f ( f : Nat ) := f" gives -> true }T

\ ---- The first place of a whole text that does not show, turns the text round or is not
\ UTF-8: in a comment or a Lean text too. A CR stands at the end of a line alone.
T{ s" def" bad-place s" " bad-place s\" a\r\nb\tc\n\n" bad-place s\" \xc3\xa9 \xe2\x88\x80" bad-place
   -> -1 -1 -1 -1 }T
T{ s\" \\ a\rdef" bad-place s\" a\n\\ b\r\r\nc" bad-place s\" a\r" bad-place -> 3 5 -1 }T
T{ s\" a\n /- \xe2\x80\xae -/" bad-place s\" lean[ \x01 ]lean" bad-place s\" \xef\xbb\xbfa" bad-place
   -> 6 6 0 }T
T{ s\" a\xff" bad-place s\" ab\xef\xbf\xbd\x01" bad-place s\" a\x01\xef\xbf\xbd" bad-place -> 1 2 1 }T

\ ---- Refusals, each at its place.
T{ s" def f := 1 Nat explicit: x end f" s" a variable is open that no word" refuses -> 27 true }T
T{ s" def f := Nat explicit: x end f" s" a variable is open" refuses nip -> true }T
T{ s" def f := 1 fun end f" s" no variable is open here" refuses  s" def f := << 1 ∀ end f" s" no variable is open" refuses
   -> 11 true 14 true }T
T{ s" def f := var: x fun end f" s" a value is missing: 'fun' takes 1, and 0 stand" refuses -> 16 true }T
T{ s" def f := var: x 1 2 fun end f" s" this value is left over: one value stands behind" refuses -> 16 true }T
T{ s" def f 1 Nat explicit: x x := 2 end f" s" this value is left over: one statement" refuses -> 6 true }T
T{ s" def f := 3 var: x x + fun end f" s" a value is missing: '+' takes 2, and 1 stand" refuses -> 20 true }T
T{ s" def f var:[ ] := 1 end f" s" a name must stand between" refuses  s" def f ∈: x := 1 end f" s" a value is missing"
   refuses -> 12 true 6 true }T
T{ s" def f 1 double + := 1 end f" s" a value is missing: '+' takes 2, and 1 stand before it"
   refuses -> 15 true }T
T{ s" def f := double end f" s" a value is missing: 'double' takes 1, and 0 stand" refuses -> 9 true }T
T{ s" def f := 1 $ end f" s" a value is missing: '$' takes 2" refuses -> 11 true }T
T{ s" def f explicit: x := 1 end f" s" a value is missing: 'explicit:' takes 1" refuses -> 6 true }T
T{ s" def f Nat explicit:[ ] := 1 end f" s" a name must stand between" refuses -> 21 true }T
T{ s" def f Nat explicit:[ 1 ] := 1 end f" s" only names stand here" refuses -> 21 true }T
T{ s" def f Nat explicit: 1 := 1 end f" s" a name must stand here" refuses -> 20 true }T
T{ s" def f Nat explicit: " s" a name must stand here" refuses nip -> true }T
T{ s" def f := 1 2 end f" s" this value is left over: one value stands before 'end'" refuses -> 9 true }T
T{ s" def f 1 Nat := 2 end f" s" this value is left over: one statement at most" refuses -> 6 true }T
T{ s" def f := end f" s" a value is missing: 'end' takes 1" refuses -> 9 true }T
T{ s" def f := 1 end g" s" this must be 'f'" refuses -> 15 true }T
T{ s" def f 1 end f" s" ':=' and a value are missing" refuses -> 8 true }T
T{ s" end" s" a name must stand here" refuses nip -> true }T
T{ s" 1 def" s" a command begins with" refuses s" x" s" a command begins" refuses
   s" $" s" a command begins" refuses s" +" s" a command begins" refuses -> 0 true 0 true 0 true 0 true }T
T{ s" Nat explicit: x" s" a command begins with" refuses -> 0 true }T
T{ s" explicit: x" s" a command begins with" refuses -> 0 true }T
T{ s" def f := 1 := end f" s" ':=' stands once" refuses nip -> true }T
T{ s" def f := 1 #x end f" s" '#x' is no word of a LeanForth text" refuses -> 11 true }T
T{ s" def f := x+1 end f" s" this is not one name" refuses -> 9 true }T
T{ s" def f := x.{u end f" s" no } ends these universes" refuses -> 9 true }T
\ A name with its universes takes what the name takes; behind a tick, nothing. .NAME stands there too.
T{ s" def f := 1 2 add_comm.{u} end f" s" def f := add_comm.{u} 1 2" gives -> true }T
T{ s" def f := ' add_comm.{u,v} 1 $ end f" s" def f := add_comm.{u,v} 1" gives -> true }T
T{ s" def f := ' .refl 1 $ end f" s" def f := .refl 1" gives -> true }T
T{ s" def f := ' .1 end f" s" a name must stand here" refuses nip -> true }T
T{ s" def f := ' x.{u}y end f" s" this is not one name" refuses nip -> true }T
\ (a, b), (), and xs[i], before whose bracket no blank stands.
T{ s" def f := tuple[ 1 2 3 + 4 ] end f" s" def f := ( 1 , 2 + 3 , 4 )" gives -> true }T
T{ s" def f := tuple[ ] end f" s" def f := ( )" gives -> true }T
T{ s" def f := tuple[ 1 end f" s" a bracket is not closed" refuses nip -> true }T
T{ s" def f := Nat explicit: x x {_//_} end f" s" def f := { x : Nat // x }" gives
   s" def f := var: x x {_|_} end f" s" def f := { x | x }" gives
   s" def f := 2 ∈: x x {_|_} end f" s" def f := { x ∈ 2 | x }" gives
   s" def f := set[ 1 2 ] end f" s" def f := { 1 , 2 }" gives -> true true true true }T
T{ s" def f := x 1 2 + _[_] end f" s" def f := x[ 1 + 2 ]" gives -> true }T
T{ s" def f := x 1 $ 2 _[_] end f" s" def f := ( x 1 )[ 2 ]" gives -> true }T
T{ s" def f := 2 _[_] end f" s" a value is missing: '_[_]' takes 2, and 1 stand" refuses nip -> true }T
T{ s" def f+g := 1 end f" s" this is not one name" refuses -> 4 true }T
T{ s" def f := two end f" s" two opened namespaces" refuses -> 9 true }T
T{ s" def f := import end f" s" imports stand before all else" refuses -> 9 true }T
T{ s" module" s" imports stand" refuses s" prelude" s" imports stand" refuses -> 0 true 0 true }T
T{ s" def f := «a b end f" s" no » ends this name" refuses -> 9 true }T
T{ s\" def f := a\xffb end f" s" this word holds a character" refuses -> 9 true }T
T{ s\" def f := a\xe2\x80\x8bb end f" s" this word holds a character" refuses -> 9 true }T
T{ s" def f := 1" s" the text ends inside 'f'" refuses -> 10 true }T
T{ s" def" s" a name must stand here" refuses nip -> true }T
T{ s" /-- a -/" s" the text ends inside" refuses nip -> true }T
T{ s" /-- a" s" no -/ ends this comment" refuses -> 0 true }T
T{ s" /- a /- b -/" s" no -/ ends this comment" refuses -> 0 true }T
T{ s" def f := lean[ 1 end f" s" no ]lean ends this Lean text" refuses -> 9 true }T
T{ s" lean[ ]lean" s" no Lean text stands between" refuses nip -> true }T
T{ s" def f := 1 def g := 2 end g" s" 'f' is not closed: 'end f' is missing" refuses -> 11 true }T
T{ s" def f := 1 /-- x -/" s" 'f' is not closed" refuses s" def f := 1 /-! x -/" s" 'f' is not closed"
   refuses -> 11 true 11 true }T

\ ---- Where reading goes on.
: goes-on ( c-addr u -- offset ) result text-refused <> abort" not refused" read-to ;
T{ s" def f := + end f def" goes-on -> 16 }T
T{ s" def f := 1 2 end f def" goes-on s" def f := 1 end g def" goes-on -> 18 16 }T
T{ s" def f 1 end f def" goes-on -> 13 }T
T{ s" def f := + /- end f -/ \ end f" goes-on -> 30 }T
T{ s\" def f := + \\ end f\nend f 1" goes-on -> 24 }T
T{ s" def f := + lean[ end f ]lean end f 1" goes-on -> 34 }T
T{ s" def f := + def g := 1 end g" goes-on s" def f := 1 def g" goes-on -> 11 11 }T
T{ s" def f := + /-- x -/ def" goes-on s" def f := + /-! x -/" goes-on -> 11 11 }T
T{ s" 1 lean[ x ]lean" goes-on -> 2 }T
T{ s" def f := + theorem g" goes-on s" def f := +" goes-on -> 11 10 }T
\ (A comment that does not end takes all that is left, and is not told: one error, one line.)
T{ s" def f := + /- end f" goes-on refusal drop s" a value is missing: '+' takes 2, and 0 stand before it" is=
   -> 19 true }T

\ ---- A text cut at every byte is a command, a refusal or nothing; never a THROW, a value
\ left on the stack or a place outside the text.
: long$ ( -- c-addr u ) s\" /-- d /- e -/ -/ theorem «t t» Nat explicit:[ a b ] var: h a b + b = := ' double lean[ x\n y ]lean $ \\ c\n end «t t»" ;
: cut-ok? ( n -- flag ) >r long$ drop r@ result 3 u<  read-to r> 1+ u< and ;
: cuts-ok ( -- n ) 0 long$ nip 1+ 0 ?do i cut-ok? 0= if 1+ then loop ;
T{ cuts-ok -> 0 }T
T{ long$ result -> text-command }T

\ ---- A value nested deep: a sign over a sign, 300 times. (10,000 need the stacks that the
\ command itself has: run once, 2026-12-27.)
create nested$ 2000 chars allot   variable nested#
: nested+ ( c-addr u -- ) tuck nested$ nested# @ + swap move nested# +! ;
: nested-text ( n -- c-addr u )
  0 nested# !  s" def f := 1" nested+  dup 0 ?do s"  1" nested+ loop  0 ?do s"  +" nested+ loop
  s"  end f" nested+  nested$ nested# @ ;
T{ 300 nested-text 0 command-read command-text nip -> text-command 2406 }T

\ ---- The values below a command's own stay as they are.
T{ 7 s" def f := 1 end f" result 8 s" def f := + end f" result -> 7 text-command 8 text-refused }T

\ ---- Short memory THROWs text-full, whatever was asked for; the next command is read.
lf-text-private order+
T{ outcome-full ' ?room catch nip -> text-full }T
: no-room ( c-addr u -- n ) 2drop text-full throw ;
' no-room is takes-of
: read-without-room ( -- code )
  s" def f := x end f" 0 ['] command-read catch >r 2drop drop r> ;
T{ read-without-room -> text-full }T
' takes-double is takes-of
T{ s" def f := 1 end f" s" def f := 1" gives -> true }T
.( tests/text/read.fs: all tests passed) cr bye
