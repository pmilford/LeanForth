\ Unit tests of src/text/actions.fs and holes.fs without Lean: the actions of a do block, and
\ texts with values in them. What Lean gets is shown with its lines, for the column tells Lean
\ which `if` an `else` belongs to: `;3` is a new line whose text begins in column 3.
include ../support/tester.fs
include ../support/checks.fs
require ../../src/text/rows.fs
lf-text order+   lf-text-private order+

\ ---- The doubles: `some` takes a value, + and == are signs.
: takes-double ( c-addr u -- n ) s" some" compare if takes-unknown else 1 then ;
' takes-double is takes-of
: sign-double ( c-addr u -- level left right true | false )
  2dup s" ==" compare 0= if 2drop 50 51 51 true exit then  s" +" compare if false else 65 65 66 true then ;
' sign-double is sign-of
include ./reading.fs

\ ---- What the actions between do[ and ]do become.
create acts 4000 allot   variable acts#
: acts+ ( c-addr u -- ) tuck acts acts# @ + swap move  acts# +! ;
: in-program ( c-addr u -- c-addr' u' ) 0 acts# !  s" def f := do[ " acts+ acts+ s"  ]do end f" acts+  acts acts# @ ;
create made-visible 4000 allot   variable made-visible#
: made-visible+ ( c-addr u -- ) tuck made-visible made-visible# @ + swap move  made-visible# +! ;
: after-blanks ( c-addr u -- c-addr' u' n )   \ and how many there were
  dup >r begin dup if over c@ bl = else false then while 1 /string repeat  r> over - ;
: line-visible ( c-addr u -- c-addr' u' )   \ from behind a line's end: its column, then its text
  after-blanks s" ;" made-visible+  n>decimal made-visible+  s"  " made-visible+ ;
: lines-visible ( c-addr u -- c-addr' u' )
  0 made-visible# !  begin dup while
    over c@ #10 = if 1 /string line-visible else over 1 made-visible+ 1 /string then repeat 2drop
  made-visible made-visible# @ ;
: becomes ( c-addr u c-addr2 u2 -- flag )   \ a command's text
  2>r result text-command <> if cr type cr 2r> 2drop false exit then
  lines-visible 2dup 2r> is= dup 0= if >r cr type cr r> else nip nip then ;
: lays ( c-addr u c-addr2 u2 -- flag )   \ the actions' text
  2>r in-program result text-command <> if cr type cr 2r> 2drop false exit then
  s" def f := do" nip /string lines-visible 2dup 2r> is= dup 0= if >r cr type cr r> else nip nip then ;
: no-program ( c-addr u c-addr2 u2 -- from flag )   \ from: counted from behind do[
  2>r in-program 2r> refused-with swap s" def f := do[ " nip - swap ;

\ ---- What a block takes, and an action with a value.
T{ s" a do-run" s" ;1 a" lays
   s" a do-run b do-run" s" ;1 a;1 b" lays
   s" a b" s" this value is left over: no word behind it takes it" no-program
   s" a do-run b" s" this value is left over: no word behind it takes it" no-program
   s" x some do-run" s" ;1 some x" lays
   s" a b do-run" s" this value is left over: an action takes one value" no-program
   s" do-return" s" ;1 return" lays
   s" a do-return" s" ;1 return a" lays
   s" lean[ a b ]lean do-return" s" ;1 return a b;2 " lays  s" lean[ a b ]lean f $ do-return" s" ;1 return a b;3 f" lays
   -> true true 0 true 9 true true 0 true true true true true }T
\ break is Lean's own there, and compared with its tree: a notation may be called break.
: signs-in ( c-addr u -- n )
  in-program 0 command-read drop  command-text 2drop  0 [: place-sign @ 0<> - ;] places-each ;
T{ s" a do-run" signs-in  s" a do-run break" signs-in over -  swap 0> -> 1 true }T
T{ s" a b do-return" s" this value is left over: an action takes one value" no-program
   s" break" s" ;1 break" lays
   s" break continue" s" ;1 break;1 continue" lays
   s" a break" s" this value is left over: no word behind it takes it" no-program
   s" do-assume-it" s" ;1 assume_it" lays
   s" do-«a b»" s" no name of an action stands behind do-" no-program
   s" do-1" s" no name of an action stands behind do-" no-program
   s" a do-it" s" this value is left over: no word behind it takes it" no-program
   -> 0 true true true 0 true true 0 true 0 true 0 true }T
T{ s" do[ a do-run ]do do-run" s" ;1 ( do a )" lays
   s" do[ a do-run ]do do-return" s" ;1 return do;2 a" lays
   s" do[ a do-run ]do some do-run" s" ;1 some do;2 a" lays
   s" try do-run" s" a value is missing: 'do-run' takes 1, and 0 stand before it" no-program
   -> true true true 4 true }T

\ ---- A value from an action, ←_ , and return_.
T{ s" g ←_ do-run" s" ;1 ← g" lays
   s" g ←_ h ←_ + do-run" s" ;1 ( ← g ) + ( ← h )" lays
   s" g some ←_ some do-run" s" ;1 some ( ← some g )" lays
   s" do[ a do-run ]do ←_ do-run" s" ;1 ← ( do a )" lays
   s" a return_ do-run" s" ;1 ( return a )" lays
   s" return_ do-run" s" a value is missing: 'return_' takes 1, and 0 stand before it" no-program
   -> true true true true true 0 true }T

\ ---- let, let mut, and a variable that is changed.
T{ s" g do-let← x" s" ;1 let x ← g" lays
   s" g do-let<- x" s" ;1 let x ← g" lays
   s" g do-let← _" s" ;1 let _ ← g" lays
   s" g do-let← '_" s" a name must stand here" no-program
   s" g do-let← tuple[ x y ]" s" ;1 let ( x , y ) ← g" lays
   s" g do-let← struct[ field x := x field y := y .. ]" s" ;1 let { x , y , .. } ← g" lays
   s" g do-let← struct[ field x := << a _ >> field y := y ]" s" ;1 let { x := ⟨ a , _ ⟩ , y } ← g" lays
   s" g do-let← struct[ x ]" s" 'field' and a name stand in the struct[ ] of a pattern" no-program
   s" g do-let← struct[ field 1 ]" s" a name must stand here" no-program
   s" g do-let← << x _ >>" s" ;1 let ⟨ x , _ ⟩ ← g" lays
   s" a b do-let← x" s" this value is left over: an action takes one value" no-program
   s" do-let← x" s" a value is missing: 'do-let←' takes 1, and 0 stand before it" no-program
   -> true true true 12 true true true true 20 true 26 true true 0 true 0 true }T
\ Behind an arrow a variable can have its type; behind := the type is the word's own value.
T{ s" g do-let← x of[ T ]" s" ;1 let ( x : T ) ← g" lays  s" a for: x of[ T ] x do-run end for" s" ;1 for ( x : T ) in a do;2 x" lays
   s" g do-let← x of[ T ] x do-run" s" ;1 let ( x : T ) ← g;1 x" lays
   s" g do-let← x of[ T ] of[ T ]" s" this is not one name" no-program nip
   s" g do-let:= x of[ T ]" s" the type of x stands before its value" no-program nip
   s" T g do-let←: x of[ T ]" s" the type of x stands before its value" no-program nip
   s" g do-to:= x of[ T ]" s" the type of x stands before its value" no-program nip
   s" g do-to← x of[ T ]" s" the type of x stands before its value" no-program nip -> true true true true true true true true }T
\ field some := some binds some, which takes nothing then; field some := a binds a.
T{ s" 1 do-let:= struct[ field some := some ] some do-run" s" ;1 let { some } := 1;1 some" lays
   s" 1 do-let:= struct[ field some := a ] a some do-run" s" ;1 let { some := a } := 1;1 some a" lays
   s" 1 do-let:= struct[ field some := some | a ]" s" ;1 let { some := some | a } := 1" lays -> true true true }T
\ Alone it is refused, with the way to write it: it could be a constructor's name.
T{ s" g do-let← struct[ field x field y := y ]" s" in a pattern a field has a pattern of its own: field NAME := NAME" no-program nip
   s" g do-let← struct[ field x ]" s" in a pattern a field has a pattern of its own" no-program nip
   s" g do-let← struct[ field x .. ]" s" in a pattern a field has a pattern of its own" no-program nip -> true true true }T
T{ s" g do-let←" s" a name must stand here" no-program
   s" g do-let← 1" s" a name must stand here" no-program
   s" T g do-let←: x" s" ;1 let x : T ← g" lays
   s" T g do-let<-: x" s" ;1 let x : T ← g" lays
   s" g do-let←: x" s" a value is missing: 'do-let←:' takes 2, and 1 stand before it" no-program
   s" 1 do-let:= x" s" ;1 let x := 1" lays
   s" T 1 do-let: x" s" ;1 let x : T := 1" lays
   s" T 1 do-let: _" s" ;1 let _ : T := 1" lays
   -> 12 true 12 true true true 2 true true true true }T
T{ s" T do-let: x" s" a value is missing: 'do-let:' takes 2, and 1 stand before it" no-program
   s" 1 do-mut:= x" s" ;1 let mut x := 1" lays
   s" T 1 do-mut: x" s" ;1 let mut x : T := 1" lays
   s" g do-mut← x" s" ;1 let mut x ← g" lays
   s" T g do-mut←: x" s" ;1 let mut x : T ← g" lays
   s" 1 do-to:= x" s" ;1 x := 1" lays
   s" g do-to← x" s" ;1 x ← g" lays
   s" g do-to<- x" s" ;1 x ← g" lays
   -> 2 true true true true true true true true }T
T{ s" 1 do-to:= tuple[ x y ]" s" ;1 ( x , y ) := 1" lays
   s" do[ a do-run ]do do-let← x" s" ;1 let x ← ( do a )" lays
   s" do[ a do-run ]do do-let:= x" s" ;1 let x := do;2 a" lays
   -> true true true }T

\ ---- have, and a function of the block.
T{ s" a do-have:= h" s" ;1 have h := a" lays
   s" T a do-have: h" s" ;1 have h : T := a" lays
   s" T a do-have: _" s" ;1 have : T := a" lays
   s" a do-have:= _" s" ;1 have := a" lays
   s" a do-have:= << x h >>" s" ;1 have ⟨ x , h ⟩ := a" lays
   s" T a do-haveI': _" s" ;1 haveI' : T := a" lays
   s" a do-haveI':= h" s" ;1 haveI' h := a" lays
   s" T a do-letI': x" s" ;1 letI' x : T := a" lays
   -> true true true true true true true true }T
T{ s" a do-letI':= x" s" ;1 letI' x := a" lays
   s" do-def g Nat explicit: x Nat := x end g" s" ;1 let g ( x : Nat ) : Nat := x" lays
   s" do-def g Nat explicit: x := x end g" s" ;1 let g ( x : Nat ) := x" lays
   -> true true true }T

\ ---- if, else, else-if: which `if` an else belongs to is told by its column.
T{ s" c if a do-run then" s" ;1 if c then;2 a" lays
   s" c if a do-run b do-run then" s" ;1 if c then;2 a;2 b" lays
   s" c if then" s" an action is missing before this word" no-program
   s" c d if a do-run then" s" this value is left over: an action takes one value" no-program
   s" if a do-run then" s" a value is missing: 'if' takes 1, and 0 stand before it" no-program
   s" c if a do-run else b do-run then" s" ;1 if c then;2 a;1 else;2 b" lays
   s" c if a do-run else then" s" an action is missing before this word" no-program
   s" c if a do-run else b do-run else d do-run then" s" what is open here is not closed by this word" no-program
   -> true true 5 true 0 true 0 true true 19 true 28 true }T
T{ s" c if a do-run else d else-if b do-run then" s" ;1 if c then;2 a;1 else if d then;2 b" lays
   s" c if a do-run else d else-if b do-run else e else-if g do-run else k do-run then" s" ;1 if c then;2 a;1 else if d then;2 b;1 else if e then;2 g;1 else;2 k" lays
   s" c if a do-run d else-if b do-run then" s" 'else' and one condition stand before this word" no-program
   s" c if a do-run else b do-run d else-if e do-run then" s" 'else' and one condition stand before this word" no-program
   s" c if d if a do-run then else b do-run then" s" ;1 if c then;2 if d then;3 a;1 else;2 b" lays
   s" c if d if a do-run else b do-run then then" s" ;1 if c then;2 if d then;3 a;2 else;3 b" lays
   s" c if a do-run else d if b do-run then then" s" ;1 if c then;2 a;1 else;2 if d then;3 b" lays
   -> true true 16 true 30 true true true true }T

\ ---- A name for the condition, in both branches and not behind them.
T{ s" c do-if: h h do-run else h do-run then h do-run" s" ;1 if h : c then;2 h;1 else;2 h;1 h" lays
   s" c do-if: _ a do-run then" s" ;1 if _ : c then;2 a" lays
   s" c do-if: x x do-run else d else-if: y y do-run else y do-run then" s" ;1 if x : c then;2 x;1 else if y : d then;2 y;1 else;2 y" lays
   -> true true true }T

\ The names of all conditions so far are known up to `then`, and not behind it: some takes a value.
T{ s" c do-if: some a do-run else d else-if: y b do-run else some do-run then" s" ;1 if some : c then;2 a;1 else if y : d then;2 b;1 else;2 some" lays
   s" c do-if: some a do-run else d else-if: _ b do-run else some do-run then" s" ;1 if some : c then;2 a;1 else if _ : d then;2 b;1 else;2 some" lays
   s" c do-if: y a do-run else d else-if: some some do-run else some y do-run then" s" this value is left over: an action takes one value" no-program
   s" c do-if: y a do-run else d else-if: some some do-run else some do-run then a some do-run" s" ;1 if y : c then;2 a;1 else if some : d then;2 some;1 else;2 some;1 some a" lays
   s" c do-if: some a do-run else d else-if b do-run else e else-if g do-run else some do-run then" s" ;1 if some : c then;2 a;1 else if d then;2 b;1 else if e then;2 g;1 else;2 some" lays
   -> true true 58 true true true }T

\ ---- Patterns: if-let[ ], else-if-let[ ].
T{ s" e if-let[ x some ] x do-run else b do-run then" s" ;1 if let some x := e then;2 x;1 else;2 b" lays
   s" e if-let←[ x some ] x do-run then" s" ;1 if let some x ← e then;2 x" lays
   s" e if-let<-[ x some ] x do-run then" s" ;1 if let some x ← e then;2 x" lays
   s" e if-let[ x some | y ] x do-run then" s" no alternatives are open here" no-program
   s" e if-let[ x y ] x do-run then" s" this value is left over: one pattern stands here" no-program
   s" e if-let[ ] x do-run then" s" a value is missing: ']' takes 1, and 0 stand before it" no-program
   s" c if a do-run else e else-if-let[ x some ] b do-run then" s" ;1 if c then;2 a;1 else if let some x := e then;2 b" lays
   s" c if a do-run else e else-if-let←[ x some ] b do-run then" s" ;1 if c then;2 a;1 else if let some x ← e then;2 b" lays
   -> true true true 17 true 10 true 10 true true true }T

\ A name in a pattern is a variable behind it, in its branch alone; a constructor is none.
:noname ( c-addr u -- flag ) s" some" compare 0= ; is pattern-variable?
T{ s" e if-let[ some ] some 5 $ do-run else 5 some do-run then" s" ;1 if let some := e then;2 some 5;1 else;2 some 5" lays
   s" c if a do-run else e else-if-let[ some ] some 5 $ do-run else 5 some do-run then" s" ;1 if c then;2 a;1 else if let some := e then;2 some 5;1 else;2 some 5" lays
   s" e if-let[ some ] 5 some do-run then" s" this value is left over: an action takes one value" no-program
   s" c if a do-run else e else-if-let[ some ] 5 some do-run then" s" this value is left over: an action takes one value" no-program
   s" e if-let[ 5 some ] a do-run then" s" this value is left over: one pattern stands here" no-program
   -> true true 17 true 41 true 10 true }T
T{ s" e do-let[ some | 5 some do-run ] some 5 $ do-run" s" ;1 let some := e |;2 some 5;1 some 5" lays
   s" e do-let←[ some | a do-run ] 5 some do-run" s" this value is left over: an action takes one value" no-program
   s" x match-with | some => some 5 $ do-run | y => 5 some do-run end match 5 some do-run" s" ;1 match x with;2 | some =>;3 some 5;2 | y =>;3 some 5;1 some 5" lays
   s" x match-with | some => 5 some do-run end match" s" this value is left over: an action takes one value" no-program
   s" e matches[ some ] do-run 5 some do-run" s" ;1 e matches some;1 some 5" lays
   -> true 31 true true 23 true true }T
\ In a quotation of a pattern the names are the library's; behind it the pattern goes on.
T{ s" x y match-with | ~q( $x ) some => a do-run end match" s" ;1 match x , y with;2 | ~q( $x ) , some =>;3 a" lays
   s" e if-let[ ~q( $x some ) ] a do-run then" s" ;1 if let ~q( some $x ) := e then;2 a" lays
   -> true true }T
\ A Lean text with let or have in it may name each of its names; `letter` and x.some are none.
T{ s" do-lean[ let some := x ]lean some 5 $ do-run" s" ;1 let some := x;2 ;1 some 5" lays
   s" do-lean[ have some := x ]lean 5 some do-run" s" this value is left over: an action takes one value" no-program
   s" do-lean[ letter some ]lean 5 some do-run" s" ;1 letter some;2 ;1 some 5" lays
   s" do-lean[ let y := x.some ]lean 5 some do-run" s" ;1 let y := x.some;2 ;1 some 5" lays
   -> true 30 true true true }T
:noname ( c-addr u -- false ) 2drop false ; is pattern-variable?
\ Directly behind let, have, mut, rec, erased a constructor's name too is a variable.
T{ s" do-lean[ let some := x ]lean 5 some do-run" s" this value is left over: an action takes one value" no-program
   s" do-lean[ let rec some := x ]lean 5 some do-run" s" this value is left over: an action takes one value" no-program
   s" do-lean[ let mut some := x ]lean 5 some do-run" s" this value is left over: an action takes one value" no-program
   s" do-lean[ erased some := x ]lean 5 some do-run" s" this value is left over: an action takes one value" no-program
   s" do-lean[ let y := some ]lean 5 some do-run" s" ;1 let y := some;2 ;1 some 5" lays
   s" do-lean[ some x; let y := x ]lean 5 some do-run" s" ;1 some x; let y := x;2 ;1 some 5" lays
   -> 29 true 33 true 33 true 32 true true true }T
\ Lean text that begins as an action does stands in parentheses: do return x is a value then.
T{ s" lean[ do return x ]lean do-run" s" ;1 (;19 do return x;3 )" lays
   s" lean[ x ]lean do-let← y" s" ;1 let y ←;19 x;2 " lays
   s" do[ a do-run ]do do-let←[ x some | b do-run ]" s" ;1 let some x ← ( do a ) |;2 b" lays
   s" do-lean[ do return x ]lean" s" ;1 do return x;2 " lays -> true true true true }T

\ ---- unless, and do-let[ p | s ].
T{ s" c unless a do-run then" s" ;1 unless c do;2 a" lays
   s" c unless a do-run else b do-run then" s" what is open here is not closed by this word" no-program
   s" c unless a do-run repeat" s" what is open here is not closed by this word" no-program
   s" e do-let[ x some | a do-run do-return ] x do-run" s" ;1 let some x := e |;2 a;2 return;1 x" lays
   s" e do-let←[ x some | do-return ]" s" ;1 let some x ← e |;2 return" lays
   s" e do-let<-[ x some | do-return ]" s" ;1 let some x ← e |;2 return" lays
   s" e do-let[ x some ]" s" what is open here is not closed by this word" no-program
   s" e do-let[ x some | ]" s" an action is missing before this word" no-program
   -> true 18 true 18 true true true true 17 true 19 true }T
T{ s" e do-let[ x some | do-return ] do-result← y" s" a block that has just been closed stands before this word" no-program
   -> 31 true }T
T{ s" e do-let[ x some | a ]" s" this value is left over: no word behind it takes it" no-program
   -> 19 true }T

\ ---- Loops over lists.
T{ s" xs for: x x do-run end for" s" ;1 for x in xs do;2 x" lays
   s" xs for: x end for" s" an action is missing before this word" no-program
   s" xs for: _ a do-run end for" s" ;1 for _ in xs do;2 a" lays
   s" xs for: tuple[ x y ] x do-run end for" s" ;1 for ( x , y ) in xs do;2 x" lays
   s" xs for: x a do-run end try" s" this must be 'for', the block that is open" no-program
   s" xs for: x a do-run" s" what is open here is not closed by this word" no-program
   s" xs membership: h for: x h do-run end for" s" ;1 for h : x in xs do;2 h" lays
   s" xs ys for: x a do-run end for" s" this value is left over: an action takes one value" no-program
   -> true 14 true true true 23 true 19 true true 0 true }T
T{ s" xs ys for:[ x y ] a do-run end for" s" ;1 for x in xs , y in ys do;2 a" lays
   s" xs membership: h ys for:[ x y ] h do-run end for" s" ;1 for h : x in xs , y in ys do;2 h" lays
   s" xs ys for:[ x ] a do-run end for" s" a name must stand here" no-program
   s" xs for:[ x y ] a do-run end for" s" one name stands here for each list" no-program
   s" for: x a do-run end for" s" a value is missing: 'for:' takes 1, and 0 stand before it" no-program
   -> true true 14 true 11 true 0 true }T

\ Their names end with them: some takes a value again.
T{ s" xs ys for:[ some y ] a do-run end for a some do-run" s" ;1 for some in xs , y in ys do;2 a;1 some a" lays
   s" xs for: some some do-run end for a some do-run" s" ;1 for some in xs do;2 some;1 some a" lays -> true true }T
\ membership: names what a loop walks over, once, and nothing else.
T{ s" xs membership: h do-run" s" 'for:' or 'for:[' stands behind this list" no-program
   s" xs membership: h membership: k for: x a do-run end for" s" 'for:' or 'for:[' stands behind this list" no-program
   s" xs membership: h some do-run" s" 'for:' or 'for:[' stands behind this list" no-program
   s" xs membership: h if a do-run then" s" 'for:' or 'for:[' stands behind this list" no-program
   -> 0 true 0 true 0 true 0 true }T

\ ---- begin c while s repeat, begin s again.
T{ s" begin c while a do-run repeat" s" ;1 while c do;2 a" lays
   s" begin a do-run again" s" ;1 repeat;2 a" lays
   s" begin a do-run while b do-run repeat" s" a value is missing: 'while' takes 1, and 0 stand before it" no-program
   s" begin a do-run c while b do-run repeat" s" a condition alone stands between 'begin' and this word" no-program
   s" begin while b do-run repeat" s" a value is missing: 'while' takes 1, and 0 stand before it" no-program
   s" begin c while b do-run again" s" what is open here is not closed by this word" no-program
   s" begin a do-run repeat" s" what is open here is not closed by this word" no-program
   s" c while" s" a condition alone stands between 'begin' and this word" no-program
   -> true true 15 true 17 true 6 true 23 true 15 true 2 true }T

\ ---- try.
T{ s" try a do-run catch: e b do-run end try" s" ;1 try;2 a;1 catch e =>;2 b" lays
   s" try a do-run catch: _ b do-run end try" s" ;1 try;2 a;1 catch _ =>;2 b" lays
   s" try a do-run finally c do-run end try" s" ;1 try;2 a;1 finally;2 c" lays
   s" try a do-run catch: e b do-run catch: g d do-run finally c do-run end try" s" ;1 try;2 a;1 catch e =>;2 b;1 catch g =>;2 d;1 finally;2 c" lays
   s" try a do-run end try" s" ;1 try;2 a" lays
   s" try catch: e b do-run end try" s" an action is missing before this word" no-program
   s" try a do-run finally c do-run catch: e b do-run end try" s" what is open here is not closed by this word" no-program
   s" catch: e" s" what is open here is not closed by this word" no-program
   -> true true true true true 4 true 30 true 0 true }T
T{ s" finally" s" what is open here is not closed by this word" no-program
   -> 0 true }T

\ ---- match.
T{ s" a b match-with | x y => c do-run d do-run | _ _ => do-return end match" s" ;1 match a , b with;2 | x , y =>;3 c;3 d;2 | _ , _ =>;3 return" lays
   s" a match-with | x => c do-run | y some => a match-with | z => d do-run end match end match" s" ;1 match a with;2 | x =>;3 c;2 | some y =>;3 match a with;4 | z =>;5 d" lays
   s" a match-with end match" s" an action is missing before this word" no-program
   s" a match-with | x => end match" s" steps are missing before this word" no-program
   s" a match-with | x => c end match" s" this value is left over: no word behind it takes it" no-program
   s" match-with | x => c do-run end match" s" a value to match is missing before this word" no-program
   s" a match-with b do-run | x => c do-run end match" s" an action stands in a block: do[ ... ]do" no-program
   s" a match-with | x => c do-run end for" s" this must be 'match', the block that is open" no-program
   -> true true 17 true 20 true 20 true 0 true 15 true 33 true }T
T{ s" a match-with | x | y => c do-run end match" s" ;1 match a with;2 | x | y =>;3 c" lays
   -> true }T

\ ---- do-block, and a name for what a block gives.
T{ s" do-block a do-run end do-block" s" ;1 do;2 a" lays
   s" do-block end do-block" s" an action is missing before this word" no-program
   s" do-block a do-run end do-block do-result← x" s" ;1 let x ← do;2 a" lays
   s" do-block a do-run end do-block do-result<- tuple[ x y ]" s" ;1 let ( x , y ) ← do;2 a" lays
   s" c if a do-run else b do-run then do-result← x" s" ;1 let x ← if c then;2 a;1 else;2 b" lays
   s" try a do-run catch: _ b do-run end try do-result← x" s" ;1 let x ← try;2 a;1 catch _ =>;2 b" lays
   s" a match-with | y => c do-run end match do-result← x" s" ;1 let x ← match a with;2 | y =>;3 c" lays
   s" a do-run do-result← x" s" a block that has just been closed stands before this word" no-program
   -> true 13 true true true true true true 9 true }T
T{ s" c if a do-run then b do-run do-result← x" s" a block that has just been closed stands before this word" no-program
   s" c if a do-run then do-result← x do-result← y" s" a block that has just been closed stands before this word" no-program
   -> 28 true 34 true }T

\ ---- A closer without its block; Lean text as an action.
T{ s" then" s" what is open here is not closed by this word" no-program
   s" else" s" what is open here is not closed by this word" no-program
   s" repeat" s" what is open here is not closed by this word" no-program
   s" again" s" what is open here is not closed by this word" no-program
   s" end for" s" a bracket is not closed before this word" no-program
   s" ]" s" what is open here is not closed by this word" no-program
   s" a do-lean[ b c ]lean" s" this value is left over: no word behind it takes it" no-program
   s" do-lean[ b c ]lean" s" ;1 b c;2 " lays
   -> 0 true 0 true 0 true 0 true 0 true 0 true 0 true true }T

\ ---- A refusal tells which word is open, the newest, and in which line of the text.
T{ s\" c if\n a do-run" s" what is open here is not closed by this word; 'if' of line 1 is still open" no-program
   s\" a do-run\n b do-run\n c do-if: h a do-run" s" what is open here is not closed by this word; 'do-if:' of line 3 is still open" no-program
   s\" xs for: x\n e do-let[ x some | do-return" s" what is open here is not closed by this word; 'do-let[' of line 2 is still open" no-program
   s\" xs for: x\n e if-let[ x some" s" what is open here is not closed by this word; 'if-let[' of line 2 is still open" no-program
   s" c if a do-run else b do-run" s" what is open here is not closed by this word; 'else' of line 1 is still open" no-program
   s\" a do-run\n do-def g Nat := x" s" what is open here is not closed by this word; 'do-def' of line 2 is still open" no-program
   s\" \n do-def g Nat a do-run" s" an action stands in a block: do[ ... ]do; 'do-def' of line 2 is still open" no-program
   s\" \n by-simp" s" a step stands in a block: by ... by-end, or { ... }; 'do[' of line 1 is still open" no-program
   -> 15 true 40 true 40 true 28 true 28 true 28 true 17 true 2 true }T
T{ s\" def f :=\n do[ a do-run end f" s" a bracket is not closed before this word; 'do[' of line 2 is still open" refused-with
   s" def f := Nat explicit: x x end f" s" a variable is open that no word like fun or ∀ has closed; 'explicit:' of line 1 is still open" refused-with
   s" def f := ]do end f" s" what is open here is not closed by this word" refused-with
   -> 23 true 27 true 9 true }T
\ Such a word can be a name in Lean, if it is no sign there: then it stands behind a tick.
:noname ( c-addr u -- flag ) s" begin" compare 0<> ; is token-now?
T{ s" def f := begin end f" s" an action stands in a block: do[ ... ]do; the name is ' begin" refused-with
   s" def f := try end f" s" an action stands in a block: do[ ... ]do" refused-with  refusal drop s" ; the name" search nip nip
   s" def f := ' begin end f" s" def f := begin" becomes -> 9 true 9 true false true }T
:noname ( c-addr u -- true ) 2drop true ; is token-now?

\ ---- Messages for the one who runs it.
T{ s\" e do-trace[ a.b ] \"x\"" s" this value is left over: no word behind it takes it" no-program
   s\" x do-trace[ a.b ] \"{_}!\"" s\" ;1 trace[ a.b ] \"{ x}!\"" lays
   s\" x do-trace[ a.b ] \"!\"" s" this value is left over: no word behind it takes it" no-program
   s\" do-trace[ a b ] \"!\"" s" one name stands in these brackets" no-program
   s" do-trace[ a.b ] c" s" a text in quotes stands behind this word" no-program
   s" m do-trace_[ a.b ]" s" ;1 trace[ a.b ] m" lays
   s" do-trace_[ a.b ]" s" a value is missing: 'do-trace_[' takes 1, and 0 stand before it" no-program
   s\" x do-dbg_trace \"a {_}\"" s\" ;1 dbg_trace \"a { x}\"" lays
   -> 0 true true 0 true 12 true 16 true true 0 true true }T
T{ s" m do-dbg_trace_" s" ;1 dbg_trace m" lays
   -> true }T

\ ---- Steps are no actions; matches[ ], ~q( ).
T{ s" a by-simp do-run" s" a step stands in a block: by ... by-end, or { ... }" no-program
   s" by-simp" s" a step stands in a block: by ... by-end, or { ... }" no-program
   s" x some matches[ y some ] do-run" s" ;1 some x matches some y" lays
   s" x matches[ y some | _ ] do-run" s" ;1 x matches some y | _" lays
   s" x matches[ y some | _ ] a == do-run" s" ;1 ( x matches some y | _ ) == a" lays
   s" a x matches[ y ] == do-run" s" ;1 a == ( x matches y )" lays
   s" x matches[ ] do-run" s" a value is missing: ']' takes 1, and 0 stand before it" no-program
   s" x matches[ y | ] do-run" s" a value is missing: ']' takes 1, and 0 stand before it" no-program
   -> 2 true 0 true true true true true 11 true 15 true }T
T{ s" matches[ y ] do-run" s" a value is missing: 'matches[' takes 1, and 0 stand before it" no-program
   s" x match-with | ~q( $a $b + ) => a do-run end match" s" ;1 match x with;2 | ~q( $a + $b ) =>;3 a" lays
   s" x ~q( $a $b + do-run" s" an action stands in a block: do[ ... ]do" no-program
   -> 0 true true 14 true }T

\ ---- Texts with values.
T{ s\" g throwError \"a\" do-run" s" this value is left over: an action takes one value" no-program
   s\" x throwError \"{_}\" do-run" s\" ;1 throwError \"{ x}\"" lays
   s\" x y throwError \"{_}, \\{ {_}\" do-run" s\" ;1 throwError \"{ x}, \\{ { y}\"" lays
   s\" throwError \"{_}\" do-run" s\" a value is missing: '\"{_}\"' takes 1, and 0 stand before it" no-program
   s\" throwError \"{x}\" do-run" s" a value has the place {_} in such a text, and the sign { is written \{" no-program
   s\" throwError \"{\" do-run" s" a value has the place {_} in such a text, and the sign { is written \{" no-program
   s" throwError x do-run" s" a text in quotes stands behind this word" no-program
   s" m throwError_ do-run" s" ;1 throwError m" lays
   -> 0 true true true 11 true 11 true 11 true 11 true true }T
\ A plain text that is a value stands in parentheses: Lean would look for holes in it.
T{ s\" \"a {x}\" throwError_ do-run" s\" ;1 throwError ( \"a {x}\" )" lays
   s\" r \"a {x}\" throwErrorAt_ do-run" s\" ;1 throwErrorAt r ( \"a {x}\" )" lays
   s\" \"{x}\" do-dbg_trace_" s\" ;1 dbg_trace ( \"{x}\" )" lays -> true true true }T
T{ s\" r x throwErrorAt \"a {_}\" do-run" s\" ;1 throwErrorAt r \"a { x}\"" lays
   s\" r throwErrorAt \"a\" do-run" s\" ;1 throwErrorAt r \"a\"" lays
   s\" throwErrorAt \"a\" do-run" s\" a value is missing: '\"a\"' takes 2, and 1 stand before it" no-program
   s" r m throwErrorAt_ do-run" s" ;1 throwErrorAt r m" lays
   s\" panic! \"a {_}\" do-run" s\" ;1 panic! \"a {_}\"" lays
   s" panic! x do-run" s" a text in quotes stands behind this word" no-program
   s" m panic!_ do-run" s" ;1 panic! m" lays
   s\" x s!\"{_}_def\" do-run" s\" ;1 s!\"{ x}_def\"" lays
   -> true true 13 true true true 7 true true true }T
T{ s\" x some s!\"{_}\" some do-run" s\" ;1 some s!\"{ some x}\"" lays
   s\" m!\"a\" do-run" s\" ;1 m!\"a\"" lays
   s\" x y f!\"{_}{_}\" do-run" s\" ;1 f!\"{ x}{ y}\"" lays
   s\" s!\"a do-run" s" no quote ends this text" no-program
   s" s!x do-run" s" ;1 s!x" lays
   s\" x r!\"{_}\" do-run" s" this is not one name: put blanks between names and signs, or write Lea" no-program
   -> true true true 0 true true 2 true }T

\ ---- A program is a value; an action needs one that is open.
T{ s" def f := a do-run end f" s" an action stands in a block: do[ ... ]do" refused-with
   s" def f := do[ ]do end f" s" an action is missing before this word" refused-with
   s" def f := do[ a do-run end f" s" a bracket is not closed before this word" refused-with
   s" def f := do[ a do-run ]do ]do end f" s" what is open here is not closed by this word" refused-with
   s" do[" s" a command begins with a word" refused-with -> 11 true 13 true 22 true 26 true 0 true }T
T{ s" def f := x do[ a do-run ]do $ g do[ a do-run b do-run ]do $ + end f" s" def f := x ( do a ) + g do;1 a;1 b" becomes
   s" theorem f 1 := by x by-match-with | a => by-simp by-end by-end end f" s" theorem f : 1 := by;1 match x with;2 | a =>;3 simp" becomes -> true true }T
T{ s" theorem f 1 := by do-return by-end end f" s" an action stands in a block" refused-with -> 18 true }T
\ (No name of a block is known behind it.)
T{ s" x for: some some end for a some do-run" s" this value is left over" no-program nip
   s" xs for: some some do-run end for x some do-run" s" ;1 for some in xs do;2 some;1 some x" lays -> true true }T
\ (It is known in each of its branches, and h of `membership: h` in the loop.)
T{ s" c do-if: some some do-run else some do-run then" s" ;1 if some : c then;2 some;1 else;2 some" lays
   s" c do-if: some a do-run else d else-if: y some do-run then" s" ;1 if some : c then;2 a;1 else if y : d then;2 some" lays
   s" xs membership: some for: x some do-run end for" s" ;1 for some : x in xs do;2 some" lays -> true true true }T
\ (An equation before `matches` stands in parentheses.)
T{ s" x y == matches[ z ] do-run" s" ;1 ( x == y ) matches z" lays -> true }T
.( tests/text/actions.fs: all tests passed) cr bye
