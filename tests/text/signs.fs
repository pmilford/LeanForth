\ Unit tests of src/text/signs.fs, without Lean: the commands that define a sign, with every
\ token of a pattern and every refusal; a sign that is a name otherwise, noted for the
\ commands behind it; and the words that came with them in the other modules: open but some
\ names, termination, universes with blanks, `with` behind a variable, names in a tuple.
include ../support/tester.fs
include ../support/checks.fs
hex require ../../src/text/rows.fs base @ decimal constant base-after-load
T{ base-after-load -> 16 }T
lf-text order+

\ ---- The doubles: + is a sign, `one` takes a value, `const` is a notation while told so.
include ./reading.fs
: takes-double ( c-addr u -- n ) s" one" is= if 1 else takes-unknown then ;
' takes-double is takes-of
: sign-double ( c-addr u -- level left right true | false )
  s" +" is= if 65 65 66 true else false then ;
' sign-double is sign-of
variable open?   \ whether the grammar still has the notation `const`
lf-text-private order+
: levels-double ( c-addr u -- level true | false ) {: a u :}
  levels-none
  a u s" ‖_‖" is= if s" ‖" sign+ 0 level+ s" ‖" sign+ 1024 true exit then
  a u s" !" is= if 1024 level+ s" !" sign+ 1024 true exit then
  a u s" ⨆" is= if s" ⨆" sign+ slot+ s" ," sign+ 67 level+ 67 true exit then
  a u s" const" is= open? @ and if s" const" sign+ 1024 true exit then  false ;
' levels-double is levels-of
order-

\ ---- Commands that define a sign: the pattern token for token, the value with its names.
T{ s\" notation \"p\" (a one b) := 1 one end notation" s\" notation \"p\" (a one b) => one 1" reads -> true }T
T{ s\" local notation \"⟪\" x \", \" y \"⟫\" := x y + end notation"
   s\" local notation \"⟪\" x \", \" y \"⟫\" => x + y" reads
   s\" /-- a -/ @[ simp ] scoped notation \"κ\" := 1 end notation"
   s\" /-- a -/ @[ simp ] scoped notation \"κ\" => 1" reads -> true true }T
\ x:100 and r:60:( .. ) name x and r; names in parentheses are none: `one` there takes nothing,
\ and here its value. A string keeps blanks, an escaped quote and what follows at once.
T{ s\" notation3 \" \\\" (\" one:100 \"b\"r:60:(scoped f => f) := one r + end notation3"
   s\" notation3 \" \\\" (\" one:100 \"b\" r:60:(scoped f => f) => one + r" reads
   s\" notation :max (priority := one) \"p\" := 1 one end notation"
   s\" notation :max (priority := one) \"p\" => one 1" reads -> true true }T
T{ s\" infix :50 \" ~ \" := ' one end infix" s\" infix :50 \" ~ \" => one" reads -> true }T
T{ s\" infixl :50 \" ~ \" := ' one end infixl" s\" infixl :50 \" ~ \" => one" reads -> true }T
T{ s\" infixr :50 \" ~ \" := ' one end infixr" s\" infixr :50 \" ~ \" => one" reads -> true }T
T{ s\" prefix :50 \" ~ \" := ' one end prefix" s\" prefix :50 \" ~ \" => one" reads -> true }T
T{ s\" postfix :50 \" ~ \" := ' one end postfix" s\" postfix :50 \" ~ \" => one" reads -> true }T
T{ s\" scoped[ A.b ] infixl :50 \" ~ \" := ' one end infixl" s\" scoped [ A.b ] infixl :50 \" ~ \" => one" reads
   s" /-- a -/ scoped[ A ] attribute[ simp ] one end attribute" s" /-- a -/ scoped [ A ] attribute [ simp ] one" reads
   s\" notation \"a\" := 1 end notation theorem t := 1 end t" s\" notation \"a\" => 1" reads -> true true true }T
\ Every refusal, with its place.
T{ s\" notation \"a" s" no quote ends this text" refused-with -> 9 true }T
\ (A text can go on over lines: what is missing here is the quote behind the next one.)
T{ s\" notation \"a\n\" := 1 \" end notation" s" no quote ends this text" refused-with -> 19 true }T
T{ s\" notation \"a\\\"" s" no quote ends this text" refused-with -> 9 true }T
T{ s\" notation \"" s" no quote ends this text" refused-with -> 9 true }T
T{ s\" notation \"a\" x" s" no ':=' ends this pattern" refused-with nip -> true }T
T{ s\" notation \"a\" (x := 1 end notation" s" no ':=' ends this pattern" refused-with nip -> true }T
T{ s" notation := 1 end notation" s" a pattern stands before ':='" refused-with -> 9 true }T
T{ s\" notation \"a\" := end notation" s" a value is missing: 'end' takes 1" refused-with nip -> true }T
T{ s\" notation \"a\" := 1 end infixl" s" this must be 'notation'" refused-with nip -> true }T
T{ s\" def a notation \"b\" := 1" s" 'a' is not closed" refused-with nip -> true }T
T{ s" scoped[ A B ] notation" s" one name stands here, up to ']'" refused-with -> 10 true }T
T{ s" scoped[ ] notation" s" a name must stand here" refused-with -> 8 true }T
T{ s" scoped[ A" s" one name stands here, up to ']'" refused-with nip -> true }T
\ It is told as a command that can change what stands behind it, and declares no name.
T{ s\" notation \"a\" := 1 end notation" result nip nip command-name nip -> text-command 0 }T
variable acts   : act-counted ( a-addr -- ) drop 1 acts +! ;
T{ 0 acts !  ' act-counted acts-each acts @ -> 1 }T

lf-text-private order+
\ ---- A sign that is a name otherwise: the text is read command by command, as the grammar
\ (open?) knows the notation or no more.
create both 400 allot   variable both#
: two-commands ( c-addr u c-addr2 u2 -- )   \ in one text
  0 both# !  2swap both both# @ + swap dup both# +! move  both both# @ + swap dup both# +! move ;
: second-made ( from flag -- c-addr u )   \ the command at `from`, the notation open or not
  open? !  both both# @ rot command-read text-command = if command-text else refusal drop then squeezed ;
s\" notation \"const\" := 1 end notation " s" def f := const one end f" two-commands
T{ both both# @ 0 command-read drop  read-to -> 34 }T
T{ 34 true second-made s" def f := one const" is= -> true }T
T{ 34 true second-made nip 0<>  s" const" noted-sign?  s" one" noted-sign? -> true true false }T
\ (Not open any more: a name again. A text read again from its beginning has noted nothing.)
T{ s" const" own-sign? open? off s" const" own-sign? open? on -> true false }T
T{ s" def f :=  const end f" 0 command-read drop s" const" noted-sign? s" const" own-sign? -> false false }T
\ A name that is a sign is no universe of the Type behind it.
T{ s" def f := const Type + end f" s" def f := const + Type" reads  open? off
   s" def f := const Type end f" s" def f := Type const" reads  open? on -> true true }T
\ A sign of several words, or none that a name could be, is not noted.
T{ s\" notation \"one two\" \"+\" := 1 end notation" 0 command-read s" one" noted-sign? s" +" noted-sign? -> text-command false false }T

\ ---- `x !` keeps its blank: x! is a name. A closing sign that no name has stands close.
: valued ( c-addr u c-addr2 u2 -- flag ) reads ;
T{ s" def f var: x x ! := 1 end f" s" def f x : x ! := 1" reads
   s" def f var: x x ‖_‖ := 1 end f" s" def f x : ‖ x‖ := 1" reads -> true true }T
T{ s" !" ends-name? s" ⁻¹" ends-name? s" " ends-name? -> true false false }T

\ ---- open but some names, export of some.
T{ s" open[ A ] hiding[ b c ]" s" open A hiding b c" reads  s" export[ A ] only[ b c ]" s" export A ( b c )" reads -> true true }T
T{ s" open[ A ] hiding[ ]" s" a name must stand between the brackets" refused-with nip -> true }T
T{ s" open[ A ] hiding[ b" s" only names stand here, up to ']'" refused-with nip -> true }T
\ Two of Mathlib's.
T{ s" initialize_simps_projections A" 2dup reads
   s" initialize_simps_projections[[ A (toFun → apply, -inv) ]]" s" initialize_simps_projections A (toFun → apply, -inv)" reads
   s" #adaptation_note /-- a b -/" s" #adaptation_note /-- a b -/ " reads  s" #adaptation_note" 2dup reads -> true true true true }T
T{ s" initialize_simps_projections" s" a name must stand here" refused-with nip -> true }T
T{ s" initialize_simps_projections[[ A" s" no ]] ends this list" refused-with nip -> true }T
T{ s" #adaptation_note /-- a" s" no -/ ends this comment" refused-with nip -> true }T

\ ---- How a function ends.
T{ s" def f var: n := n termination-by n decreasing-by by-simp end f" s" def f n := n termination_by n decreasing_by simp" reads
   s" def f var: n := n termination-by[ a _ ] a a + end f" s" def f n := n termination_by a _ => a + a" reads
   s" def f := by by-simp by-end termination-by 1 end f" s" def f := by simp termination_by 1" reads
   -> true true true }T
T{ s" termination-by 1" s" this stands behind the value of a declaration" refused-with -> 0 true }T
T{ s" def f termination-by 1" s" this stands behind the value of a declaration" refused-with -> 6 true }T
T{ s" def f := termination-by 1 end f" s" a value is missing: 'termination-by' takes 1" refused-with nip -> true }T
T{ s" def f := 1 termination-by[ 1 ] 1 end f" s" only names stand here, up to ']'" refused-with nip -> true }T
T{ s" decreasing-by by-simp" s" this stands behind the value of a declaration" refused-with -> 0 true }T

\ ---- Universes: one token, with blanks or none; the name declared has none.
T{ s" theorem a.{u, v} := ' one.{u, v} end a" s" theorem a.{u, v} := one.{u, v}" reads  command-name s" a" is= -> true true }T
T{ s" theorem a.{u v} := 1 end a.{u v}" s" this is not one name" refused-with nip -> true }T
T{ s" theorem .{u} := 1" s" a name must stand here" refused-with nip -> true }T
T{ s" theorem a.{u := 1" s" no } ends these universes" refused-with -> 8 true }T
T{ s" a.{u" universes-open? s" a.{u}" universes-open? s" a" universes-open? -> true false false }T

\ ---- Lean's _ for a type; a condition on a bound variable; names in a tuple; dsimp%.
T{ s" def f '_ explicit: k := 1 end f" s" def f ( k : _ ) := 1" reads -> true }T
T{ s" def f := '_ ∈: x  x x + with  x ⨆ end f" s" def f := ⨆ x ∈ _ with x + x , x" reads
   s" def f := A explicit: x  x with  x ⨆ end f" s" def f := ⨆ x : A with x , x" reads -> true true }T
T{ s" def f := 1 with end f" s" no variable is open here for this word to close" refused-with -> 11 true }T
T{ s" def f := '_ ∈: x with x ⨆ end f" s" a value is missing: 'with' takes 1" refused-with nip -> true }T
T{ s" def f := '_ ∈: x x x with x ⨆ end f" s" this value is left over: one value stands behind a variable" refused-with nip -> true }T
T{ s" def f := var: tuple[ a << b _ >> ] a fun end f" s" def f := fun ( a , ⟨ b , _ ⟩ ) => a" reads -> true }T
T{ s" def f := var: tuple[ a" s" " refused-with nip -> true }T
T{ s" def f := 1 one dsimp% end f" s" def f := dsimp% one 1" reads  s" def f := dsimp% end f" s" a value is missing" refused-with nip -> true true }T

\ ---- What stands before a field.
T{ s" structure A where @[ simp ] field x ' one protected field y ' one end A"
   s" structure A where @[ simp ] x : one protected y : one" reads -> true }T
\ ---- Words that stay in Lean's order, between [[ and ]].
T{ s\" recommended_spelling[[ \"le\" for \"≤\" in [LE.le, a] ]]" s\" recommended_spelling \"le\" for \"≤\" in [LE.le, a]" reads
   s" to_dual_name_hint[[ A B, C D ]]" s" to_dual_name_hint A B, C D" reads
   s\" extend_docs[[ A before \"b c\" ]]" s\" extend_docs A before \"b c\"" reads
   s\" deprecated_module[[ (since := \"2026\") ]]" s\" deprecated_module (since := \"2026\" )" reads
   s" grind_pattern[[ h => f x, p ]]" s" grind_pattern h => f x, p" reads
   s" scoped grind_pattern[[ h => p ]]" s" scoped grind_pattern h => p" reads -> true true true true true true }T
\ (The terms of a pattern are Lean text, the others are not.)
T{ s" grind_pattern[[ h => p ]]" result nip nip lean-parts  s" extend_docs[[ A ]]" result nip nip lean-parts -> text-command 1 text-command 0 }T
T{ s" grind_pattern[[ h => p" s" no ]] ends this list" refused-with nip -> true }T
T{ s" def f := grind_pattern[[ h => p ]]" s" 'f' is not closed" refused-with nip -> true }T
\ A name and its value, up to end and the word itself.
T{ s" to_dual_for a := 1 one end to_dual_for" s" to_dual_for a := one 1" reads
   s" to_dual_insert_cast a := var: x x fun end to_dual_insert_cast" s" to_dual_insert_cast a := fun x => x" reads
   command-name nip -> true true 0 }T
T{ s" to_dual_for a 1 end to_dual_for" s" ':=' and a value stand behind this name" refused-with nip -> true }T
T{ s" to_dual_for := 1" s" a name must stand here" refused-with nip -> true }T
T{ s" to_dual_for a := end to_dual_for" s" a value is missing" refused-with nip -> true }T
T{ s" to_dual_for a := 1 end a" s" this must be 'to_dual_for'" refused-with nip -> true }T

\ ---- @fun, and a pair with its type.
T{ s" def f := var:[ a b ] a @fun end f" s" def f := @fun a b => a" reads
   s" def f := var: a var: b a @fun @fun end f" s" def f := @fun a b => a" reads
   s" def f := var: a var: b a @fun apart @fun end f" s" def f := @fun a => @fun b => a" reads
   s" def f := var: a var: b a fun @fun end f" s" def f := @fun a => fun b => a" reads -> true true true true }T
T{ s" def f := 1 @fun end f" s" no variable is open here" refused-with nip -> true }T
T{ s" def f := A explicit: tuple[ a << b _ >> ] a b $ {_|_} end f" s" def f := { ( a , ⟨ b , _ ⟩ ) : A | a b }" reads
   s" def f := A explicit: tuple[ _ _ ] 1 {_|_} end f" s" def f := { ( _ , _ ) : A | 1 }" reads
   s" def f := A explicit: tuple[ a b ] a fun end f" s" def f := fun ( ( a , b ) : A ) => a" reads -> true true true }T
T{ s" def f := explicit: tuple[ a b ] a fun end f" s" a value is missing" refused-with nip -> true }T
T{ s" def f := A explicit: tuple[ a" s" " refused-with nip -> true }T
\ (The pattern's names end with it: behind it one is the function again.)
T{ s" def f := A explicit: tuple[ one b ] b {_|_} 1 one $ end f"
   s" def f := { ( one , b ) : A | b } ( one 1 )" reads -> true }T
.( tests/text/signs.fs: all tests passed) cr bye
