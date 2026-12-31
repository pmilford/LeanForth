\ Unit tests of what src/text reads for programs (docs/design/LEANFORTH_PROGRAMS.md), without
\ Lean: quoted.fs (texts, characters, names as data, nat_lit, Q( ) and q( )), #[ ], and the
\ commands syntax, opaque, register_option and COMMAND[[ ... ]] of signs.fs and command.fs.
include ../support/tester.fs
include ../support/checks.fs
require ../../src/text/rows.fs
lf-text order+   lf-text-private order+

\ ---- The double: `double` takes a value.
: takes-double ( c-addr u -- n ) s" double" compare if takes-unknown else 1 then ;
' takes-double is takes-of
include ./reading.fs
: as-made ( c-addr u c-addr2 u2 -- flag )   \ the text made, blanks and lines as they are
  2>r result text-command = if 2r> is= else 2drop 2r> 2drop false then ;
\ v is the value of def f, which Lean reads as c-addr2 u2.
create one-value 1000 allot   variable one-value#
: put+ ( c-addr u -- ) tuck one-value one-value# @ + swap move  one-value# +! ;
: in-def ( c-addr u before-addr before-u after-addr after-u -- c-addr' u' )
  2>r 0 one-value# ! put+ put+ 2r> put+  one-value one-value# @ ;
: means ( c-addr u c-addr2 u2 -- flag )
  2>r s" def f := " s"  end f" in-def 2r>
  2>r result text-command <> if cr type 2r> 2drop false exit then
  squeezed s" def f := " nip /string  2dup 2r> is= dup 0= if >r cr type cr r> else nip nip then ;
: meaningless ( c-addr u c-addr2 u2 -- from flag )   \ from: counted from the value's begin
  2>r s" def f := " s"  end f" in-def 2r> refused-with swap s" def f := " nip - swap ;

\ ---- Texts: one token to the closing quote, blanks, escapes and lines and all.
T{ s\" \"a  b\"" s\" \"a b\"" means  s\" \"\"" s\" \"\"" means
   s\" \"a \\\" ] end f\"" s\" \"a \\\" ] end f\"" means  s\" \"a\" \"b\" $" s\" \"a\" \"b\"" means -> true true true true }T
: lines-kept? ( c-addr u -- flag ) result text-command = if s\" \"a  b\n c \\\n  d\"" search nip nip else 2drop false then ;
T{ s\" def f := \"a  b\n c \\\n  d\" end f" lines-kept? -> true }T
T{ s\" \"a b" s" no quote ends this text" meaningless  s\" \"a\\\"" s" no quote ends this text" meaningless
   s\" \"a\x07 b\"" s" this word holds a character that does not show" meaningless nip
   s\" \"a\n b\x07\"" s" this word holds a character that does not show" meaningless nip -> 0 true 0 true true true }T
T{ s\" \"a\"" s" a command begins" refused-with -> 0 true }T

\ ---- Characters, a blank and a quote among them; ' before a name is the tick.
\ A field of one stands behind it as it is, for no dot goes on with it; behind a name it would.
T{ s\" \"a b\" .length" s\" \"a b\".length" means  s" 'c' .toNat" s" 'c'.toNat" means  s" 0x1F .succ" s" 0x1F.succ" means
   s" 31 .succ" s" ( 31 ).succ" means  s" `a.b .size" s" ( `a.b ).size" means -> true true true true true }T
T{ s" 'c'" s" 'c'" means  s" ' '" s" ' '" means  s" ' ' 'x' $" s" ' ' 'x'" means  s" '\n'" s" '\n'" means
   s\" '\"'" s\" '\"'" means  s" ' double" s" double" means -> true true true true true true }T
T{ s" ' ' double" s" double ' '" means  s" ' 'a" s" a name must stand here" meaningless -> true 2 true }T
T{ s" 'ab" s" ''ab' is no word" meaningless  s" a' 1 $" s" a' 1" means -> 0 true true }T
T{ s" ''" s" '''' is no word" meaningless -> 0 true }T

\ ---- Numbers to the base 16.
T{ s" 0x1F600 double" s" double 0x1F600" means  s" 0xaF" s" 0xaF" means  s" 0x" s" '0x' is no word" meaningless
   s" 0x1G" s" '0x1G' is no word" meaningless  s" 1F" s" '1F' is no word" meaningless -> true true 0 true 0 true 0 true }T

\ ---- Names as data.
T{ s" `a.b" s" `a.b" means  s" ``a.b" s" ``a.b" means  s" `double 1 $" s" `double 1" means
   s" `«a b».c" s" `«a b».c" means -> true true true true }T
T{ s" `" s" '`' is no word" meaningless  s" `a+" s" '`a+' is no word" meaningless  s" ```a" s" '```a' is no word" meaningless
   -> 0 true 0 true 0 true }T

\ ---- nat_lit and #[ ].
T{ s" 1 nat_lit" s" nat_lit 1" means  s" 1 nat_lit double" s" double ( nat_lit 1 )" means  s" 1 nat_lit .cast" s" ( nat_lit 1 ).cast" means
   s" 1 2 nat_lit" s" this value is left over" meaningless
   s" nat_lit" s" a value is missing: 'nat_lit' takes 1" meaningless  s" ' x nat_lit" s" one number stands before this word" meaningless
   -> true true true 0 true 0 true 4 true }T
T{ s" #[ ]" s" #[ ]" means  s\" #[ 1 \"a\" 2 double ]" s\" #[ 1 , \"a\" , double 2 ]" means
   s" #[ 1 >>" s" what is open here is not closed by this word" meaningless -> true true 5 true }T

\ ---- Q( ), q( ), and a type in it.
T{ s" Q( $a double )" s" Q( double $a )" means  s" q( 1 )" s" q( 1 )" means  s" q( 1 $T : )" s" q( 1 : $T )" means
   s" 1 2 :" s" ( 1 : 2 )" means  s" q( 1 2 : double )" s" q( double ( 1 : 2 ) )" means
   s" q( [ 1 2 : ] )" s" q( [ ( 1 : 2 ) ] )" means  s" Q( q( 1 ) $(_) )" s" Q( $( q( 1 ) ) )" means -> true true true true true true true }T
T{ s" 1 )" s" what is open here is not closed by this word" meaningless  s" Q( 1 ]" s" what is open here is not closed by this word" meaningless
   s" Q( [ 1 )" s" what is open here is not closed by this word" meaningless  s" [ 1 )" s" what is open here is not closed by this word" meaningless
   -> 2 true 5 true 7 true 4 true }T
T{ s" Q( )" s" a value is missing: ')' takes 1" meaningless  s" Q( 1 2 )" s" this value is left over" meaningless
   s" q( 1 2 3 : )" s" this value is left over" meaningless  s" Q( 1" s" a bracket is not closed before this word" meaningless nip -> 3 true 3 true 3 true true }T
\ A variable of the program is no name inside, and one again behind it. A name of its own is.
: with-double ( c-addr u -- c-addr' u' ) s" def f 0 explicit: double := " s"  end f" in-def ;
T{ s" Q( 1 double ) double $" with-double s" def f ( double : 0 ) := Q( double 1 ) double" reads
   s" Q( 1 var: double double fun double ) double" with-double s" this value is left over: one value stands in these brackets" refused-with nip -> true true }T
T{ s" def f 0 explicit: x := Q( 1 2 ) end f" s" this value is left over" refused-with nip
   s" def f 0 explicit: double := double end f" s" def f ( double : 0 ) := double" reads -> true true }T

\ ---- StateRefT S M: both are arguments of it, and what is applied to it stands behind.
T{ s" 1 0 double StateRefT" s" StateRefT 1 ( double 0 )" means  s" 1 2 StateRefT 3 $" s" StateRefT 1 2 3" means
   s" 1 StateRefT" s" a value is missing: 'StateRefT' takes 2" meaningless -> true true 2 true }T

\ ---- x@p, a pattern with a name for all of it.
T{ s" ' a 1 _@_" s" a@ 1" means  s" ' a ' b double _@_ double" s" double a@ ( double b )" means
   s" 1 ' a _@_" s" the name of a pattern stands before the pattern" meaningless
   s" ' b double 1 _@_" s" the name of a pattern stands before the pattern" meaningless
   s" 1 _@_" s" a value is missing: '_@_' takes 2" meaningless -> true true 6 true 13 true 2 true }T

\ ---- syntax: Lean's pattern, a string as one token wherever it stands.
T{ s\" syntax \"foo \" ident (\" at \" ident)? \"↔\"? : tactic end syntax" s\" syntax \"foo \" ident ( \" at \" ident)? \"↔\" ? : tactic" reads
   s\" syntax rule := ident (\"[\" term,* \"]\")? end syntax" s\" syntax rule := ident ( \"[\" term,* \"]\" )?" reads
   s\" @[ a ] scoped syntax :65 (name := foo) sepBy1(ident, \" end \") : tactic end syntax"
   s\" @[ a ] scoped syntax :65 (name := foo) sepBy1(ident, \" end \" ) : tactic" reads
   s\" scoped[ A ] syntax \"a\" : term end syntax" s\" scoped [ A ] syntax \"a\" : term" reads -> true true true true }T
T{ s" syntax end syntax" s" a pattern stands before 'end'" refused-with  s\" syntax \"a\" : term" s" no 'end' ends this pattern" refused-with nip
   s\" syntax \"a\" (b end syntax" s" no 'end' ends this pattern" refused-with nip  s\" syntax \"a\" end notation" s" this must be 'syntax'" refused-with
   s\" syntax (\"a b end syntax" s" no quote ends this text" refused-with -> 7 true true true 15 true 8 true }T

\ ---- opaque: with a value or without; register_option.
T{ s" opaque f 0 explicit: x 1 end f" s" opaque f ( x : 0 ) : 1" reads  s" opaque f 1 := 2 end f" s" opaque f : 1 := 2" reads -> true true }T
T{ s" opaque f 1 2 end f" s" this value is left over" refused-with  s" opaque f 1 := end f" s" a value is missing: 'end' takes 1" refused-with nip
   s" opaque f 1 := 2 end g" s" this must be 'f'" refused-with nip  s" opaque f 1 field a end f" s" a field stands" refused-with nip -> 9 true true true true }T
\ (Only the opaque one: the next declaration needs its value again.)
T{ s" opaque f 1 end f" s" opaque f : 1" reads  s" def f 1 end f" s" ':=' and a value are missing before 'end'" refused-with nip -> true true }T
T{ s" register_option a.b 1 := struct[ field c := 2 ] end a.b" s" register_option a.b : 1 := { c := 2 }" reads
   s" register_option a.b 1 end a.b" s" ':=' and a value are missing before 'end'" refused-with nip -> true true }T

\ ---- COMMAND[[ .. ]], where no command is open.
T{ s" register_hint[[ 200 abel ]]" s" register_hint 200 abel" reads  s" /-- d -/ foo[[ [A, B] (c := true) ]]" s" /-- d -/ foo [A, B] (c := true)" reads
   s" foo[[ ]]" s" foo" reads -> true true true }T
T{ s" foo[[ a" s" no ]] ends this list" refused-with nip  s" def f := foo[[ a ]] end f" s" this is not one name" refused-with nip
   s" [[ a ]]" s" a command begins" refused-with nip -> true true true }T
\ Not one that has words of its own, whether it begins with a word or with a bracket.
T{ s" theorem[[ a : 1 = 1 := b ]]" s" this command has words of its own" refused-with  s" set_option[[ a true ]]" s" this command has words of its own" refused-with
   s" attribute[[ [ simp ] a ]]" s" this command has words of its own" refused-with  s" deriving[[ instance A for B ]]" s" deriving instance A for B" reads
   -> 0 true 0 true 0 true true }T
\ Each word that changes the grammar says so.
: acts ( -- n ) 0 [: 2@ nip by-word = if 1+ then ;] acts-each ;
T{ s\" syntax \"a\" : term end syntax" result nip nip acts  s" foo[[ a ]]" result nip nip acts  s" opaque f 1 end f" result nip nip acts
   -> text-command 1 text-command 1 text-command 0 }T
\ What closes a bracket is set while the files load, and not once a context is made: tasks share it.
context-seal
T{ ' noop at-end round-signs ' closes catch >r 2drop drop r> -> -2 }T
T{ round-signs at-end cells + @ -> 0 }T
.( tests/text/programs.fs: all tests passed) cr bye
