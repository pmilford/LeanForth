\ Unit tests of quotations.fs without Lean: syntax as a value of a program, in Lean's order
\ and in words, and the names that one binds as a pattern (docs/user/LF_PROGRAMS.md).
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

: counts ( c-addr u -- text pictures ) s" def f := " s"  end f" in-def result nip nip picture-parts lean-parts ;

\ ---- In Lean's order. The category stands at the sign before it.
T{ s" def f := `[[ tactic| abel ! ]] end f" s" def f := `(tactic| abel !) " reads   s" `[[ $x + (y) ]]" s" `($x + (y)) " means
   s" `[[ a | b ]]" s" `(a | b) " means  s" `[[ | a ]]" s" `(| a) " means  s" `[[ a| ]] 1 $" s" `(a|) 1" means -> true true true true true }T
T{ s" def f := `[[ a" s" no ]] ends this Lean text" refused-with nip  s" 1 `[[ a ]]" s" this value is left over" meaningless nip  s" `[[ a ]]" s" a command begins" refused-with nip
   -> true true true }T
\ One with a program in it counts as Lean text, with a name as a picture.
T{ s" `[[ a $(x) $y $[$z],* ]]" counts  s" `[[ a $(f x) ]]" counts  s" `[[ [$(a),$(f)] ]]" counts  s" `[[ [$(a),$(f 1)] ]]" counts  s" `[[ $( a ) ]]" counts
   s" `[[ a ]] `[[ b $(f x) ]] $" counts  s" 1" counts
   -> text-command 1 0 text-command 0 1 text-command 1 0 text-command 0 1 text-command 0 1 text-command 1 1 text-command 0 0 }T

\ ---- In words.
T{ s" `( $a double )" s" `( double $a )" means  s" `( 1 ) `( 2 ) $" s" `( 1 ) `( 2 )" means
   s" def f 0 explicit: double := `( double 1 ) double end f" s" a value is missing: 'double' takes 1" refused-with nip
   s" def f 0 explicit: double := `(tactic| double by-exact ) end f" s" a value is missing: 'double' takes 1" refused-with nip
   s" `(tactic| by-abel )" s" `(tactic| abel )" means  s" `(tactic| by-abel by-ring )" s" `(tactic| abel ; ring )" means -> true true true true true true }T
T{ s" `( )" s" a value is missing: ')' takes 1" meaningless nip  s" `( 1 2 )" s" this value is left over" meaningless nip
   s" `(tactic| )" s" steps are missing before this word" meaningless nip  s" `(tactic| 1 )" s" this value is left over: no word behind it takes it" meaningless nip
   s" `(tactic| by-abel" s" a bracket is not closed" meaningless nip  s" `(tactic| by-abel ]" s" what is open here is not closed by this word" meaningless nip
   -> true true true true true true }T

\ ---- As a pattern: what stands behind $ is a name of the arm, and nothing else is one.
: arm-with ( c-addr u value-addr value-u -- c-addr' u' )
  2>r 0 one-value# ! s" def f := match[ 1 | " put+ put+ s"  => " put+ 2r> put+ s"  ] end f" put+  one-value one-value# @ ;
: bound? ( c-addr u -- flag ) s" 1 double" arm-with s" this value is left over" refused-with nip ;
: free? ( c-addr u -- flag ) s" 1 double" arm-with result nip nip text-command = ;
T{ s" `[[ $double ]]" bound?  s" `[[ tactic| a $double:term ]]" bound?  s" `[[ [$[$double],*] ]]" bound?  s" `[[ a%$double ]]" bound?  s" `[[ (x : $double) ]]" bound?
   s" `( $double )" bound?  s" `(tactic| $double by-exact )" bound? -> true true true true true true true }T
T{ s" `[[ double ]]" free?  s" `[[ $x:double ]]" free?  s" `[[ double($x) ]]" free?  s" `[[ $(double) ]]" free?  s" `[[ $_ double ]]" free?  s" `( 1 double )" free?
   -> true true true true true true }T
.( tests/text/quotations.fs: all tests passed) cr bye
