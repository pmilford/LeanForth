\ Unit tests of what src/text/command.fs reads beside theorem and def, without Lean: attributes
\ with arguments, commands before another one, alias, attribute, set_option, open only and scoped.
include ../support/tester.fs
include ../support/checks.fs
require ../../src/text/rows.fs
lf-text order+

\ ---- The double: `double` takes a value.
: takes-double ( c-addr u -- n ) s" double" compare if takes-unknown else 1 then ;
' takes-double is takes-of
: is= ( c-addr u c-addr2 u2 -- flag ) compare 0= ;
\ (A Lean text stands on lines of its own: any blanks and line ends are one blank here.)
create one-line 4000 allot   variable one-line#
: one-line+ ( char -- ) one-line one-line# @ + c! 1 one-line# +! ;
: after-blank? ( -- flag ) one-line# @ 0= if true exit then one-line one-line# @ + 1- c@ bl = ;
: squeezed ( c-addr u -- c-addr' u' )
  0 one-line# !  bounds ?do i c@ dup bl > if one-line+ else drop after-blank? 0= if bl one-line+ then then loop
  one-line one-line# @ ;
: result ( c-addr u -- c-addr' u' n )
  0 command-read dup text-command = if command-text rot else
  dup text-refused = if refusal drop rot else >r s" " r> then then ;
: reads ( c-addr u c-addr2 u2 -- flag )
  2>r result text-command = if squeezed 2dup 2r> is= dup 0= if >r cr type cr r> else nip nip then
  else cr type cr 2r> 2drop false then ;
: refused-with ( c-addr u c-addr2 u2 -- from flag )
  2>r result text-refused = refusal nip nip swap  2over 2r@ nip min 2r> is= and
  dup 0= if 2swap cr type cr else 2nip then ;

\ ---- Attributes: a word, one taken off, one with arguments, a Lean text.
T{ s" @[ simp ext lean[ a b ]lean ] theorem t := 1 end t" s" @[ simp , ext , a b ] theorem t := 1" reads -> true }T
T{ s" @[ simp[[ high ]] simps! ] def t := 1 end t" s" @[ simp high , simps! ] def t := 1" reads -> true }T
T{ s" @[ to_additive[[ ( attr := simp ) foo ]] ] def t := 1 end t" s" @[ to_additive ( attr := simp ) foo ] def t := 1" reads -> true }T
\ A comment in the arguments; what stands in it is no attribute, but behind it can be one.
T{ s" @[ to_additive[[ ( attr := simp ) /-- a (b c) d -/ ]] ] def t := 1 end t"
   s" @[ to_additive ( attr := simp ) /-- a (b c) d -/ ] def t := 1" reads -> true }T
T{ s" @[ to_additive[[ /-- a" s" no -/ ends this comment" refused-with -> 17 true }T
\ priority: and scoped, local.
T{ s" omit Nat instance: _ end omit" s" omit [ Nat ]" reads  s" omit[ h k ]" s" omit h k" reads -> true true }T
T{ s" omit a := 1 end omit" s" ':=' stands once" refused-with -> 7 true }T
T{ s" priority: 100 instance a Nat := 1 end a" s" instance ( priority := 100 ) a : Nat := 1" reads -> true }T
T{ s" scoped priority: low instance _ Nat := 1 end instance" s" scoped instance ( priority := low ) : Nat := 1" reads -> true }T
T{ s" priority: 100 def a := 1 end a" s" the word 'instance' stands behind a priority" refused-with -> 10 true }T
T{ s" priority: ] instance a := 1 end a" s" a name must stand here" refused-with -> 10 true }T
T{ s" def a priority: 1 instance b" s" 'a' is not closed" refused-with -> 6 true }T
T{ s" @[ simp[[ high ] theorem t := 1 end t" s" no ]] ends this list" refused-with -> 37 true }T
T{ s" @[ =[[ high ]] ] theorem t := 1 end t" s" this is not one name" refused-with -> 3 true }T
T{ s" @[ -= ] theorem t := 1 end t" s" this is not one name" refused-with -> 3 true }T

\ ---- attribute, alias.
T{ s" attribute[ -simp local[[ simp ]] ] a b.c end attribute" s" attribute [ -simp , local simp ] a b.c" reads -> true }T
T{ s" attribute[ simp ] a end foo" s" this must be 'attribute'" refused-with -> 24 true }T
T{ s" attribute[ simp ] a 1 end attribute" s" a name must stand here" refused-with -> 20 true }T
T{ s" attribute[ simp ] a" s" a name must stand here" refused-with -> 19 true }T
T{ s" alias a := ' b end a" s" alias a := b" reads  s" alias[ a _ ] := ' b end alias" s" alias ⟨ a , _ ⟩ := b" reads -> true true }T
T{ s" alias[ a 1 ] := ' b end alias" s" a name must stand here" refused-with -> 9 true }T

\ ---- What can change the meaning of the words behind it: its place, and A for an attribute.
create told 200 allot   variable told#
: told+ ( c-addr u -- ) tuck told told# @ + swap move told# +! ;
: act-shown ( a-addr -- ) 2@ swap n>decimal told+ if s" A " else s"  " then told+ ;
: acts ( c-addr u -- c-addr' u' ) result drop 2drop  0 told# !  ['] act-shown acts-each  told told# @ ;
: acts-are ( c-addr u c-addr2 u2 -- flag ) 2>r acts 2dup 2r> compare 0= dup if nip nip else -rot cr type cr then ;
T{ s" open A" s" 0 " acts-are  s" open[ A ] only[ b ]" s" 0 " acts-are  s" open-scoped[ A ]" s" 0 " acts-are
   s" namespace A" s" 0 " acts-are  s" set_option a.b 1" s" 0 " acts-are  s" lean[ open A ]lean" s" 0 " acts-are
   -> true true true true true true }T
T{ s" section A" s" " acts-are  s" universe u" s" " acts-are  s" include[ a b ]" s" " acts-are
   s" theorem t := by by-lean[ x ]lean end t" s" 16 " acts-are -> true true true true }T
T{ s" @[ simp ext ] theorem t := 1 end t" s" " acts-are  s" @[ simp macro ] theorem t := 1 end t" s" 8A " acts-are
   s" @[ macro[[ a ]] simp[[ high ]] ] theorem t := 1 end t" s" 3A " acts-are
   s" attribute[ -instance -simp ] a end attribute" s" 11A " acts-are  s" @[ lean[ simp ]lean ] def t := 1 end t" s" 3 " acts-are
   -> true true true true true }T
\ An attribute that its neighbour gives, with blanks around the signs or none; a name behind the
\ brackets is none, and where no bracket ends them all are looked at.
T{ s" @[ to_additive[[ ( attr := simp ) /-- a ( evil ) -/ ]] ] def t := 1 end t" s" " acts-are
   s" @[ to_additive[[ ( attr := simp /-- a -/ , evil ) ]] ] def t := 1 end t" s" 3A " acts-are -> true true }T
T{ s" @[ to_additive[[ ( attr := simp , norm_cast ) foo ]] ] def t := 1 end t" s" " acts-are
   s" @[ to_additive[[ (attr := simp↓, instance) foo ]] ] def t := 1 end t" s" 3A " acts-are
   s" @[ to_additive[[ (attr:=macro) ]] ] def t := 1 end t" s" 3A " acts-are
   s" @[ simps[[ attr := low 100 ]] ] def t := 1 end t" s" " acts-are
   s" @[ simps[[ attr := aesop (low) [safe] ]] ] def t := 1 end t" s" " acts-are
   s" @[ simps[[ attr := term_parser ]] ] def t := 1 end t" s" 3A " acts-are -> true true true true true true }T
\ The next command has its own.
T{ s" open A" acts 2drop  s" theorem t := 1 end t" s" " acts-are -> true }T

\ ---- A command before another: what it names is not the next one's.
T{ s" open A in theorem t := 1 end t" s" open A in theorem t := 1" reads -> true }T
T{ s" set_option a.b true in variable c explicit: x end variable in @[ simp ] theorem t := 1 end t"
   s" set_option a.b true in variable ( x : c ) in @[ simp ] theorem t := 1" reads command-name s" t" is= -> true true }T
T{ s" variable c explicit: double end variable in theorem t a double := 1 end t"
   s" variable ( double : c ) in theorem t : double a := 1" reads -> true }T
T{ s" lean[ omit [A] ]lean in theorem t := 1 end t" s" omit [A] in theorem t := 1" reads lean-parts -> true 1 }T
T{ s" open A in" s" the text ends inside" refused-with nip -> true }T
T{ s" in theorem t := 1 end t" result nip nip -> text-refused }T

\ ---- One line.
T{ s" set_option a.b 100" s" set_option a.b 100" reads -> true }T
T{ s" set_option a.b" s" a value stands behind the option's name" refused-with -> 14 true }T
T{ s" open[ A ] only[ b c ]" s" open A ( b c )" reads  s" open-scoped[ A B ]" s" open scoped A B" reads -> true true }T
T{ s" assert_not_exists[ A B ]" s" assert_not_exists A B" reads -> true }T
T{ s" open[ A ] only[ ]" s" a name must stand between the brackets" refused-with nip -> true }T
order-
.( tests/text/command.fs: all tests passed) cr bye
