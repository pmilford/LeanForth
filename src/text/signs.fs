\ Commands of a LeanForth text that define a sign: notation, infixl and their like, and
\ Mathlib's notation3 (docs/user/LF_TEXT.md, "Signs of your own"; docs/design/
\ LEANFORTH_TEXT.md, "Commands that define a sign"). Untrusted, as read.fs, whose words
\ these are.
\
\   notation "⟪" x ", " y "⟫" := x y inner end notation
\   infixl :50 " ~ " := ' R end infixl
\
\ Between the first word and `:=` stands Lean's pattern as Lean writes it, token for
\ token: a string keeps its blanks. Its operands are variables of the value behind `:=`.
\ A sign that looks as a name does (const, σ) is noted: from then on it is no name.
\
\   sign-begun ( "pattern :=" -- )   notation, notation3, infix, infixl, infixr, prefix,
\       postfix; the value and `end` are those of a declaration
\   scoped-in ( "name ]" -- )   scoped[ NAMESPACE ], before such a command
\   projections-with ( "tokens ]]" -- )   initialize_simps_projections[[ NAME ( ... ) ]]
\   noted-text ( "comment" -- )   #adaptation_note /-- ... -/
\
\ Example (rows.fs has the spellings):
\   s" infixl :50 { ~ } := ' R end infixl" ...   \ with quotes for the braces; its text is
\                              \ infixl :50 " ~ " => R
\
\ State: read.fs's record.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./command.fs

text-open
lf-text-private set-current

\ ---- The tokens of a pattern.
\ c-addr' is where the quote stands that closes the one at the beginning of c-addr u;
\ false: none does in this line.
: past-escape ( c-addr u -- c-addr' u' )   \ \" ends no string
  2dup s" \" string-prefix? if 2 else 1 then over min /string ;
: string-ends? ( c-addr u -- flag )
  dup 0= if 2drop true exit then
  2dup s\" \"" string-prefix? if 2drop true else s\" \n" string-prefix? then ;
: string-end ( c-addr u -- c-addr' flag )
  1 /string  begin 2dup string-ends? 0= while past-escape repeat
  over -rot s\" \"" string-prefix? ;
: string-token ( c-addr u -- c-addr u' )   \ all of a string that begins there
  drop dup rd rd-text 2@ + over - string-end
  0= s" no quote ends this text of a sign" ?refuse
  1+ over -  2dup token! 2dup ?shown ;
: string-token? ( c-addr u -- flag ) s\" \"" string-prefix? ;
\ A sign alone in its quotes that is a name otherwise.
: inside-quotes ( c-addr u -- c-addr' u' ) 1- 1 /string lfa-trim ;
: ?sign-noted ( c-addr u -- )
  inside-quotes 2dup one-name? if swap offset tuck + sign-noted else 2drop then ;
\ x and y:100 are operands; what stands in parentheses is none: (scoped f => f).
: ?operand ( c-addr u -- )
  2dup s" :" search if nip - else 2drop then
  2dup one-name? if local+ else 2drop then ;
: depth-here ( c-addr u -- n )   \ 1 at a (, -1 at a )
  2dup s" (" string-prefix? if 2drop 1 else s" )" string-prefix? then ;
: depth-of ( c-addr u -- n )   \ how many more ( than ) a token has
  0 {: n :}  begin dup while 2dup depth-here n + to n  1 /string repeat 2drop n ;
: plain-token ( n c-addr u -- n' )
  {: n a u :}  n 0= if a u ?operand then  a u depth-of n + ;
: pattern-ends? ( n c-addr u -- n c-addr u flag )
  dup 0= s" no ':=' ends this pattern" ?refuse
  2dup s" :=" lfa-token=  3 pick 0= and ;
: pattern-token ( n c-addr u -- n' )
  2dup string-token? if string-token ?sign-noted else plain-token then ;
: pattern-taken ( "pattern :=" -- p )
  level-max closed whole 0 {: p n :}
  begin n next-token pattern-ends? 0= while
    pattern-token to n  p here-token part+ drop repeat
  2drop drop p ;

: sign-begun ( "pattern :=" -- )
  act+ heading the-token own-name!  pattern-taken
  dup first-part 0= s" a pattern stands before ':='" ?refuse  command+
  s" =>" stands-for command+  in-body rd rd-phase ! ;
: scoped-in ( "name ]" -- )   \ scoped[
  ?closed s" scoped" stands-for before+ s" [" stands-for before+
  name-token 2drop here-token before+
  next-token s" ]" lfa-token= 0= s" one name stands here, up to ']'" ?refuse
  here-token before+ ;

\ ---- Commands of Mathlib with an order of their own.
: projections-with ( "tokens ]]" -- )
  the-token 2 - names-heading  level-max closed whole arguments-to drop
  command+ command-done ;
: noted-text ( "comment" -- )   \ #adaptation_note
  heading  s" /--" ahead? if comment-piece command+ then  command-done ;
text-close
base !   \ the BASE this file was loaded with
