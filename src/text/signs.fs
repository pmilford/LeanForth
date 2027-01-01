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
\   tokens-given ( "tokens ]]" -- )   initialize_simps_projections[[ NAME ( ... ) ]]
\   syntax-begun ( "pattern end syntax" -- )   syntax "foo " ident : tactic end syntax
\   general-command ( "tokens ]]" c-addr u -- true | c-addr u false )   true: it was a
\       command that has no word of its own, register_simp_attr[[ foo ]]
\   terms-given ( "tokens ]]" -- )   grind_pattern[[ f => p, q ]], whose terms are Lean's
\   value-given ( "name := v" -- )   to_dual_for f := v end to_dual_for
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
\ A sign alone in its quotes that is a name otherwise.
: inside-quotes ( c-addr u -- c-addr' u' ) 1- 1 /string lfa-trim ;
: ?sign-noted ( c-addr u -- )
  inside-quotes 2dup one-name? if swap offset tuck + sign-noted else 2drop then ;
\ x and y:100 are operands; what stands in parentheses is none: (scoped f => f). Of the
\ words of `macro` and `elab` x:term is one, and no ppSpace.
: before-colon ( c-addr u n -- c-addr u' )   \ n: the length where there is no colon
  >r 2dup [char] : before-char nip  tuck = if drop r> else rdrop then ;
: name-local ( c-addr u -- ) 2dup one-name? if local+ else 2drop then ;
: ?operand ( c-addr u -- ) dup before-colon name-local ;
: ?argument-name ( c-addr u -- ) 0 before-colon name-local ;
: depth-here ( c-addr u -- n )   \ 1 at a (, -1 at a )
  2dup s" (" string-prefix? if 2drop 1 else s" )" string-prefix? then ;
: depth-of ( c-addr u -- n )   \ how many more ( than ) a token has
  0 {: n :}  begin dup while 2dup depth-here n + to n  1 /string repeat 2drop n ;
: outer-part ( n xt part -- n' )
  dup piece-text string-token? if 2drop exit then
  piece-text rot >r  2 pick 0= if 2dup r@ execute then  rdrop depth-of + ;
\ xt ( c-addr u -- ) on each token of a pattern outside of parentheses.
: operands-bound ( p xt -- )
  dup 1+ swap ?do  0 swap first-part begin dup while
    tuck i swap outer-part  swap next-part repeat 2drop loop ;
\ A quote begins a token of its own, wherever it stands: (" at " x)? is ( " at " x)? .
: up-to-quote ( c-addr u -- c-addr u' ) [char] " before-char 2dup token! ;
: pattern-token ( n c-addr u -- n' )
  2dup string-token? if string-token ?sign-noted else up-to-quote depth-of + then ;
\ The word that ends it stands outside of all its parentheses, n of which are open.
: pattern-ends? ( n c-addr u end-addr end-u -- flag ) lfa-token= swap 0= and ;
: ?pattern-goes-on ( u end-addr end-u -- )   \ u: the token's length, 0 behind the last
  rot if 2drop exit then  s" no '" why+ why+ s" ' ends this pattern" refuse ;
: more-pattern? ( n "token" end-addr end-u -- n c-addr u flag )   \ false: its end
  {: n e v :}  next-token  dup e v ?pattern-goes-on
  {: a u :}  n a u  n a u e v pattern-ends? 0= ;
: pattern-to ( "pattern end" end-addr end-u -- p )
  level-max closed whole {: e v p :}
  0 begin e v more-pattern? while pattern-token  p here-token part+ drop repeat
  2drop drop p ;
: pattern-taken ( "pattern :=" -- p ) s" :=" pattern-to ;

: pattern-opened ( "pattern :=" -- p )
  act+ heading the-token own-name!  pattern-taken
  dup first-part 0= s" a pattern stands before ':='" ?refuse ;
: value-awaited ( p -- )
  command+  s" =>" stands-for command+  in-body rd rd-phase ! ;
: sign-begun ( "pattern :=" -- )
  pattern-opened dup ['] ?operand operands-bound  value-awaited ;
: scoped-in ( "name ]" -- )   \ scoped[
  ?closed s" scoped" stands-for before+ s" [" stands-for before+
  name-token 2drop here-token before+
  next-token s" ]" lfa-token= 0= s" one name stands here, up to ']'" ?refuse
  here-token before+ ;

\ syntax "foo " ident : tactic end syntax: the pattern is all of it.
: syntax-begun ( "pattern end syntax" -- )
  act+ heading the-token own-name!  s" end" pattern-to
  dup first-part 0= s" a pattern stands before 'end'" ?refuse  command+ name-ended ;

\ ---- Commands of Lean and of Mathlib whose words stand in Lean's order.
: tokens-given ( "tokens ]]" -- )
  the-token 2 - names-heading  level-max closed whole arguments-to drop
  command+ command-done ;
\ theorem[[ .. ]] would be a second way to say what has words, and one that is asked less.
: with-own-words? ( c-addr u -- flag )   \ of COMMAND[[ : a word of its own, or COMMAND[
  2dup 1- openers name-table-find 0<>  if 2drop true else 2 - spelling 0<> then ;
: ?no-own-form ( c-addr u -- )
  with-own-words? s" this command has words of its own" ?refuse ;
:noname ( "tokens ]]" c-addr u -- true | c-addr u false )   \ any other command
  dup 3 < if false exit then
  2dup s" [[" text-ends? dup if
    drop ?no-own-form act+ tokens-given true then ; is general-command
: terms-given ( "tokens ]]" -- ) lean-counted tokens-given ;
: value-given ( "name := v" -- )
  heading the-token own-name!  name-token 2drop here-token command+
  s" :=" ahead? 0= s" ':=' and a value stand behind this name" ?refuse
  here-token command+  in-body rd rd-phase ! ;
: noted-text ( "comment" -- )   \ #adaptation_note
  heading  s" /--" ahead? if comment-piece command+ then  command-done ;
text-close
base !   \ the BASE this file was loaded with
