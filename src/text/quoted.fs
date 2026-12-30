\ Values of a LeanForth text that are data for a program
\ (docs/design/LEANFORTH_PROGRAMS.md, section 3.3; docs/user/LF_TEXT.md): texts,
\ characters, names, and Lean text with values in it, Mathlib's Q( ) and q( ).
\ Untrusted, as read.fs, whose words these are.
\
\   "a b"  'c'  `a.b  ``a.b     each one token, as Lean writes it
\   nat_lit ( n -- v )          the number itself, without the OfNat of a type
\   StateRefT ( S M -- v )      actions of M that can change a value of type S
\   Q( T )  q( t )  q( t T : )  ( -- v ) an expression as data: from the opening word to )
\       the variables of the program outside are no names; $x takes one of them in
\
\ Example (rows of this file):
\   s" def f := Q( $a 1 = ) end f" 0 command-read drop command-text type
\                              \ prints def f := Q( $a = 1 )
\
\ State: read.fs's record.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./terms.fs

text-open
lf-text-private set-current

\ ---- One token of Lean's. (And ' ' is a character, not a tick.)
: character? ( c-addr u -- flag )
  dup 3 < if 2drop false exit then
  2dup s" '" string-prefix? -rot s" '" text-ends? and ;
: name-as-data? ( c-addr u -- flag )
  2dup s" `" string-prefix? 0= if 2drop false exit then  1 /string
  2dup s" `" string-prefix? if 1 /string then one-name? ;
: as-data? ( c-addr u -- flag )
  {: a u :}  a u character?  a u name-as-data? or ;
: text-value ( c-addr u -- v ) ?open string-token 2drop here-token ;
: data-token ( i*v c-addr u -- j*v true | c-addr u false )
  2dup string-token? if text-value true exit then
  2dup as-data? if 2drop itself true else pipe-token then ;
' data-token is term-token
: blank-ahead? ( -- flag )   \ the tick just read begins ' ': its end is read then
  rest s"  '" string-prefix? if s" '" ahead? else false then ;
: next-name ( "name" -- v )   \ '
  blank-ahead? if the-token drop 2 - 3 token! else ?open next-token ?tickable then
  itself ;
' next-name spelled '

\ (It binds as f 1 does: g ( nat_lit 1 ), but a ^ nat_lit 1.)
: natural ( n -- v )   \ nat_lit
  ?open 1 ?values  dup piece-text decimal-digits? 0=
  s" one number stands before this word" ?refuse
  level-lead closed whole  s" nat_lit" stands-for part+  swap +alone ;
' natural spelled nat_lit

: state-held ( S M -- v )   \ StateRefT S M, a word of Lean's and no name
  ?open 2 ?values {: S M :}
  level-max closed whole s" StateRefT" stands-for part+
  S argument part+  M argument part+ ;
' state-held spelled StateRefT

\ ---- Q( T ), q( t ), and q( t T : ), which Lean writes q(t : T).
bracket: type-quote-signs Q( )
bracket: term-quote-signs q( )
bracket: pattern-quote-signs ~q( )
: quote-begun ( bracket -- ) bracket-opened names-hidden ;
: type-quoted ( -- ) type-quote-signs quote-begun ;
: term-quoted ( -- ) term-quote-signs quote-begun ;
: pattern-quoted ( -- ) pattern-quote-signs quote-begun ;   \ a pattern of Qq
: quote-closed ( v -- v )
  s" one value stands in these brackets" 1 ?at-most 1 ?values
  newest-style bracket-closed ;
' quote-closed at-round type-quote-signs closes
' quote-closed at-round term-quote-signs closes
' quote-closed at-round pattern-quote-signs closes
: round-closed ( i*v -- j*v ) at-round closed-by ;
: typed-quote? ( i*v ":" -- i*v flag )   \ t T : ) inside such brackets
  values 2 =  at-round closer-here 0<> and if s" )" ahead? else false then ;
: ascribed-here ( e T -- v )   \ :
  typed-quote? if
    >r level-max closed whole swap +alone r> typed quote-closed else ascribed then ;
' type-quoted spelled Q(
' term-quoted spelled q(
' pattern-quoted spelled ~q(
' round-closed spelled )
' ascribed-here spelled :
text-close
base !   \ the BASE this file was loaded with
