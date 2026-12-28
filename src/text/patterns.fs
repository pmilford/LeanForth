\ Patterns of a LeanForth text: x, _, -, rfl, << a b >>, a | b (docs/user/LF_TEXT.md).
\ Untrusted, as read.fs, whose words these are.
\
\   one-pattern ( c-addr u -- p c-addr' u' )   the pattern that this token begins, and the
\       token behind it; the names in it can be used from there on
\   just-pattern patterns-to ( ... "patterns ]" -- p )   one, or some behind a piece
\   untyped untyped-all ( "pattern" -- )   var: x, var:[ x << a b >> ]
\
\ Example:
\   s" def f := var: << a b >> a fun end f" 0 command-read drop command-text type
\                              \ prints def f := fun ⟨ a , b ⟩ => a
\
\ State: read.fs's record.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./open.fs

text-open
lf-text-private set-current
\ ---- Patterns: x, _, -, rfl, << a b >>, a | b; a bar binds before a blank does.
defer pattern ( c-addr u -- p )
: no-name? ( c-addr u -- flag )
  2dup s" -" lfa-token= >r 2dup s" rfl" lfa-token= >r anonymous? 2r> or or ;
: pattern-name ( c-addr u -- p )
  2dup no-name? 0= if 2dup ?name 2dup local+ then 2drop here-token ;
: bars ( p "text" -- p c-addr u )   \ and the token behind them
  begin next-token 2dup s" |" lfa-token= while
    2drop here-token part+ next-token pattern part+ 0 over piece piece-level !
  repeat ;
: one-pattern ( c-addr u -- p c-addr' u' ) pattern wrapped bars ;
: tuple-end? ( c-addr u -- flag ) 2dup s" >>" lfa-token= >r s" ⟩" lfa-token= r> or ;
: tuple-pattern ( "patterns >>" -- p )
  s" ⟨" stands-for wrapped 0 {: p n :}  next-token
  begin 2dup tuple-end? 0= while
    n if p comma part+ to p then  one-pattern rot p swap part+ to p  n 1+ to n
  repeat 2drop  p s" ⟩" stands-for part+ ;
: tuple-begins? ( c-addr u -- flag )
  2dup s" <<" lfa-token= >r s" ⟨" lfa-token= r> or ;
:noname ( c-addr u -- p )
  2dup tuple-begins? if 2drop tuple-pattern else pattern-name then ; is pattern
: list-end? ( c-addr u -- flag ) s" ]" lfa-token= ;
: patterns-to ( p "patterns ]" -- p )
  next-token begin 2dup list-end? 0= while
    one-pattern 2>r level-max level-max placed part+ 2r> repeat 2drop ;

\ ---- Variables without a type. The parts of a pair can have the names: var: << a b >>.
: names-or-pattern ( p c-addr u -- p )
  2dup tuple-begins? if 2drop tuple-pattern part+ exit then  2dup ?name name+ ;
: one-untyped ( p "x" -- p ) next-token names-or-pattern ;
: untyped-to ( p "names ]" -- p )
  0 {: n :}  begin next-token 2dup list-end? 0= while names-or-pattern n 1+ to n repeat
  2drop  n 0= s" a name must stand between the brackets" ?refuse ;
: untyped ( "x" -- ) ['] one-untyped bare-opened ;
: untyped-all ( "names ]" -- ) ['] untyped-to bare-opened ;
\ The name of have and let: a pair can have its place, _ stands for none, and '_ for
\ Lean's own _, which is a name that nothing can say.
: blank-name$ ( -- c-addr u ) s" '_" ;
: name-pair-or-none ( p "x" -- p )
  next-token 2dup anonymous? if 2drop exit then
  2dup blank-name$ lfa-token= if 2drop s" _" stands-for part+ else names-or-pattern then ;
text-close
base !   \ the BASE this file was loaded with
