\ Texts with values in them: x s!"{_}_def" is Lean's s!"{x}_def"
\ (docs/design/LEANFORTH_PROGRAMS.md, section 3.3; docs/user/LF_PROGRAMS.md).
\ Untrusted, as read.fs, whose words these are.
\
\ Each hole {_} takes one of the values before the text, in the order of the holes, as
\ printf does. \{ is a brace; another { is refused, for Lean would read a value there. In
\ a plain text "{_}" nothing is a hole.
\
\   holed ( v1 .. vn c-addr u -- p )   the text, in its quotes, with its values
\   s!".." m!".." f!".."               each one token, a value
\   throwError ".." and such ( v1 .. vn "text" -- v )   and throwError_ ( m -- v ), for a
\       message that is a value; do-trace[ c ] ".."  an action
\
\ Example (rows of this file):
\   s\" def f := x s!\"{_}_def\" end f" 0 command-read drop command-text type
\                              \ prints def f := s! "{ x }_def"
\
\ State: read.fs's record.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./quoted.fs
require ./actions.fs

text-open
lf-text-private set-current

\ ---- The text in pieces: each up to the { of a hole, the next one from its } on.
: to-brace ( c-addr u -- c-addr' u' )   \ or to the end; \{ is none
  begin dup 0= >r 2dup s" {" string-prefix? r> or 0= while past-escape repeat ;
: hole? ( c-addr u -- flag )
  dup 0= if 2drop false exit then  s" {_}" string-prefix? dup 0=
  s" a value has the place {_} in such a text, and the sign { is written \{" ?refuse ;
: holes ( c-addr u -- n )
  0 {: n :}  begin to-brace 2dup hole? while 3 /string  n 1+ to n repeat 2drop n ;
: cut-at-hole ( c-addr u -- c-addr' u' c-addr n )   \ the rest, and the piece before it
  over >r to-brace  over 1+ r@ - >r  2 /string  r> r> swap ;
: piece-of-text ( p c-addr u -- p' )
  here-place token  over first-part if glued then  part+ ;
: hole+ ( v1 .. vn c-addr u p k -- v1 .. vn c-addr' u' p' )   \ k: how deep the value is
  {: a u p k :}  k pick  a u cut-at-hole {: v b w c n :}
  b w  p c n piece-of-text  v alone part+ ;
\ (Lean's sign s! and the text are two tokens without a blank between them.)
: holed ( v1 .. vn c-addr u -- p )
  2dup holes {: a u n :}  n ?values  a u level-max closed whole
  n 0 ?do n 1- i - hole+ loop  {: c w p :}  n ndrop  p c w piece-of-text ;

\ ---- s!"..", m!"..", f!"..".
name-table: text-signs   text-signs these-names s! m! f!
: signed-text? ( c-addr u -- flag )
  dup 3 < if 2drop false exit then
  2dup 2 /string string-token? if drop 2 text-signs name-table-find 0<>
  else 2drop false then ;
: signed-text ( v1 .. vn c-addr u -- v )
  ?open {: a u :}  a u 2 /string string-token holed  dup first-part glued drop
  a 2 here-place token wrapped swap part+ ;
:noname ( i*v c-addr u -- j*v true | c-addr u false )
  2dup signed-text? if signed-text true else data-token then ; is term-token

\ ---- Words that read a text, or take a message from the stack.
: text-behind ( v1 .. vn "text" -- v1 .. vn c-addr u )
  next-token 2dup string-token? 0=
  s" a text in quotes stands behind this word" ?refuse  string-token ;
: thrown ( v1 .. vn c-addr u "text" -- v )   \ throwError ".."
  {: a u :}  ?open text-behind holed  a u open-headed swap part+ ;
\ (A plain text would be read as one with holes.)
: +message ( p m -- p )
  dup piece-text string-token? if parenthesized part+ else +alone then ;
: thrown-value ( m c-addr u -- v )   \ throwError_
  2>r ?open 1 ?values  2r> open-headed swap +message ;
: thrown-at ( r v1 .. vn "text" -- v )   \ throwErrorAt ".."
  ?open text-behind holed  2 ?values
  s" throwErrorAt" open-headed rot argument part+ swap part+ ;
: thrown-value-at ( r m -- v )   \ throwErrorAt_
  ?open 2 ?values  s" throwErrorAt" open-headed rot argument part+ swap +message ;
: panicking ( "text" -- v )   \ panic! "..", a plain text
  ?open text-behind 2drop here-token  s" panic!" open-headed swap part+ ;
: trace-head ( "name ]" -- p )   \ trace[ c ]
  s" trace[" stands-for wrapped a-name
  next-token list-end? 0= s" one name stands in these brackets" ?refuse  s" ]" +sign ;
: traced ( v1 .. vn "name ] text" -- )   \ do-trace[ c ] ".."
  ?acts trace-head {: p :}  text-behind holed
  p swap part+ step+ ;
: traced-value ( m "name ]" -- )   \ do-trace_[ c ]
  ?act-value trace-head swap +message step+ ;
: debugged ( v1 .. vn "text" -- )   \ do-dbg_trace ".."
  ?acts text-behind holed  s" dbg_trace" stands-for wrapped swap part+ step+ ;
: debugged-value ( m -- )   \ do-dbg_trace_
  ?act-value s" dbg_trace" stands-for wrapped swap +message step+ ;

step-row thrown throwError throwError     step-row thrown-value throwError throwError_
' thrown-at spelled throwErrorAt          ' thrown-value-at spelled throwErrorAt_
' panicking spelled panic!                step-row thrown-value panic! panic!_
' debugged spelled do-dbg_trace           ' debugged-value spelled do-dbg_trace_
' traced spelled do-trace[                ' traced-value spelled do-trace_[
text-close
base !   \ the BASE this file was loaded with
