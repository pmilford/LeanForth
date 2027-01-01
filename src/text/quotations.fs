\ Quotations of a LeanForth text: pieces of Lean's syntax as values of a program
\ (docs/design/LEANFORTH_TEXTS_9.md, section 2; docs/user/LF_PROGRAMS.md). Untrusted, as
\ read.fs, whose words these are.
\
\   picture ( "text ]]" -- v )   `[[ tactic| abel ! ]] : Lean's `(tactic| abel !), which
\       stands in Lean's order: a Lean text, as lean[ ]lean
\   term-quote ( -- )   `( v ) : a term in words, up to its )
\   step-quote ( -- )   `(tactic| step ) : steps in words, up to their )
\ A name outside of a quotation is no name in it. As a pattern it binds what stands
\ behind each $: x and ys of `[[ tactic| foo $x:term $[$ys],* ]].
\
\ Example (rows of this file):
\   s" def f := `[[ tactic| abel ! ]] end f" 0 command-read drop
\   command-text type        \ prints def f := `(tactic| abel !)
\
\ State: read.fs's record; how many pictures the command has is its rd-pictures.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./quoted.fs
require ./steps.fs

text-open
lf-text-private set-current

\ ---- A picture. One with a program in it, $(f x), is counted with the Lean texts.
: picture-opener ( -- c-addr u ) s" `[[" ;
: picture-closer ( -- c-addr u ) s" ]]" ;
\ Behind $( : one name and its ) are no program.
: named-only? ( c-addr u -- flag )
  2dup name? 0= if 2drop false exit then
  2dup name-size /string s" )" string-prefix? ;
: program-in? ( c-addr u -- flag )
  begin s" $(" search while
    2 /string 2dup named-only? 0= if 2drop true exit then repeat 2drop false ;
: picture-counted ( c-addr u -- )
  program-in? if lean-counted else 1 rd rd-pictures +! then ;
: picture ( "text ]]" -- v )
  ?open  picture-closer lean-to  dup piece-text 2dup picture-counted
  picture-copy  rot piece-place picture-token ;
' picture spelled `[[

\ ---- In words.
bracket: syntax-signs `( )
: term-quote ( -- ) syntax-signs quote-begun ;
' term-quote spelled `(
' quote-closed at-round syntax-signs closes
: step-quote ( -- )
  ?open level-max closed whole here-token part+
  0 quoted-steps-signs block-opened names-hidden ;
' step-quote spelled `(tactic|
: step-quote-ended ( -- v ) steps-done s" )" stands-for part+ ;
' step-quote-ended at-round quoted-steps-signs closes
text-close
base !   \ the BASE this file was loaded with
