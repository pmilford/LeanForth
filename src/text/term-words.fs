\ Terms of a Lean file that name something for what is behind them, and structures by
\ their fields, in the words of terms.fs and arms.fs: if:, let:, have:, show, struct[
\ (docs/user/LF_TEXT.md). Untrusted, as words.fs, whose forms these are.
\
\ State: the record of words.fs.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./structure-words.fs

bridge-open
text-open
lf-text-private set-current

\ ---- if h : p then a else b; the parts are the kind's own.
: if-words ( stx -- )
  {: f :}  f 3 child-of above-out  ['] if-begun say  f 1 child-of untyped-each
  f 5 child-of inner-out  f 7 child-of inner-out  ['] if-ended closing-say ;
: if-out ( stx -- ) ['] if-words scoped-out ;
term-forms ' if-out has-words termDepIfThenElse

\ ---- let x : T := e; body, and have.
: let-words ( stx -- )
  dup 1 child-of leaves# ?words
  dup 2 child-of over head-text ['] word-out let-opened  4 child-of operand-out
  ['] let-ended closing-say ;
: let-term-out ( stx -- ) ['] let-words scoped-out ;
term-forms ' let-term-out has-words let
term-forms ' let-term-out has-words have
term-forms ' let-term-out has-words letI
term-forms ' let-term-out has-words haveI

\ ---- show T from e, show T by ...
: show-out ( stx -- )
  dup 2 child-of ['] operand-out from-or-by-out
  1 child-of operand-out  ['] shown sign-say ;
term-forms ' show-out has-words show

: inferred-out ( stx -- )   \ inferInstanceAs <| T, or (T)
  dup children# 1- child-of operand-out  ['] inferred sign-say ;
term-forms ' inferred-out has-words inferInstanceAs
: dsimped-out ( stx -- )   \ dsimp% e, without settings
  dup last-part-of 2dup leaves# 1+ swap leaves# <> ?words
  nip operand-out  ['] dsimped sign-say ;
term-forms ' dsimped-out has-words dsimpPercent
: taken-in-out ( stx -- )   \ $h or $(e)
  dup stx-text 2dup taken-in? if word-out drop exit then  2drop
  dup children# 4 <> ?words  2 child-of dup children# 3 <> ?words
  1 child-of operand-out  ['] taken-in sign-say ;
term-forms ' taken-in-out has-words antiquot

\ ---- { s with a := 1, b }
: struct-field-out ( stx -- )
  indent locals# {: f n names :}  lines? if f n 2 + line-for then
  ['] field-begun say  f 0 child-of stx-text ?one-name word-out
  f 1 child-of dup children# if n 2 + field-parts else drop then
  n wr wr-indent !  names names-back ;
: struct-out ( stx -- )
  dup 3 child-of leaves# over 4 child-of leaves# or ?words
  ['] struct-begun say
  dup 1 child-of dup children# if 0 child-of ['] inner-out items-each else drop then
  2 child-of 0 child-of ['] struct-field-out items-each  ['] list-closed closing-say ;
term-forms ' struct-out has-words structInst

\ ---- e |>.f, and e |>.f[ a b ]
: pipe-out ( stx -- )
  dup 3 child-of leaves# ?words
  dup 0 child-of operand-out  s" |>." word-out  dup 2 child-of stx-text out+
  4 child-of dup children# 0= if drop exit then
  s" [" out+  ['] inner-out children-each  ['] list-closed closing-say ;
term-forms ' pipe-out has-words pipeProj
text-close
bridge-close
base !   \ the BASE this file was loaded with
