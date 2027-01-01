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
\ (The ( e ) of $(e) has a name that nobody declares, and is known by standing here.)
: ?in-antiquote ( stx -- stx )
  dup node? 0= ?words  dup 1 ctor-get s" antiquotNestedExpr" name-is? 0= ?words
  dup node-said ;
: taken-in-out ( stx -- )   \ $h or $(e)
  dup stx-text 2dup taken-in? if word-out drop exit then  2drop
  dup children# 4 <> ?words  2 child-of ?in-antiquote
  1 child-of operand-out  ['] taken-in sign-say ;
term-forms ' taken-in-out has-words antiquot

\ ---- { s with a := 1, b, .. }
: line-of-struct ( stx -- ) lines? if indent 2 + line-for else drop then ;
: struct-field-out ( stx -- )
  indent {: f n :}  f line-of-struct  f n 2 + named-field-out  n wr wr-indent ! ;
: rest-out ( optEllipsis -- )   \ ..
  dup leaves# 0= if drop exit then
  indent swap dup line-of-struct  ['] leaf-out swap leaves-each  wr wr-indent ! ;
: sources-out ( null -- )   \ of s with
  dup children# if 0 child-of ['] inner-out items-each else drop then ;
: struct-out ( stx -- )
  dup 4 child-of leaves# ?words
  ['] struct-begun say  dup 1 child-of sources-out
  dup 2 child-of 0 child-of ['] struct-field-out items-each  3 child-of rest-out
  ['] list-closed closing-say ;
term-forms ' struct-out has-words structInst

\ ---- e |>.f, and e |>.f[ a b ]
: pipe-out ( stx -- )
  dup 3 child-of leaves# ?words
  dup 0 child-of operand-out  s" |>." word-out  dup 2 child-of stx-text out+
  4 child-of dup children# 0= if drop exit then
  s" [" out+  ['] inner-out children-each  ['] list-closed closing-say ;
term-forms ' pipe-out has-words pipeProj

: named-pattern-out ( stx -- )   \ x@p; one with a name for its proof has no word
  dup 2 child-of leaves# ?words  dup 0 child-of operand-out  3 child-of operand-out
  ['] named-pattern sign-say ;
term-forms ' named-pattern-out has-words namedPattern

\ ---- Data for a program: "a b", 'c', `a.b, nat_lit 1, Q(T), q(t : T).
: string-out ( stx -- )   \ (r"a" is no token of the text)
  stx-text 2dup string-token? 0= ?words  word-out ;
term-forms ' string-out has-words str
: data-out ( stx -- ) stx-text 2dup as-data? 0= ?words  word-out ;
term-forms ' data-out has-words char
term-forms ' data-out has-words quotedName
term-forms ' data-out has-words doubleQuotedName
: state-out ( stx -- )   \ StateRefT S M; one with `$` before M has no word
  dup 2 child-of s" macroDollarArg" kind-is? ?words
  dup 1 child-of operand-out  2 child-of operand-out  ['] state-held sign-say ;
term-forms ' state-out has-words stateRefT
: natural-out ( stx -- ) 1 child-of operand-out  ['] natural sign-say ;
term-forms ' natural-out has-words rawNatLit
: quote-type-out ( null -- )   \ of `: T`
  dup children# if 0 child-of 1 child-of inner-out ['] ascribed-here say else drop then ;
: quoted-out ( stx -- )
  1 child-of dup inner-out s" typeAscription" kind-is? if ['] kept-apart say then ;
: quote-parts ( stx -- )
  dup quoted-out  2 child-of quote-type-out  ['] round-closed closing-say ;
: as-quoted ( stx xt -- )   \ the variables outside are no names in it, nor a pattern's
  [: locals# rd rd-hidden cell-with ;] false rd rd-patterned cell-with ;
: quote-out ( stx -- )
  dup 0 child-of leaf-out  ['] quote-parts as-quoted ;
term-forms ' quote-out has-words termQ(__)
term-forms ' quote-out has-words termQ(__)_1
: pattern-quote-out ( stx -- )   \ ~q( t )
  dup 0 child-of leaf-out
  [: quoted-out  ['] round-closed closing-say ;] as-quoted ;
term-forms ' pattern-quote-out has-words matcher
: other-patterns-out ( patterns -- )   \ p | q
  dup children# 0 ?do i if s" |" word-out then dup i child-of term-out 2 +loop drop ;
: matching-out ( stx -- )   \ e matches[ p | q ]
  dup 0 child-of operand-out  ['] matching say
  2 child-of ['] other-patterns-out as-pattern  ['] list-closed say ;
term-forms ' matching-out has-words term_Matches_|
text-close
bridge-close
base !   \ the BASE this file was loaded with
