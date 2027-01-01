\ The quotations of a program of a Lean file as words of a LeanForth text, from Lean's
\ trees of them (docs/user/LF_PROGRAMS.md). The way back is quotations.fs. Untrusted, as
\ words.fs, whose forms these are.
\
\ A quotation is written in words where all of it has some, else as a picture, in Lean's
\ order: `[[ tactic| abel ! ]]. When the words of a text are written again (round.fs) it
\ stands as the text has it.
\
\ State: the record of words.fs.

\ (Nor is one in words that Lean would read otherwise: in-pictures, cli/text-out.fs.)

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./term-words.fs

bridge-open
text-open
lf-text-private set-current

\ ---- In Lean's order.
: inside-quote ( from to -- from' to' ) 1- swap 2 + swap ;   \ without `( and )
: picture-ended ( -- ) picture-closer out+ ;
: picture-text ( c-addr u -- )   \ of the Lean file, in `[[ ]]
  {: a u :}  a u  a ww ww-text 2@ drop - a u column-of
  picture-opener lean-within picture-ended ;
: picture-out ( stx -- )
  dup all-said  span-of 2dup comments-in-lean
  inside-quote lean-between lfa-trim picture-text ;
: picture-place? ( place|0 -- flag ) dup if place-raw @ raw-picture = then ;
: picture-again ( stx place -- )
  swap all-said  ['] picture say  s"  " out+
  place-text 2 /string 1- out+  s"  " out+ picture-ended ;

\ ---- In words. A part without words makes a picture of the whole.
: quoted-term-out ( stx -- )   \ `( v ); one of another category, `(doElem| ), has 5 parts
  dup children# 3 <> ?words  ['] term-quote say  1 child-of inner-out ;
: some-steps-out ( seq1 -- )   \ s; t: each in its line
  indent {: n :}  0 child-of n 2 + steps-lines  n fresh-line ;
: quoted-steps-out ( stx -- )   \ `(tactic| steps )
  ['] step-quote say  1 child-of
  dup s" seq1" kind-is? if ['] some-steps-out else ['] one-step then scoped-out ;
: of-steps? ( stx -- flag ) 0 child-of leaf-text s" `(tactic|" lfa-token= ;
: quote-words ( stx -- )
  dup of-steps? if quoted-steps-out else quoted-term-out then
  ['] round-closed closing-say ;
\ Lean keeps the quotation as data, its ↦ and ; too, and the words give => and lines; but
\ between the steps of `(tactic| s; t) they give the ; . (A text written again has these.)
: other-signs-in? ( stx -- flag )
  dup node? if own-signs? else drop false then ;
: other-signs-within? ( stx -- flag )   \ of a term, or between steps
  dup s" seq1" kind-is?
  if 0 child-of ['] other-signs-in? any-child? else other-signs-in? then ;
: ?as-the-words ( stx -- )
  ww ww-again @ if drop exit then  ww ww-pictures @ ?words
  1 child-of other-signs-within? ?words ;
: all-in-words ( stx -- )
  dup ?as-the-words
  [: ['] quote-words as-quoted ;] true ww ww-no-lean cell-with ;
: holds-quote? ( stx -- flag ) recursive
  dup syntax-quote? if drop true else ['] holds-quote? any-child? then ;
: syntax-quote-out ( stx -- )
  ww ww-again @ if dup whole-place dup picture-place? if picture-again exit then drop then
  ['] all-in-words ['] picture-out in-words-or ;
term-forms ' syntax-quote-out has-words quot
term-forms ' syntax-quote-out has-words quotSeq
term-forms ' syntax-quote-out has-words dynamicQuot
\ $es,* in a row.
: row-taken-out ( stx -- ) dup all-said  stx-text 2dup taken-in? 0= ?words  word-out ;
term-forms ' row-taken-out has-words antiquot_suffix_splice
text-close
bridge-close
base !   \ the BASE this file was loaded with
