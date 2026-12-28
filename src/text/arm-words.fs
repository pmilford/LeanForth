\ Alternatives and fields of a Lean file in the words of arms.fs: definitions by cases, fun
\ and match with alternatives, `where` with its fields (docs/user/LF_TEXT.md, "By cases" and
\ "Fields"). Untrusted, as words.fs, whose forms these are.
\
\   arms-out ( matchAlts n -- )   | p q => v, each on a line from column n
\
\ State: the record of words.fs.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./step-words.fs

bridge-open
text-open
lf-text-private set-current

\ ---- Alternatives: matchAlt[ | patterns => value ], some patterns behind each other with |.
: patterns-out ( groups -- )
  dup children# 0 ?do
    ['] arm say  dup i child-of ['] term-out items-each 2 +loop drop ;
\ (Steps begin in the line of the =>, and end below the bar.)
: steps-behind-out ( stx n -- ) wr wr-indent ! lines? term-as ;
: arm-words ( matchAlt n -- )
  {: a n :}  n 2 + wr wr-indent !  a 1 child-of patterns-out  ['] arm-assigned say
  a 3 child-of dup s" byTactic" kind-is? if n steps-behind-out else term-out then
  n wr wr-indent ! ;
: arm-out ( matchAlt n -- )   \ the names of its patterns end with it
  lines? if 2dup line-for then  locals# >r arm-words r> rd rd-locals slab-cut ;
\ (Two and more never stand in one line.)
: arms-out ( matchAlts n -- )
  {: n :}  0 child-of dup children# 1 > if ?another-line then  dup children# 0 ?do dup i child-of n arm-out loop drop ;
' arms-out is cases-below
: inner-arms-out ( matchAlts -- )   \ up to the word that closes them
  indent {: n :}  n 2 + arms-out  n wr wr-indent !  ['] list-closed closing-say ;

\ ---- fun[ and match[
: fun-arms-out ( stx matchAlts -- ) nip ['] fun-arms say inner-arms-out ;
fun-forms ' fun-arms-out has-words matchAlts
: matched-out ( matchDiscr -- )   \ (match h : x has no words yet)
  dup 0 child-of leaves# ?words  1 child-of term-out ;
: match-out ( stx -- )
  dup 1 child-of leaves# over 2 child-of leaves# or ?words
  ['] match-arms say  dup 3 child-of ['] matched-out items-each  5 child-of inner-arms-out ;
term-forms ' match-out has-words match

\ ---- What stands in the place of a declaration's := and value.
: equations-out ( stx -- )
  0 child-of dup 1 child-of leaves# over 2 child-of leaves# or ?words
  0 child-of 2 arms-out ;
value-forms ' equations-out has-words declValEqns
\ A field: its name, its variables, its type, and := and its value or alternatives.
: field-assigned-out ( stx n -- )
  over s" structInstFieldDef" kind-is? if
    over 1 child-of leaves# ?words  swap 2 child-of swap fact-value exit then
  over s" structInstFieldEqns" kind-is? 0= ?words
  over 0 child-of leaves# ?words  swap 1 child-of swap 2 + arms-out ;
: field-type ( null -- ) dup children# if 0 child-of 1 child-of above-out else drop then ;
: field-parts ( parts n -- )
  over children# 3 <> ?words  over 2 child-of 0 child-of leaves# 1 > ?words
  {: parts n :}  parts 0 child-of fact-binders  parts 1 child-of field-type
  parts 2 child-of n field-assigned-out ;
: where-field-out ( stx n -- )
  2dup line-for  locals# {: f n names :}  ['] field-begun say
  f 0 child-of stx-text ?one-name word-out  f 1 child-of n field-parts
  names rd rd-locals slab-cut ;
: where-out ( stx -- )   \ where and fields; the separators between them stay out
  dup 2 child-of leaves# ?words
  dup 0 child-of 0 line-for  ['] fields-begun say
  1 child-of 0 child-of dup children# 0 ?do dup i child-of 2 where-field-out 2 +loop drop ;
value-forms ' where-out has-words whereStructInst
text-close
bridge-close
base !   \ the BASE this file was loaded with
