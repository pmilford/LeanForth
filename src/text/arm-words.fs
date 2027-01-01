\ Alternatives and fields of a Lean file in the words of arms.fs: definitions by cases,
\ fun and match with alternatives, `where` with its fields (docs/user/LF_TEXT.md, "By
\ cases" and "Fields"). Untrusted, as words.fs, whose forms these are.
\
\   arms-out ( matchAlts n -- )   | p q => v, each on a line from column n
\
\ State: the record of words.fs.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./step-words.fs

bridge-open
text-open
lf-text-private set-current

\ ---- Alternatives: matchAlt[ | patterns => value ], with several patterns | between
\ them.
: pattern-groups-out ( groups -- )
  dup children# 0 ?do
    ['] arm say  dup i child-of ['] term-out items-each 2 +loop drop ;
: patterns-out ( groups -- ) dup ['] pattern-groups-out as-pattern  pattern-known ;
\ (Steps begin in the line of the =>, and end below the bar.)
: steps-behind-out ( stx n -- ) wr wr-indent ! lines? term-as ;
: arm-words ( matchAlt n -- )
  {: a n :}  n 2 + wr wr-indent !  a 1 child-of patterns-out  ['] arm-assigned say
  a 3 child-of dup s" byTactic" kind-is? if n steps-behind-out else term-out then
  n wr wr-indent ! ;
: arm-out ( matchAlt n -- )
  lines? if 2dup line-for then  ['] arm-words scoped-out ;
\ (Two and more never stand in one line.)
: arms-out ( matchAlts n -- )
  {: n :}  0 child-of dup children# 1 > if ?another-line then
  dup children# 0 ?do dup i child-of n arm-out loop drop ;
' arms-out is cases-below
: inner-arms-out ( matchAlts -- )   \ up to the word that closes them
  indent {: n :}  n 2 + arms-out  n wr wr-indent !  ['] list-closed closing-say ;

\ ---- fun[ and match[
: fun-arms-out ( stx matchAlts -- ) nip ['] fun-arms say inner-arms-out ;
fun-forms ' fun-arms-out has-words matchAlts
: unnamed-out ( stx -- )   \ of h : x, which has words only without its h
  dup 0 child-of leaves# ?words  1 child-of term-out ;
: match-out ( stx -- )
  1 2 ?both-empty
  ['] match-arms say  dup 3 child-of ['] named-value-out items-each
  5 child-of inner-arms-out ;
term-forms ' match-out has-words match

\ ---- What stands in the place of a declaration's := and value, and behind it: how Lean
\ sees that a function ends, by a measure, with names for the variables, and by steps.
: measure-alone ( null -- xt )   \ [structural]
  leaves# if ['] measured-by-structure else ['] measured then ;
: measure-with ( null -- xt )
  leaves# if ['] measured-with-structure else ['] measured-with then ;
: measure-names-out ( null -- )   \ names =>
  ['] variable-out swap 0 child-of leaves-each  ['] list-closed say ;
: measure-word-out ( terminationBy -- )
  dup 1 child-of  over 2 child-of leaves# if
    measure-with say  2 child-of measure-names-out else measure-alone say drop then ;
: measured-out ( terminationBy n -- )
  2dup line-for  over measure-word-out  2 + wr wr-indent !  3 child-of term-out ;
: measure-out ( null n -- )
  over leaves# 0= if 2drop exit then  swap 0 child-of swap
  over s" terminationBy" kind-is? 0= ?words  measured-out ;
: decreasing-out ( null n -- )
  over leaves# 0= if 2drop exit then  swap 0 child-of swap
  2dup line-for  ['] decreasing say  swap 1 child-of seq-items swap 2 + steps-lines ;
:noname ( stx n -- )
  over 0 child-of over measure-out  swap 1 child-of swap decreasing-out ; is suffix-out

\ ---- where-def f T := v end f, a function behind the value: Lean's `where` has them all.
: where-part-out ( stx i -- )   \ as modifier-out's
  over leaves# if over 0 line-for modifier-out else 2drop then ;
: helper-begun ( letRecDecl -- )   \ [comment] [attributes] f
  dup 0 child-of 0 where-part-out  dup 1 child-of 1 where-part-out
  dup 0 line-for  ['] where-def say  2 child-of let-name 2dup word-out name-had ;
: helper-given ( letRecDecl n -- )   \ its value, and how it ends
  over 2 child-of let-value over fact-value  swap 3 child-of
  dup leaves# 0= if 2drop exit then  over 2 + suffix-out fresh-line ;
: helper-ended ( letRecDecl -- )
  ['] any-ended say  2 child-of let-name 2dup word-out name-had ;
: helper-out ( letRecDecl n -- )
  over helper-begun  over 2 child-of fact-type-out  helper-given ;
: where-def-out ( letRecDecl -- )
  dup indent ['] helper-out scoped-out  helper-ended ;
:noname ( null -- )
  dup leaves# 0= if drop exit then  0 child-of
  dup 2 child-of leaves# ?words  1 child-of ['] where-def-out items-each ; is helpers-out
: equations-out ( stx -- )
  0 child-of dup 0 child-of 2 arms-out  dup 1 child-of 0 suffix-out
  2 child-of helpers-out ;
value-forms ' equations-out has-words declValEqns
\ A field: its name, its variables, its type, and := and its value or alternatives.
: private-value ( stx -- )
  ['] any-assigned say  s" private" word-out  value-behind ;
: field-value-out ( structInstFieldDef n -- )
  over 1 child-of leaves#
  if drop 2 child-of private-value else swap 2 child-of swap fact-value then ;
: field-assigned-out ( stx n -- )
  over s" structInstFieldDef" kind-is? if field-value-out exit then
  over s" structInstFieldEqns" kind-is? 0= ?words
  over 0 child-of leaves# ?words  swap 1 child-of swap 2 + arms-out ;
: type-if-given-out ( null -- )
  dup children# if 0 child-of 1 child-of above-out else drop then ;
: field-parts ( parts n -- )
  over children# 3 <> ?words  over 2 child-of 0 child-of leaves# 1 > ?words
  {: parts n :}  parts 0 child-of fact-binders  parts 1 child-of type-if-given-out
  parts 2 child-of n field-assigned-out ;
: lone-field-out ( stx -- )   \ field a, and in a pattern a := a
  rd rd-patterned @ if field-own-name names-itself-out else drop then ;
: field-words-out ( stx n -- )
  ['] field-begun say  over 0 child-of stx-text ?one-name word-out
  over 1 child-of dup children# if swap field-parts drop else 2drop lone-field-out then ;
: named-field-out ( stx n -- )   \ field a, whose value has its name, or field a := v
  ['] field-words-out scoped-out ;
: where-field-out ( stx n -- ) 2dup line-for named-field-out ;
: where-out ( stx -- )   \ where and fields; the separators between them stay out
  dup 2 child-of leaves# ?words
  dup 0 child-of 0 line-for  ['] fields-begun say
  1 child-of 0 child-of dup children# 0 ?do dup i child-of 2 where-field-out 2 +loop drop
  ;
value-forms ' where-out has-words whereStructInst
text-close
bridge-close
base !   \ the BASE this file was loaded with
