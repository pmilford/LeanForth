\ The notations of a Lean file that bind a variable, ⨆ i ∈ s, f i, in the words of
\ binding.fs: the other operands, the variable, the body, and the word (docs/user/
\ LF_TEXT.md). Untrusted, as words.fs, whose forms these are.
\
\   binding-form? ( stx -- flag )   bound-out ( stx -- )   both deferred in words.fs
\
\ State: the record of words.fs, and what `levels-of` leaves in read.fs's.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./block-words.fs

bridge-open
text-open
lf-text-private set-current
name-table: variable-parts
variable-parts these-names extBinders bigOpBinders
: variable-part? ( stx -- flag ) variable-parts kind-value 0<> ;
: absent? ( stx -- flag ) dup list? if children# 0= else drop false then ;
\ with p, of ∑ x ∈ s with p, f x: no part, but told behind the variable.
: with-part? ( stx -- flag )
  dup list? if 0 child-of s" BigOpWith" kind-is? else drop false then ;
: part? ( stx -- flag )
  dup operand? over absent? 0= and swap with-part? 0= and ;
: parts# ( stx -- n ) 0 swap 2 ctor-get [: part? if 1+ then ;] array-each ;
: part-at ( stx k -- stx' )   \ k: below parts#
  {: stx k :}  -1 begin 1+  stx over child-of part? if k 1- to k then  k 0< until
  stx swap child-of ;
\ (Lean is asked again for the word: the terms before it ask for their own.)
: described? ( stx -- flag ) kind-text levels-of dup if nip then ;
:noname ( stx -- flag )
  dup ['] variable-part? any-child? 0= if drop false exit then
  dup described? 0= if drop false exit then
  binds? if parts# levels# = else drop false then ; is binding-form?
\ (name-like? can ask Lean for other notations, and the word is lost with that.)
: described-word ( stx -- c-addr u )
  dup described? 0= ?words  binding-word name-like? ?words
  described? drop binding-word ;
: bound-word ( stx -- c-addr u )
  dup dup kind-text row-of ?dup if nip name-entry-name else described-word then
  ?own-word ;
: others-out ( stx body -- )
  {: stx body :}  stx parts# 0 ?do  stx i part-at
    dup variable-part? i body = or if drop else operand-out then loop ;
\ (i : a) (j : b): from the second on, each with the word that joins it to those before.
: one-of-group-out ( k group -- )
  1 child-of ext-binder-out  if s" together" word-out then ;
: groups-out ( collection -- )
  0 child-of dup children# 0 ?do
    i over i child-of one-of-group-out loop drop ;
: one-variable-out ( part -- )
  0 child-of dup collection? if groups-out else ext-binder-out then ;
: condition-out ( null -- )
  0 child-of dup 1 child-of leaves# ?words  2 child-of above-out  ['] narrowed say ;
: behind-part ( stx -- )
  dup variable-part? if one-variable-out exit then
  dup with-part? if condition-out else drop then ;
: variable-behind ( stx -- ) 2 ctor-get ['] behind-part array-each ;
: bound-words ( stx -- )
  dup node-said
  dup described? 0= ?words  body-place {: stx body :}
  stx body others-out  stx variable-behind  stx body part-at inner-out
  stx bound-word closing-word-out ;
:noname ( stx -- ) ['] bound-words scoped-out ; is bound-out
text-close
bridge-close
base !   \ the BASE this file was loaded with
