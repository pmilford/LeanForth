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
: part? ( stx -- flag ) dup operand? swap absent? 0= and ;
: parts# ( stx -- n ) 0 swap 2 ctor-get [: part? if 1+ then ;] array-each ;
: part-at ( stx k -- stx' )
  {: stx k :}  stx children# 0 do  stx i child-of dup part? if
    k 0= if unloop exit then  k 1- to k then  drop loop  0 ;
\ (Lean is asked again for the word: the terms before it ask for their own.)
: described? ( stx -- flag ) kind-text levels-of dup if nip then ;
:noname ( stx -- flag )
  dup ['] variable-part? any-child? 0= if drop false exit then
  dup described? 0= if drop false exit then
  binds? if parts# levels# = else drop false then ; is binding-form?
: bound-word ( stx -- c-addr u )
  dup kind-text row-of ?dup if nip name-entry-name exit then
  described? 0= ?words  binding-word  2dup name-like? ?words ;
: others-out ( stx body -- )
  {: stx body :}  stx parts# 0 ?do  stx i part-at
    dup variable-part? i body = or if drop else operand-out then loop ;
\ ((i : a) (j : b) has not the two parts of one variable: Lean's text.)
: one-variable-out ( part -- ) 0 child-of ext-binder-out ;
: variable-behind ( stx -- )
  2 ctor-get [: dup variable-part? if one-variable-out else drop then ;] array-each ;
: bound-words ( stx -- )
  dup described? 0= ?words  body-place {: stx body :}
  stx body others-out  stx variable-behind  stx body part-at inner-out
  stx bound-word closing-word-out ;
:noname ( stx -- ) ['] bound-words scoped-out ; is bound-out
text-close
bridge-close
base !   \ the BASE this file was loaded with
