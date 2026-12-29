\ Structures and classes of a Lean file in the words of structure.fs (docs/user/
\ LF_TEXT.md, "Structures"). Untrusted, as words.fs, whose forms these are. Fields in
\ parentheses or brackets have no words yet: such a command is Lean text.
\
\ State: the record of words.fs.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./bound-words.fs

bridge-open
text-open
lf-text-private set-current
: child-text ( stx i -- c-addr u ) child-of leaf-text ;
\ ---- extends[ P Q ], and the type that Lean allows behind it.
: parents-out ( null -- )
  dup children# 0= if drop exit then
  0 child-of dup 2 line-for  ['] parents-begun say
  dup 1 child-of ['] unnamed-out items-each  ['] list-closed say
  2 child-of field-type ;

\ ---- One field: the comment before it, its name, variables, type, and what it has when
\ none is given.
: comment-line-out ( stx -- ) 2 fresh-line stx-text out+ 2 fresh-line ;
: field-modifier-out ( stx i -- )   \ the attributes, or a word: a line of its own
  over leaves# if modifier-out 2 fresh-line else 2drop then ;
: field-modifiers-out ( declModifiers -- )
  dup 0 child-of dup children# if comment-line-out else drop then
  dup children# 1 ?do dup i child-of i field-modifier-out loop drop ;
: default-out ( binder -- )   \ := v, or := by steps
  dup s" binderTactic" kind-is? if
    dup own-signs? if ['] any-assigned say kept-steps-out exit then
    2 child-of seq-items 2 assigned-steps exit then
  dup s" binderDefault" kind-is? 0= ?words  1 child-of 2 fact-value ;
: field-words ( field -- )
  dup 1 child-text ?one-name word-out  dup 2 child-of
  dup 0 child-of fact-binders  1 child-of field-type
  3 child-of dup children# if 0 child-of default-out else drop then ;
: simple-field-out ( field -- )
  locals# swap  ['] field-begun say  dup field-words
  swap names-back  1 child-text local+ ;
\ (x : A), {x : A} and [h : C x], in the words of a header; variables of the field's own,
\ x (y : B), have none.
: bracketed-type-out ( signature -- )
  dup 0 child-of leaves# ?words  signature-type dup scalar? ?words type-above-out ;
: bracketed-as ( field one all -- )
  2>r dup 3 child-of bracketed-type-out  2 child-of 2r> names-out ;
: explicit-field-out ( field -- )
  dup 4 child-of children# 0= if ['] explicit ['] explicit-all bracketed-as exit then
  dup 3 child-of bracketed-type-out  dup 4 child-of 0 child-of default-value-out
  2 child-of ['] defaulted ['] defaulted-all names-out ;
: implicit-field-out ( field -- ) ['] implicit ['] implicit-all bracketed-as ;
: instance-field-out ( field -- )
  dup 3 child-of bracketed-type-out  ['] instance say
  2 child-of sole-child variable-out ;
name-table: field-forms   \ xt ( field -- )
field-forms ' simple-field-out has-words structSimpleBinder
field-forms ' explicit-field-out has-words structExplicitBinder
field-forms ' implicit-field-out has-words structImplicitBinder
field-forms ' instance-field-out has-words structInstBinder
: record-field-out ( field -- )
  dup 2 line-for  dup 0 child-of field-modifiers-out  dup field-forms form-in execute ;
: where-word-out ( null -- )   \ `where`, where Lean has it
  dup leaves# 0= if drop exit then
  dup 0 s" where" atom-child? 0= ?words  0 line-for  ['] fields-begun say ;
: own-constructor-out ( null -- )   \ NAME ::, without variables
  dup leaves# 0= if drop exit then  0 child-of
  dup s" structCtor" kind-is? 0= ?words  dup 2 child-of children# ?words
  dup 2 line-for  dup 0 child-of field-modifiers-out
  ['] constructor-begun say  1 child-text ?one-name word-out ;
: record-fields-out ( null -- )   \ where and the fields
  dup children# 0= if drop exit then
  dup where-word-out  dup 1 child-of own-constructor-out
  2 child-of 0 child-of ['] record-field-out children-each ;
: derived-name-out ( derivingClass -- )
  dup 0 child-of leaves# ?words  1 child-of known-name-out ;
: derived-classes ( stx -- stx' )   \ of deriving A, B; Lean has a node around it or not
  dup s" optDeriving" kind-is? if 0 child-of then
  dup 0 s" deriving" atom-child? 0= ?words  1 child-of ;
:noname ( stx -- )
  dup leaves# 0= if drop exit then  derived-classes  dup 0 line-for  ['] derived say
  ['] derived-name-out items-each  ['] list-closed say ; is derived-out
: record-header-out ( stx -- )   \ its name, variables and type
  dup 1 child-of named-out  2 child-of signature-out ;
: structure-out ( stx -- )
  dup children# 6 <> ?words  dup 0 child-of 0 child-text word-out
  dup record-header-out  dup 3 child-of parents-out
  dup 4 child-of record-fields-out  dup 5 child-of derived-out
  1 child-of 0 child-text end-word-out ;
declaration-forms ' structure-out has-words structure

\ ---- inductive: a constructor has a name, variables and perhaps a type.
: constructor-head ( ctor -- )   \ the comment on it, and its name
  dup 2 child-of leaves# ?words  dup 2 line-for
  dup 0 child-of dup children# if comment-line-out else drop then
  ['] constructor-begun say  3 child-text ?one-name word-out ;
: constructor-out ( ctor -- )
  dup constructor-head  locals# swap 4 child-of
  dup 0 child-of fact-binders  1 child-of field-type  names-back ;
: ?inductive-parts ( stx -- )
  dup children# 8 <> ?words  dup 5 child-of leaves# swap 7 child-of leaves# or ?words ;
: inductive-out ( stx -- )
  dup ?inductive-parts  dup 0 child-text word-out
  dup record-header-out  dup 3 child-of where-word-out
  dup 4 child-of ['] constructor-out children-each  dup 6 child-of derived-out
  1 child-of 0 child-text end-word-out ;
declaration-forms ' inductive-out has-words inductive
text-close
bridge-close
base !   \ the BASE this file was loaded with
