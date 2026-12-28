\ Structures and classes of a Lean file in the words of structure.fs (docs/user/
\ LF_TEXT.md, "Structures"). Untrusted, as words.fs, whose forms these are. Fields in
\ parentheses or brackets, a constructor with a name and `deriving` have no words yet:
\ such a command is Lean text.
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
: field-comment-out ( declModifiers -- )
  dup leaves# over 0 child-of leaves# <> ?words
  0 child-of dup children# if 2 fresh-line stx-text out+ 2 fresh-line else drop then ;
: default-out ( binder -- )   \ := v, or := by steps
  dup s" binderTactic" kind-is? if 2 child-of seq-items 2 assigned-steps exit then
  dup s" binderDefault" kind-is? 0= ?words  1 child-of 2 fact-value ;
: field-words ( field -- )
  dup 1 child-text ?one-name word-out  dup 2 child-of
  dup 0 child-of fact-binders  1 child-of field-type
  3 child-of dup children# if 0 child-of default-out else drop then ;
: simple-field-out ( field -- )
  dup s" structSimpleBinder" kind-is? 0= ?words
  dup 2 line-for  dup 0 child-of field-comment-out
  locals# swap  ['] field-begun say  dup field-words
  swap names-back  1 child-text local+ ;
: record-fields-out ( null -- )   \ where and the fields
  dup children# 0= if drop exit then
  dup 0 child-text s" where" compare over 1 child-of leaves# or ?words
  dup 0 child-of 0 line-for  ['] fields-begun say
  2 child-of 0 child-of ['] simple-field-out children-each ;
: ?all-parts ( stx -- ) dup children# 6 <> ?words  5 child-of leaves# ?words ;
: structure-out ( stx -- )
  dup ?all-parts  dup 0 child-of 0 child-text word-out  dup 1 child-of named-out
  dup 2 child-of signature-out  dup 3 child-of parents-out
  dup 4 child-of record-fields-out
  1 child-of 0 child-text end-word-out ;
declaration-forms ' structure-out has-words structure
text-close
bridge-close
base !   \ the BASE this file was loaded with
