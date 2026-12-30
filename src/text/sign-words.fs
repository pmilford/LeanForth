\ The commands of a Lean file that define a sign, in the words of signs.fs: notation,
\ infixl and their like, notation3, each with scoped[ NAMESPACE ] before it or not; and
\ commands of Lean and of Mathlib whose words stay in Lean's order (docs/user/LF_TEXT.md,
\ "Signs of your own"). Untrusted, as words.fs, whose forms these are.
\
\ State: the record of words.fs.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./command-words.fs

bridge-open
text-open
lf-text-private set-current

\ ---- The pattern: its tokens as the file has them, a string always by itself.
: string-leaf? ( leaf -- flag ) leaf-text s\" \"" string-prefix? ;
\ Whether nothing stands between it and the leaf before, which ends at `to`; -1: a string.
: stands-close? ( to leaf -- flag )
  dup string-leaf? if 2drop false else leaf-place drop = then ;
: pattern-word ( to leaf -- to' )
  tuck stands-close? >r  dup leaf-text r> if out+ else word-out then
  dup string-leaf? if drop -1 else leaf-place nip then ;
\ What the name of an operand is: the first leaf of a part, when it is a name.
: operand-named ( stx -- )
  ['] any-leaf first-leaf dup 0= if drop exit then
  dup ident? if leaf-text local+ else drop then ;
\ The parts stand behind the command's word, up to `=>` and the value.
: sign-pattern-out ( stx -- )
  -1 over children# 2 - 4 ?do over i child-of ['] pattern-word swap leaves-each loop drop
  dup children# 3 - child-of ['] operand-named children-each ;
: value+end-out ( stx c-addr u -- )   \ := v end NAME
  {: a u :}  ['] any-assigned say  2 wr wr-indent !  term-out  a u ended-in-line ;
: sign-command ( stx -- )
  3 0 do dup i child-of i modifier-out loop
  dup 3 child-of ['] any-leaf first-leaf leaf-text 2dup word-out 2>r
  dup sign-pattern-out  last-part-of 2r> value+end-out ;
command-forms ' sign-command has-words notation
command-forms ' sign-command has-words mixfix
command-forms ' sign-command has-words notation3
: scoped-command ( stx -- )   \ [doc] [attributes] scoped [ NAME ] command
  2 0 do dup i child-of i modifier-out loop
  s" scoped[" word-out  dup 4 child-of leaf-text ?one-name word-out  s" ]" word-out
  6 child-of command-form ;
command-forms ' scoped-command has-words scopedNS

\ ---- Others, in Lean's order.
: projections-out ( stx -- )   \ word [?] (NAME [rules])
  dup 1 child-of leaves# ?words  dup 0 child-of leaf-text word-out  2 child-of
  dup leaves# 1 = if 0 child-of leaf-out exit then
  s" [[" out+  dup 0 child-of leaf-text ?one-name word-out
  1 child-of 0 swap argument-part drop  s" ]]" word-out ;
command-forms ' projections-out has-words commandInitialize_simps_projections_
command-forms ' projections-out has-words initialize_simps_projections
: behind-word ( stx k -- )   \ all parts from the k-th on, between [[ and ]]
  s" [[" out+  {: stx k :}  0 stx children# k ?do stx i child-of argument-part loop drop
  s" ]]" word-out ;
: tokens-out ( stx -- ) dup 0 child-of leaf-text word-out  1 behind-word ;
command-forms ' tokens-out has-words commandTo_dual_name_hint__,,
command-forms ' tokens-out has-words commandExtend_docs__Before__After_
command-forms ' tokens-out has-words deprecated_module
: spelling-out ( stx -- )   \ [doc] recommended_spelling ...
  dup 0 child-of 0 modifier-out  dup 1 child-of leaf-text word-out  2 behind-word ;
command-forms ' spelling-out has-words recommended_spelling
: terms-out ( stx -- )   \ grind_pattern f => p, q
  ['] marked-out over 0 child-of leaves-each
  dup 1 child-of leaf-text word-out  2 behind-word ;
command-forms ' terms-out has-words grindPattern
: value-command ( stx -- )   \ to_dual_for f := v
  dup 0 child-of leaf-text 2dup word-out 2>r  dup 1 child-of leaf-text ?one-name word-out
  last-part-of 2r> value+end-out ;
command-forms ' value-command has-words commandTo_dual_insert_cast_:=_
command-forms ' value-command has-words commandTo_dual_for_:=_
: note-out ( stx -- )   \ #adaptation_note /-- ... -/
  dup 0 child-of leaf-text word-out
  1 child-of dup children# if stx-text raw-out else drop then ;
command-forms ' note-out has-words adaptationNoteCmd
text-close
bridge-close
base !   \ the BASE this file was loaded with
