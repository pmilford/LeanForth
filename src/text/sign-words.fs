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

\ ---- The pattern: its tokens as the file has them.
\ What the name of an operand is: the first leaf of a part, when it is a name.
: operand-named ( stx -- )
  ['] any-leaf first-leaf dup 0= if drop exit then
  dup ident? if leaf-text local+ else drop then ;
\ The parts stand behind the command's word, up to `=>` and the value.
: parts-out ( stx to from -- )   \ those from .. to
  rot {: stx :}  0 -rot ?do stx i child-of argument-part loop drop ;
: sign-pattern-out ( stx -- )
  dup dup children# 2 - 4 parts-out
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

\ ---- A command with its own word at any place: what stands before it is a comment,
\ attributes, or words like scoped.
: atom? ( stx -- flag ) dup scalar? if drop false exit then  dup node? swap ident? or 0= ;
: word-place ( stx -- k )
  dup children# 0 ?do dup i child-of atom? if drop i unloop exit then loop
  true ?words ;
: before-kind ( part -- i )   \ as modifier-out counts them
  0 child-of dup s" docComment" kind-is? if drop 0 exit then
  s" attributes" kind-is? if 1 else 2 then ;
: before-part-out ( part -- )
  dup scalar? ?words
  dup s" declModifiers" kind-is? if modifiers-out else dup before-kind modifier-out then ;
: up-to-word-out ( stx -- k )   \ k: where its word stands
  dup word-place {: stx k :}  k 0 ?do stx i child-of before-part-out loop
  stx k child-of leaf-text ?one-token word-out  k ;
: syntax-out ( stx -- )   \ syntax "foo " ident : tactic
  dup up-to-word-out 1+ over children# swap parts-out  s" syntax" ended-in-line ;
command-forms ' syntax-out has-words syntax
command-forms ' syntax-out has-words syntaxAbbrev
: option-registered-out ( stx -- )   \ register_option NAME : T := v
  dup up-to-word-out drop  dup 2 child-of leaf-text ?one-name 2dup word-out 2>r
  dup 4 child-of 2 line-from  last-part-of 2r> value+end-out ;
command-forms ' option-registered-out has-words registerOption

\ ---- Others, in Lean's order.
: projections-out ( stx -- )   \ word [?] (NAME [rules])
  dup 1 child-of leaves# ?words  dup 0 child-of leaf-text word-out  2 child-of
  dup leaves# 1 = if 0 child-of leaf-out exit then
  s" [[" out+  dup 0 child-of leaf-text ?one-name word-out
  1 child-of 0 swap argument-part drop  s" ]]" word-out ;
command-forms ' projections-out has-words commandInitialize_simps_projections_
command-forms ' projections-out has-words initialize_simps_projections
: behind-word ( stx k -- )   \ all parts from the k-th on, between [[ and ]]
  s" [[" out+  over children# swap parts-out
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
\ What stands behind := or => is a value, whose words are Forth's: mutual ... end holds
\ declarations. (Not in round brackets: (attr := simp) is an argument.)
: this-sign? ( stx c-addr u -- flag )
  {: stx a u :}  stx atom? if stx a u atom-is? else false then ;
: value-sign? ( stx -- flag ) dup s" :=" this-sign? swap s" =>" this-sign? or ;
: in-round? ( node -- flag )
  dup children# if 0 child-of s" (" this-sign? else drop false then ;
: holds-value? ( stx -- flag ) recursive
  dup node? 0= if value-sign? exit then
  dup in-round? if drop false else ['] holds-value? any-child? then ;
\ COMMAND[[ a 1 "b" ]]: names, numbers, texts and the command's own words. One that holds
\ a term or a step of more than one word stays Lean text.
\ (A text that is written again had words for it.)
defer holds-lean? ( stx -- flag )   \ cli/text-out.fs
: lean-inside? ( stx -- flag )
  ww ww-again @ if drop false else dup holds-lean? swap holds-value? or then ;
:noname ( stx -- )
  dup lean-inside? ?words  dup node-said
  dup up-to-word-out 1+ behind-word ; is general-out
text-close
bridge-close
base !   \ the BASE this file was loaded with
