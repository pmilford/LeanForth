\ The commands of a Lean file that say what a piece of syntax means, in the words of
\ grammar.fs: macro, elab, macro_rules, elab_rules, simproc_decl and its like
\ (docs/user/LF_PROGRAMS.md, "Commands"). Untrusted, as words.fs, whose forms these are.
\
\ State: the record of words.fs.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./sign-words.fs

bridge-open
text-open
lf-text-private set-current

\ ---- The names that a value behind the pattern has.
: ?expected-known ( stx -- )   \ `<= t`, where that is what stx is
  dup leaves# 2 <> if drop exit then
  dup 0 child-of s" <=" this-sign? if 1 child-of leaf-text local+ else drop then ;
: expected-known ( stx -- )
  [: dup node? if ?expected-known else drop then ;] children-each ;

\ ---- macro and elab: [ comment attributes local ] word [ :prec ] [ (name := k) ]
\ [ (priority := n) ] arguments tail, and in the tail : category [ <= t ] => value.
: tail-value ( tail -- stx )
  last-part-of dup s" macroRhs" kind-is? if 0 child-of then ;
: word-of ( stx k -- stx c-addr u ) over swap child-of leaf-text ;
: but-last-out ( stx i n -- )   \ its parts from the i-th on, but for the last n
  swap >r over children# swap - r> parts-out ;
: macro-parts-out ( stx k tail -- ) >r 1+ 1 but-last-out  r> 0 2 but-last-out ;
: macro-names-known ( stx tail -- )
  swap dup children# 2 - child-of ['] name-noted children-each  expected-known ;
: macro-pattern-out ( stx k -- ) over last-part-of macro-parts-out ;
: macro-value-out ( stx k -- )
  over last-part-of tail-value assigned-out  word-of ended-in-line drop ;
: macro-out ( stx -- )
  dup up-to-word-out  2dup macro-pattern-out
  over dup last-part-of macro-names-known  macro-value-out ;
command-forms ' macro-out has-words macro
command-forms ' macro-out has-words elab

\ ---- macro_rules and elab_rules: [ (kind := k) ] [ : category ] [ <= t ] alternatives.
: syntax-rules-out ( stx -- )
  dup up-to-word-out  2dup 1+ 1 but-last-out  over expected-known
  over last-part-of 2 arms-out  word-of end-word-out drop ;
command-forms ' syntax-rules-out has-words macro_rules
command-forms ' syntax-rules-out has-words elab_rules

\ ---- simproc_decl NAME ( pattern ) := value. (↓ and [simp] before the name: no words.)
: simproc-name ( stx k -- stx' i )   \ the name's place; nothing stands before it
  1+ over swap full-child  over children# 6 - over <> ?words ;
: simproc-out ( stx -- )
  dup dup up-to-word-out simproc-name  child-of leaf-text ?one-name
  2dup own-name! 2dup word-out 2>r
  dup dup children# 4 - child-of 2 line-from
  last-part-of assigned-out  2r> ended-in-line ;
command-forms ' simproc-out has-words command_Simproc_decl_(_):=_
command-forms ' simproc-out has-words command_Dsimproc_decl_(_):=_
command-forms ' simproc-out has-words command__Simproc__[_]_(_):=_
command-forms ' simproc-out has-words command__Dsimproc__[_]_(_):=_

\ ---- initialize f T ← acts end f, and initialize _ acts end initialize:
\ modifiers initializeKeyword [ f type ← ] acts.
: start-header-out ( null -- )
  dup 0 child-of leaf-text ?one-name 2dup own-name! word-out
  1 child-of 1 child-of 2 line-from  ['] start-assigned say ;
: start-name ( stx -- c-addr u )   \ what `end` says
  dup 2 child-of dup leaves# if nip else drop 1 child-of then 0 child-of leaf-text ;
: start-named-out ( stx -- )   \ the name and its type, or _
  2 child-of dup leaves# if start-header-out else drop s" _" word-out then ;
: start-out ( stx -- )
  dup 0 child-of modifiers-out  dup 1 child-of 0 child-of leaf-out  dup start-named-out
  0 wr wr-indent !  dup 3 child-of ['] acts-below scoped-out  start-name end-word-out ;
command-forms ' start-out has-words initialize
text-close
bridge-close
base !   \ the BASE this file was loaded with
