\ The steps of blocks.fs in a Lean file: match, first, conv, lift, wlog, by_contra!, ext
\ with a depth, generalize, and settings with a value (docs/user/LF_TEXT.md, "Steps").
\ Untrusted, as words.fs, whose forms these are.
\
\ State: the record of words.fs.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./action-words.fs

bridge-open
text-open
lf-text-private set-current

\ ---- match and first.
: match-case ( matchAlt n -- )
  {: a n :}  a n line-for  a 1 child-of patterns-out  ['] arm-assigned say
  a 3 child-of dup s" tacticSeq" kind-is? 0= ?words  n case-steps-out ;
: match-case-out ( matchAlt n -- ) ['] match-case scoped-out ;
: matched-out ( stx -- )
  1 2 ?both-empty  indent {: stx n :}
  stx 3 child-of ['] named-value-out items-each  ['] match-begun say
  stx 5 child-of 0 child-of dup children# 0 ?do dup i child-of n match-case-out loop drop
  n fresh-line  ['] steps-ended say ;
step-forms ' matched-out has-words match
: first-case-out ( group n -- )
  2dup line-for  ['] arm say  swap 1 child-of swap case-steps-out ;
: first-out ( stx -- )
  indent {: stx n :}  ['] first-begun say
  stx 1 child-of dup children# 0 ?do dup i child-of n first-case-out loop drop
  n fresh-line  ['] steps-ended say ;
step-forms ' first-out has-words first

\ ---- conv => steps, p by-conv-in, by-conv-at: h; and two of the steps in it.
: sought-out ( null -- )   \ of in p: p, before the step
  dup leaves# 0= if drop exit then
  dup 1 child-of leaves# ?words  2 child-of above-out ;
: conv-head-out ( stx -- )   \ p by-conv-in, or by-conv-at: h; not both
  dup 1 child-of leaves# 0<> over 2 child-of leaves# 0<> and ?words
  dup 2 child-of sought-out  dup tactic-out
  dup 2 child-of leaves# if s" -in" out+ then
  1 child-of dup leaves# if s" -at:" out+ 1 child-of known-name-out else drop then ;
: conv-out ( stx -- ) dup conv-head-out  4 child-of closed-block ;
step-forms ' conv-out has-words conv
step-forms ' conv-out has-words convLHS
step-forms ' conv-out has-words convRHS
\ on_goal 2 => steps, slice_lhs 2 4 => steps: the numbers, the word, the steps.
: digits-out ( leaf -- ) leaf-text 2dup decimal-digits? 0= ?words word-out ;
: numbered-steps ( stx -- )   \ (what is no number has no words: on_goal -1)
  dup children# 2 - {: stx k :}
  k 1 ?do stx i child-of ['] digits-out swap leaves-each loop
  stx tactic-out  stx k 1+ child-of closed-block ;
step-forms ' numbered-steps has-words tacticOn_goal_=>_
step-forms ' numbered-steps has-words sliceLHS
step-forms ' numbered-steps has-words sliceRHS
: arg-out ( stx -- ) dup 1 child-of number-out tactic-out ;   \ arg 1
step-forms ' arg-out has-words arg
: entered-out ( enterArg -- )   \ a place, or a name for a variable
  0 child-of dup s" argArg" kind-is? if number-out else pattern-out then ;
: enter-out ( stx -- )   \ enter [1, x]
  dup names-begun  2 child-of ['] entered-out items-each  ['] list-closed say ;
step-forms ' enter-out has-words enter

\ ---- Values with a word of Lean's between them.
: lift-names-out ( null -- )   \ of with m hm
  dup children# 0= if drop exit then  ['] with-names say
  dup children# 1 ?do dup i child-of dup leaves# if pattern-out else drop then loop drop
  ['] list-closed say ;
: lift-proof-out ( null -- )   \ of using h, and the step's word
  dup children# if 1 child-of above-out s" by-lift-using" else drop s" by-lift" then
  word-out ;
: lift-out ( stx -- )   \ lift n to T using h with m hm
  dup 1 child-of above-out  dup 3 child-of above-out
  dup 4 child-of lift-proof-out  5 child-of lift-names-out ;
step-forms ' lift-out has-words lift
: wlog-as ( stx k c-addr u -- )   \ h : P generalizing x with H, from its k-th child on
  {: stx k a u :}  stx k 2 + child-of above-out  a u word-out  stx k child-of pattern-out
  stx k 3 + child-of generalized-out
  stx k 4 + child-of dup children# if with-out else drop then ;
: wlog-out ( stx -- ) 1 s" by-wlog:" wlog-as ;
step-forms ' wlog-out has-words wlog
: wlog!-out ( stx -- )   \ without settings
  dup 1 child-of leaves# ?words  2 s" by-wlog!:" wlog-as ;
step-forms ' wlog!-out has-words wlog!
: one-name-of? ( null -- flag )   \ one pattern, a name
  dup children# 1 = if 0 child-of pattern-bare sole-name? else drop false then ;
: contra-names-out ( stx patterns -- )   \ by_contra! h, or by_contra! with patterns
  dup one-name-of? if
    swap tactic-out s" :" out+  0 child-of pattern-out exit then
  swap names-begun  ['] pattern-out children-each  ['] list-closed say ;
: contra-out ( stx k -- )   \ k: the part with the names; one with : P is behind it
  2dup 1+ child-of {: stx k type :}  type type-before  stx k child-of
  dup children# 0= if drop stx tactic-out exit then
  type children# if dup one-name-of? 0= ?words then  stx swap contra-names-out ;
: by-contra!-out ( stx -- ) dup 1 child-of leaves# ?words  2 contra-out ;
: by-contra-out ( stx -- ) 1 contra-out ;
step-forms ' by-contra-out has-words byContra
step-forms ' by-contra!-out has-words byContra!
: ext-out ( stx -- )   \ ext x : 1
  dup 2 child-of type-before
  dup 1 child-of children# if all-patterns else tactic-out then ;
step-forms ' ext-out has-words ext
: generalize-out ( stx -- )   \ generalize h : e = x
  dup 1 child-of sole-child {: arg :}  arg 1 child-of operand-out
  arg 3 child-of leading-text new-name-out  s" =" word-out  arg 0 child-of equation-out
  dup tactic-out  2 child-of dup leaves# if 0 child-of located-out else drop then ;
step-forms ' generalize-out has-words generalize
: clear-except-out ( stx -- )   \ clear * - x y
  s" by-clear-except[" word-out  3 child-of ['] known-name-out children-each
  ['] list-closed say ;
step-forms ' clear-except-out has-words clearExceptTactic
text-close
bridge-close
base !   \ the BASE this file was loaded with
