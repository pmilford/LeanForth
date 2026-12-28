\ Terms of a Lean file that name something for what is behind them, and structures by their
\ fields, in the words of terms.fs and arms.fs: if:, let:, have:, show, struct[ (docs/user/
\ LF_TEXT.md). Untrusted, as words.fs, whose forms these are.
\
\ State: the record of words.fs.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./arm-words.fs

bridge-open
text-open
lf-text-private set-current

\ ---- if h : p then a else b; the parts are the kind's own.
: if-words ( stx -- )
  {: f :}  f 3 child-of above-out  ['] if-begun say  f 1 child-of untyped-each
  f 5 child-of inner-out  f 7 child-of inner-out  ['] if-ended closing-say ;
: if-out ( stx -- ) ['] if-words scoped-out ;
term-forms ' if-out has-words termDepIfThenElse

\ ---- let x : T := e; body, and have. A pair can have the name's place.
: let-pattern ( letDecl -- pattern type value )
  0 child-of dup s" letPatDecl" kind-is? 0= ?words
  dup 0 child-of dup odd-part? ?words  over 2 child-of rot 4 child-of ;
: simple-let ( letDecl -- name type value )
  dup 1 let-part children# ?words
  dup 0 child-of 0 child-of  over 2 let-part  rot let-value ;
: let-parts ( letDecl -- name type value )
  dup 0 child-of s" letIdDecl" kind-is? if simple-let else let-pattern then ;
\ (Lean's own `_` for a name, `let _ := e`, has no words: _ stands for none.)
: bound-name-out ( name -- )   \ a letId, or a pattern
  dup s" letId" kind-is? if 0 child-of then  dup s" hole" kind-is? ?words
  dup s" hygieneInfo" kind-is? if drop s" _" word-out exit then  untyped-part ;
: let-opened ( letDecl c-addr u -- )   \ c-addr u: let or have
  2>r let-parts {: name type value :}  type children# {: typed? :}
  typed? if type 0 child-of 1 child-of above-out then  value above-out
  2r> word-out typed? if s" :" else s" :=" then out+  name bound-name-out ;
: let-words ( stx -- )
  dup 1 child-of leaves# ?words
  dup 2 child-of over head-text let-opened  4 child-of operand-out  ['] let-ended closing-say ;
: let-term-out ( stx -- ) ['] let-words scoped-out ;
term-forms ' let-term-out has-words let
term-forms ' let-term-out has-words have

\ ---- show T from e, show T by ...
: show-out ( stx -- )
  dup 2 child-of dup s" fromTerm" kind-is? if 1 child-of operand-out else
    dup s" byTactic'" kind-is? 0= ?words by-out then
  1 child-of operand-out  ['] shown sign-say ;
term-forms ' show-out has-words show

\ ---- { s with a := 1, b }
: struct-field-out ( stx -- )
  indent locals# {: f n names :}  lines? if f n 2 + line-for then
  ['] field-begun say  f 0 child-of stx-text ?one-name word-out
  f 1 child-of dup children# if n 2 + field-parts else drop then
  n wr wr-indent !  names rd rd-locals slab-cut ;
: struct-out ( stx -- )
  dup 3 child-of leaves# over 4 child-of leaves# or ?words
  ['] struct-begun say
  dup 1 child-of dup children# if 0 child-of ['] inner-out items-each else drop then
  2 child-of 0 child-of ['] struct-field-out items-each  ['] list-closed closing-say ;
term-forms ' struct-out has-words structInst
text-close
bridge-close
base !   \ the BASE this file was loaded with
