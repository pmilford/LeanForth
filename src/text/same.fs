\ Whether two of Lean's trees say the same (docs/design/LEANFORTH_TEXT.md, "What `round
\ trip` means"): the same kinds, tokens and names, and the same terms in parentheses, but
\ for seven things that LeanForth's words do not tell apart, nor Lean's elaborators:
\ the arrow of `fun` (=> or ↦); the parentheses of variables of one type that stand alone
\ behind `fun`, `∀` or `∃` (∀ x : A, p and ∀ (x : A), p); `;` or a new line between two
\ steps or actions, and `,` or one between two fields or behind the last; parentheses in a
\ pattern of rcases; inferInstanceAs <| T or (T), whose last part alone Lean's
\ elaborator takes; show T by ... or show T from by ..., which Lean's macro makes of
\ the first; and the field { a } or { a := a }, of which it makes the second.
\ None of the seven is let pass in what Lean keeps as data, sign by sign: the steps that a
\ variable or a field has when none are given, the right side of a sign of one's own, and
\ a quotation.
\ other-signs? says that there was one. Places, blanks and comments are not
\ compared (the design lists what can see them).
\
\   same-tree? ( stx1 stx2 -- flag )   both borrowed
\   other-signs? ( -- flag )   the last two differed in one of the seven
\   pairs-missing ( -- a-addr n )   the terms in parentheses that only the first of the
\       last two has: the n places of the `(`, a cell each. (A writer adds these.)
\   pairs-all ( stx -- )   all the terms in parentheses of a tree, as if they were missing
\   compared-none ( -- )   nothing compared yet
\
\ Example:  tree1 tree2 same-tree? .     \ prints 0 for `(a) + b` and `a + b`
\
\ State: one record in the task's context, cp. Recursion as deep as the trees.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./tree.fs

bridge-open
import: one-leaf? Lean.Syntax.structEq ( stx1 stx2 -- u8 )
text-open
begin-structure /comparing
  /slab +field cp-missing    \ the places of `(` that the second tree lacks
  field: cp-extra            \ true: it has one that the first lacks
  field: cp-signs           \ true: they differ in what means the same
end-structure
/comparing context-record: cp
lf-text set-current
: compared-none ( -- )
  1 cells cp cp-missing slab-ready  cp cp-missing slab-clear
  cp cp-extra off  cp cp-signs off ;
: other-signs? ( -- flag ) cp cp-signs @ ;
: pairs-missing ( -- a-addr n ) cp cp-missing slab-data ;
lf-text-private set-current
: signs-differ ( -- ) cp cp-signs on ;
defer alike? ( stx1 stx2 -- flag )   \ same-tree?, any parentheses noted
: arrow? ( leaf -- flag ) dup s" =>" atom-is? swap s" ↦" atom-is? or ;
: same-leaf? ( leaf1 leaf2 -- flag )
  2dup one-leaf? if 2drop true exit then
  arrow? swap arrow? and  dup if signs-differ then ;
: no-separator? ( stx -- flag ) dup s" null" kind-is? swap children# 0= and ;
: sign? ( stx c-addr u -- flag )   \ whether it is that atom
  {: stx a u :}  stx scalar? stx node? or if false else stx a u atom-is? then ;
: comma? ( stx -- flag ) s" ," sign? ;
: separator? ( stx -- flag ) dup s" ;" sign? swap comma? or ;
: separated-by? ( stx1 stx2 -- flag ) no-separator? swap separator? and ;
: separates-alike? ( stx1 stx2 -- flag )   \ `;`, or `,` of fields, and a new line
  2dup separated-by? if 2drop true else swap separated-by? then
  dup if signs-differ then ;
: one-kind? ( node1 node2 -- flag ) 1 ctor-get swap 1 ctor-get name-eq 0<> ;
\ (Steps with a line behind them at their column, as `⟩` can stand, or fields with a `,`
\ behind the last: Lean's parser has read a separator there.)
: separator-behind? ( node n -- flag )
  dup 0= over 1 and or if 2drop false exit then
  over s" null" kind-is? 0= if 2drop false exit then
  1- child-of dup comma? swap no-separator? or ;
: steps# ( node -- n ) dup children# tuck separator-behind? + ;
: same-children? ( node1 node2 -- flag )
  over steps# over steps# <> if 2drop false exit then
  over children# over children# <> if signs-differ then
  dup steps# 0 ?do over i child-of over i child-of alike? 0= if
    2drop false unloop exit then loop 2drop true ;

\ ---- Variables of one type behind fun, ∀, ∃: with parentheses, or without.
: type-behind ( stx -- T | missing )   \ of `: T`, a node of its own or not
  dup children# 1 = if 0 child-of then 1 child-of ;
: alone-in ( stx c-addr u -- stx' | missing )   \ the only child, of that kind
  2>r dup children# 1 = if 0 child-of else drop 0 box then
  dup 2r> kind-is? 0= if drop 0 box then ;
: names+type ( binders type -- names T )   \ of ∀; T missing: it is not so
  dup children# if type-behind exit then  drop
  s" explicitBinder" alone-in dup 1 child-of swap 2 child-of type-behind ;
: fun-names+type ( binders type -- names T )
  dup children# if type-behind exit then  drop
  s" typeAscription" alone-in dup 1 child-of swap 3 child-of 0 child-of ;
: exists-names+type ( binders -- names T )
  0 child-of dup s" unbracketedExplicitBinders" kind-is? if
    two-children type-behind exit then
  s" bracketedExplicitBinders" alone-in dup 1 child-of swap 3 child-of ;
: name-said ( s leaf -- s' )
  leaf-text msg+ s"  " msg+ ;
: names-said ( stx -- s ) s" " msg-new swap ['] name-said swap leaves-each ;
: one-text? ( s1 s2 -- flag ) 2dup string-eq -rot dec dec ;   \ both let go
: same-names? ( names1 names2 -- flag ) names-said swap names-said one-text? ;
: same-typed? ( names1 T1 names2 T2 -- flag )
  {: n1 t1 n2 t2 :}
  t1 scalar? t2 scalar? or if false exit then
  t1 t2 alike? if n1 n2 same-names? else false then ;
: binds-the-same? ( node1 node2 xt -- flag )   \ xt ( node -- names T )
  {: s t xt :}  s xt execute t xt execute same-typed? ;
: last-same? ( node1 node2 -- flag )
  dup children# 1- tuck child-of >r child-of r> alike? ;
: of-forall ( stx -- names T ) dup 1 child-of swap 2 child-of names+type ;
: of-fun ( stx -- names T ) two-children fun-names+type ;
: of-exists ( stx -- names T ) 1 child-of exists-names+type ;
name-table: binder-readers
binder-readers ' of-forall has-words forall
binder-readers ' of-forall has-words piNotation   \ Mathlib's Π, a macro for ∀
binder-readers ' of-fun has-words basicFun
\ (Of ∃ and what is written like it: the kind of its variables tells it.)
: binder-reader ( stx -- xt | 0 )
  dup binder-readers kind-value ?dup if nip exit then
  1 child-of s" explicitBinders" kind-is? if ['] of-exists else 0 then ;
: last-part-of ( stx -- stx' ) dup children# 1- child-of ;
: alike-but-signs? ( node1 node2 xt -- flag )
  {: xt :} xt execute swap xt execute swap alike? dup if signs-differ then ;
name-table: collections
collections these-names extBinderCollection bigOpBinderCollection
: collection? ( stx -- flag ) collections kind-value 0<> ;
\ ⨆ (i : A), of one variable, and ⨆ i : A: Lean's macros take both for the same.
: only-group ( stx -- stx' )   \ of extBinders: the variable in it, in parentheses or not
  0 child-of dup collection? if
    0 child-of dup children# 1 = if 0 child-of 1 child-of then then ;
\ For each kind the part of it that must be alike: xt ( node -- stx ).
name-table: said-otherwise
said-otherwise ' only-group has-words extBinders
said-otherwise ' only-group has-words bigOpBinders
said-otherwise ' last-part-of has-words inferInstanceAs   \ with <| before it, or not
: first-child ( stx -- stx' ) 0 child-of ;
\ { a } and { a := a }.
: field-own-name ( structInstField -- leaf ) 0 child-of 0 child-of ;
: alone? ( structInstField -- flag ) 1 child-of children# 0= ;
: names-itself? ( structInstField -- flag )   \ a := a, without variables or a type
  s" := " msg-new over field-own-name name-said
  swap 1 child-of names-said one-text? ;
: alone-and-itself? ( field1 field2 -- flag ) names-itself? swap alone? and ;
: either-itself? ( field1 field2 -- flag )
  2dup alone-and-itself? if 2drop true else swap alone-and-itself? then ;
: same-field? ( field1 field2 -- flag )
  2dup either-itself? if ['] first-child 2each alike? else 2drop false then
  dup if signs-differ then ;
: same-but-signs? ( node1 node2 -- flag )
  dup said-otherwise kind-value ?dup if alike-but-signs? exit then
  dup binder-reader dup 0= if nip nip exit then
  >r 2dup last-same? if r> binds-the-same? else 2drop rdrop false then
  dup if signs-differ then ;
: same-otherwise? ( node1 node2 -- flag )
  dup s" structInstField" kind-is? if same-field? else same-but-signs? then ;
said-otherwise ' first-child has-words doSeqItem   \ with ; behind it, or not
\ The steps behind `show T`, with `from` before them or not.
: shown-steps ( stx -- stx' | missing )
  dup s" fromTerm" kind-is? if 1 child-of dup s" byTactic" kind-is?
  else dup s" byTactic'" kind-is? then  if 1 child-of else drop 0 box then ;
: shown-alike? ( node1 node2 -- flag )
  shown-steps swap shown-steps {: s2 s1 :}
  s1 scalar? s2 scalar? or if false exit then
  s1 s2 alike? dup if signs-differ then ;
: same-node? ( node1 node2 -- flag )
  2dup one-kind? 0= if shown-alike? exit then
  2dup same-children? if 2drop true else same-otherwise? then ;
\ What Lean keeps as data has the signs in it, so they must be the same ones.
2 constant quote-kind   \ a quotation of syntax, among them
name-table: kept-as-data
kept-as-data these-names binderTactic notation mixfix notation3
quote-kind kept-as-data names-worth quot quotSeq dynamicQuot
: same-to-the-sign? ( node1 node2 -- flag )
  cp cp-signs @ {: before :}  cp cp-signs off
  same-node? cp cp-signs @ 0= and  before cp cp-signs ! ;
: nodes-alike? ( node1 node2 -- flag )
  dup kept-as-data kind-value if same-to-the-sign? else same-node? then ;
\ ---- Parentheses.
: pair-noted ( stx -- )
  pair-place dup 0< if drop exit then  cp cp-missing slab-push ?room ;
\ All those of a tree, as if they were missing: without them Lean can have read another
\ tree, whose parts stand beside none of these.
lf-text set-current
defer pairs-all ( stx -- )
lf-text-private set-current
:noname ( stx -- )
  dup node? 0= if drop exit then
  dup pair? if dup pair-noted then  ['] pairs-all children-each ; is pairs-all
: more-pairs? ( stx1 stx2 -- flag ) pair? 0= swap pair? and ;
\ ((a)) beside (a): the inner pair is missing. A writer who adds that one alone has made
\ (a) again, so the outer one is noted with it.
: ?outer-noted ( stx1 stx2 -- stx1 stx2 )
  over pair? over pair? and 0= if exit then
  2dup 1 child-of swap 1 child-of swap more-pairs? if over pair-noted then ;
: pairs-apart ( stx1 stx2 -- stx1' stx2' )
  begin 2dup more-pairs? while swap dup pair-noted 1 child-of swap repeat
  begin 2dup swap more-pairs? while 1 child-of cp cp-extra on repeat  ?outer-noted ;
: bare-pattern ( stx -- stx' pairs? )
  false swap begin unwrapped-pattern dup pattern-pair? while
    nip true swap 1 child-of repeat swap ;
: patterns-apart ( stx1 stx2 -- stx1' stx2' )
  bare-pattern >r swap bare-pattern >r swap  r> r> <> if signs-differ then ;
:noname ( stx1 stx2 -- flag )
  patterns-apart pairs-apart
  over scalar? over scalar? or if = exit then
  over obj-tag over obj-tag <> if separates-alike? exit then
  dup node? if nodes-alike? else same-leaf? then ; is alike?
lf-text set-current
: same-tree? ( stx1 stx2 -- flag )
  compared-none alike?  pairs-missing nip 0=  cp cp-extra @ 0= and and ;
text-close
bridge-close
base !   \ the BASE this file was loaded with
