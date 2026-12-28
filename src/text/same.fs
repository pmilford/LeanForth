\ Whether two of Lean's trees say the same (docs/design/LEANFORTH_TEXT.md, "What `round
\ trip` means"): the same kinds, tokens and names, up to parentheses that only hold a term
\ together, the arrow of `fun` (=> or ↦), and the parentheses of variables of one type
\ that stand alone behind `fun`, `∀` or `∃`: ∀ x : A, p and ∀ (x : A), p; and up to `;`
\ or a new line between two steps of a proof. Places and comments are not compared. A `(` that makes a function of `·` is part of the term.
\
\   same-tree? ( stx1 stx2 -- flag )   both borrowed
\
\ Example:  tree1 tree2 same-tree? .     \ prints -1 for `(a) + b` and `a + b`
\
\ State: none. Recursion as deep as the trees.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./tree.fs

bridge-open
import: one-leaf? Lean.Syntax.structEq ( stx1 stx2 -- u8 )
text-open
lf-text set-current
defer same-tree? ( stx1 stx2 -- flag )
lf-text-private set-current
: arrow? ( leaf -- flag ) dup s" =>" atom-is? swap s" ↦" atom-is? or ;
: same-leaf? ( leaf1 leaf2 -- flag )
  2dup one-leaf? if 2drop true exit then  arrow? swap arrow? and ;
: no-separator? ( stx -- flag ) dup s" null" kind-is? swap children# 0= and ;
: semicolon? ( stx -- flag )
  dup scalar? over node? or if drop false else s" ;" atom-is? then ;
: separates-alike? ( stx1 stx2 -- flag )   \ `;` and a new line
  2dup semicolon? swap no-separator? and -rot no-separator? swap semicolon? and or ;
: one-kind? ( node1 node2 -- flag ) 1 ctor-get swap 1 ctor-get name-eq 0<> ;
: same-children? ( node1 node2 -- flag )
  over children# over children# <> if 2drop false exit then
  dup children# 0 ?do over i child-of over i child-of same-tree? 0= if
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
    dup 0 child-of swap 1 child-of type-behind exit then
  s" bracketedExplicitBinders" alone-in dup 1 child-of swap 3 child-of ;
: name-said ( s leaf -- s' )
  leaf-text msg+ s"  " msg+ ;
: names-said ( stx -- s ) s" " msg-new swap ['] name-said swap leaves-each ;
: same-names? ( names1 names2 -- flag )
  names-said swap names-said {: s t :}
  s string-text t string-text compare 0=  s dec t dec ;
: same-typed? ( names1 T1 names2 T2 -- flag )
  {: n1 t1 n2 t2 :}
  t1 scalar? t2 scalar? or if false exit then
  t1 t2 same-tree? if n1 n2 same-names? else false then ;
: binds-the-same? ( node1 node2 xt -- flag )   \ xt ( node -- names T )
  {: s t xt :}  s xt execute t xt execute same-typed? ;
: last-same? ( node1 node2 -- flag )
  dup children# 1- tuck child-of >r child-of r> same-tree? ;
: of-forall ( stx -- names T ) dup 1 child-of swap 2 child-of names+type ;
: of-fun ( stx -- names T ) dup 0 child-of swap 1 child-of fun-names+type ;
: of-exists ( stx -- names T ) 1 child-of exists-names+type ;
: binder-reader ( stx -- xt | 0 )
  dup s" forall" kind-is? if drop ['] of-forall exit then
  dup s" basicFun" kind-is? if drop ['] of-fun exit then
  1 child-of s" explicitBinders" kind-is? if ['] of-exists else 0 then ;
: same-but-signs? ( node1 node2 -- flag )
  dup binder-reader dup 0= if nip nip exit then
  >r 2dup last-same? if r> binds-the-same? else 2drop rdrop false then ;
: same-node? ( node1 node2 -- flag )
  2dup one-kind? 0= if 2drop false exit then
  2dup same-children? if 2drop true else same-but-signs? then ;
:noname ( stx1 stx2 -- flag )
  bare swap bare
  over scalar? over scalar? or if = exit then
  over obj-tag over obj-tag <> if separates-alike? exit then
  dup node? if same-node? else same-leaf? then ; is same-tree?
text-close
bridge-close
base !   \ the BASE this file was loaded with
