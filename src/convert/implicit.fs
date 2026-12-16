\ The binders Lean adds to a theorem itself (converter slice 1c, the
\ design review's slice 2; docs/user/CONVERT.md): a section variable the
\ statement names (Lean's `variable`) and an auto-bound implicit (Lean's
\ autoImplicit: Term.lean's withAutoBoundImplicit binds a name of the
\ header that is no local and no constant, then elaborates the header
\ again). The converter does the same: a statement stopped at such a name
\ keeps it (cv-tries; for x.f, its first part x) and converts the theorem
\ again. With names kept, the binders before the text's own are written
\ from the library's stored type, which holds what Lean made of them, in
\ its order, with its kinds, types and universes: the leading binders up
\ to the one that is the text's first (its name and kind), or, when the
\ text writes none, up to the last a kept name names and the hidden
\ instance binders right after it. Each kept name must be among them,
\ else the theorem stops at it as before. A hidden (hygienic) binder,
\ Lean's anonymous [C α] of a variable or the type it gave a name it bound,
\ is named inst✝ or x✝ and its place.
\ The library answers through deferred words the command line sets
\ (cli/convert-stored.fs): cv-binder ( c-addr u i -- n-addr n-u kind
\ true | false ), binder i of the constant's stored type, its name (empty
\ when hygienic) and Lean's kind (0 explicit, 1 implicit, 2 strict
\ implicit, 3 instance); cv-binder-type ( c-addr u i base -- ) writes its
\ type, the binders before it being the locals from base on;
\ cv-universe ( c-addr u i -- n-addr n-u true | false ), the constant's
\ universe parameter i. Untrusted: a binder written otherwise than Lean's
\ is a statement the kernel's comparison with the library tells apart.
\ State: the context's slabs and the record cvi.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/texts.fs
require ./convert.fs

defer cv-binder ( c-addr u i -- n-addr n-u kind true | false )
defer cv-binder-type ( c-addr u i base -- )
defer cv-universe ( c-addr u i -- n-addr n-u true | false )

begin-structure /cvi   \ the text's first binder; the locals the added ones start at
  2 cells +field cvi-name   field: cvi-kind   field: cvi-base
end-structure
/cvi context-record: cvi

\ ---- The theorem's universe names, a line each, once a name.
2 cells context-slab: cv-univs
: cv-univ-text+ ( c-addr u -- )
  2dup cv-univs cv-listed? if 2drop exit then 2dup cv-univs slab-2push cv-room
  cv-line s" universe" cv-pair ;
\ The theorem's full name, held in cv-names while it is converted.
: cv-full! ( c-addr u -- ) dup >r 0 cv-put-at drop cv-top r> cv-keep cv cv-full 2! ;

\ ---- The names kept: the identifiers that stopped the statement.
1 cells context-slab: cv-autos
16 constant cv-autos-most
: cv-auto-text ( ident -- c-addr u ) cv-text cv-split 2>r 2drop 2r> ;
: cv-kept? ( c-addr u -- flag )
  cv-autos slab-count 0 ?do 2dup i cv-autos slab-at @ cv-auto-text compare 0=
    if 2drop true unloop exit then loop 2drop false ;
: cv-new-name? ( -- flag ) cv cv-at @ cv-auto-text cv-kept? 0= ; \ the one stopped at
\ The statement stopped at a name not kept, room for it: kept, true. A
\ name kept again is one the binders Lean added do not hold.
: cv-bindable? ( -- flag )
  cv cv-why @ cv-unknown = cv cv-stating @ and cv cv-at @ cv-ident? and
  cv-autos slab-count cv-autos-most < and dup if drop cv-new-name? then
  dup if drop cv cv-at @ cv-autos slab-push ok? then ;
: cv-again? ( code -- code flag ) dup cv-throw = if cv-bindable? else false then ;
: cv-once ( in decl xt -- in decl xt code ) \ one try: its refusal's code, or 0
  0 cv-names-back >r 2dup r@ catch dup if nip nip then r> swap ;
: cv-tries ( in decl xt -- in decl code ) \ again while a refusal keeps a name
  0 cv-autos slab-cut begin cv-once cv-again? while drop repeat nip ;

\ ---- The stored type's binders: the text's first among them.
texts-begin texts+ Lean.Parser.Term.explicitBinder Lean.Parser.Term.implicitBinder
texts+ Lean.Parser.Term.strictImplicitBinder Lean.Parser.Term.instBinder
texts-end constant cv-group-kinds   \ a binder group's kind, Lean's numbering
texts-begin texts+ explicit: implicit: strict-implicit: instance: texts-end
constant cv-kind-words
: cv-group-kind ( group -- kind ) ['] cv-kind? cv-group-kinds texts-index ;
: cv-ident-text ( stx -- c-addr u ) dup cv-ident? if cv-text else drop 0 0 then ;
: cv-group-name ( group -- c-addr u ) \ its first name; empty for none
  dup cv-group-kind 3 = if 1 stx-get cv-opt cv-ident-text exit then
  1 stx-get 0 stx-arg cv-binder-id cv-ident-text ;
: cv-first ( sig -- flag ) \ the text's first binder, into cvi; false for none
  0 stx-get dup cv-parts 0= if drop false exit then 0 stx-arg
  dup cv-group-name cvi cvi-name 2! cv-group-kind cvi cvi-kind ! true ;
: cv-stored ( i -- n-addr n-u kind true | false ) cv cv-full 2@ rot cv-binder ;
: cv-binders# ( -- n ) 0 begin dup cv-stored while drop 2drop 1+ repeat ;
: cv-first-here? ( i -- flag ) \ binder i (below cv-binders#) is the text's first
  cv-stored drop cvi cvi-kind @ = 0= if 2drop false exit then
  cvi cvi-name 2@ dup if compare 0= else 2drop 2drop true then ;
\ No binders shown (the library lacks the theorem, or no binder is the
\ text's first): the theorem stops at the first name kept, as before.
: cv-stop-kept ( why -- ) 0 cv-autos slab-at @ swap cv-stop ; \ at the first name kept
: cv-unshown ( -- ) cv-unknown cv-stop-kept ;
: cv-first-at ( n -- p ) 0 ?do i cv-first-here? if i unloop exit then loop cv-unshown 0 ;
\ With no binder written: up to the last a kept name names, and the
\ hidden instance binders right after it.
: cv-named? ( i -- flag ) cv-stored 2drop cv-kept? ; \ i below cv-binders#
: cv-last-named ( n -- p ) 0 swap 0 ?do i cv-named? if drop i 1+ then loop ;
: cv-hidden-instance? ( i -- flag ) cv-stored if 3 = swap 0= and nip else false then ;
: cv-instances-after ( p -- p' ) begin dup cv-hidden-instance? while 1+ repeat ;
: cv-added# ( sig -- p ) \ the binders Lean added before the text's
  cv-binders# dup 0= if cv-unshown then swap cv-first
  if cv-first-at else cv-last-named cv-instances-after then ;
\ ---- Writing them: universes, then a line a binder, each a local.
: cv-writable ( c-addr u -- c-addr u ) 2dup cv-name-why ?dup if cv-stop-kept then ;
: cv-stored-universes ( -- )
  0 begin dup >r cv cv-full 2@ r> cv-universe
  while cv-keep cv-writable cv-univ-text+ 1+ repeat drop ;
\ A hygienic binder, which no text names: inst✝ or x✝ and its place.
: cv-hidden-base ( kind -- c-addr u ) 3 = if s" inst✝" else s" x✝" then ;
: cv-hidden-name ( i c-addr u kind -- c-addr u )
  over if drop rot drop exit then nip nip cv-hidden-base 0 cv-put-at swap u>decimal rot
  cv-put-at cv-top swap cv-keep ;
: cv-binder-type-of ( i -- i ) \ its type, the names it spells given back
  cv-names-at >r dup cv cv-full 2@ rot cvi cvi-base @ cv-binder-type r> cv-names-back ;
: cv-binder-line ( i -- )
  cv-line cv-binder-type-of dup cv-stored drop >r cv-keep r> dup >r cv-hidden-name
  cv-writable 2dup r> cv-kind-words texts-at cv-pair 0 0 cv-bind-text ;
: cv-prefix ( sig -- sig ) \ the binders Lean added, when names were kept
  cv-autos slab-count 0= if exit then cv-stored-universes
  cv-mark cvi cvi-base ! dup cv-added# 0 ?do i cv-binder-line loop ;

base !   \ the BASE this file was loaded with
