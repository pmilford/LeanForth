\ The binders Lean adds to a theorem itself (converter slice 1c, the
\ design review's slice 2; docs/user/CONVERT.md): a section variable the
\ statement names (Lean's `variable`) and an auto-bound implicit (Lean's
\ autoImplicit: Term.lean's withAutoBoundImplicit binds a name of the
\ header that is no local and no constant, then elaborates the header
\ again). The converter does the same: a statement stopped at such a name
\ keeps it (cv-tries; for x.f, its first part x) and converts the theorem
\ again. With names kept, the binders before the text's own are written
\ from the library's stored type, which holds what Lean made of them, in
\ its order, with its kinds, types and universes: the leading binders
\ before the text's own, found where the text's whole binder list (each
\ name's kind, and its name where the text gives one) fits the stored
\ binders, which must be at one place only (review H2), or, when the text
\ writes none, up to the last a kept name names and the instance binders
\ right after it (Lean includes an instance variable whose variables are
\ included). Each kept name must be among them, else the theorem stops at
\ it as before. A hidden (hygienic) binder,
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
require ../lib/sort.fs
require ./convert.fs

defer cv-binder ( c-addr u i -- n-addr n-u kind true | false )
defer cv-binder-type ( c-addr u i base -- )
defer cv-universe ( c-addr u i -- n-addr n-u true | false )

begin-structure /cvi   \ the locals the added ones start at; the text's binders' place
  field: cvi-kind   field: cvi-base   field: cvi-m   field: cvi-p   field: cvi-count
  field: cvi-own   \ how many of cv-univs are the theorem's own, .{u, v}
  field: cvi-first   \ the first identifier kept, where a stop of the kept names is
end-structure
/cvi context-record: cvi
begin-structure /cvh   \ a binder of the text: its name (empty: none) and kind
  2 cells +field cvh-name   field: cvh-kind
end-structure
/cvh context-slab: cv-own

\ ---- The theorem's universe names: collected, once a name, from its
\ head, the stored binders and the statement, then written a line each
\ in Lean's order (DeclUtil.lean sortDeclLevelParams; review M1): the
\ file's `universe` names in scope that it uses, in their order; its own
\ .{u, v}, in theirs; the rest (auto-bound) by Name.lt, which for these
\ one-part names is the order of their bytes.
2 cells context-slab: cv-univs
/sorter context-record: cv-univ-sort
: cv-univ-text+ ( c-addr u -- )
  2dup cv-univs cv-listed? if 2drop exit then cv-univs slab-2push cv-room ;
: cv-univ-line ( c-addr u -- ) cv-line s" universe" cv-pair ;
: cv-used-line ( c-addr u -- ) 2dup cv-univs cv-listed? if cv-univ-line else 2drop then ;
: cv-own-line ( c-addr u -- ) \ unless a `universe` name, written with those
  2dup parse-universes text-among? if 2drop else cv-univ-line then ;
: cv-by-name ( a-addr1 a-addr2 -- n ) >r 2@ r> 2@ compare ;
: cv-rest ( -- a-addr n ) \ the names after the theorem's own
  cvi cvi-own @ dup cv-univs slab-at cv-univs slab-count rot - ;
: cv-rest-sorted ( -- a-addr n )
  2 cells ['] cv-by-name cv-univ-sort sorter-init cv-room
  cv-rest 2dup cv-univ-sort sort-records cv-room ;
: cv-universe-lines ( -- )
  parse-universes ['] cv-used-line pairs-each
  0 cv-univs slab-at cvi cvi-own @ ['] cv-own-line pairs-each
  cv-rest-sorted ['] cv-own-line pairs-each ;
\ The theorem's full name, held in cv-names while it is converted.
: cv-full! ( c-addr u -- ) cv-kept cv cv-full 2! ;

\ ---- The names kept: the texts of the identifiers that stopped the
\ statement (for x.f, x).
2 cells context-slab: cv-autos
16 constant cv-autos-most
: cv-auto-text ( ident -- c-addr u ) cv-text dotted-first ;
: cv-kept? ( c-addr u -- flag ) cv-autos cv-listed? ;
: cv-keep-ident ( ident -- outcome ) \ its text kept; the first one's place too
  cv-autos slab-count 0= if dup cvi cvi-first ! then cv-auto-text cv-autos slab-2push ;
: cv-new-name? ( -- flag ) cv cv-at @ cv-auto-text cv-kept? 0= ; \ the one stopped at
\ The statement stopped at a name not kept, room for it: kept, true. A
\ name kept again is one the binders Lean added do not hold.
: cv-bindable? ( -- flag )
  cv cv-why @ cv-unknown = cv cv-stating @ and cv cv-at @ cv-ident? and
  cv-autos slab-count cv-autos-most < and dup if drop cv-new-name? then
  dup if drop cv cv-at @ cv-keep-ident ok? then ;
: cv-again? ( code -- code flag ) dup cv-throw = if cv-bindable? else false then ;
: cv-once ( in decl xt -- in decl xt code ) \ one try: its refusal's code, or 0
  0 cv-names-back >r 2dup r@ catch dup if nip nip then r> swap ;
: cv-tries ( in decl xt -- in decl code ) \ again while a refusal keeps a name
  0 cv-autos slab-cut begin cv-once cv-again? while drop repeat nip ;

\ ---- The stored type's binders: the text's own among them.
texts-begin texts+ Lean.Parser.Term.explicitBinder Lean.Parser.Term.implicitBinder
texts+ Lean.Parser.Term.strictImplicitBinder Lean.Parser.Term.instBinder
texts-end constant cv-group-kinds   \ a binder group's kind, Lean's numbering
texts-begin texts+ explicit: implicit: strict-implicit: instance: texts-end
constant cv-kind-words
: cv-group-kind ( group -- kind ) ['] cv-kind? cv-group-kinds texts-index ;
: cv-ident-text ( stx -- c-addr u ) dup cv-ident? if cv-text else drop 0 0 then ;
: cv-stored ( i -- n-addr n-u kind true | false ) cv cv-full 2@ rot cv-binder ;
: cv-binders# ( -- n ) 0 begin dup cv-stored while drop 2drop 1+ repeat ;
\ The text's binders, a name each with its group's kind (an instance
\ with no name: one, its name empty; a hole's name is empty too).
: cv-head! ( c-addr u addr -- ) dup >r cvh-name 2! cvi cvi-kind @ r> cvh-kind ! ;
: cv-head+ ( c-addr u -- ) 1 cv-own slab-claim cv-room cv-own slab-at cv-head! ;
: cv-name-head ( name -- ) cv-binder-id cv-ident-text cv-head+ ;
: cv-unnamed? ( names -- flag ) cvi cvi-kind @ 3 = swap cv-absent? and ;
: cv-group-heads ( group -- )
  dup cv-group-kind cvi cvi-kind ! 1 stx-get
  dup cv-unnamed? if drop 0 0 cv-head+ else ['] cv-name-head cv-each then ;
: cv-heads-of ( sig -- m )
  cv-own slab-clear 0 stx-get ['] cv-group-heads cv-each cv-own slab-count ;
\ Stored binder p+j is the text's binder j: the same kind and name (both
\ empty for a hygienic one).
: cv-same-binder? ( n-addr n-u kind j -- flag )
  cv-own slab-at tuck cvh-kind @ = if cvh-name 2@ compare 0= else drop 2drop false then ;
: cv-fits-at? ( p j -- flag ) \ stored binder p+j (one of them) is the text's binder j
  dup >r + cv-stored drop r> cv-same-binder? ;
: cv-fits? ( p -- flag )
  cvi cvi-m @ 0 ?do dup i cv-fits-at? 0= if drop false unloop exit then loop drop true ;
: cv-fit ( p -- ) \ counted, the first kept
  dup cv-fits? 0= if drop exit then cvi cvi-count @ 0= if dup cvi cvi-p ! then
  drop 1 cvi cvi-count +! ;
: cv-offsets ( m n -- ) \ every place the m binders fit among the n stored
  over cvi cvi-m ! swap - 1+ 0 max 0 cvi cvi-count ! 0 ?do i cv-fit loop ;
\ No binders shown (the library lacks the theorem, or the text's fit
\ nowhere): the theorem stops at the first name kept, as before; they fit
\ in two places: it stops there too, for Lean's are not known.
: cv-stop-kept ( why -- ) cvi cvi-first @ swap cv-stop ; \ at the first name kept
: cv-unshown ( -- ) cv-unknown cv-stop-kept ;
: cv-one-place ( -- p )
  cvi cvi-count @ dup 0= if cv-unshown then
  1 > if c" binders Lean added that the text's own fit in two places" cv-stop-kept then
  cvi cvi-p @ ;
\ With no binder written: up to the last a kept name names, and the
\ instance binders right after it, named or not.
: cv-named? ( i -- flag ) cv-stored 2drop cv-kept? ; \ i below cv-binders#
: cv-last-named ( n -- p ) 0 swap 0 ?do i cv-named? if drop i 1+ then loop ;
: cv-instance-binder? ( i -- flag ) cv-stored if 3 = nip nip else false then ;
: cv-instances-after ( p -- p' ) begin dup cv-instance-binder? while 1+ repeat ;
: cv-added# ( sig -- p ) \ the binders Lean added before the text's
  cv-binders# dup 0= if cv-unshown then swap cv-heads-of ?dup
  if swap cv-offsets cv-one-place else cv-last-named cv-instances-after then ;
\ ---- Writing them: universes, then a line a binder, each a local.
: cv-writable ( c-addr u -- c-addr u ) 2dup cv-name-why ?dup if cv-stop-kept then ;
\ In a theorem of two universes or more, a stored one that neither the
\ text nor a `universe` in scope names was a level metavariable while
\ Lean elaborated, an auto-bound binder's ({α : ?T}, TermElabM.lean:
\ 2000-2003), named u_1, u_2 only after, as the statement meets them
\ (MetavarContext.lean:1462-1479). Until then Level.normalize orders
\ metavariables by their creation, not by name (Level.lean:293; a
\ constant's are made last first, Meta/Basic.lean:929-931), so Lean's
\ `max (succ u_2) (succ u_1)` is the other order by name. Such a
\ universe is not declared; its binder is written `_`
\ (cli/convert-stored.fs), for the front end to make and name the
\ metavariables as Lean. With one universe no order can differ.
: cv-multi? ( -- flag ) cv cv-full 2@ 1 cv-universe dup if nip nip then ;
\ A name levelMVarToParam gives: u_ and a number (mkParamName,
\ MetavarContext.lean:1451-1460; the front end's elv-names).
: cv-mvar-name? ( c-addr u -- flag )
  2dup 2 min s" u_" compare if 2drop false else 2 /string decimal-digits? then ;
: cv-left? ( c-addr u -- flag ) \ such a name, named neither by the text nor a `universe`
  2dup cv-univs cv-listed? if 2drop false exit then
  2dup parse-universes text-among? if 2drop false else cv-mvar-name? then ;
: cv-stored-univ+ ( c-addr u -- )
  cv-multi? if 2dup cv-left? if 2drop exit then then cv-writable cv-univ-text+ ;
: cv-stored-universes ( -- )
  0 begin dup >r cv cv-full 2@ r> cv-universe
  while cv-keep cv-stored-univ+ 1+ repeat drop ;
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
: cv-any-kept? ( -- flag ) cv-autos slab-count 0<> ; \ names kept: binders Lean added
: cv-prefix ( sig -- sig ) \ the binders Lean added, when names were kept
  cv-any-kept? 0= if exit then
  cv-mark cvi cvi-base ! dup cv-added# 0 ?do i cv-binder-line loop ;
\ The universes known before the statement's: the theorem's own
\ (counted), then (forms.fs) those the text's sorts name, then, when
\ names were kept, the stored type's (but those left, cv-left?).
: cv-own-universes ( -- ) cv-univs slab-count cvi cvi-own ! ;
: cv-added-universes ( -- ) cv-any-kept? if cv-stored-universes then ;

base !   \ the BASE this file was loaded with
