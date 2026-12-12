\ The syntax store of natural LeanForth (ADR 0021 D8; plan task FE1a): the
\ trees the natural reader builds (reader.fs), shaped like Lean's syntax
\ after macro expansion, which the elaborator will read (plan FE1e). Each
\ node has a kind, three fields and its position in the author's text
\ (line * 65536 + column, author/source.fs). Kinds and fields:
\   syn-k-const   a: the declaration of the run it names (author/constants.fs)
\   syn-k-var     a: its binder's name (a name ID), which the elaborator
\                 looks up in the local context, as Lean resolves a name
\                 b: its binder's type node as written (the binder kinds
\                 of a variable applied to arguments: syn-pi-kind)
\   syn-k-num     a: the numeral's value (Lean's num literal, an OfNat numeral)
\   syn-k-app     a: the function node  b: the number of arguments, which
\                 are the a fields of the syn-k-arg nodes right after it
\   syn-k-arg     a: one argument node of the application before it
\   syn-k-binop   a: Lean's function name (a name ID)  b, c: the operands
\                 (Lean's binop% f a b)
\   syn-k-binrel  the same for a relation (Lean's binrel% f a b)
\   syn-k-hyp     a: the name of a hypothesis a tactic introduces  b: its
\                 argument in the tactic record (tactic-syntax.fs)
\   syn-k-rightact  as binop% for Lean's rightact% f a b (x ^ n): the
\                 right operand acts on the left one and is elaborated
\                 apart (Elab/Extra.lean, toTree's processLeaf)
\   syn-k-hole    _, Lean's hole (plan row TB2, batch 3b)  b: a type
\                 ascribed to it when c is true (calc's first hole,
\                 Lean's (_ : T): syn-ascribe! ( type node -- ),
\                 syn-ascribed? ( node -- type true | false ))
\   syn-k-synthetic  ?_ or ?: NAME, Lean's syntheticHole  a: the name
\                 (a name ID), 0 for ?_
\   syn-k-anon    << a b >>, Lean's anonymous constructor ⟨a, b⟩ (plan
\                 row TB2, batch 3c)  b: the number of items, which are
\                 the a fields of the syn-k-arg nodes right after it, as
\                 an application's arguments
\   syn-k-universe  a universe parameter's name taken as an operand (u 1
\                 +, u v max; statement slice A)  a: its level (a
\                 parameter of core/levels.fs)
\   syn-k-sort    Prop, Sort or Type (Lean's sort, elabSort, elabTypeStx)
\                 a: the level's node, or -1 for none  b: 1 for Type (one
\                 successor more), 0 for Sort and Prop
\   syn-k-level-op  u v max or u v imax, a universe level's max or imax
\                 a: the level tag (core/levels.fs)  b, c: the operands
\   syn-k-binder  a binder inside a term (statement slice B)  a: its name
\                 (a name ID, 0 for _)  b: its kind (present/binder-table.fs)
\                 c: its type's node; at its binder word
\   syn-k-forall  Lean's ∀ x : T, body (forall or ∀ closing the binder)
\                 b: the binder's node  c: the body's node
\   syn-k-fun     Lean's fun (x : T) => body (fun or λ), b and c as forall's
\   syn-k-arrow   Lean's T → U (-> or →)  b: the domain  c: the range
\   syn-k-ascription  Lean's (e : T) (statement slice C: e T :)  b: the
\                 term's node  c: the type's node; at :
\   syn-k-str     Lean's string literal "s" (statement slice C: s" s")
\                 a: the literal's term (core/string-literals.fs), made
\                 as it is read
\   syn-k-explicit  Lean's @f (simp batch 8: @ NAME), the function of
\                 the application it makes  a: the name's node
\ So 0 n + n = is binrel% Eq (binop% HAdd.hAdd 0 n) n, and x y f, with f
\ taking two explicit arguments, is app f [x, y]. An operator's name is
\ Lean's hygienic one (HAdd.hAdd✝, Eq✝ in Lean's expansion): it always
\ means the global constant, so the elaborator (plan FE1e) resolves it at
\ the root, never through namespace, open or a local binder. Nodes are in a heap
\ store that grows up to a limit, only the heap's (plan task 6.2.0);
\ indices stay valid until syn-reset, which a new declaration does, and
\ addresses until the next node. Untrusted: a tree says what was written,
\ never what it means; the kernel checks whatever the elaborator makes.
\ Words: syn-reset, syn-new ( kind pos -- node true | false ), syn-arg-new
\ ( node -- true | false ), syn-slots ( node n -- flag ) n more argument
\ slots made (false when the heap refuses one), syn-node-new ( n kind pos
\ -- node true | false ) a node and its n slots, syn-arg! ( node i arg -- )
\ fills slot i, syn-last! ( node arg -- node ) its last slot (plan row
\ TB2, batch 3c: ⟨ ⟩ nodes the elaborator and by-exists[ make), the
\ setters syn-a! syn-b! syn-c! ( node x --
\ node ), the readers syn-kind@ syn-a@ syn-b@ syn-c@ syn-at@ ( node -- x ),
\ syn-arg ( node i -- arg ), syn-count ( -- n ), syn-valid? ( node -- flag ),
\ syn-hole? ( node -- flag ) (a hole of either kind: Lean's isHole),
\ syn-ascription? ( node -- flag ) (Lean's isTypeAscription),
\ syn-binder? ( node -- flag ) (a forall, fun or arrow node), syn-pi?
\ ( node -- flag ), syn-pi-kind@ ( pi -- kind ) and syn-pi-kind ( node k
\ -- kind true | false ) (a type's binders as written),
\ syn-first-while ( node xt -- node' ) (down the first operands while xt holds),
\ syn-explicit? ( node -- flag ) (@f or an application of it: Lean's
\ isExplicit or isExplicitApp), syn-fn ( app -- node ) (the function
\ without its @), syn-plain-hole? ( node -- flag ) (Lean's hole _ itself).
\ State: the store header syn-store, a member of the checker context
\ (ADR 0009) whose block is on the heap, freed by its teardown word.

require ../lib/lib.fs

1 constant syn-k-const
2 constant syn-k-var
3 constant syn-k-num
4 constant syn-k-app
5 constant syn-k-arg
6 constant syn-k-binop
7 constant syn-k-binrel
8 constant syn-k-hyp
9 constant syn-k-rightact
10 constant syn-k-hole
11 constant syn-k-synthetic
12 constant syn-k-anon
13 constant syn-k-universe
14 constant syn-k-sort
15 constant syn-k-level-op
16 constant syn-k-binder
17 constant syn-k-forall
18 constant syn-k-fun
19 constant syn-k-arrow
20 constant syn-k-ascription
21 constant syn-k-str
22 constant syn-k-explicit

begin-structure /syn
  field: syn-kind
  field: syn-a
  field: syn-b
  field: syn-c
  field: syn-at        \ position in the author's text
end-structure

store-header context-record: syn-store
16 constant syn-room
max-n store-header - /syn cell+ / constant syn-limit
: syn-make ( -- )
  syn-room /syn 0 syn-store store-heap-init ok? 0= abort" syntax: no heap"
  syn-limit syn-store store-limit! ok? 0= abort" syntax: limit" ;
' syn-make context-setup
:noname ( -- ) syn-store store-heap-free ; context-teardown

: syn-reset ( -- ) syn-store store-clear ;
: syn-count ( -- n ) syn-store store-count @ ;
: syn-valid? ( node -- flag ) syn-store store-valid? ;
\ Node node's record (unchecked: a node this store gave).
: syn-node ( node -- addr ) syn-store store-slot ;

\ A new node of kind at pos, its fields 0: false when the heap refuses.
: syn-fill ( kind pos addr -- ) dup /syn erase tuck syn-at ! syn-kind ! ;
: syn-new ( kind pos -- node true | false )
  syn-store store-ready ok? 0= if 2drop false exit then
  syn-store store-new-slot 0= if 2drop false exit then >r syn-fill r> true ;

\ Fields.
: syn-kind@ ( node -- kind ) syn-node syn-kind @ ;
: syn-a@ ( node -- x ) syn-node syn-a @ ;
: syn-b@ ( node -- x ) syn-node syn-b @ ;
: syn-c@ ( node -- x ) syn-node syn-c @ ;
: syn-at@ ( node -- pos ) syn-node syn-at @ ;
: syn-hole? ( node -- flag ) syn-kind@ syn-k-hole syn-k-synthetic one-of2? ;
: syn-ascription? ( node -- flag ) syn-kind@ syn-k-ascription = ;
: syn-binder? ( node -- flag ) syn-kind@ syn-k-forall syn-k-arrow 1+ within ;
\ @f (Lean's isExplicit) or an application of it (isExplicitApp); a
\ function without its @.
: syn-at-sign? ( node -- flag ) syn-kind@ syn-k-explicit = ;
: syn-explicit? ( node -- flag )
  dup syn-kind@ syn-k-app = if syn-a@ then syn-at-sign? ;
: syn-fn ( app -- node ) syn-a@ dup syn-at-sign? if syn-a@ then ;
\ Lean's hole _ itself (Parser.Term.hole): not ?_, nor calc's (_ : T).
: syn-plain-hole? ( node -- flag )
  syn-node dup syn-kind @ syn-k-hole = swap syn-c @ 0= and ;
\ A type's binders as written (statement slice B): a forall or an arrow;
\ its binder's kind (an arrow's 0, present/binder-table.fs's explicit
\ kind); the kind of the k-th (from 0), false past the last.
\ The node at the end of a chain of first operands (b) while xt ( node --
\ flag ) holds: the leaf of a left-nested operator, the base of u 1 + 2 +.
: syn-first-while ( node xt -- node' )
  begin 2dup execute while swap syn-b@ swap repeat drop ;
\ A type as written under its ascriptions: (T : S) is T (statement slice
\ C), as are a pi's body (syn-pi-body) and its binders' kinds.
: syn-bare ( node -- node' ) ['] syn-ascription? syn-first-while ;
: syn-pi-body ( pi -- node ) syn-c@ syn-bare ;
: syn-pi? ( node -- flag ) syn-kind@ syn-k-forall syn-k-arrow one-of2? ;
: syn-pi-kind@ ( pi -- kind )
  dup syn-kind@ syn-k-arrow = if drop 0 else syn-b@ syn-b@ then ;
: syn-pi-kind ( node k -- kind true | false )
  swap syn-bare swap
  begin over syn-pi? 0= if 2drop false exit then
  ?dup while 1- swap syn-pi-body swap repeat syn-pi-kind@ true ;
\ A type ascribed to a hole (b, c true), or none.
: syn-ascribe! ( type node -- ) syn-node true over syn-c ! syn-b ! ;
: syn-ascribed? ( node -- type true | false )
  syn-node dup syn-c @ if syn-b @ true else drop false then ;
: syn-a! ( node x -- node ) over syn-node syn-a ! ;
: syn-b! ( node x -- node ) over syn-node syn-b ! ;
: syn-c! ( node x -- node ) over syn-node syn-c ! ;

\ Applications: the arguments follow the node, one syn-k-arg node each,
\ made right after it (syn-arg-new, which also counts it).
: syn-arg-new ( app -- true | false )
  dup syn-at@ syn-k-arg swap syn-new 0= if drop false exit then
  drop dup syn-b@ 1+ syn-b! drop true ;
: syn-arg ( app i -- arg ) + 1+ syn-a@ ;
: syn-arg! ( app i arg -- ) >r + 1+ r> syn-a! drop ;
: syn-slots ( node n -- flag )
  0 ?do dup syn-arg-new 0= if drop false unloop exit then loop drop true ;
: syn-node-new ( n kind pos -- node true | false )
  syn-new 0= if drop false exit then tuck swap syn-slots dup 0= if nip then ;
: syn-last! ( node arg -- node ) over dup syn-b@ + swap syn-a! drop ;
