\ Natural-number literals (plan task 5.2.3; ADR 0014 K7, rules L1-L3):
\ Lean's Expr.lit (.natVal n). LeanForth stores one as a leaf, tag
\ lf-tag-lit, whose second field is the number of limbs of n (lib/
\ bignum.fs's limbs: cells, least significant first, the top one not
\ zero, so 0 has none) and whose first field is the index of its limbs
\ in this context's limb slab (lf-lit-limbs), or 0 for n = 0. Term fields
\ are 32 bits wide (terms.fs), so even a one-limb n is kept in the slab
\ (compact-store plan step S3; before, it was the first field). The
\ representation is unique, so two literals are
\ Lean's == exactly when their counts and limbs are (lf-lit-same?). A
\ literal is a leaf of its own: every pass treats it as a closed term
\ without levels, as Lean's passes treat Expr.lit. The limbs live in the
\ context that made the literal, as its terms do (terms.fs), a node after
\ its limbs, and are given back only with the terms or after them: so a
\ place is always older than a node that names it, and no node outlives
\ its limbs. A check's are
\ charged to its memory limit and given back with its scratch (the
\ input's slab marks, core/input.fs; review rvRS F3), while a rollback
\ within a check leaves them (unreferenced) in the slab. String
\ literals stay unsupported forms (core/unsupported-forms.fs, U2).
\ Within a check equal literals have one place, so they are one node (the
\ sharing below; ADR 0014 Amendment 13).
\ Untrusted [import][kernel] data; nothing here checks types. But the
\ kernel trusts that two numbers never share a place: lf-lit-at?.
\ State: the limb slab and the table of places, members of the checker
\ context.

require ../lib/lib.fs
require ../lib/json.fs
require ../lib/bignum.fs
require ../lib/slab.fs
require ../lib/memo.fs
require ../lib/bytes.fs
require ./generation-handles.fs
require ./terms.fs

11 constant lf-tag-lit
\ An input literal of a term view (terms.fs) has its limbs in the leaf table.
lf-tag-lit tag-nat lf-term-input-leaf-tag
1 cells context-slab: lf-lit-limbs

\ A worker sharing another context's fed input (shared input, ADR 0016
\ S8; import/feed.fs's lf-feed-shared) copies that context's limbs into
\ its own empty slab, so that the input literals' fields name the same
\ limbs (a few kilobytes: 261 cells for Mathlib's first sixth); ok,
\ invalid or full as terms.fs's lf-slab-copy-in.
: lf-lit-copy ( source -- outcome ) lf-lit-limbs swap lf-slab-copy-in ;
: lf-lit-leaf? ( node -- flag ) lf-term-tag@ lf-tag-lit = ;
\ A literal leaf's payload in its slab: the address of its first entry
\ (the leaf's first field; valid until the slab grows) and its count (the
\ second); string-literals.fs's bytes too. The limbs of a literal leaf.
: lf-lit-payload ( leaf slab -- addr n )
  over lf-term-first@ swap slab-at swap lf-term-second@ ;
: lf-lit-vector ( leaf -- addr n ) lf-lit-limbs lf-lit-payload ;
\ A literal's bit length, 0 for 0.
: lf-lit-bits ( leaf -- n ) lf-lit-vector limbs-bits ;
\ Lean's ==, Nat.beq: the same count and limbs.
: lf-lit-limbs= ( a1 a2 n -- flag ) cells tuck compare 0= ;
: lf-lit-same? ( a b -- flag )
  lf-lit-vector rot lf-lit-vector rot over <> if 2drop drop false exit then
  lf-lit-limbs= ;
\ The value of a literal of at most one limb.
: lf-lit-small? ( leaf -- flag ) lf-term-second@ 2 < ;
: lf-lit-cell ( leaf -- u )
  dup lf-term-second@ if lf-term-first@ lf-lit-limbs slab-at @ else drop 0 then ;
\ Whether a literal is above the cell value u (unsigned); one of more than
\ one limb always is (review s3a-decide B5: the bounds of counts and
\ exponents).
: lf-lit-u> ( leaf u -- flag )
  over lf-lit-small? if swap lf-lit-cell u< else 2drop true then ;

\ A literal from n normalized limbs at addr: the first field, the limbs
\ kept in the slab when n is 1 or more (ok, or full). The limbs are
\ charged to a check's memory limit (scratch-meter.fs; full past it) and
\ given back with its scratch (core/input.fs's lf-input-rollback; review
\ rvRS F3).
: lf-lit-claim ( n -- i outcome )
  dup cells lf-meter-charge if lf-lit-limbs slab-claim else drop -1 outcome-full then ;
: lf-lit-kept ( addr n -- first outcome )
  dup lf-lit-claim ok-then? 0= if nip nip no-result exit then
  dup >r lf-lit-limbs slab-at swap cells move r> outcome-ok ;
\ The n limbs from place first lie in the slab, the top one not 0. (Unsigned: a sum past
\ the largest cell lies outside too.)
: lf-lit-span? ( first n -- flag )
  over 0< if 2drop false exit then
  + lf-lit-limbs slab-count 2dup u> if 2drop false exit then
  drop 1- lf-lit-limbs slab-at @ 0<> ;

\ A check's literals by their limbs, one table per context, emptied when
\ a check begins: a literal made again takes the place it has, so equal
\ literals are one node, as Lean's == makes them one key (expr_maps.h
\ 13-17). It holds the literals the check computed or audited, no others:
\ then its steps and bytes do not depend on the rest of the input. The key
\ is a hint and an entry may be stale (its place given back, and taken
\ again by another number): a place counts only when it lies in the slab
\ and the limbs there are the ones asked for. No room for an entry, or no
\ table, is a miss: a literal then takes a new place.
/memo context-record: lf-lit-table   \ (limb or hash of limbs, count) -> place
:noname ( -- ) lf-lit-table memo-free ; context-teardown
: lf-lit-forget ( -- )
  2 1 lf-lit-table memo-ready drop ['] lf-meter-admit lf-lit-table memo-admit! ;
\ How many, for the check's memory limit (kernel/check-declaration.fs).
: lf-lit-entries ( -- n ) lf-lit-table memo-count ;
: lf-lit-key ( addr n -- k n )
  dup 1 = if swap @ swap else tuck 0 -rot ['] fnv-step cells-each swap then ;
\ Whether place i holds exactly these limbs. The word that must be right:
\ a wrong yes makes two numbers one node.
: lf-lit-at? ( addr n i -- flag )
  2dup swap lf-lit-span? 0= if 2drop drop false exit then
  lf-lit-limbs slab-at swap lf-lit-limbs= ;
: lf-lit-find ( addr n -- i true | false )
  2dup lf-lit-key lf-lit-table memo@ 0= if 2drop false exit then
  dup >r lf-lit-at? r> swap dup 0= if nip then ;
: lf-lit-placed ( first n -- addr n ) swap lf-lit-limbs slab-at swap ;
: lf-lit-note ( first n -- ) over swap lf-lit-placed lf-lit-key lf-lit-table memo! drop ;
\ An input literal the audit reached: its place, unless one is known.
: lf-lit-enter ( first n -- )
  dup 0= if 2drop exit then
  2dup lf-lit-placed lf-lit-find if 2drop drop else lf-lit-note then ;
\ The place of a number computed: the one known, or a new one.
: lf-lit-shared ( addr n -- first outcome )
  2dup lf-lit-find if nip nip outcome-ok exit then
  tuck lf-lit-kept ok-then? 0= if nip no-result exit then
  2dup swap lf-lit-note nip outcome-ok ;
\ The first field for n limbs at addr: 0 for 0, which has none, else the
\ place xt gives them.
: lf-lit-field ( addr n xt -- first outcome )
  over 0= if 2drop drop 0 outcome-ok else execute then ;
: lf-lit-first ( addr n -- first outcome ) ['] lf-lit-shared lf-lit-field ;
: lf-hterm-lit ( addr n -- index identity true | false )
  dup >r lf-lit-first ok-then? 0= if r> 2drop false exit then
  lf-tag-lit swap r> lf-term-add lf-hterm-result ;
\ A literal from a number of lib/bignum.fs.
: lf-hterm-big ( big -- index identity true | false ) big-vector lf-hterm-lit ;
\ A literal of one cell's value, its limb passed through a cell of the
\ context.
1 cells context-record: lf-lit-one
: lf-hterm-cell ( u -- index identity true | false )
  lf-lit-one ! lf-lit-one dup @ 0<> 1 and lf-hterm-lit ;

\ Fields of a well-formed literal leaf (the audit,
\ core/constant-term-boundary.fs): a count of 0 with 0, or of 1 and more
\ limbs in the slab, the top one not 0. A sound one is entered in the
\ check's table.
: lf-lit-fields? ( first second -- flag )
  dup 0< if 2drop false exit then
  dup 0= if drop 0= exit then lf-lit-span? ;
: lf-lit-check ( first second walk -- outcome )
  drop 2dup lf-lit-fields? if lf-lit-enter outcome-ok else 2drop outcome-invalid then ;

\ Scratch arenas on the heap for one computation (kernel/reduce-nat.fs,
\ the importer): the arena record and its memory in one block of cells.
: lf-lit-arena ( cells -- arena outcome )
  cells dup /big-arena + allocate if 2drop -1 outcome-full exit then
  dup >r /big-arena + swap r@ big-arena-init r> outcome-ok ;
: lf-lit-arena-free ( arena -- ) free drop ;
\ A literal leaf copied into arena as a number.
: lf-lit>big ( leaf arena -- big outcome )
  >r lf-lit-vector dup r@ arena-claim 0= if 2drop r> drop outcome-full no-result exit then
  >r r@ big-limbs swap cells move r> r> drop outcome-ok ;
\ The number whose decimal digits are at addr u, read into a fresh arena
\ and given to xt ( big -- i*x true | false ); false for text that is not
\ digits, or with no room. The arena is freed after.
: lf-lit-decimal-by ( addr u xt -- i*x true | false )
  >r dup 9 / 8 + lf-lit-arena ok? 0= if drop 2drop r> drop false exit then
  >r r@ decimal>big ok? if 2r@ drop execute else drop false then
  r> lf-lit-arena-free r> drop ;
\ The literal whose decimal digits are at addr u (the importer): as a
\ handle, or false for text that is not digits, or no room.
: lf-hterm-decimal ( addr u -- index identity true | false )
  ['] lf-hterm-big lf-lit-decimal-by ;
\ The same literal's fields, its limbs kept in the slab but no node made:
\ an input literal of a term view (terms.fs), whose node is the tier's. It
\ takes a place of its own always.
: lf-lit-input ( addr n -- first outcome ) ['] lf-lit-kept lf-lit-field ;
: lf-lit-fields-big ( big -- first n true | false )
  big-vector tuck lf-lit-input ok? if swap true else 2drop false then ;
: lf-lit-decimal ( addr u -- first n true | false )
  ['] lf-lit-fields-big lf-lit-decimal-by ;
