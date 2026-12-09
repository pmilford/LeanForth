\ Discrimination-tree keys of the elaboration data (plan row FE1e1;
\ docs/design/FE1E_APPLICATIONS.md §3.1): the keys of Lean's instance tree,
\ as src/front/elab-data.fs reads them from a format-2 file, kept for the
\ instance table (FE1e3). A key is one of Lean's DiscrTree.Key: star,
\ other, arrow, a natural-number literal, a string literal, a constant
\ applied to n arguments, a projection of field i of a structure applied
\ to n arguments -- or, in an instance the export lacks, a foreign key: a
\ constant, or a projection of a structure, that no declaration of the
\ library has, kept as text, which no query of the library can equal.
\ LeanForth-specific (Lean's keys over the importer stage's declaration
\ numbers). Untrusted.
\
\ Keys are numbered from 0 in the order kept. Reading them, for any key k
\ below elab-keys# (unchecked):
\   elab-key-tag ( k -- tag )     elab-key-star, -other, -lit, -str,
\                                 -const, -arrow, -proj or -foreign
\   elab-key-star? ( k -- flag )  whether it is the star
\   elab-key-decl ( k -- d )      a constant's or projection's declaration
\   elab-key-idx ( k -- i )       a projection's field
\   elab-key-arity ( k -- n )     Lean's Key.arity: the terms that follow
\                                 k in a path (a constant's arguments; a
\                                 projection's plus one, its structure;
\                                 arrow 1, its domain; a foreign key's
\                                 arity field, which is Lean's; 0
\                                 otherwise)
\   elab-key-text ( k -- c-addr u ) a literal's decimal digits (canonical:
\                                 no sign, no leading zero), a string
\                                 literal's bytes, a foreign key's name
\                                 as elab-data.fs encodes it; valid
\                                 until texts are next added
\   elab-key= ( k1 k2 -- flag )   Lean's equality of keys (Key's BEq);
\                                 texts compared byte for byte
\   elab-key-hash ( k -- h )      a 32-bit hash, equal for equal keys
\   elab-one-term? ( k n -- flag ) whether keys k .. k+n-1 are one term
\                                 in Lean's path order: each key followed
\                                 by as many terms as its arity
\   elab-term-end ( k -- k' )     the key after the one term that starts
\                                 at k (there must be one)
\ Making them (elab-data.fs): elab-key-new ( tag -- k outcome ) a key of
\ that tag, every field 0 (-1 when not ok); elab-key-ref! ( d k -- ) its
\ declaration, elab-key-arity! ( n k -- ) its arity field (a projection's
\ without the structure), elab-key-idx! ( i k -- ); a texted key's text
\ is every byte added between elab-key-text-start ( k -- ) and
\ elab-key-text-end ( k -- ), each run of bytes by elab-text-room
\ ( n -- addr outcome ), whose addr is valid until the next room, or by
\ elab-text-bytes ( c-addr u -- outcome ) and elab-text-u32 ( u --
\ outcome ) (a 32-bit field, lib/u32.fs's u32-le!); a foreign key's name
\ is its parts, first to last, each elab-text-str-part ( c-addr u --
\ outcome ) (0, the length and the bytes) or elab-text-num-part ( u --
\ outcome ) (1 and the number, below 2^32); elab-key-foreign-new ( name
\ n -- k outcome ) is the foreign key of the context's name (core/
\ names.fs) applied to n arguments (a constant the data lacks, as a
\ definition of the LeanForth text: front/discr-keys.fs), unsupported
\ for a number part of 2^32 or more; elab-keys-clear ( -- ) forgets every
\ key and text; elab-keys-mark
\ ( -- keys texts ) and elab-keys-drop ( keys texts -- ) forget those made
\ since the mark. A query's free variable has its own tag, elab-key-fvar
\ (its term in the declaration field), which no data key has. Outcomes (ADR 0008):
\ ok, or full when the heap has no room.
\ Comparing two paths, each one term (elab-one-term?; unchecked):
\   elab-keys-compare ( k n k' n' -- r ) elab-keys-same when they are
\                                 equal key for key; elab-keys-wider
\                                 when the first has a star wherever
\                                 they differ, over a term of the second
\                                 that is no star (Lean's no_index: the
\                                 export drops the annotation, so keys
\                                 recomputed from its types are
\                                 narrower than Lean's recorded ones;
\                                 docs/design/SIMP_DATA.md §4, the wide
\                                 rule); elab-keys-differ otherwise
\ Example: a recorded path HAdd.hAdd Nat Nat Nat * * * against the one
\ recomputed, HAdd.hAdd Nat Nat Nat * * 0, is wider; the other way round
\ it differs.
\
\ State: two context slabs: elab-keys (four cells a key: tag, arity
\ field, declaration or text offset, field index or text length) and
\ elab-texts (bytes). Requires lib/slab.fs and hash32.fs through lib.fs
\ and context.fs, lib/u32.fs and core/names.fs. Loads in decimal
\ whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/hash32.fs
require ../lib/u32.fs
require ../core/names.fs

0 constant elab-key-star    1 constant elab-key-other   2 constant elab-key-lit
3 constant elab-key-str     4 constant elab-key-const   5 constant elab-key-arrow
6 constant elab-key-proj    7 constant elab-key-foreign 8 constant elab-key-fvar

begin-structure /ek
  field: ek-tag   field: ek-arity   \ the head: equal keys have equal heads
  field: ek-ref                     \ the declaration, or the text's offset
  field: ek-extra                   \ a projection's field, or the text's length
end-structure
/ek context-slab: elab-keys
1 chars context-slab: elab-texts

: ek ( k -- addr ) elab-keys slab-at ;
: elab-keys# ( -- n ) elab-keys slab-count ;
: elab-key-tag ( k -- tag ) ek ek-tag @ ;
: elab-key-star? ( k -- flag ) elab-key-tag elab-key-star = ;
: elab-key-decl ( k -- d ) ek ek-ref @ ;
: elab-key-idx ( k -- i ) ek ek-extra @ ;
\ Arrow (its domain) and a projection (its structure) add one term.
: ek-more ( tag -- n ) elab-key-arrow elab-key-proj one-of2? negate ;
: elab-key-arity ( k -- n ) ek dup ek-arity @ swap ek-tag @ ek-more + ;
: ek-texted? ( tag -- flag )
  elab-key-lit elab-key-str elab-key-foreign one-of3? ;
: elab-key-text ( k -- c-addr u ) ek dup ek-ref @ elab-texts slab-at swap ek-extra @ ;

\ Equality: the heads (tag, arity field), then the texts of a texted key,
\ else the other two fields.
: ek-head= ( k1 k2 -- flag ) ek swap ek [ 2 cells ] literal tuck compare 0= ;
: ek-cells= ( k1 k2 -- flag ) ek swap ek /ek tuck compare 0= ;
: ek-texts= ( k1 k2 -- flag ) elab-key-text rot elab-key-text compare 0= ;
: elab-key= ( k1 k2 -- flag )
  2dup ek-head= 0= if 2drop false exit then
  over elab-key-tag ek-texted? if ek-texts= else ek-cells= then ;
: ek-head-hash ( k -- h ) ek dup ek-tag @ hash-fmix swap ek-arity @ hash-step ;
: ek-rest-hash ( k -- h )
  dup elab-key-tag ek-texted? if elab-key-text hash-bytes exit then
  ek dup ek-ref @ hash-fmix swap ek-extra @ hash-step ;
: elab-key-hash ( k -- h ) dup ek-head-hash swap ek-rest-hash hash-step ;

\ One term: open counts the terms still to come; it must stay above 0
\ until the last key and be 0 after it.
: ek-term-step ( open k -- open' ) elab-key-arity + 1- ;
: elab-one-term? ( k n -- flag )
  1 -rot over + swap ?do
    dup 0= if drop unloop false exit then i ek-term-step
  loop 0= ;
: elab-term-end ( k -- k' ) 1 begin over ek-term-step swap 1+ swap dup 0= until drop ;

\ Comparing two paths: the second walked key by key beside the first's
\ next key k. An equal key steps both by one; a star of the first over a
\ term of the second that is no star steps the second past that term. m
\ counts the first's keys not found equal, its stars that covered a
\ term: 0 at the end is the same path, more a wider one (below 0 the
\ first ran past its end: it was no term).
0 constant elab-keys-same   1 constant elab-keys-wider   2 constant elab-keys-differ
: ek-covers? ( k i -- flag ) elab-key-star? 0= swap elab-key-star? and ;
: ek-term-span ( i -- u ) dup elab-term-end swap - ;
\ -1 when key k equals key i, the keys of the term at i when k covers
\ it, else 0.
: ek-class ( k i -- c ) 2dup ek-covers? if nip ek-term-span else elab-key= then ;
: ek-take ( k m -- k+1 m k ) swap 1+ swap over 1- ;   \ the first's next key
: ek-count ( m c -- m' u ) tuck 0< + swap abs ;     \ an equal key counted
: ek-walk ( k m end' k' -- m' true | false )   \ false at the first difference
  ?do ek-take i ek-class ?dup 0= if 2drop false unloop exit then ek-count +loop
  nip true ;
: ek-verdict ( m -- r )
  dup 0< if drop elab-keys-differ exit then 0> elab-keys-wider and ;
: elab-keys-compare ( k n k' n' -- r )
  bounds ek-walk if ek-verdict else elab-keys-differ then ;

\ Making keys and texts.
: elab-key-new ( tag -- k outcome )
  1 elab-keys slab-claim dup ok? 0= if nip nip no-result exit then
  drop tuck ek dup /ek erase ek-tag ! outcome-ok ;
: elab-key-ref! ( x k -- ) ek ek-ref ! ;
: elab-key-arity! ( n k -- ) ek ek-arity ! ;
: elab-key-idx! ( i k -- ) ek ek-extra ! ;
: elab-text-room ( n -- addr outcome )
  elab-texts slab-claim dup ok? if swap elab-texts slab-at swap else nip no-result then ;
: ek-texts# ( -- n ) elab-texts slab-count ;
: elab-key-text-start ( k -- ) ek-texts# swap ek ek-ref ! ;
: elab-key-text-end ( k -- ) ek dup ek-ref @ ek-texts# swap - swap ek-extra ! ;
: elab-text-bytes ( c-addr u -- outcome )
  dup elab-text-room ok-then? if swap move outcome-ok else nip nip then ;
: elab-text-u32 ( u -- outcome )
  4 elab-text-room ok-then? if u32-le! outcome-ok else nip then ;
: elab-text-str-part ( c-addr u -- outcome )
  0 elab-text-u32 ok-then2? 0= if exit then
  dup elab-text-u32 ok-then2? if elab-text-bytes then ;
: elab-text-num-part ( u -- outcome ) 1 elab-text-u32 ok-then? if elab-text-u32 then ;
\ A foreign key of a name: its parts, first to last (part j is the
\ ancestor depth-1-j components up).
: ek-num-part ( u -- outcome )
  dup u32-mask u> if drop outcome-unsupported else elab-text-num-part then ;
: ek-part ( id -- outcome )
  dup lf-name-str? if lf-name-text elab-text-str-part exit then
  lf-name-payload ek-num-part ;
: ek-part-at ( name j -- name outcome )
  over lf-name-depth swap - 1- over swap lf-name-ancestor ek-part ;
: ek-name-text ( k name -- k outcome )
  over elab-key-text-start ['] lf-name-depth ['] ek-part-at ok-each-of ;
: elab-key-foreign-new ( name n -- k outcome )
  elab-key-foreign elab-key-new ok-then? 0= if nip nip no-result exit then
  tuck elab-key-arity! swap ek-name-text ok-then? if dup elab-key-text-end outcome-ok
  else no-result then ;
: elab-keys-clear ( -- ) elab-keys slab-clear elab-texts slab-clear ;
\ Keys made for a while (front/discr-keys.fs's paths and query keys): a
\ mark of the keys and texts so far, and forgetting all made after it.
: elab-keys-mark ( -- keys texts ) elab-keys# ek-texts# ;
: elab-keys-drop ( keys texts -- )
  elab-texts slab-cut elab-keys slab-cut ;

base !   \ the BASE this file was loaded with
