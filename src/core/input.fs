\ The input of a checking run (ADR 0012, E1): the declarations the
\ importer decoded, in input order, each with its name, kind, safety,
\ universe parameters, type and value roots and reducibility hint. They
\ point into the term, level, name and constant-reference stores, which
\ hold the decoded terms. Declaration i is the i-th added, counting from 0.
\
\ The importer (in phase 2 a test-only transport) adds declarations with
\ lf-input-add and ends loading with lf-input-end, which marks every input
\ store (store-mark), and the literals' limb and byte slabs (slab-mark;
\ review rvRS F3). From then on nothing may be added or written below
\ the marks: a check allocates its scratch above them, and
\ lf-input-rollback returns the stores and slabs to the marks after each
\ check, whatever its outcome. lf-input-intact? tells whether the input is still
\ as loading left it, as far as counts and identities show: every mark
\ still valid (no reset, nothing rolled back below it) and the name bytes
\ still there (their count not below the count when loading ended).
\ Records below the marks are never written again by any word; tests
\ check that with a digest. lf-input-add checks each record's ranges and
\ that its references are live, not its typing or scope.
\
\ Per context, shared by workers. ADR 0012 (E1) makes the input one
\ shared, read-only tier; the term, level, name and reference stores are
\ members of the checker context (lib/context.fs), so the input lives in
\ the context that loaded it, and so do its declarations and marks. A
\ check can run only in a context holding the input. A parallel check's
\ workers hold it by reading the loading context's in place (shared
\ input, ADR 0016 S8; lf-input-borrow below, import/feed.fs's
\ lf-feed-shared): its declarations, name index and inductive data
\ through copies of their headers, which they never write or free (the
\ stage's tier, the view's tables and the references likewise, in their
\ modules). lf-input-end records a fingerprint
\ of the input region: every input store's records, identities, count and
\ generation below its mark, then the name bytes in use and their count.
\ Two contexts that loaded the same input from a fresh start have the
\ same fingerprint, and an environment (kernel/environment.fs) is bound to
\ the fingerprint it was made over, so a context holding no input or a
\ different one fails closed.
\
\ The fingerprint's limits (ADR 0012, amended 2026-11-02): it guards
\ against mistakes, such as checking in a context that loaded another
\ input, not against forgery: FNV-style mixing is not a cryptographic
\ hash, and two different inputs can share one. It is computed once, when
\ loading ends; later changes are caught by lf-input-intact? as far as
\ counts and identities show, never by the fingerprint. Plan task 7.2.1
\ splits the stores into a shared input tier and per-context scratch.
\ Seal only after every context member is declared: a marked store whose
\ context moves no longer matches its mark.
\
\ Untrusted [import] data; part of the first checker's [kernel] path, not
\ yet through the review gate. A declaration may have any number of
\ universe parameters (plan task 6.2.0; Mathlib's most is 30): an
\ importer's record points at its own array of them, and lf-input-add
\ copies them into the input's cells (lf-input-more); lf-param-capacity,
\ 64, is no limit: only the number run records 0.1 report. The number of
\ declarations is a capacity setting (lf-input-capacity!). The
\ fingerprint also covers the references' universe arguments (their
\ pool) and, under a name view (names.fs), every input name's hash.
\ State: the declaration store lf-inputs (a heap store), the name index
\ lf-input-names and the inductive data lf-input-more (heap slabs), one
\ record, lf-input-state, and the importer's setting lf-input-room-cell
\ (below), all members of the checker context; written only
\ while loading and by
\ lf-input-reset, then read by every check in that context, and by every
\ worker that borrowed them (whose members then hold copies of their
\ headers, flagged in lf-input-state). The layout is host-specific and
\ never serialized.

require ../lib/lib.fs
require ../lib/slab.fs
require ../lib/store-columns.fs
require ./literals.fs
require ./string-literals.fs
require ../lib/bytes.fs
require ./terms.fs
require ./levels.fs
require ./names.fs
require ./constant-references.fs

32 constant lf-input-default
64 constant lf-param-capacity

\ Declaration kinds, as Lean's ConstantInfo; 0 is no kind.
1 constant lf-kind-definition
2 constant lf-kind-theorem
3 constant lf-kind-axiom
4 constant lf-kind-opaque
5 constant lf-kind-quotient
6 constant lf-kind-inductive
7 constant lf-kind-constructor
8 constant lf-kind-recursor
9 constant lf-kind-block         \ an empty inductive block (ADR 0016 amendment 1)
\ The kinds with a value: definition, theorem, opaque.
: lf-kind-valued? ( kind -- flag )
  lf-kind-definition lf-kind-theorem lf-kind-opaque one-of3? ;
\ Safety and reducibility hints, coded as the NDJSON reader codes them.
0 constant lf-safety-safe
1 constant lf-safety-unsafe
2 constant lf-safety-partial
0 constant lf-hint-opaque
1 constant lf-hint-abbrev
2 constant lf-hint-regular

begin-structure /lf-idecl
  field: lf-idecl-name      \ name ID, not anonymous
  field: lf-idecl-kind      \ lf-kind-...
  field: lf-idecl-safety    \ lf-safety-...
  field: lf-idecl-type      \ term index of the type
  field: lf-idecl-value     \ term index of the value, or -1 for none
  field: lf-idecl-hint      \ lf-hint-...; opaque for every kind but a definition
  field: lf-idecl-height    \ a regular hint's height, else 0
  field: lf-idecl-arity     \ number of universe parameters
  field: lf-idecl-params    \ an importer's record: the address of their name
                            \ IDs, in order (unused in the input's copy)
  field: lf-idecl-param-at  \ set by lf-input-add: where it put them, the
                            \ first of arity cells of lf-input-more
  field: lf-idecl-prev      \ set by lf-input-add: the declaration before it
                            \ of the same name, plus one; 0 for none
  field: lf-idecl-more      \ an inductive type, constructor or recursor: its
                            \ data's first cell in lf-input-more, plus one; else 0
  field: lf-idecl-block     \ a member of an inductive block: the block's
                            \ header cell in lf-input-more, plus one; else 0
end-structure

\ The declarations: a heap store growing up to a capacity that is a
\ setting of each context, as for terms (terms.fs); a new context starts
\ with lf-input-default.
store-header context-record: lf-inputs
: lf-inputs-make ( -- )
  lf-input-default /lf-idecl 0 lf-inputs store-heap-init ok? 0= abort" input: no heap" ;
' lf-inputs-make context-setup
:noname ( -- ) lf-inputs store-heap-free ; context-teardown
: lf-input-capacity ( -- n ) lf-inputs store-limit @ ;
: lf-input-capacity! ( n -- outcome ) lf-inputs store-limit! ;

\ The name index (ADR 0016 C4; ADR 0012 E5): for each name ID, the newest
\ declaration of that name plus one (0 for none), and in each declaration
\ the one before it of the same name (lf-idecl-prev); lf-input-add fills
\ both. When names are interned in a shared input tier (a name view,
\ names.fs), the declarations named n are exactly n's chain, so the
\ environment reads the chain instead of scanning every earlier
\ declaration (lf-input-indexed?); tests check that both agree. A heap
\ slab of cells, a member of the checker context with a teardown word.
/slab context-record: lf-input-names
\ A heap slab of cells for a context, of any length a cell can count.
: lf-input-cells-make ( slab -- ) >r 1 cells max-n 1 cells / r> slab-init drop ;
: lf-input-names-make ( -- ) lf-input-names lf-input-cells-make ;
' lf-input-names-make context-setup
:noname ( -- ) lf-input-names slab-free ; context-teardown
: lf-input-newest-cell ( name -- addr ) lf-input-names column-at ;
: lf-input-indexed? ( -- flag ) lf-name-viewed? ;

\ Inductive data (ADR 0015 B1; plan task 5.2.1a): the exported fields of
\ inductive types, constructors and recursors that the declaration record
\ has no room for, and each inductive block's header, as cells of one
\ heap slab, lf-input-more, written only while loading. A declaration's
\ lf-idecl-more and lf-idecl-block give its first cell and its block's
\ header (plus one; 0 for none). Lists are a count followed by the items.
\   block header  first member's declaration index, types, constructors,
\                 recursors (the members follow it in input order)
\   type          numParams numIndices numNested flags (bit 0 isRec, bit 1
\                 isReflexive) | all: count, names | ctors: count, names
\   constructor   induct cidx numParams numFields
\   recursor      numParams numIndices numMotives numMinors k (true or
\                 false) | all: count, names | rules: count, then per rule
\                 its constructor's name, nfields and right side (a term)
\ The numbers are the file's, never trusted: the checker of a block
\ computes its own and compares where Lean's replay compares (ADR 0015 B3,
\ B4). A heap slab of cells, a member of the checker context.
/slab context-record: lf-input-more
: lf-input-more-make ( -- ) lf-input-more lf-input-cells-make ;
' lf-input-more-make context-setup
:noname ( -- ) lf-input-more slab-free ; context-teardown
0 constant lf-hdr-first   1 constant lf-hdr-types   2 constant lf-hdr-ctors
3 constant lf-hdr-recs    4 constant /lf-hdr
0 constant lf-ity-params  1 constant lf-ity-indices  2 constant lf-ity-nested
3 constant lf-ity-flags   4 constant lf-ity-all
0 constant lf-ict-induct  1 constant lf-ict-cidx  2 constant lf-ict-params
3 constant lf-ict-fields  4 constant /lf-ict
0 constant lf-irc-params  1 constant lf-irc-indices  2 constant lf-irc-motives
3 constant lf-irc-minors  4 constant lf-irc-k  5 constant lf-irc-all
3 constant /lf-rule
1 constant lf-ity-rec-bit
2 constant lf-ity-reflexive-bit
\ Reading. Unchecked: the offsets are those lf-input-add accepted.
: lf-more-count ( -- n ) lf-input-more slab-count ;
: lf-more-cell ( k -- addr ) lf-input-more slab-at ;
: lf-more@ ( k -- x ) lf-more-cell @ ;
\ A declaration's data and its block's header: the address of the first
\ cell, or 0 for none.
\ A reference is its first cell's index plus one, 0 for none.
: lf-more-at ( ref -- addr|0 ) ?dup if 1- lf-more-cell else 0 then ;
: lf-idecl-data ( decl -- addr|0 ) lf-idecl-more @ lf-more-at ;
: lf-idecl-header ( decl -- addr|0 ) lf-idecl-block @ lf-more-at ;
\ Field k of a data record, and a list at addr: its items and count.
: lf-more-field ( addr k -- x ) cells + @ ;
: lf-more-list ( addr -- items n ) cell-count ;
\ The list after the one at addr.
: lf-more-next ( addr -- addr' ) dup @ 1+ cells + ;
\ A type's lists: all, then ctors; a recursor's all, then its rules.
: lf-ity-all@ ( data -- items n ) lf-ity-all cells + lf-more-list ;
: lf-ity-ctors@ ( data -- items n ) lf-ity-all cells + lf-more-next lf-more-list ;
: lf-irc-all@ ( data -- items n ) lf-irc-all cells + lf-more-list ;
: lf-irc-rules@ ( data -- rules n ) lf-irc-all cells + lf-more-next lf-more-list ;
\ Rule k of a rules list: its constructor's name, nfields and right side.
: lf-irc-rule ( rules k -- addr ) /lf-rule * cells + ;
\ A rule's three cells: its constructor's name, its fields, its right side.
: lf-irule-ctor ( rule -- name ) @ ;
: lf-irule-nfields ( rule -- n ) cell+ @ ;
: lf-irule-rhs ( rule -- root ) 2 cells + @ ;

5 constant lf-input-stores#
2 constant lf-input-slabs#
begin-structure /lf-inrec
  field: lf-inrec-sealed        \ true once loading has ended
  field: lf-inrec-name-bytes    \ name bytes in use when it ended
  field: lf-inrec-fingerprint   \ the input region's fingerprint then
  field: lf-inrec-borrowed      \ true: the declarations are another context's
  lf-input-stores# /store-mark * +field lf-inrec-marks
  lf-input-slabs# /slab-mark * +field lf-inrec-slab-marks
  field: lf-inrec-session       \ the session tier (names.fs) when it ended, or 0
  /tier-mark +field lf-inrec-tier-mark   \ then the session mark
  field: lf-inrec-stepping      \ true while a step adds declarations
  \ The input as the step found it (lf-input-open), for lf-input-unstep:
  lf-input-stores# /store-mark * +field lf-inrec-old-marks
  lf-input-slabs# /slab-mark * +field lf-inrec-old-slab-marks
  /tier-mark +field lf-inrec-old-tier-mark
  field: lf-inrec-old-print     \ the fingerprint
  field: lf-inrec-old-bytes     \ the name bytes in use
  field: lf-inrec-old-more      \ the inductive data's cells
  field: lf-inrec-old-names     \ the names under the view
  field: lf-inrec-old-pairs     \ the references' universe arguments
  field: lf-inrec-old-live      \ the term view's live end (terms.fs)
  field: lf-inrec-undoable      \ true from lf-input-open to lf-input-unstep
end-structure
/lf-inrec context-record: lf-input-state
\ Declarations read in place from another context (lf-input-borrow below):
\ the copies of its headers are erased, never freed, here first -- at a
\ reset, and before the teardown words above, which then find nothing.
: lf-input-borrowed? ( -- flag ) lf-input-state lf-inrec-borrowed @ ;
: lf-input-unborrow ( -- )
  lf-input-borrowed? 0= if exit then
  lf-inputs store-header erase lf-input-names /slab erase lf-input-more /slab erase
  false lf-input-state lf-inrec-borrowed ! ;
' lf-input-unborrow context-teardown

\ The room each check gets above the input (plan task 6.2.2; compact-store
\ plan step S5; import/feed.fs): the most term nodes, levels and constant
\ references, each, that a check may make; 0, the default of a new
\ context, sets no limit but memory's (and the 32-bit term numbers'), so a
\ check's scratch grows as it needs and is full only when the heap
\ refuses. A member of the checker context.
1 cells context-record: lf-input-room-cell
: lf-input-room! ( n -- ) lf-input-room-cell ! ;
: lf-input-room ( -- n ) lf-input-room-cell @ ;

\ The input stores, in the order of their marks.
create lf-input-stores ' lf-terms , ' lf-levels , ' lf-names , ' lf-crefs , ' lf-inputs ,
: lf-input-store ( k -- store ) cells lf-input-stores + @ execute ;
: lf-input-mark ( k -- mark ) /store-mark * lf-input-state lf-inrec-marks + ;
\ Its count, as a value: objects of input store k lie below it (for
\ readers such as the derivation log, which may not hold an address).
\ For the terms (k = 0) it is a term number: under an input view the
\ input nodes are below the store's own records (terms.fs); for the
\ references (k = 3) a reference number: a context that reads another's
\ (constant-references.fs's lf-cref-under) numbers its own above them.
3 constant lf-input-cref-k
: lf-input-mark-count ( k -- n )
  dup lf-input-mark mark-count @ swap case
    0 of lf-term-base + endof  lf-input-cref-k of lf-cref-base + endof endcase ;
\ Whether test ( mark store -- flag ) holds for every input store.
: lf-input-all? ( test -- flag )
  true lf-input-stores# 0 ?do over i lf-input-mark i lf-input-store rot execute and loop
  nip ;
: lf-input-bytes ( -- addr ) lf-input-state lf-inrec-name-bytes ;
: lf-input-sealed? ( -- flag ) lf-input-state lf-inrec-sealed @ true = ;
\ The literals' slabs, marked with the stores (review rvRS F3): the limbs
\ of natural-number literals (literals.fs) and the bytes of string
\ literals (string-literals.fs) that loading kept stay; a check's go back
\ with its scratch (lf-input-rollback), and its memory limit counts them
\ (lf-input-slab-bytes, kernel/check-declaration.fs).
create lf-input-slabs ' lf-lit-limbs , ' lf-str-bytes ,
: lf-input-slab ( k -- slab ) cells lf-input-slabs + @ execute ;
: lf-input-slab-mark ( k -- mark ) /slab-mark * lf-input-state lf-inrec-slab-marks + ;
: lf-input-slabs-all? ( xt -- flag )
  true lf-input-slabs# 0 ?do
    over i lf-input-slab-mark i lf-input-slab rot execute and loop nip ;
: lf-slab-marked? ( mark slab -- flag ) slab-mark ok? ;
: lf-slab-back? ( mark slab -- flag ) slab-rollback ok? ;
\ The units the literals of this check kept above the marks, in bytes.
: lf-input-slab-above ( k -- u )
  dup lf-input-slab dup slab-count swap slab-unit rot lf-input-slab-mark
  slab-mark-count @ rot swap - 0 max * ;
: lf-input-slab-bytes ( -- u ) 0 lf-input-slab-above 1 lf-input-slab-above + ;

\ The fingerprint: cells, then bytes, mixed in order with lib/bytes.fs's
\ fnv-step and bytes-mix (within one host only; never compared across
\ machines or written out).
: lf-fp-cells ( h addr n -- h' ) ['] fnv-step cells-each ;
: lf-fp-width ( store -- n ) store-width @ 1 cells / ;
: lf-fp-records ( h count store -- h' )
  tuck lf-fp-width * swap store-records swap lf-fp-cells ;
: lf-fp-identities ( h count store -- h' ) store-identities swap lf-fp-cells ;
: lf-fp-state ( h store -- h' )
  dup store-count @ rot swap fnv-step swap store-generation @ fnv-step ;
\ One store below count, with its count and generation.
: lf-fp-store ( h count store -- h' )
  rot over lf-fp-state -rot 2dup 2>r lf-fp-records 2r> lf-fp-identities ;
\ The references: the source's, for a context that reads them in place.
: lf-input-marked ( k -- count store )
  dup lf-input-mark mark-count @ over lf-input-store rot lf-input-cref-k =
  if lf-cref-input-of then ;
\ The name bytes in use when loading ended, and their count. Unchecked:
\ the count is within the pool (lf-input-end checks it).
: lf-fp-names ( h -- h' ) lf-input-bytes @ tuck fnv-step lf-name-bytes rot bytes-mix ;
\ The universe arguments of the references, in their pool, and under a
\ name view the count and stored hash of every name.
: lf-fp-pool ( h -- h' ) lf-cref-input-pairs 2* lf-fp-cells ;
: lf-fp-view-names ( h -- h' )
  lf-name-numbers tuck fnv-step swap 0 ?do i lf-name-hash fnv-step loop ;
\ Under a term view (terms.fs), the input nodes' count and the tier read
\ in place (its address: within one run of one host only).
: lf-fp-terms ( h -- h' )
  lf-term-viewed? if lf-term-base fnv-step lf-term-tier fnv-step then ;
: lf-fp-view ( h -- h' ) lf-name-viewed? if lf-fp-view-names then lf-fp-terms ;
\ The inductive data: its count, then its cells.
: lf-fp-more ( h -- h' )
  lf-more-count tuck fnv-step swap ?dup if 0 lf-more-cell swap lf-fp-cells then ;
: lf-input-print ( -- h )
  0 lf-input-stores# 0 ?do i lf-input-marked lf-fp-store loop lf-fp-names lf-fp-pool
  lf-fp-view lf-fp-more ;
\ The fingerprint recorded when loading ended; 0 before.
: lf-input-fingerprint ( -- h ) lf-input-state lf-inrec-fingerprint @ ;

\ Reading declarations. Unchecked: i is a valid index.
: lf-input-count ( -- n ) lf-inputs store-count @ ;
: lf-input-decl ( i -- decl ) lf-inputs store-slot ;
: lf-input-name ( i -- name ) lf-input-decl lf-idecl-name @ ;
: lf-param@ ( params k -- name ) cells + @ ;
\ An added declaration's parameters (in lf-input-more, which grows only
\ while loading).
: lf-idecl-params@ ( decl -- params n )
  dup lf-idecl-param-at @ lf-more-cell swap lf-idecl-arity @ ;
: lf-input-params ( i -- params n ) lf-input-decl lf-idecl-params@ ;
\ The newest declaration named name, and the one named alike before d;
\ -1 for none. Unchecked: a valid name, d a valid index.
: lf-input-newest ( name -- d|-1 )
  dup lf-input-names slab-capacity u< if lf-input-newest-cell @ 1- else drop -1 then ;
: lf-input-before ( d -- d'|-1 ) lf-input-decl lf-idecl-prev @ 1- ;

\ Whether the input is as loading left it (see above).
\ The session mark (see "The session" below): valid, or no session.
: lf-input-session ( -- tier|0 ) lf-input-state lf-inrec-session @ ;
: lf-input-tier-mark ( -- mark ) lf-input-state lf-inrec-tier-mark ;
: lf-input-session-valid? ( -- flag )
  lf-input-session ?dup 0= if true exit then
  dup lf-name-tier = swap lf-input-tier-mark swap tier-mark-valid? and ;
: lf-input-intact? ( -- flag )
  lf-input-sealed? ['] store-mark-valid? lf-input-all? and
  ['] slab-mark-valid? lf-input-slabs-all? and
  lf-name-used @ lf-input-bytes @ >= and lf-input-session-valid? and ;
\ Checked: declaration i of an intact input.
: lf-input-read ( i -- decl outcome )
  lf-input-intact? over lf-inputs store-valid? and
  if lf-input-decl outcome-ok else drop 0 outcome-invalid then ;

\ Checks of a record before it is added: ranges, and live references.
: lf-input-name-ok? ( decl -- flag ) lf-idecl-name @ dup 0> swap lf-name-valid? and ;
: lf-input-kind-ok? ( decl -- flag )
  lf-idecl-kind @ lf-kind-definition lf-kind-recursor between? ;
: lf-input-safety-ok? ( decl -- flag ) lf-idecl-safety @ lf-safety-partial upto? ;
\ A regular hint has a height of at least 0; the others have height 0.
: lf-hint-ok? ( hint height -- flag )
  over lf-hint-regular = if nip 0< 0= else 0= swap lf-hint-abbrev upto? and then ;
: lf-input-hint-ok? ( decl -- flag )
  dup lf-idecl-hint @ over lf-idecl-height @ lf-hint-ok?
  over lf-idecl-kind @ lf-kind-definition = rot lf-idecl-hint @ lf-hint-opaque = or and ;
: lf-param-ok? ( name -- flag ) dup 0> swap lf-name-valid? and ;
: lf-param-at-ok? ( params k -- params flag ) over swap lf-param@ lf-param-ok? ;
: lf-params-ok? ( params n -- flag ) ['] lf-param-at-ok? all? nip ;
: lf-input-params-ok? ( decl -- flag )
  dup lf-idecl-arity @ dup 0< 0=
  if swap lf-idecl-params @ swap lf-params-ok? else 2drop false then ;
: lf-input-value-ok? ( value -- flag ) dup -1 = if drop true else lf-term-root? then ;
: lf-input-roots-ok? ( decl -- flag )
  dup lf-idecl-type @ lf-term-root? swap lf-idecl-value @ lf-input-value-ok? and ;
\ The inductive data, when present: a record of the declaration's kind
\ that lies wholly within lf-input-more, its lists' counts nonnegative;
\ the block header likewise. Nothing else about the data is checked here.
: lf-more-span? ( k n -- flag ) over 0< 0= -rot + lf-more-count upto? and ;
\ A list at cell k that fits: the cell after it, or -1.
: lf-more-list-end ( k -- k' )
  dup 1 lf-more-span? 0= if drop -1 exit then
  dup lf-more@ dup 0< if 2drop -1 exit then
  1+ 2dup lf-more-span? if + else 2drop -1 then ;
: lf-more-rules-end ( k -- k' )
  dup 1 lf-more-span? 0= if drop -1 exit then
  dup lf-more@ dup 0< if 2drop -1 exit then /lf-rule * 1+ 2dup lf-more-span?
  if + else 2drop -1 then ;
: lf-more-type? ( k -- flag )
  lf-ity-all + lf-more-list-end dup 0< if drop false exit then lf-more-list-end 0< 0= ;
: lf-more-ctor? ( k -- flag ) /lf-ict lf-more-span? ;
: lf-more-rec? ( k -- flag )
  lf-irc-all + lf-more-list-end dup 0< if drop false exit then lf-more-rules-end 0< 0= ;
: lf-more-kind? ( k kind -- flag )
  over 0< if 2drop false exit then
  case lf-kind-inductive of lf-more-type? endof
    lf-kind-constructor of lf-more-ctor? endof
    lf-kind-recursor of lf-more-rec? endof nip false swap endcase ;
: lf-input-more-ok? ( decl -- flag )
  dup lf-idecl-more @ ?dup if 1- swap lf-idecl-kind @ lf-more-kind? else drop true then ;
: lf-input-block-ok? ( decl -- flag )
  lf-idecl-block @ ?dup if 1- /lf-hdr lf-more-span? else true then ;
\ An empty inductive block (lf-kind-block): the one declaration of an
\ inductive record with no type, constructor or recursor, which Lean's
\ kernel rejects (emptyBlock); the importer adds it so that the checker
\ can say so (ADR 0016 amendment 1). No name, no universe parameter, no
\ type, no value, no data; safe; a member of its block, whose header it
\ points at.
: lf-input-empty-ok? ( decl -- flag )
  dup lf-idecl-name @ 0= over lf-idecl-arity @ 0= and over lf-idecl-type @ -1 = and
  over lf-idecl-value @ -1 = and over lf-idecl-more @ 0= and
  over lf-idecl-safety @ lf-safety-safe = and over lf-input-hint-ok? and
  over lf-idecl-block @ 0<> and swap lf-input-block-ok? and ;
: lf-input-decl-ok? ( decl -- flag )
  dup lf-idecl-kind @ lf-kind-block = if lf-input-empty-ok? exit then
  dup lf-input-name-ok? over lf-input-kind-ok? and over lf-input-safety-ok? and
  over lf-input-hint-ok? and over lf-input-params-ok? and over lf-input-roots-ok? and
  over lf-input-more-ok? and swap lf-input-block-ok? and ;

\ Loading. lf-input-add copies a /lf-idecl record the importer filled and
\ gives its index: ok; invalid, adding nothing, after loading has ended or
\ for a record that fails the checks above; full when the store has no
\ room. lf-input-end marks every input store and ends loading: ok; or
\ invalid, still loading, when loading had already ended, the name store
\ or its byte count is out of range, or a store is invalid.
\ The offset the next cell of lf-input-more gets, and appending a cell
\ there: ok, or full when the slab has no room.
: lf-more-here ( -- k ) lf-more-count ;
: lf-more-append ( x -- outcome ) lf-input-more slab-push ;
\ Room in the name index for decl's name (the test hook of lib/store.fs is
\ asked before it grows, as for the store's own block), and the links of
\ declaration i.
: lf-input-index-room ( decl -- outcome )
  lf-idecl-name @ 1+ dup lf-input-names slab-capacity > 0= if drop outcome-ok exit then
  lf-inputs store-grow-refused? if drop outcome-full exit then
  lf-input-names column-reserve ;
: lf-input-link ( i -- )
  dup lf-input-name lf-input-newest-cell 2dup @ swap lf-input-decl lf-idecl-prev !
  swap 1+ swap ! ;
\ The record's parameters appended to lf-input-more: where they begin, and
\ ok or full.
: lf-input-param, ( params i -- params outcome ) over swap lf-param@ lf-more-append ;
: lf-input-params, ( decl -- k outcome )
  lf-more-here swap dup lf-idecl-params @ swap lf-idecl-arity @
  ['] lf-input-param, ok-each nip ;
\ The copy keeps where its parameters are, never the importer's address
\ (which differs from context to context and would change the input's
\ fingerprint).
: lf-input-placed ( k decl i -- i )
  nip tuck lf-input-decl tuck lf-idecl-param-at ! 0 swap lf-idecl-params ! ;
: lf-input-copy ( decl -- i outcome )
  dup lf-input-index-room dup ok? 0= if nip -1 swap exit then drop
  dup lf-input-params, dup ok? 0= if nip nip -1 swap exit then drop swap
  lf-inputs store-ready drop
  lf-inputs store-new-slot 0= if 2drop -1 outcome-full exit then
  >r over swap /lf-idecl move r> lf-input-placed dup lf-input-link outcome-ok ;
: lf-input-add ( decl -- i outcome )
  lf-input-sealed? if drop -1 outcome-invalid exit then
  dup lf-input-decl-ok? if lf-input-copy else drop -1 outcome-invalid then ;
\ Inductive data, while loading (see lf-input-more above): appending a
\ cell (lf-more-here gives its offset): ok; invalid once loading has
\ ended; full when the slab has no room. A declaration that refers to
\ the data is added after it.
: lf-more, ( x -- outcome )
  lf-input-sealed? if drop outcome-invalid else lf-more-append then ;
: lf-mark-ok? ( mark store -- flag ) store-mark ok? ;
: lf-input-seal ( -- )
  lf-name-used @ lf-input-bytes ! lf-input-print lf-input-state lf-inrec-fingerprint !
  true lf-input-state lf-inrec-sealed ! ;
\ Under a name session (names.fs's lf-name-session) its tier is marked
\ with the stores: the session mark.
: lf-input-session-marked? ( -- flag )
  lf-name-sessioned? 0= if 0 lf-input-state lf-inrec-session ! true exit then
  lf-name-tier dup lf-input-state lf-inrec-session !
  lf-input-tier-mark swap tier-mark ok? ;
: lf-input-marked? ( -- flag )
  ['] lf-mark-ok? lf-input-all? ['] lf-slab-marked? lf-input-slabs-all? and
  lf-input-session-marked? and ;
: lf-input-end ( -- outcome )
  lf-input-sealed? lf-name-state-valid? 0= or if outcome-invalid exit then
  lf-input-marked? if lf-input-seal outcome-ok else outcome-invalid then ;

\ After a check: every input store back to its mark, the literals' slabs
\ to theirs and the name bytes back to their count; ok, or invalid with
\ nothing changed when the input is not intact. The terms, levels and
\ references go back through their
\ own rollbacks, which take their entries out of the hash-consing and
\ interning tables too (terms.fs, levels.fs, constant-references.fs;
\ review rvS4 M1: with plain store-rollback the tables kept an entry for
\ every record given back and grew with every declaration).
: lf-store-back ( mark store -- outcome )
  dup lf-terms = if drop lf-term-rollback exit then
  dup lf-levels = if drop lf-level-rollback exit then
  dup lf-crefs = if drop lf-cref-rollback exit then store-rollback ;
: lf-mark-back ( mark store -- flag ) lf-store-back ok? ;
\ A session's tier goes back to the session mark too: the names a check
\ made, and a candidate it was building, given back.
: lf-input-session-back? ( -- flag )
  lf-input-session ?dup if lf-input-tier-mark swap tier-rollback ok? else true then ;
: lf-input-rollback ( -- outcome )
  lf-input-intact? 0= if outcome-invalid exit then
  ['] lf-mark-back lf-input-all? ['] lf-slab-back? lf-input-slabs-all? and
  lf-input-session-back? and lf-input-bytes @ lf-name-used ! flag>outcome ;

\ ---- The session (ADR 0012 E1 as amended 2026-12-19; plan 8.2.1g;
\ kernel/env-session.fs). An input whose names are made in a session tier
\ (names.fs's lf-name-session, the session of a term view too, terms.fs's
\ lf-term-session) grows a step at a time after it ended, as Lean's
\ environment does a declaration at a time: lf-input-open readies it for
\ one more step, the importer adds the step's records above the marks
\ (import/feed.fs's lf-feed-step), and lf-input-step ends it, every
\ store, slab and the session tier marked again at its count, so the
\ records below the old marks stay as they were and the new ones join
\ them. The fingerprint is chained: the old one mixed with the step's
\ records (each store's from its old mark to its new count, the names,
\ the references' universe arguments, the name bytes, the inductive data
\ and the term view's live end), so that two contexts that took the same
\ steps from the same start have the same one. lf-input-unstep gives the
\ step back, whether it ended or not, before the next lf-input-open:
\ every store, slab and the session tier rolled back to the old marks,
\ the name index as it was, the old fingerprint. While a step is open
\ the input is not intact, so no check runs and no environment is
\ current.
\ lf-input-open ( -- outcome ): ok; invalid, nothing changed, without a
\ session or for an input that is not intact or has a step open.
\ lf-input-step ( -- outcome ): ok; invalid with no step open or for a
\ name store out of range, full when a mark's stack cannot grow -- the
\ step then still open. lf-input-unstep ( -- outcome ): ok; invalid,
\ nothing changed, when there is no step to give back (none opened, or
\ given back already) or a rollback refuses (a store broken: the input
\ then stays open, never intact).
: lf-input-stepping? ( -- flag ) lf-input-state lf-inrec-stepping @ ;
: lf-input-old ( -- addr ) lf-input-state lf-inrec-old-marks ;
: lf-input-old-mark ( k -- mark ) /store-mark * lf-input-old + ;
: lf-input-marks-size ( -- u ) 0 lf-inrec-session 0 lf-inrec-marks - ;
: lf-input-marks-saved ( st -- st )
  dup lf-inrec-marks over lf-inrec-old-marks lf-input-marks-size move
  lf-input-tier-mark over lf-inrec-old-tier-mark /tier-mark move ;
: lf-input-ends-saved ( st -- st )
  lf-input-fingerprint over lf-inrec-old-print !
  lf-input-bytes @ over lf-inrec-old-bytes ! lf-more-count over lf-inrec-old-more ! ;
: lf-input-counts-saved ( st -- st )
  lf-input-ends-saved lf-name-numbers over lf-inrec-old-names !
  lf-cref-input-pairs nip over lf-inrec-old-pairs !
  lf-term-live over lf-inrec-old-live ! ;
: lf-input-saved ( -- )
  lf-input-state lf-input-marks-saved lf-input-counts-saved
  true swap lf-inrec-undoable ! ;
: lf-input-open-ok? ( -- flag )
  lf-input-session 0<> lf-input-intact? and lf-input-stepping? 0= and
  lf-input-borrowed? 0= and ;
: lf-input-open ( -- outcome )
  lf-input-open-ok? 0= if outcome-invalid exit then
  lf-input-saved lf-input-state true over lf-inrec-stepping ! lf-inrec-sealed off
  outcome-ok ;
\ The step's records in the fingerprint: each store's span from its old
\ mark, with its count and generation, as lf-fp-store mixes them from 0.
: lf-fp-span-records ( h from n store -- h' )
  >r r@ lf-fp-width * swap r> store-slot swap lf-fp-cells ;
: lf-fp-span-ids ( h from n store -- h' ) >r swap r> store-identity swap lf-fp-cells ;
: lf-fp-span ( h from to store -- h' )
  >r over - rot r@ lf-fp-state 2 pick 2 pick r@ lf-fp-span-records
  -rot r> lf-fp-span-ids ;
: lf-fp-store-step ( h k -- h' )
  dup lf-input-old-mark mark-count @ swap lf-input-store dup store-count @ swap
  lf-fp-span ;
: lf-fp-stores-step ( h -- h' ) lf-input-stores# 0 ?do i lf-fp-store-step loop ;
: lf-fp-names-step ( h -- h' )
  lf-name-used @ tuck fnv-step swap lf-input-state lf-inrec-old-bytes @ tuck -
  swap lf-name-bytes + swap bytes-mix ;
: lf-fp-pool-step ( h -- h' )
  lf-cref-input-pairs lf-input-state lf-inrec-old-pairs @ tuck - >r 2* cells + r>
  2* lf-fp-cells ;
: lf-fp-view-step ( h -- h' )
  lf-name-numbers dup >r fnv-step lf-input-state lf-inrec-old-names @ r> swap
  ?do i lf-name-hash fnv-step loop lf-term-live fnv-step ;
: lf-fp-more-step ( h -- h' )
  lf-more-count tuck fnv-step swap lf-input-state lf-inrec-old-more @ tuck -
  ?dup if swap lf-more-cell swap lf-fp-cells else drop then ;
: lf-input-step-print ( -- h )
  lf-input-fingerprint lf-fp-stores-step lf-fp-names-step lf-fp-pool-step
  lf-fp-view-step lf-fp-more-step ;
\ The new marks: the slabs' and the session tier's, which can be full,
\ then the stores', which cannot fail for valid stores. The old ones are
\ kept apart (lf-input-saved), so a failure leaves the step to give back.
: lf-input-remarked? ( -- flag )
  ['] lf-slab-marked? lf-input-slabs-all?
  lf-input-tier-mark lf-input-session tier-mark ok? and
  ['] lf-mark-ok? lf-input-all? and ;
: lf-input-step-ok? ( -- flag ) lf-input-stepping? lf-name-state-valid? and ;
: lf-input-step ( -- outcome )
  lf-input-step-ok? 0= if outcome-invalid exit then
  lf-input-step-print lf-input-remarked? 0= if drop outcome-full exit then
  lf-input-state tuck lf-inrec-fingerprint ! lf-name-used @ lf-input-bytes !
  true over lf-inrec-sealed ! lf-inrec-stepping off outcome-ok ;
\ Giving the step back. The name index first, newest declaration first,
\ while the declarations are there; then the stores, slabs and tier to
\ the old marks, which become the marks again.
: lf-input-unlink ( i -- )
  dup lf-input-decl lf-idecl-prev @ swap lf-input-name lf-input-newest-cell ! ;
: lf-input-unlinked ( -- )
  4 lf-input-old-mark mark-count @ lf-input-count
  2dup < if 1- do i lf-input-unlink -1 +loop else 2drop then ;
: lf-old-store-back ( k -- flag ) dup lf-input-old-mark swap lf-input-store lf-mark-back ;
: lf-old-slab-back ( k -- flag )
  dup /slab-mark * lf-input-state lf-inrec-old-slab-marks + swap lf-input-slab
  lf-slab-back? ;
: lf-input-all-back? ( -- flag )
  true lf-input-stores# 0 ?do i lf-old-store-back and loop
  lf-input-slabs# 0 ?do i lf-old-slab-back and loop
  lf-input-state lf-inrec-old-tier-mark lf-input-session tier-rollback ok? and ;
: lf-input-marks-restored ( st -- st )
  dup lf-inrec-old-marks over lf-inrec-marks lf-input-marks-size move
  dup lf-inrec-old-tier-mark lf-input-tier-mark /tier-mark move ;
: lf-input-counts-restored ( st -- st )
  dup lf-inrec-old-print @ over lf-inrec-fingerprint !
  dup lf-inrec-old-bytes @ dup lf-input-bytes ! lf-name-used !
  dup lf-inrec-old-more @ lf-input-more slab-cut ;
: lf-input-restored ( -- )
  lf-input-state lf-input-marks-restored lf-input-counts-restored
  true over lf-inrec-sealed ! dup lf-inrec-stepping off lf-inrec-undoable off ;
: lf-input-unstep-ok? ( -- flag )
  lf-input-session 0<> lf-input-state lf-inrec-undoable @ and ;
: lf-input-broken ( -- outcome ) true lf-input-state lf-inrec-stepping ! outcome-invalid ;
: lf-input-unstep ( -- outcome )
  lf-input-unstep-ok? 0= if outcome-invalid exit then
  lf-input-unlinked false lf-input-state lf-inrec-sealed !
  lf-input-all-back? if lf-input-restored outcome-ok else lf-input-broken then ;

\ Start loading a new input in this context: forget every declaration and
\ end the sealed state. Every environment made over the old input then
\ fails closed: its fingerprint covers the declarations' identities, which
\ never repeat.
: lf-input-remake ( -- )
  lf-input-borrowed? if lf-input-unborrow lf-inputs-make lf-input-names-make
  lf-input-more-make then ;
: lf-input-reset ( -- )
  lf-input-remake
  lf-inputs store-clear lf-input-state /lf-inrec erase lf-input-names column-erase
  lf-input-more slab-clear ;

\ Sharing a fed input (ADR 0016 S8; plan task 7.2.1; import/feed.fs's
\ lf-feed-shared, which makes a parallel check's workers): this context
\ reads the declarations, their name index and their inductive data of
\ the source context in place, through copies of their headers, its own
\ empty ones freed first; nothing of the source is written or freed here
\ (lf-input-unborrow). The source fed and sealed them and must outlive
\ this context; lf-input-pristine? tells whether it is sealed, reads no
\ other context's input and has made no reference since it sealed (the
\ references' count at its mark), whose table others read
\ (constant-references.fs's lf-cref-borrow); a source must make none while
\ others read it. lf-input-borrow: ok; invalid, nothing changed, when the
\ source is this context or is not pristine, or this context's input is
\ sealed, borrowed or holds a declaration. lf-input-end seals it
\ afterwards, as after a feed.
: lf-input-in ( k source -- count mark-count )
  >r dup lf-input-store r@ context-in store-count @
  swap lf-input-mark r> context-in mark-count @ ;
: lf-input-pristine? ( source -- flag )
  lf-input-state over context-in dup lf-inrec-sealed @ true =
  swap lf-inrec-borrowed @ 0= and
  if lf-input-cref-k swap lf-input-in = else drop false then ;
: lf-input-lendable? ( source -- flag )
  dup lf-context @ <> swap lf-input-pristine? and
  lf-input-sealed? 0= and lf-input-borrowed? 0= and lf-input-count 0= and ;
: lf-input-copy-in ( source -- )
  lf-inputs store-heap-free lf-input-names slab-free lf-input-more slab-free
  >r lf-inputs r@ context-in lf-inputs store-header move
  lf-input-names r@ context-in lf-input-names /slab move
  lf-input-more r> context-in lf-input-more /slab move
  true lf-input-state lf-inrec-borrowed ! ;
: lf-input-borrow ( source -- outcome )
  dup lf-input-lendable? if lf-input-copy-in outcome-ok else drop outcome-invalid then ;
