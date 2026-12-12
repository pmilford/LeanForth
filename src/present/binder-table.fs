\ Presentation side table (plan task 2.4.2): for each term, its binder name,
\ binder kind and source record ID; for each named constant, its declared
\ type. Printing reads it, and so does the front end, which copies binder
\ names and kinds onto rebuilt binders and reads a node's own kind through
\ lf-pres-own-kind (getFunInfo, useImplicitLambda, elabAppArgs: while
\ the term store shares nodes, a store binder's entry may be another
\ binder's of the same shared node, and an input binder's record or a
\ library binder's entry another binder's of the export, so none is read;
\ with sharing off, as in every authoring run, each store binder is its
\ own node and, unless it is the library's, its entry its own).
\ Untrusted. The checker never loads this module, so no entry can change
\ a kernel verdict: a wrong or missing entry changes how
\ a term is printed and, in the untrusted front end, what it elaborates,
\ which the kernel then checks. Requires terms.fs and names.fs.
\ An importer (the coming Forth NDJSON reader) or a test fills it with
\ lf-pres-binder! and lf-pres-source! per term and lf-pres-declare per
\ declaration, or, for the declared types, by feeding the input (core/input.fs),
\ where lf-pres-type@ finds what the table does not hold. A term entry is stamped with the term's identity and the
\ name store's generation, a declaration with its type's identity and that
\ generation, so after a reset of either store a stale entry reads as
\ absent instead of describing another term.
\ State: one context record, lf-pres, and a slab of term entries,
\ lf-pres-terms, one unit per record of the term store, both members of
\ the checker context (ADR 0009). Each context has its own table; one
\ context is single-threaded. The slab grows only when an entry is
\ recorded (lf-pres-claim), never with the term store, so a check, which
\ records none, keeps no 40 bytes per term node for it (plan task 6.5.9;
\ until 2026-11-12 it was a column of the term store, lib/store-columns.fs,
\ which every context grew with its store). A unit beyond the slab's
\ capacity reads as an empty entry; recording one the heap has no room
\ for is full.

require ../lib/lib.fs
require ../lib/slab.fs
require ../lib/store-columns.fs
require ../core/terms.fs
require ../core/names.fs
require ../core/input.fs

0 constant lf-binder-default    \ (x : A), explicit
1 constant lf-binder-implicit   \ {x : A}
2 constant lf-binder-strict     \ strict implicit, written with double braces
3 constant lf-binder-instance   \ [x : A], instance implicit
4 constant lf-binder-export     \ added to a recorded kind: the export's (lf-pres-lent?)
1024 constant lf-pres-declaration-capacity

begin-structure /lf-pterm
  field: lf-pterm-identity   \ identity of the term when recorded; 0 when empty
  field: lf-pterm-name       \ binder name ID, or -1 for none
  field: lf-pterm-names      \ name-store generation of that ID
  field: lf-pterm-kind       \ binder kind, + lf-binder-export: the export's
  field: lf-pterm-source     \ source record ID, or -1 for none
end-structure

begin-structure /lf-pdecl
  field: lf-pdecl-name       \ the constant's name ID
  field: lf-pdecl-names      \ name-store generation of that ID
  field: lf-pdecl-type       \ term index of the declared type
  field: lf-pdecl-identity   \ that term's identity
end-structure

begin-structure /lf-pres
  field: lf-pres-count       \ declaration records in use
  lf-pres-declaration-capacity /lf-pdecl * +field lf-pres-decls
end-structure
/lf-pres context-record: lf-pres
/lf-pterm context-slab: lf-pres-terms

\ A store record's entry: unit u of the slab is term lf-term-base + u, the
\ term store's own records following the input nodes of a view
\ (core/terms.fs). Unchecked: the unit is held (lf-pres-held?, or
\ lf-pres-hold gave ok).
: lf-pres-unit ( term -- u ) lf-term-base - ;
: lf-pres-entry ( term -- entry ) lf-pres-unit lf-pres-terms slab-at ;
: lf-pres-held? ( term -- flag ) lf-pres-unit lf-pres-terms slab-capacity u< ;
\ Room for term's entry, new units empty: ok, or full when the heap has
\ none.
: lf-pres-hold ( term -- outcome ) lf-pres-unit 1+ lf-pres-terms column-reserve ;
: lf-pres-decl ( i -- decl ) /lf-pdecl * lf-pres lf-pres-decls + ;
\ The number of declaration records, clamped into range so that a
\ corrupted count can never address outside the table.
: lf-pres-count@ ( -- n ) lf-pres lf-pres-count @ 0 max lf-pres-declaration-capacity min ;

\ Forget every entry.
: lf-pres-reset ( -- ) lf-pres /lf-pres erase lf-pres-terms column-erase ;

\ Term entries. A live term's entry is claimed for it: an entry stamped for
\ an earlier term at the same index is cleared first. Term identities start
\ at 1, so an empty entry never matches. An input node of a view has no
\ entry: its record holds its binder's name and kind (lf-pres-binder@).
: lf-pres-blank ( identity entry -- )
  dup /lf-pterm erase -1 over lf-pterm-name ! -1 over lf-pterm-source ! lf-pterm-identity
  ! ;
: lf-pres-live ( term -- identity true | false )
  dup lf-term-input? if drop false else lf-term-identity then ;
\ Claiming a term's entry: the entry and ok; else -1 and invalid for a
\ term that is not live, or -1 and the slab's refusal, full when the heap
\ has no room for the term's unit (review rvPF1 4). Before the slab, the
\ column grew with the term store, so such a term could not be made at
\ all (the term store was full); now the term is made and only its entry
\ is refused. The callers of lf-pres-binder! and lf-pres-source! in
\ cli/print.fs, author/build.fs (sources only) and present/log-view.fs
\ drop the outcome: a refused entry loses only that binder name or source
\ ID in the printed text, never a verdict (review of pf1-fix L4).
\ author/build.fs stops on a refused binder (60): the front end reads
\ kinds (review C4 of 2026-11-18).
: lf-pres-take ( identity term -- entry )
  lf-pres-entry 2dup lf-pterm-identity @ = if nip else tuck lf-pres-blank then ;
: lf-pres-claim ( term -- entry outcome )
  dup lf-pres-live 0= if drop-invalid no-result exit then
  over lf-pres-hold ok-then2? if swap lf-pres-take outcome-ok else no-result then ;
\ The entry of a live term, only when it was recorded for that term: a
\ live term whose unit the slab holds (a read never grows the slab), and
\ an entry stamped with its identity.
: lf-pres-held ( term -- term identity true | false )
  dup lf-pres-live if over lf-pres-held? dup 0= if nip nip then else drop false then ;
: lf-pres-recorded ( term identity -- entry true | false )
  swap lf-pres-entry tuck lf-pterm-identity @ = dup 0= if nip then ;
: lf-pres-current ( term -- entry true | false )
  lf-pres-held if lf-pres-recorded else false then ;
: lf-pres-known ( n -- n true | false ) dup 0< if drop false else true then ;

\ Record a binder's name ID and kind on a live lambda or Pi node, the kind
\ as the binder's own. The name must be a valid ID of the current name
\ store (0, anonymous, is valid). Anything else is invalid, and a node
\ whose entry the heap has no room for is full; either changes nothing.
\ The entry's kind cell holds kind', the kind plus lf-binder-export when
\ it is the export's (lf-pres-library-binder!, below).
: lf-pres-kind? ( kind -- flag ) lf-binder-default lf-binder-instance between? ;
: lf-pres-naming? ( name kind -- flag ) lf-pres-kind? swap lf-name-valid? and ;
: lf-pres-binder-node? ( term -- flag )
  lf-term-read if 2drop lf-tag-lam lf-tag-pi 1+ within else false then ;
: lf-pres-node ( term -- entry outcome )
  dup lf-pres-binder-node? if lf-pres-claim else drop-invalid no-result then ;
: lf-pres-binder-set ( name kind' entry -- )
  tuck lf-pterm-kind ! lf-name-generation @ over lf-pterm-names ! lf-pterm-name ! ;
: lf-pres-binder-to ( name kind' term -- outcome )
  lf-pres-node ok-keep2? if lf-pres-binder-set outcome-ok else nip then ;
: lf-pres-record ( term name kind' valid -- outcome )
  if rot lf-pres-binder-to else 2drop drop-invalid then ;
: lf-pres-binder! ( term name kind -- outcome ) 2dup lf-pres-naming? lf-pres-record ;

\ A binder's name ID and kind, when recorded for this term and the name is
\ still live in the same name-store generation; for an input binder of a
\ view, read from its record (compact-store plan step S5; terms.fs's
\ lf-term-input-binder@), when the name is valid.
: lf-pres-name-live? ( entry -- flag )
  dup lf-pterm-name @ swap lf-pterm-names @ lf-name-current? ;
: lf-pres-input-binder@ ( term -- name kind true | false )
  lf-term-input-binder@ 0= if false exit then
  over lf-name-valid? if true else 2drop false then ;
\ The same with kind' (lf-pres-marked@): an input binder's record is
\ always the export's.
: lf-pres-input-marked@ ( term -- name kind' true | false )
  lf-pres-input-binder@ if lf-binder-export + true else false then ;
: lf-pres-entry@ ( term -- name kind' true | false )
  lf-pres-current 0= if false exit then
  dup lf-pres-name-live?
  if dup lf-pterm-name @ swap lf-pterm-kind @ true else drop false then ;
: lf-pres-marked@ ( term -- name kind' true | false )
  dup lf-term-input? if lf-pres-input-marked@ else lf-pres-entry@ then ;
: lf-pres-unmarked ( kind' -- kind ) lf-binder-export 1- and ;
: lf-pres-binder@ ( term -- name kind true | false )
  lf-pres-marked@ if lf-pres-unmarked true else false then ;
\ The binder's name and kind, or the anonymous name and default binder
\ when none is recorded (the printer's and the exporter's reading).
: lf-pres-binder-name ( term -- name kind )
  lf-pres-binder@ 0= if 0 lf-binder-default then ;
\ A binder's kind as recorded for the node, whoever's it is: an input
\ binder's record, a store binder's entry (lf-pres-binder@ without the
\ name). The reading of the printer and of the front end where Lean's
\ node itself is read: a text declaration's leading binders
\ (front/meta-env.fs: the run made them, with sharing off), a telescope's
\ binder past its declaration's (front/telescope.fs's
\ lf-binder-kind-at, withLocalDecl's binderInfo), skipInstances' lambda
\ head (transform.fs) and simpa's applies test.
: lf-pres-kind@ ( term -- kind true | false )
  lf-pres-binder@ if nip true else false then ;
\ The library's kinds. Lean's export writes one node for expressions that
\ differ only in binder kinds (docs/design/S1_INTERFACE.md section 4), so
\ a kind read from it may be another binder's: an input node's record, a
\ binder that front/lib-decode.fs decoded from the export, and a copy of
\ either (front/meta-spine.fs's lf-meta-named, Lean's update*! keeping a
\ rebuilt binder's) are the export's, never the binder's own (review of
\ simp batch 7, M1). Where Lean's own kind is known, a declaration's
\ leading binders and their domains' (the data's binder_kinds records),
\ the callers read it from the declaration (front/meta-env.fs's
\ lf-menv-kinds and lf-menv-kinds-in), never from the node.
\ lf-pres-library-binder! ( term name kind -- outcome ) is
\ lf-pres-binder! for a decoded binder, its kind marked as the export's;
\ lf-pres-lent? ( term -- flag ) whether a node's kind is the export's;
\ lf-pres-binder-copy ( new old -- outcome ) gives new old's name and
\ kind, still the export's when old's are: ok when old has none, else
\ lf-pres-binder!'s outcome. Example: `pi s" x" nm lf-binder-implicit
\ lf-pres-library-binder!`, then `pi lf-pres-lent?` is true.
: lf-pres-library-binder! ( term name kind -- outcome )
  2dup lf-pres-naming? swap lf-binder-export + swap lf-pres-record ;
: lf-pres-export? ( kind' -- flag ) lf-binder-export < 0= ;
: lf-pres-entry-lent? ( term -- flag )
  lf-pres-current if lf-pterm-kind @ lf-pres-export? else false then ;
: lf-pres-lent? ( term -- flag ) dup lf-term-input? swap lf-pres-entry-lent? or ;
: lf-pres-marked! ( term name kind' -- outcome )
  dup lf-pres-export? 0= if lf-pres-binder! exit then
  lf-pres-unmarked lf-pres-library-binder! ;
: lf-pres-binder-copy ( new old -- outcome )
  lf-pres-marked@ if lf-pres-marked! else drop outcome-ok then ;
\ Whether a node's recorded kind is its own binder's: a store node while
\ the store shares none (lf-term-sharing? false, as in every authoring
\ run: each binder its own node, so the entry its own), unless the kind
\ is the export's (lf-pres-lent?); nor a store node while the store
\ shares nodes (one node may be two binders of different kinds).
: lf-pres-own? ( term -- flag ) lf-pres-lent? lf-term-sharing? or 0= ;
\ A binder's own kind, the front end's one reading of a pi or lambda node
\ where no declaration gives it (Lean reads binderInfo from the node:
\ front/fun-info.fs's getFunInfo, elab-app.fs's elabAppArgs,
\ elab-term.fs's useImplicitLambda): its recorded kind when that is its
\ own (lf-pres-own?: never the export's), else none; for a store binder
\ with no entry, unnamed (a kind, or -1 for none: a binder made without a
\ kind is explicit, and no node it shares holds another). Example:
\ `pi lf-binder-default lf-pres-own-kind`.
: lf-pres-own-kind ( term unnamed -- kind true | false )
  over lf-pres-kind@ if nip swap lf-pres-own? dup 0= if nip then exit then
  swap lf-term-input? if drop false else lf-pres-known then ;

\ Source record ID of any live term: an opaque nonnegative number chosen
\ by the importer, such as the NDJSON line or expression index. A negative
\ ID or a term that is not live is invalid, a term whose entry the heap
\ has no room for full; either changes nothing.
: lf-pres-source! ( term source -- outcome )
  dup 0< if 2drop outcome-invalid exit then
  swap lf-pres-claim ok-keep? if lf-pterm-source ! outcome-ok else nip then ;
: lf-pres-source@ ( term -- source true | false )
  lf-pres-current if lf-pterm-source @ lf-pres-known else false then ;

\ Lean's export spelling of a binder kind ("default", "implicit",
\ "strictImplicit" or "instImplicit"), and the kind of a spelling;
\ anything else is refused.
: lf-pres-kind-spelling ( kind -- c-addr u )
  case lf-binder-implicit of s" implicit" endof
    lf-binder-strict of s" strictImplicit" endof
    lf-binder-instance of s" instImplicit" endof
    s" default" rot endcase ;
: lf-pres-spells? ( c-addr u kind -- c-addr u flag )
  lf-pres-kind-spelling 2over compare 0= ;
: lf-pres-kind-text ( c-addr u -- kind true | false )
  lf-binder-instance 1+ lf-binder-default
  ?do i lf-pres-spells? if 2drop i true unloop exit then loop 2drop false ;

\ Declarations: a constant's name and the term of its declared type, so
\ the printer knows which arguments Lean shows. Declaring a name again
\ replaces its type, and a record that went stale is reused. A table full
\ of live records is full; bad input is invalid.
: lf-pres-decl-name? ( decl -- flag )
  dup lf-pdecl-name @ swap lf-pdecl-names @ lf-name-current? ;
: lf-pres-decl-type? ( decl -- flag )
  dup lf-pdecl-type @ lf-term-identity
  if swap lf-pdecl-identity @ = else drop false then ;
: lf-pres-decl-live? ( decl -- flag ) dup lf-pres-decl-name? swap lf-pres-decl-type? and ;
: lf-pres-match? ( name decl -- flag )
  tuck lf-pdecl-name @ = swap lf-pres-decl-live? and ;
: lf-pres-find ( name -- decl true | false )
  lf-pres-count@ 0 ?do dup i lf-pres-decl lf-pres-match?
    if drop i lf-pres-decl true unloop exit then loop drop false ;
\ A name the table has no record of is looked up in the input's declarations
\ (core/input.fs), the newest of that name: an importer that feeds the
\ input need not copy every declaration's type into the table, which holds
\ lf-pres-declaration-capacity of them.
: lf-pres-input-type@ ( name -- type true | false )
  lf-input-newest dup 0< if drop false exit then
  lf-input-decl lf-idecl-type @ dup 0< if drop false else true then ;
: lf-pres-type@ ( name -- type true | false )
  dup lf-pres-find if nip lf-pdecl-type @ true else lf-pres-input-type@ then ;

: lf-pres-append ( -- decl true | false )
  lf-pres-count@ dup lf-pres-declaration-capacity < 0= if drop false exit then
  dup 1+ lf-pres lf-pres-count ! lf-pres-decl true ;
\ A record whose name or type went stale is reused before a new one.
: lf-pres-dead ( -- decl true | false )
  lf-pres-count@ 0 ?do i lf-pres-decl dup lf-pres-decl-live? 0= if true unloop exit then
  drop
  loop false ;
: lf-pres-slot ( name -- decl true | false )
  lf-pres-find if true exit then lf-pres-dead if true else lf-pres-append then ;
: lf-pres-decl-set ( name type decl -- )
  >r dup lf-term-identity drop r@ lf-pdecl-identity ! r@ lf-pdecl-type !
  lf-name-generation @ r@ lf-pdecl-names ! r> lf-pdecl-name ! ;
: lf-pres-decl-args? ( name type -- flag ) lf-term-valid? swap lf-name-valid? and ;
: lf-pres-declare ( name type -- outcome )
  2dup lf-pres-decl-args? 0= if 2drop outcome-invalid exit then
  over lf-pres-slot if lf-pres-decl-set outcome-ok else 2drop outcome-full then ;
