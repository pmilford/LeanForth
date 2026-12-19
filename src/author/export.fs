\ LeanForth text to the kernel (plan task 8.2.1c; ADR 0017 Amendment 1,
\ A1 and A3, and its Amendment 2): the theorems, definitions and axioms an
\ authoring run made (runner.fs), written as the records of a Lean export
\ in lean4export's format 3.1.0, one line at a time, to a sink. The
\ command line's sink hands each line to the importer stage
\ (import/stage.fs, stage-produce), which reads it as it reads Lean's own
\ exports, so the terms the words built reach the kernel by the path every
\ export takes: staged, fed and checked by check-declaration, the verdicts
\ printed from the published slots (cli/check-lf.fs). Untrusted, like the
\ words: a wrong record is a different claim, which the checker checks as
\ it is, and the stage checks every record's shape.
\
\ The lines: a metadata record naming LeanForth as the exporter (the stage
\ takes it only when asked to read other exporters, stage-any-version!);
\ every name of the run's name store but the anonymous one, in ID order, a
\ name's export index its ID; every level but zero and every term node but
\ a projection's leaf, in store order, numbered from 1 and from 0 (the
\ stores only append, so a node's parts come before it and every record
\ names earlier ones only); then each theorem, definition and axiom in the
\ order it ended, with its universe parameters, type and value, a
\ theorem's helper theorems (front/aux-lemma.fs) just before it. A
\ definition's hints are regular with Lean's height (getMaxHeight): one
\ more than the greatest height of a definition its value names, the
\ file's own or the library's (lfa-decl-height). Import stubs and library
\ constants are not written: a checked run refuses stubs (library.fs), and
\ the library's declarations are in its own export. Binder names and kinds
\ come from the presentation side table, as the words recorded them; Lean's
\ kernel ignores them. The lines are framed by the record layer the
\ kernel bridge's writer shares (import/lean-records.fs): one JSON text a
\ line, which refuses bytes that are not UTF-8, with each object's keys in
\ Lean's order and the names' strings escaped as Lean's Json.compress
\ escapes them.
\
\ Same format, not the same bytes (review L1; ADR 0017 Amendment 2): each
\ record has the form and key order of the pinned exporter's, but the
\ numbering differs. lean4export writes names, levels and expressions as
\ it first meets them, declaration by declaration, one record for equal
\ nodes; here they come store by store, and nodes the term store keeps
\ apart (binders are never shared) get records of their own. The metadata
\ names LeanForth as the exporter and no Lean build ("githash": "none").
\ So a declaration means exactly what Lean's export of the same source
\ means (tests/author/check_author.py compares every fixture's records
\ with pinned Lean's export, record for record), but the file differs.
\
\ lf-author-export ( sink -- outcome ): sink ( c-addr u -- outcome ) is
\ given each line, without its line feed. A metavariable in the term or
\ level store (core/mvar-leaves.fs) refuses the whole run before any line:
\ invalid, elaboration incomplete (ADR 0021 D2).
\ lf-author-export-reached ( sink -- outcome ), for the front end's
\ declarations (plan row FE1f): the same records, but of the term nodes
\ and levels the declarations' types and values reach (core/reach.fs)
\ only, numbered in the same store order; a metavariable they reach
\ refuses the run before any line (invalid), one they do not reach is
\ neither written nor refused, and no heap for the marks is full. When
\ the declarations reach every node, the records are lf-author-export's,
\ byte for byte (tests/front/handover.fs). The first outcome that is
\ not ok stops the writing and is returned: the sink's; the JSON writer's (full
\ for a line longer than lrw-line-capacity, invalid for a name that is not
\ UTF-8); full for no heap for the numbering tables; unsupported for a node
\ no record holds (none the words build). Example, with a sink that types:
\   : show ( c-addr u -- outcome ) type cr outcome-ok ;
\   lf-author-begin s" theorem t Prop explicit: p p := p end t" lf-author-text drop
\   ' show lf-author-export .   \ the export's lines, then 0 (ok)
\ State: one context record, lfx (the addresses of the numbering tables,
\ heap blocks freed before lf-author-export returns, and whether only the
\ nodes reached are written); the sink, the outcome and the line being
\ built are the record layer's (lean-records.fs, its own context record).

require ../lib/lib.fs
require ../lib/bytes.fs
require ../lib/blocks.fs
require ../lib/decimal.fs
require ../core/terms.fs
require ../core/let-terms.fs
require ../core/levels.fs
require ../core/names.fs
require ../core/literals.fs
require ../core/string-literals.fs
require ../core/projections.fs
require ../core/constant-references.fs
require ../core/constant-term-boundary.fs
require ../core/tagged-sort-boundary.fs
require ../core/mvar-leaves.fs
require ../core/reach.fs
require ../present/binder-table.fs
require ../import/lean-records.fs
require ./constants.fs

begin-structure /lfx
  field: lfx-expr-table     \ heap: per term node, its expression number, or -1
  field: lfx-level-table    \ heap: per level, its level number
  field: lfx-height-table   \ heap: per declaration, a definition's height
  field: lfx-mark-table     \ heap: per term node, a cell: reached from a value
  field: lfx-reaching       \ true: only the nodes the declarations reach
end-structure
/lfx context-record: lfx
\ The nodes written: every node, or only those the declarations reach
\ (core/reach.fs) for lf-author-export-reached.
: lfx-reaching? ( -- flag ) lfx lfx-reaching @ ;
: lfx-wanted? ( term -- flag ) lfx-reaching? if lf-reached? else drop true then ;
: lfx-level-wanted? ( level -- flag )
  lfx-reaching? if lf-level-reached? else drop true then ;

\ The numbering tables: a cell per term node, level and declaration.
: lfx-cell ( i table -- addr ) @ swap cells + ;
: lfx-expr# ( term -- n ) lfx lfx-expr-table lfx-cell @ ;
: lfx-expr! ( n term -- ) lfx lfx-expr-table lfx-cell ! ;
: lfx-level# ( level -- n ) lfx lfx-level-table lfx-cell @ ;
: lfx-level! ( n level -- ) lfx lfx-level-table lfx-cell ! ;
: lfx-height@ ( i -- h ) lfx lfx-height-table lfx-cell @ ;
: lfx-height! ( h i -- ) lfx lfx-height-table lfx-cell ! ;
: lfx-tables ( -- flag )
  lf-term-count @ cells dup lfx lfx-expr-table block-zeroed
  lf-level-count @ cells lfx lfx-level-table block-zeroed outcome-and
  lfa-decl-count cells lfx lfx-height-table block-zeroed outcome-and
  swap lfx lfx-mark-table block-zeroed outcome-and ok? ;
: lfx-free ( -- )
  lfx lfx-expr-table heap-release lfx lfx-level-table heap-release
  lfx lfx-height-table heap-release lfx lfx-mark-table heap-release ;

\ Names, in ID order (lean-records.fs writes each record).
: lfx-name-str ( id -- ) dup dup lf-name-prefix@ swap lf-name-text lrw-name-str ;
: lfx-name-num ( id -- ) dup dup lf-name-prefix@ swap lf-name-payload lrw-name-num ;
: lfx-name ( id -- ) dup lf-name-num? if lfx-name-num else lfx-name-str then ;
: lfx-names ( -- ) lf-name-count @ 1 ?do i lfx-name loop ;

\ Levels: {"il":N,"succ":L}, "max":[A,B], "imax":[A,B] or "param":NAME.
\ Every zero is level 0, which the format never writes. A level no record
\ holds (not wanted, or no level of the store) is numbered -1, and a
\ reference to it refuses the run (unsupported), never written as zero.
: lfx-level-node? ( level -- flag ) 0 lf-level-count @ within ;
: lfx-level-of ( level -- n ) dup lfx-level-node? if lfx-level# else drop -1 then ;
: lfx-level-ref ( level -- n )
  lfx-level-of dup 0< if outcome-unsupported lrw-refuse 0 max then ;
: lfx-pair ( n slot -- n l1 l2 )
  dup node-first @ lfx-level-ref swap node-second @ lfx-level-ref ;
\ Two CASEs, one arm per tag written (zero never is); any other tag is
\ refused (unsupported), never written as another level (review S6).
: lfx-binary-level ( n slot -- )
  dup node-tag @ case lf-level-tag-max of lfx-pair lrw-max endof
    lf-level-tag-imax of lfx-pair lrw-imax endof
    nip nip outcome-unsupported lrw-refuse endcase ;
: lfx-level-line ( n slot -- )
  dup node-tag @ case
    lf-level-tag-succ of node-first @ lfx-level-ref lrw-succ endof
    lf-level-tag-param of node-first @ lrw-param endof
    >r lfx-binary-level r> endcase ;
: lfx-zero? ( level -- flag ) lf-level-slot node-tag @ lf-level-tag-zero = ;
: lfx-level ( next level -- next' )
  dup lfx-zero? if 0 swap lfx-level! exit then
  dup lfx-level-wanted? 0= if -1 swap lfx-level! exit then
  2dup lfx-level! lf-level-slot over swap lfx-level-line 1+ ;
: lfx-levels ( -- ) 1 lf-level-count @ 0 ?do i lfx-level loop drop ;

\ Expressions, numbered from 0 (lean-records.fs places "ie" in each
\ record by Lean's key order). A reference to a
\ projection's leaf, which no record holds (the words never make one,
\ values.fs), to a node not wanted, or to no node of the store (a
\ declaration's value -1, review fe1f M1) is refused (unsupported), never
\ written as a number.
: lfx-node? ( term -- flag ) 0 lf-term-count @ within ;
: lfx-expr-of ( term -- n ) dup lfx-node? if lfx-expr# else drop -1 then ;
: lfx-expr-ref ( term -- n ) lfx-expr-of dup 0< if outcome-unsupported lrw-refuse then ;
: lfx-ref0 ( term -- n ) lfx-expr-ref 0 max ;
: lfx-ref ( term c-addr u -- ) rot lfx-ref0 -rot lrw-member ;
\ Each node's record ( n term -- ), n its number.
: lfx-sort ( n term -- ) lf-term-first@ lfx-level-ref lrw-sort ;
: lfx-bvar ( n term -- ) lf-term-first@ lrw-bvar ;
: lfx-app ( n term -- )
  dup lf-term-first@ lfx-ref0 swap lf-term-second@ lfx-ref0 lrw-app ;
\ A binder's name and kind come from the presentation side table, as the
\ words recorded them; its kinds are Lean's binder information codes.
: lfx-binder ( term -- )
  dup lf-pres-binder-name lrw-binder-info over lf-term-second@ s" body" lfx-ref
  s" name" lrw-member lf-term-first@ s" type" lfx-ref lrw-expr-close ;
: lfx-lam ( n term -- ) swap s" lam" lrw-expr-open lfx-binder ;
: lfx-forall ( n term -- ) swap s" forallE" lrw-expr-open lfx-binder ;
\ A let, LET (v, fun x : T => b) (core/let-terms.fs): Lean's letE record,
\ body, name, nondep, type and value, the name its binder's (the tactics'
\ have and let, plan row TB2; the binder's own record is written too). A
\ let whose second part is no lambda is malformed: no record holds it.
\ letE's members: body, name, nondep, type and value.
: lfx-let-record ( n term -- )
  swap s" letE" lrw-expr-open dup lf-let-body s" body" lfx-ref
  dup lf-let-binder lf-pres-binder-name drop s" name" lrw-member
  dup lf-let-nondep s" nondep" lrw-flag dup lf-let-type s" type" lfx-ref
  lf-let-value s" value" lfx-ref lrw-expr-close ;
: lfx-let ( n term -- )
  dup lf-let-well? if lfx-let-record else 2drop outcome-unsupported lrw-refuse then ;
: lfx-levels-of ( addr count -- )
  s" us" lrw-list
  0 ?do dup i lf-cref-pair@ drop lfx-level-ref lrw-u loop drop lrw-list-end ;
: lfx-const ( n term -- )
  swap s" const" lrw-expr-open lf-const-slot
  dup lf-cref-name@ drop s" name" lrw-member lf-cref-pairs lfx-levels-of lrw-expr-close ;
: lfx-lit ( n term -- ) lf-lit-cell u>decimal lrw-nat ;
\ A string literal (statement slice C's s"), as lean4export writes one.
: lfx-str ( n term -- ) lf-str-text lrw-str ;
: lfx-proj ( n term -- )
  swap s" proj" lrw-expr-open dup lf-proj-leaf lf-proj-idx s" idx" lrw-member
  dup lf-proj-struct s" struct" lfx-ref lf-proj-leaf lf-proj-name s" typeName" lrw-member
  lrw-expr-close ;
\ Two CASEs, one arm per tag the words build.
: lfx-other ( n term tag -- )
  case lf-tag-constant of lfx-const endof lf-tag-lit of lfx-lit endof
    lf-tag-projection of lfx-proj endof lf-tag-let of lfx-let endof
    lf-tag-let-nondep of lfx-let endof  lf-tag-str of lfx-str endof
    nip nip outcome-unsupported lrw-refuse endcase ;
: lfx-expr-line ( n term -- )
  dup lf-term-tag@ case
    lf-tag-symbolic-sort of lfx-sort endof lf-tag-bvar of lfx-bvar endof
    lf-tag-app of lfx-app endof lf-tag-lam of lfx-lam endof
    lf-tag-pi of lfx-forall endof  dup >r lfx-other r> endcase ;
\ A projection's leaf is no expression of its own: the projection holds
\ it; a node not wanted is none either.
: lfx-skip? ( term -- flag ) dup lf-proj-leaf? swap lfx-wanted? 0= or ;
: lfx-expr ( next term -- next' )
  dup lfx-skip? if -1 swap lfx-expr! exit then
  2dup lfx-expr! over swap lfx-expr-line 1+ ;
: lfx-exprs ( -- ) 0 lf-term-count @ 0 ?do i lfx-expr loop drop ;

\ Heights (Lean's getMaxHeight): the nodes a value reaches are marked in
\ one sweep down from it, as a node's parts come before it; each constant
\ reached brings the height of the definition it names.
: lfx-mark ( term -- ) true swap lfx lfx-mark-table lfx-cell ! ;
: lfx-marked? ( term -- flag ) lfx lfx-mark-table lfx-cell @ ;
: lfx-unmark ( -- ) lfx lfx-mark-table @ lf-term-count @ cells erase ;
: lfx-decl-height ( i -- h )
  dup lfa-library? if lfa-decl lfa-decl-height @ exit then
  dup lfa-decl-kind lf-decl-def = if lfx-height@ else drop 0 then ;
: lfx-named-height ( name -- h ) lfa-decl-find if lfx-decl-height else 0 then ;
: lfx-const-height ( term -- h )
  lf-const-name lfx-named-height ;
: lfx-visit ( h term -- h' )
  dup lf-term-binary? if dup lf-term-first@ lfx-mark lf-term-second@ lfx-mark exit then
  dup lf-term-const? if lfx-const-height max else drop then ;
: lfx-reached ( h term -- h' ) dup lfx-marked? if lfx-visit else drop then ;
: lfx-sweep ( h top -- h' ) 0 swap do i lfx-reached -1 +loop ;
\ A value that is no node, refused when its record is written, marks
\ nothing outside the table.
: lfx-value-height ( value -- h )
  dup lfx-node? 0= if drop 1 exit then lfx-unmark dup lfx-mark 0 swap lfx-sweep 1+ ;

\ Declarations: {"thm":{...}}, {"def":{...}}, {"axiom":{...}}.
: lfx-params ( decl -- )
  s" levelParams" lrw-list dup lf-fdecl-universe
  swap lf-fdecl-universes @ ['] lrw-u cells-each lrw-list-end ;
: lfx-all ( decl -- ) s" all" lrw-list lf-fdecl-name @ lrw-u lrw-list-end ;
: lfx-head ( decl -- ) dup lfx-params lf-fdecl-name @ s" name" lrw-member ;
: lfx-typed ( decl -- ) lf-fdecl-type @ s" type" lfx-ref ;
: lfx-valued ( decl -- ) lf-fdecl-value @ s" value" lfx-ref ;
: lfx-thm ( decl -- )
  s" thm" lrw-decl-open dup lfx-all dup lfx-head dup lfx-typed lfx-valued lrw-decl-close ;
: lfx-axiom ( decl -- )
  s" axiom" lrw-decl-open false lrw-unsafe dup lfx-head lfx-typed lrw-decl-close ;
\ A definition: regular hints (code 2) of its height, safe (code 1).
: lfx-def ( height decl -- )
  s" def" lrw-decl-open dup lfx-all 2 rot lrw-hints dup lfx-head
  1 lrw-safety dup lfx-typed lfx-valued lrw-decl-close ;
: lfx-definition ( i -- )
  dup lfa-decl lf-fdecl-value @ lfx-value-height 2dup swap lfx-height!
  swap lfa-decl lfx-def ;
\ A CASE with one arm per kind written; stubs and library constants are not.
: lfx-declaration ( i -- )
  dup lfa-decl-kind case lf-decl-theorem of lfa-decl lfx-thm endof
    lf-decl-def of lfx-definition endof lf-decl-axiom of lfa-decl lfx-axiom endof
    nip endcase ;
\ A theorem's helpers (constants.fs's lfa-decl-owner) first, in the order
\ they were made, as Lean's addDecl adds each before the theorem that
\ names it (Meta/Tactic/AuxLemma.lean:64): they lie between it and the
\ next record of the file's own (a library record may come between).
: lfx-own? ( j -- flag ) dup lfa-library? 0= swap lfa-helper? 0= and ;
: lfx-helper-of? ( i j -- i flag ) lfa-decl-owner@ over 1+ = ;
: lfx-helpers ( i -- i )
  lfa-decl-count over 1+ ?do i lfx-own? if leave then
    i lfx-helper-of? if i lfx-declaration then loop ;
: lfx-in-order ( i -- ) dup lfa-helper? if drop exit then lfx-helpers lfx-declaration ;
: lfx-declarations ( -- ) lfa-decl-count 0 ?do i lfx-in-order loop ;

\ Public word; see the header.
: lfx-records ( -- ) lrw-meta lfx-names lfx-levels lfx-exprs lfx-declarations ;
: lfx-write ( -- ) lfx-tables if lfx-records else outcome-full lrw-refuse then lfx-free ;
\ A metavariable among the nodes to be written refuses the run before any
\ line is: elaboration is incomplete (ADR 0021 D2), whatever the front end
\ believes. Every node: one anywhere in the stores (core/mvar-leaves.fs);
\ the nodes reached: one they reach (core/reach.fs).
: lfx-holes? ( -- flag ) lfx-reaching? if lf-reach-holes? else lf-holes? then ;
\ The stored names pass the full audit first (lf-name-audit-all?: every
\ entry and every kept hash; ADR 0005 Amendment 1): the names handed to
\ the kernel's check of a .lf text were each read and checked, and every
\ name lfx-name writes has a well-formed chain.
: lfx-unwritable? ( -- flag ) lfx-holes? lf-name-audit-all? 0= or ;
: lfx-checked ( -- ) lfx-unwritable? if outcome-invalid lrw-refuse else lfx-write then ;
\ The roots: each theorem's, definition's and axiom's type and value.
: lfx-root ( i -- )
  dup lfa-decl-kind lf-decl-stub < 0= if drop exit then
  lfa-decl dup lf-fdecl-type @ lf-reach-term lf-fdecl-value @ lf-reach-term ;
: lfx-roots ( -- ) lfa-decl-count 0 ?do i lfx-root loop lf-reach-sweep ;
: lfx-reach-write ( -- )
  lf-reach-open if lfx-roots lfx-checked else outcome-full lrw-refuse then
  lf-reach-close ;
: lfx-export ( sink reaching -- outcome )
  lfx lfx-reaching ! lrw-start lfx-reaching? if lfx-reach-write else lfx-checked then
  lrw-outcome ;
: lf-author-export ( sink -- outcome ) false lfx-export ;
: lf-author-export-reached ( sink -- outcome ) true lfx-export ;
