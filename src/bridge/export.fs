\ The kernel bridge's object writer: Lean 4.35.0's declarations and
\ ConstantInfos, as Lean's objects hold them, written as the records of a
\ lean4export 3.1.0 export (the record layer import/lean-records.fs), for
\ the importer stage to read and LeanForth's kernel to check: the add path's
\ (docs/development/BRIDGE.md "Adding declarations") and the module files'
\ (bridge/module-export.fs, docs/development/MODULE_FILES.md "Constants
\ written for the kernel"). On the trust boundary: a wrong record makes the
\ kernel check a different declaration; so every field is written from the
\ object, no field is guessed, and a node the format has no record for
\ refuses the whole run (tests/bridge/add-decl.fs and tests/bridge/
\ module-export.fs read each kind back from the stage). LeanForth-specific.
\
\ A run: bx-start ( sink -- ) writes the metadata; then bx-cinfo ( cinfo -- )
\ writes a ConstantInfo of the four simple kinds (axiomInfo, defnInfo,
\ thmInfo or opaqueInfo), bx-quot ( val -- ) a QuotVal's line, bx-block
\ ( types ctors recs -- ) an inductive block's line, of three Lean Arrays of
\ InductiveVals, ConstructorVals and RecursorVals in their order (borrowed);
\ bx-end ( -- outcome ) ends the run. bx-export ( cinfos decl sink --
\ outcome ) is one run: each ConstantInfo of the Lean Array cinfos (borrowed),
\ then the declaration decl (borrowed; axiomDecl, defnDecl, thmDecl,
\ opaqueDecl, or mutualDefnDecl, each of its definitions in order). Each
\ declaration's names, levels and expressions come before its own line,
\ every object written once, numbered as its record is written (a pointer
\ memo: names from 1, the anonymous name 0; levels from 1, zero 0;
\ expressions from 0). sink ( c-addr u -- outcome ) is given each line
\ (lean-records.fs's lrw-start). The outcome is the first refusal: the
\ sink's or the JSON writer's; full when a memo finds no heap; unsupported
\ for an object no record holds (a ConstantInfo or declaration of another
\ kind, a metavariable or free variable, a level metavariable, a de Bruijn
\ index, name part, count or projection index too large for a cell);
\ invalid for an object without the shape of what its field holds (expr.fs's
\ and decl.fs's shapes: a module file's objects may be any objects), never
\ written as another record. bx-ok? ( -- flag ) is true while nothing was
\ refused; bx-refuse ( outcome -- ) refuses the run (a caller's reason). As
\ lean4export writes them by default, an mdata node is written as the
\ expression it holds, and a letE's nondep flag as false (Lean's kernel
\ types both lets one way: type_checker.cpp's infer_let reads no flag).
\ bx-records ( -- n ) the declaration lines the last run wrote.
\
\ Example (the seeds of Lean loaded and bound):
\   mk-empty-array decl ' sink bx-export   \ an export of decl alone
\
\ State: one context record, bx (the three memos, emptied after each run
\ and freed with the context, and the counters), so that each context
\ writes its own export; one run at a time in a context. A pointer memo
\ numbers objects that live through the run: the caller keeps every object
\ it writes alive until bx-end. Recursion: an expression's depth, as the C++
\ walks recurse, on the return and locals stacks and, a cell or more a level
\ (the parts written so far), on the data stack: scripts/leanforth-run.sh
\ raises all three (64 MiB of data stack for run and check --olean).

base @ decimal
require ../lib/memo.fs
require ../import/lean-records.fs
require ./decl.fs

bridge-open
lf-bridge-private set-current
begin-structure /bx
  /memo +field bx-names
  /memo +field bx-levels
  /memo +field bx-exprs
  field: bx-name#           \ the next name's number
  field: bx-level#          \ the next level's number
  field: bx-expr#           \ the next expression's number
  field: bx-decls           \ the declaration lines written
  field: bx-mark            \ the group mark of the line being written
  field: bx-marks           \ xt ( cinfo -- mark ), or 0: every mark 0
end-structure
/bx context-record: bx
: bx-free ( -- ) bx bx-names memo-free bx bx-levels memo-free bx bx-exprs memo-free ;
' bx-free context-teardown

\ ---- Numbers: a memo from an object's address to its number.
: no-record ( -- 0 ) outcome-unsupported lrw-refuse 0 ;
\ An object without the shape of what its field names (expr.fs, decl.fs): invalid.
: malformed ( -- ) outcome-invalid lrw-refuse ;
: malformed-0 ( x -- 0 ) drop malformed 0 ;
\ The anonymous name and level zero are box 0; another scalar is no Name or Level.
: zero# ( x -- 0 ) 0 box <> if malformed then 0 ;
: memo-ok ( outcome -- ) dup ok? if drop else lrw-refuse then ;
\ A memo emptied for a run, or made (lib/memo.fs's memo-ready, whose name a
\ bridge word of replace.fs hides here).
: emptied ( memo -- ) dup memo-live? if dup memo-empty then
  dup memo-live? if drop else >r 1 1 r> memo-init memo-ok then ;
: bx-ready ( -- )
  bx bx-names emptied bx bx-levels emptied bx bx-exprs emptied
  1 bx bx-name# ! 1 bx bx-level# ! 0 bx bx-expr# ! 0 bx bx-decls !
  0 bx bx-mark ! ;
: bx-empty ( -- ) bx bx-names memo-empty bx bx-levels memo-empty bx bx-exprs memo-empty ;
\ The number of o in memo, if it has one.
: known ( o memo -- n true | false ) 0 swap memo@ ;
\ o's number in memo: n, given as o's record is written.
: numbered! ( n o memo -- ) 0 swap memo! memo-ok ;
: next ( o memo counter -- n ) dup @ dup >r 1+ swap ! r@ -rot numbered! r> ;
: name-new ( n -- in ) bx bx-names bx bx-name# next ;
: level-new ( l -- il ) bx bx-levels bx bx-level# next ;
: expr-new ( e -- ie ) bx bx-exprs bx bx-expr# next ;
\ A small Nat (a scalar) as a cell, else unsupported (0).
: small ( nat -- u ) dup scalar? if unbox else drop no-record then ;

\ ---- Names: anonymous (box 0), Name.str 1 (pre, String), Name.num 2 (pre, Nat).
: name-line ( in pre n -- )
  dup name-str? if name-last string-text lrw-name-str exit then
  name-last small lrw-name-num ;
: name# ( n -- in )
  dup scalar? if zero# exit then dup bx bx-names known if nip exit then
  dup name-link? 0= if malformed-0 exit then
  dup name-pre recurse over name-new {: n pre in :} in pre n name-line in ;
: name. ( n -- ) name# drop ;
: name, ( n -- ) name# lrw-u ;
\ A List of names: each written (names.), or each number listed (names,).
: names-each ( list xt -- ) over list-shaped? if list-each else 2drop malformed then ;
: names. ( list -- ) ['] name. names-each ;
: names, ( list -- ) ['] name, names-each ;

\ ---- Levels: zero (box 0), succ 1, max 2, imax 3, param 4; mvar 5 has no record.
defer level# ( l -- il )
: level-succ ( l -- il ) dup level-arg level# swap level-new tuck swap lrw-succ ;
: level-param ( l -- il ) dup level-arg name# swap level-new tuck swap lrw-param ;
: level-pair ( l -- il ) {: l :}
  l level-arg level# l level-rhs level# l level-new {: a b il :}
  il a b l level-kind l-max = if lrw-max else lrw-imax then il ;
: level-line ( l -- il )
  dup level-kind case l-succ of level-succ endof l-param of level-param endof
    l-max of level-pair endof l-imax of level-pair endof nip no-record swap endcase ;
:noname ( l -- il )
  dup scalar? if zero# exit then dup bx bx-levels known if nip exit then
  dup level-shaped? if level-line else malformed-0 then ;
is level#
: level. ( l -- ) level# drop ;
: level, ( l -- ) level# lrw-u ;

\ ---- Expressions, by expr-kind (expr.fs); each line's members in key order.
defer expr# ( e -- ie )
: bvar-line ( e -- ie ) dup bvar-idx small swap expr-new tuck swap lrw-bvar ;
: sort-line ( e -- ie ) dup sort-level level# swap expr-new tuck swap lrw-sort ;
: app-line ( e -- ie ) {: e :}
  e app-fn expr# e app-arg expr# e expr-new {: f a ie :} ie f a lrw-app ie ;
: const-line ( e -- ie ) {: e :}
  e const-name name# e const-levels ['] level. list-each e expr-new {: n ie :}
  ie s" const" lrw-expr-open n s" name" lrw-member
  s" us" lrw-list e const-levels ['] level, list-each lrw-list-end lrw-expr-close ie ;
: binder-line ( e c-addr u -- ie ) {: e key ku :}
  e binding-name name# e binding-domain expr# e binding-body expr# e expr-new
  {: n t b ie :}
  ie key ku lrw-expr-open e binding-info lrw-binder-info b s" body" lrw-member
  n s" name" lrw-member t s" type" lrw-member lrw-expr-close ie ;
: let-members ( nondep n t v b -- )
  s" body" lrw-member 2>r s" name" lrw-member s" nondep" lrw-flag
  2r> swap s" type" lrw-member s" value" lrw-member ;
: let-line ( e -- ie ) {: e :}
  false e let-name name# e let-type expr# e let-value expr# e let-body expr#
  e expr-new {: ie :} ie s" letE" lrw-expr-open let-members lrw-expr-close ie ;
\ A literal: Literal.natVal 0 (a Nat) or strVal 1 (a String).
: lit-text ( lit -- c-addr u )
  dup obj-tag if 0 ctor-get string-text else 0 ctor-get nat>decimal then ;
: lit-line ( e -- ie ) {: e :}
  e expr-new {: ie :} ie e lit-value lit-text
  e lit-value obj-tag if lrw-str else lrw-nat then ie ;
: proj-line ( e -- ie ) {: e :}
  e proj-sname name# e proj-expr expr# e proj-idx small e expr-new {: n s i ie :}
  ie s" proj" lrw-expr-open i s" idx" lrw-member s s" struct" lrw-member
  n s" typeName" lrw-member lrw-expr-close ie ;
\ An mdata node is the expression it holds (lean4export's default).
: mdata# ( e -- ie ) dup mdata-expr expr# tuck swap bx bx-exprs numbered! ;
: expr-line-2 ( e kind -- ie )
  case k-let of let-line endof      k-lit of lit-line endof
    k-mdata of mdata# endof         k-proj of proj-line endof
    nip no-record swap endcase ;
: expr-line ( e -- ie )
  dup expr-kind case k-bvar of bvar-line endof    k-sort of sort-line endof
    k-const of const-line endof  k-app of app-line endof
    k-lam of s" lam" binder-line endof  k-pi of s" forallE" binder-line endof
    expr-line-2 0 endcase ;
:noname ( e -- ie ) dup bx bx-exprs known if nip exit then
  dup expr-shaped? if expr-line else malformed-0 then ;
is expr#

\ ---- Declarations: a Val's names, levels and expressions first, then its line.
: head-parts ( val -- ) dup val-name name. dup val-params names. val-type expr# drop ;
: val-parts ( val kind -- ) {: val kind :}
  val head-parts val kind val-value ?dup if expr# drop then
  val kind val-all ?dup if names. then ;
: m-names ( list c-addr u -- ) lrw-list names, lrw-list-end ;
: m-all ( val kind -- ) val-all s" all" m-names ;
: m-head ( val -- )
  dup val-params s" levelParams" m-names val-name name# s" name" lrw-member ;
: m-type ( val -- ) val-type expr# s" type" lrw-member ;
: m-value ( val kind -- ) val-value expr# s" value" lrw-member ;
: m-unsafe ( val kind -- ) val-safety 0= lrw-unsafe ;
: m-group ( -- ) bx bx-mark @ lrw-group ;
: axiom-line ( val -- )
  s" axiom" lrw-decl-open m-group dup kind-axiom m-unsafe
  dup m-head m-type lrw-decl-close ;
: hints ( val -- code height )
  dup 2 ctor-get hints-shaped? if kind-defn val-hints else drop malformed 0 0 then ;
: defn-line ( val -- )
  s" def" lrw-decl-open dup kind-defn m-all m-group dup hints lrw-hints dup m-head
  dup kind-defn val-safety lrw-safety dup m-type kind-defn m-value lrw-decl-close ;
: thm-line ( val -- )
  s" thm" lrw-decl-open dup kind-thm m-all dup m-head dup m-type kind-thm m-value
  lrw-decl-close ;
: opaque-line ( val -- )
  s" opaque" lrw-decl-open dup kind-opaque m-all m-group
  dup kind-opaque m-unsafe dup m-head
  dup m-type kind-opaque m-value lrw-decl-close ;
\ The line of a Val of a simple kind (0 .. 3: the callers ask simple-kind?).
: val-line ( val kind -- )
  case kind-axiom of axiom-line endof kind-defn of defn-line endof
    kind-thm of thm-line endof drop opaque-line 0 endcase ;
: counted-line ( -- ) 1 bx bx-decls +! ;
: bx-val ( val kind -- )
  2dup val-shaped? if 2dup val-parts val-line counted-line else 2drop malformed then ;
\ A ConstantInfo of tag 0 .. 3 holds the Val of the declaration kind of that tag.
: info? ( cinfo -- flag ) dup obj-tag 1 0 shaped? ;
: cinfo-mark ( cinfo -- mark ) bx bx-marks @ ?dup if execute else drop 0 then ;
: cinfo, ( cinfo -- )
  dup info? 0= if drop malformed exit then
  dup obj-tag dup simple-kind?
  if over cinfo-mark bx bx-mark ! swap 0 ctor-get swap bx-val exit then
  2drop no-record drop ;
: cinfos, ( array -- ) ['] cinfo, array-each ;

\ ---- The quotient's four constants, a line each.
: quot-line ( val -- )
  s" quot" lrw-decl-open dup quot-kind lrw-quot-kind dup m-head m-type lrw-decl-close ;
\ ---- An inductive block: its types, constructors and recursors (Lean Arrays of their
\ Vals), their names and expressions first, then one line of three lists in key order.
: shaped ( kind xt val -- kind xt )
  dup 3 pick val-shaped? if over execute else drop malformed then ;
: shaped-each ( array kind xt -- ) rot ['] shaped array-each 2drop ;
: rule. ( rule -- )
  dup rule-shaped? if dup rule-ctor name. rule-rhs expr# drop else drop malformed then ;
: rules-each ( val xt -- ) swap recv-rules dup list-shaped? if swap list-each else
  2drop malformed then ;
: type-parts ( val -- ) dup head-parts dup ind-all names. ind-ctors names. ;
: ctor-parts ( val -- ) dup head-parts ctorv-induct name. ;
: rec-parts ( val -- ) dup head-parts dup recv-all names. ['] rule. rules-each ;
: count, ( nat c-addr u -- ) rot small -rot lrw-member ;
: ctor-element ( val -- )
  lrw-open dup ctorv-cidx s" cidx" count, dup ctorv-induct name# s" induct" lrw-member
  dup ctorv-unsafe? lrw-unsafe dup m-head dup ctorv-fields# s" numFields" count,
  dup ctorv-params# s" numParams" count, m-type lrw-close ;
: rule-element ( rule -- )
  lrw-open dup rule-ctor name# s" ctor" lrw-member dup rule-fields# s" nfields" count,
  rule-rhs expr# s" rhs" lrw-member lrw-close ;
: rec-counts ( val -- )
  dup recv-indices# s" numIndices" count, dup recv-minors# s" numMinors" count,
  dup recv-motives# s" numMotives" count, recv-params# s" numParams" count, ;
: rec-element ( val -- )
  lrw-open dup recv-all s" all" m-names dup recv-unsafe? lrw-unsafe
  dup recv-k? s" k" lrw-flag dup m-head dup rec-counts
  s" rules" lrw-list dup ['] rule-element rules-each lrw-list-end m-type lrw-close ;
: type-flags ( val -- )
  dup ind-rec? s" isRec" lrw-flag dup ind-reflexive? s" isReflexive" lrw-flag
  ind-unsafe? lrw-unsafe ;
: type-element ( val -- )
  lrw-open dup ind-all s" all" m-names dup ind-ctors s" ctors" m-names dup type-flags
  dup m-head dup ind-indices# s" numIndices" count, dup ind-nested# s" numNested" count,
  dup ind-params# s" numParams" count, m-type lrw-close ;
: elements ( array kind xt c-addr u -- ) lrw-list shaped-each lrw-list-end ;
: block-line ( types ctors recs -- )
  s" inductive" lrw-decl-open info-rec ['] rec-element 2>r swap info-ctor
  ['] ctor-element s" ctors" elements 2r> s" recs" elements
  info-induct ['] type-element s" types" elements lrw-decl-close ;
\ In lean4export's order: the types, the constructors, the recursors.
: block-parts ( types ctors recs -- )
  rot info-induct ['] type-parts shaped-each swap info-ctor ['] ctor-parts shaped-each
  info-rec ['] rec-parts shaped-each ;
\ The mark of a declaration for Lean's relaxed check (ADR 0023 R11): an
\ unsafe or partial one given alone (1; a safe one has none), and the
\ first definition of the rest of a mutual declaration's list (2 more
\ follow, 3 the last).
lf-bridge set-current
: alone-mark ( val kind -- mark ) val-safety 1 <> 1 and ;
: member-mark ( list -- mark ) tl scalar? if 3 else 2 then ;
lf-bridge-private set-current
: marked, ( val kind mark -- ) bx bx-mark ! bx-val ;
: defns, ( list -- )
  begin dup scalar? 0= while dup hd kind-defn 2 pick member-mark marked, tl repeat drop ;
: decl, ( decl -- )
  dup decl-kind dup simple-kind?
  if swap decl-val swap 2dup alone-mark marked, exit then
  kind-mutual = if decl-defs defns, else drop no-record drop then ;
lf-bridge set-current
\ The marks of the ConstantInfos the next run writes: xt ( cinfo -- mark ),
\ until bx-end; without one they have none (a module file's never do).
: bx-marks! ( xt -- ) bx bx-marks ! ;
\ A run of the writer: started on a sink (the metadata written), then lines, then ended
\ with its outcome (bx-export is one such run).
: bx-start ( sink -- ) lrw-start bx-ready lrw-meta ;
: bx-end ( -- outcome ) bx-empty 0 bx-marks! lrw-outcome ;
: bx-ok? ( -- flag ) lrw-ok? ;
: bx-refuse ( outcome -- ) lrw-refuse ;
: bx-cinfo ( cinfo -- ) cinfo, ;
: bx-quot ( val -- )
  dup info-quot val-shaped? if dup head-parts quot-line counted-line exit then
  drop malformed ;
\ The line only of a block whose parts were written: it reads the rules again.
: bx-block ( types ctors recs -- )
  3dup block-parts bx-ok? if block-line counted-line else 2drop drop then ;
: bx-export ( cinfos decl sink -- outcome ) bx-start swap cinfos, decl, bx-end ;
: bx-records ( -- n ) bx bx-decls @ ;
bridge-close
base !
