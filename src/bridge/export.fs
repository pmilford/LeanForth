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
\ bx-cinfos ( cinfos -- ) the lines of a Lean Array of ConstantInfos, the members of a
\ block as one; bx-end ( -- outcome ) ends the run. bx-export ( cinfos sink -- outcome )
\ is one run: each ConstantInfo of the Lean Array cinfos (borrowed) in order, the
\ members of an inductive block (inductInfos, then its ctorInfos, then its
\ recInfos, one after the other) as one line, so that the k-th ConstantInfo is
\ the checker's k-th declaration. Each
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
\ written as another record.
\ As lean4export writes them by default, an mdata node is written as the
\ expression it holds, and a letE's nondep flag as false (Lean's kernel
\ types both lets one way: type_checker.cpp's infer_let reads no flag).
\ bx-records ( -- n ) the declaration lines the last run wrote.
\
\ Two ends (ADR 0030). A run gives each name, level and expression to its taker, a table
\ with a word for each kind of piece: the line writer, or, after bx-direct ( stage -- )
\ right behind bx-start, the stage itself (import/pieces.fs), which must be the one that
\ the sink's lines go to. Declarations are lines in both. Both ways give a stage the same
\ bytes and refusals, but for a constant with more levels than a line has room for
\ (tests/bridge/two-ways.fs). A taker for another purpose is given by bx-taken-by
\ ( taker -- ), as bridge/term-sum.fs does.
\ bx-end lets the taker go; after a THROW in a run bx-let-go
\ ( -- ) does.
\
\ Example (the seeds of Lean loaded and bound):
\   cinfos ' sink bx-export   \ an export of those ConstantInfos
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
require ../import/pieces.fs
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
  3 cells +field bx-members \ the block being gathered: its types', constructors' and
                            \ recursors' Vals, Lean Arrays (owned)
  field: bx-taker           \ who takes the pieces: a /taker's words
  field: bx-stage           \ the stage of the direct one, or 0
end-structure
/bx context-record: bx
: members ( -- end start ) bx bx-members 3 cells bounds ;
: members-free ( -- ) members held-all-go ;
: bx-free ( -- )
  members-free bx bx-names memo-free bx bx-levels memo-free bx bx-exprs memo-free ;
' bx-free context-teardown

\ ---- The taker's words: ( i*x -- ), the piece's own number first.
begin-structure /taker
  field: tk-name-str        \ in pre c-addr u
  field: tk-name-num        \ in pre u
  field: tk-succ            \ il l
  field: tk-param           \ il name
  field: tk-max             \ il l1 l2
  field: tk-imax            \ il l1 l2
  field: tk-bvar            \ ie u
  field: tk-sort            \ ie l
  field: tk-const           \ ie name levels, a Lean List whose members have numbers
  field: tk-app             \ ie fn arg
  field: tk-lam             \ ie info name type body
  field: tk-forall          \ ie info name type body
  field: tk-let             \ ie name type value body
  field: tk-proj            \ ie name idx struct
  field: tk-nat             \ ie c-addr u, digits
  field: tk-str             \ ie c-addr u
end-structure
macro: taker ( -- a-addr ) bx bx-taker @ ;macro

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
\ A piece of one member x, through the taker's word xt ( number x -- ).
: level-given ( l x xt -- il ) >r swap level-new tuck swap r> execute ;
: expr-given ( e x xt -- ie ) >r swap expr-new tuck swap r> execute ;
\ A small Nat (a scalar) as a cell, else unsupported (0).
: small ( nat -- u ) dup scalar? if unbox else drop no-record then ;

\ ---- Names: anonymous (box 0), Name.str 1 (pre, String), Name.num 2 (pre, Nat).
: name-line ( in pre n -- )
  dup name-str? if name-last string-text taker tk-name-str perform exit then
  name-last small taker tk-name-num perform ;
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
: level-succ ( l -- il ) dup level-arg level# taker tk-succ @ level-given ;
: level-param ( l -- il ) dup level-arg name# taker tk-param @ level-given ;
: level-pair ( l -- il ) {: l :}
  l level-arg level# l level-rhs level# l level-new {: a b il :}
  il a b taker l level-kind l-max = if tk-max else tk-imax then perform il ;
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
: bvar-line ( e -- ie ) dup bvar-idx small taker tk-bvar @ expr-given ;
: sort-line ( e -- ie ) dup sort-level level# taker tk-sort @ expr-given ;
: app-line ( e -- ie ) {: e :}
  e app-fn expr# e app-arg expr# e expr-new {: f a ie :}
  ie f a taker tk-app perform ie ;
: const-line ( e -- ie ) {: e :}
  e const-name name# e const-levels ['] level. list-each e expr-new {: n ie :}
  ie n e const-levels taker tk-const perform ie ;
: binder-line ( e xt -- ie ) {: e xt :}   \ xt: the taker's word
  e binding-name name# e binding-domain expr# e binding-body expr# e expr-new
  {: n t b ie :} ie e binding-info n t b xt execute ie ;
: let-line ( e -- ie ) {: e :}
  e let-name name# e let-type expr# e let-value expr# e let-body expr# e expr-new
  {: n t v b ie :} ie n t v b taker tk-let perform ie ;
\ A literal: Literal.natVal 0 (a Nat) or strVal 1 (a String).
: lit-text ( lit -- c-addr u )
  dup obj-tag if 0 ctor-get string-text else 0 ctor-get nat>decimal then ;
: lit-line ( e -- ie ) {: e :}
  e expr-new {: ie :} ie e lit-value lit-text
  taker e lit-value obj-tag if tk-str else tk-nat then perform ie ;
: proj-line ( e -- ie ) {: e :}
  e proj-sname name# e proj-expr expr# e proj-idx small e expr-new {: n s i ie :}
  ie n i s taker tk-proj perform ie ;
\ An mdata node is the expression it holds (lean4export's default).
: mdata# ( e -- ie ) dup mdata-expr expr# tuck swap bx bx-exprs numbered! ;
: expr-line-2 ( e kind -- ie )
  case k-let of let-line endof      k-lit of lit-line endof
    k-mdata of mdata# endof         k-proj of proj-line endof
    nip no-record swap endcase ;
: expr-line ( e -- ie )
  dup expr-kind case k-bvar of bvar-line endof    k-sort of sort-line endof
    k-const of const-line endof  k-app of app-line endof
    k-lam of taker tk-lam @ binder-line endof  k-pi of taker tk-forall @ binder-line endof
    expr-line-2 0 endcase ;
:noname ( e -- ie ) dup bx bx-exprs known if nip exit then
  dup expr-shaped? if expr-line else malformed-0 then ;
is expr#

\ ---- The line writer; each line's members in key order.
: const-text ( ie name levels -- )
  rot s" const" lrw-expr-open swap s" name" lrw-member
  s" us" lrw-list ['] level, list-each lrw-list-end lrw-expr-close ;
: binder-text ( ie info name type body c-addr u -- )
  {: ie info n t b key ku :}
  ie key ku lrw-expr-open info lrw-binder-info b s" body" lrw-member
  n s" name" lrw-member t s" type" lrw-member lrw-expr-close ;
: lam-text ( ie info name type body -- ) s" lam" binder-text ;
: forall-text ( ie info name type body -- ) s" forallE" binder-text ;
: let-text ( ie name type value body -- )
  {: ie n t v b :}
  ie s" letE" lrw-expr-open b s" body" lrw-member n s" name" lrw-member false s" nondep"
  lrw-flag t s" type" lrw-member v s" value" lrw-member lrw-expr-close ;
: proj-text ( ie name idx struct -- )
  {: ie n i s :}
  ie s" proj" lrw-expr-open i s" idx" lrw-member s s" struct" lrw-member
  n s" typeName" lrw-member lrw-expr-close ;
create line-taker   \ in /taker's order
  ' lrw-name-str , ' lrw-name-num , ' lrw-succ , ' lrw-param , ' lrw-max , ' lrw-imax ,
  ' lrw-bvar , ' lrw-sort , ' const-text , ' lrw-app , ' lam-text , ' forall-text ,
  ' let-text , ' proj-text , ' lrw-nat , ' lrw-str ,

\ ---- The stage as the taker: a piece of n items through import/pieces.fs's word xt, and
\ nothing after the first refusal, as the sink gets no line then.
: to-stage ( i*x n xt -- )
  lrw-ok? if nip bx bx-stage @ swap execute lrw-refuse else drop ndrop then ;
: direct-name-str ( in pre c-addr u -- ) 4 ['] piece-name-str to-stage ;
: direct-name-num ( in pre u -- ) 3 ['] piece-name-num to-stage ;
: direct-succ ( il l -- ) 2 ['] piece-succ to-stage ;
: direct-param ( il name -- ) 2 ['] piece-param to-stage ;
: direct-max ( il l1 l2 -- ) 3 ['] piece-max to-stage ;
: direct-imax ( il l1 l2 -- ) 3 ['] piece-imax to-stage ;
: direct-bvar ( ie u -- ) 2 ['] piece-bvar to-stage ;
: direct-sort ( ie l -- ) 2 ['] piece-sort to-stage ;
: direct-item ( level -- ) level# 1 ['] piece-item to-stage ;
: direct-const ( ie name levels -- )
  0 ['] piece-list to-stage  ['] direct-item list-each  2 ['] piece-const to-stage ;
: direct-app ( ie fn arg -- ) 3 ['] piece-app to-stage ;
: direct-lam ( ie info name type body -- ) 5 ['] piece-lam to-stage ;
: direct-forall ( ie info name type body -- ) 5 ['] piece-forall to-stage ;
: direct-let ( ie name type value body -- ) 5 ['] piece-let to-stage ;
: direct-proj ( ie name idx struct -- ) 4 ['] piece-proj to-stage ;
: direct-nat ( ie c-addr u -- ) 3 ['] piece-nat to-stage ;
: direct-str ( ie c-addr u -- ) 3 ['] piece-str to-stage ;
create stage-taker   \ in /taker's order
  ' direct-name-str , ' direct-name-num , ' direct-succ , ' direct-param ,
  ' direct-max , ' direct-imax , ' direct-bvar , ' direct-sort , ' direct-const ,
  ' direct-app , ' direct-lam , ' direct-forall , ' direct-let , ' direct-proj ,
  ' direct-nat , ' direct-str ,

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

\ ---- The quotient's four constants, a line each.
: quot-line ( val -- )
  s" quot" lrw-decl-open dup quot-kind lrw-quot-kind dup m-head m-type lrw-decl-close ;
: quot, ( val -- )
  dup info-quot val-shaped? if dup head-parts quot-line counted-line exit then
  drop malformed ;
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
\ The mark of a block: alone, for an unsafe one of a run that marks (bx-marks!).
: block-mark ( types -- mark )
  bx bx-marks @ 0= over array-size 0= or if drop 0 exit then
  0 array-uget-borrowed ind-unsafe? 1 and ;
: block-line ( types ctors recs -- )
  {: types ctors recs :}  s" inductive" lrw-decl-open
  ctors info-ctor ['] ctor-element s" ctors" elements  types block-mark lrw-group
  recs info-rec ['] rec-element s" recs" elements
  types info-induct ['] type-element s" types" elements  lrw-decl-close ;
\ In lean4export's order: the types, the constructors, the recursors.
: block-parts ( types ctors recs -- )
  rot info-induct ['] type-parts shaped-each swap info-ctor ['] ctor-parts shaped-each
  info-rec ['] rec-parts shaped-each ;
\ The line only of a block whose parts were written: it reads the rules again.
: block, ( types ctors recs -- )
  3dup block-parts lrw-ok? if block-line counted-line else 2drop drop then ;

\ ---- ConstantInfos one after another: a simple kind's Val is its line (a ConstantInfo of
\ tag 0 .. 3 holds the Val of the declaration kind of that tag); a block's members are
\ gathered by kind, and its line written when another block or kind begins.
: members-new ( -- ) members held-all-new ;
: member-array ( kind -- a-addr ) info-induct - cells bx bx-members + ;
: gathered ( kind -- n ) member-array @ array-size ;
: gathered, ( -- )
  info-induct gathered info-ctor gathered + info-rec gathered + 0= if exit then
  info-induct member-array @ info-ctor member-array @ info-rec member-array @ block,
  members-new ;
: member, ( val kind -- )
  dup info-rec <> info-rec gathered 0<> and if gathered, then
  swap counted swap member-array held+ ;
: info? ( cinfo -- flag ) dup obj-tag 1 0 shaped? ;
: cinfo-mark ( cinfo -- mark ) bx bx-marks @ ?dup if execute else drop 0 then ;
: other, ( val kind -- ) 2drop no-record drop ;
\ A ConstantInfo's line; one of no simple kind is xt's ( val kind -- ).
: cinfo-with ( cinfo xt -- ) {: xt :}
  dup info? 0= if drop malformed exit then
  dup cinfo-val over cinfo-kind dup simple-kind? 0= if xt execute drop exit then
  rot cinfo-mark bx bx-mark ! bx-val ;
: gather ( val kind -- )
  dup info-quot = if drop gathered, quot, exit then
  dup info-induct info-rec 1+ within if member, else other, then ;
: cinfo, ( cinfo -- )
  dup obj-tag simple-kind? if gathered, then ['] gather cinfo-with ;
: cinfos, ( array -- ) members-new ['] cinfo, array-each gathered, members-free ;
\ The marks of a declaration for Lean's relaxed check (ADR 0023 R11): an unsafe or partial
\ one given alone has 1, a safe one none; of a mutual declaration, a definition has 2 when
\ more follow, the last has 3.
lf-bridge set-current
: alone-mark ( val kind -- mark ) val-safety 1 <> 1 and ;
: member-mark ( last? -- mark ) if 3 else 2 then ;
\ The marks of the ConstantInfos the next run writes: xt ( cinfo -- mark ),
\ until bx-end; without one they have none (a module file's never do).
: bx-marks! ( xt -- ) bx bx-marks ! ;
\ A run of the writer: started on a sink (the metadata written), then lines, then ended
\ with its outcome (bx-export is one such run).
: bx-let-go ( -- ) 0 bx bx-stage !  line-taker bx bx-taker ! ;
: bx-start ( sink -- ) bx-let-go lrw-start bx-ready lrw-meta ;
: bx-direct ( stage -- ) bx bx-stage !  stage-taker bx bx-taker ! ;
\ The pieces go to a taker of the caller's until bx-end (bridge/term-sum.fs).
: bx-taken-by ( taker -- ) bx bx-taker ! ;
: bx-end ( -- outcome ) bx-let-go bx-empty 0 bx-marks! lrw-outcome ;
: bx-cinfo ( cinfo -- ) ['] other, cinfo-with ;
: bx-quot ( val -- ) quot, ;
: bx-block ( types ctors recs -- ) block, ;
\ The definitions of a mutual group, an Array of their Vals, marked as one (ADR 0027 U2).
: bx-group ( vals -- )
  dup array-size 0 ?do
    dup array-size 1- i = member-mark bx bx-mark !
    dup i array-uget-borrowed kind-defn bx-val
  loop drop ;
: bx-cinfos ( cinfos -- ) cinfos, ;
: bx-export ( cinfos sink -- outcome ) bx-start bx-cinfos bx-end ;
: bx-records ( -- n ) bx bx-decls @ ;
bridge-close
base !
