\ The kernel bridge's object writer: Lean 4.35.0's declarations and
\ ConstantInfos, as Lean's objects hold them, written as the records of a
\ lean4export 3.1.0 export (the record layer import/lean-records.fs), for
\ the importer stage to read and LeanForth's kernel to check (the add path,
\ docs/development/BRIDGE.md "Adding declarations"). On the trust
\ boundary: a wrong record makes the kernel check a different declaration;
\ so every field is written from the object, no field is guessed, and a
\ node the format has no record for refuses the whole run (tests/bridge/
\ add-decl.fs reads each kind back from the stage). LeanForth-specific.
\
\ bx-export ( cinfos decl sink -- outcome ): the metadata, then each
\ ConstantInfo of the Lean Array cinfos (borrowed; axiomInfo, defnInfo,
\ thmInfo or opaqueInfo, in order), then the declaration decl (borrowed;
\ axiomDecl, defnDecl, thmDecl, opaqueDecl, or mutualDefnDecl, each of its
\ definitions in order), each declaration's names, levels and expressions
\ before its own line, every object written once, numbered as its record
\ is written (a pointer memo: names from 1, the anonymous name 0; levels
\ from 1, zero 0; expressions from 0). sink ( c-addr u -- outcome ) is
\ given each line (lean-records.fs's lrw-start). The outcome is the first
\ refusal: the sink's or the JSON writer's; full when a memo finds no heap;
\ unsupported for an object no record holds (a ConstantInfo or declaration
\ of another kind, a metavariable or free variable, a level metavariable,
\ a de Bruijn index, name part or projection index too large for a cell),
\ never written as another record. As lean4export writes them by default,
\ an mdata node is written as the expression it holds, and a letE's nondep
\ flag as false (Lean's kernel types both lets one way: type_checker.cpp's
\ infer_let reads no flag). bx-records ( -- n ) the declaration lines the
\ last run wrote.
\
\ Example (the seeds of Lean loaded and bound):
\   mk-empty-array decl ' sink bx-export   \ an export of decl alone
\
\ State: one context record, bx (the three memos, emptied after each run
\ and freed with the context, and the counters), so that each context
\ writes its own export; one run at a time in a context. Recursion: an
\ expression's depth, on the return stack (16M cells in bin/leanforth run),
\ as the C++ walks recurse.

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
end-structure
/bx context-record: bx
: bx-free ( -- ) bx bx-names memo-free bx bx-levels memo-free bx bx-exprs memo-free ;
' bx-free context-teardown

\ ---- Numbers: a memo from an object's address to its number.
: no-record ( -- 0 ) outcome-unsupported lrw-refuse 0 ;
: memo-ok ( outcome -- ) dup ok? if drop else lrw-refuse then ;
\ A memo emptied for a run, or made (lib/memo.fs's memo-ready, whose name a
\ bridge word of replace.fs hides here).
: emptied ( memo -- ) dup memo-live? if dup memo-empty then
  dup memo-live? if drop else >r 1 1 r> memo-init memo-ok then ;
: bx-ready ( -- )
  bx bx-names emptied bx bx-levels emptied bx bx-exprs emptied
  1 bx bx-name# ! 1 bx bx-level# ! 0 bx bx-expr# ! 0 bx bx-decls ! ;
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
\ xt ( x -- ) on each element of a Lean List.
: each ( list xt -- ) {: xt :}
  begin dup scalar? 0= while dup hd xt execute tl repeat drop ;

\ ---- Names: anonymous (box 0), Name.str 1 (pre, String), Name.num 2 (pre, Nat).
: name-line ( in pre n -- )
  dup obj-tag 1 = if 1 ctor-get string-text lrw-name-str exit then
  1 ctor-get small lrw-name-num ;
: name# ( n -- in )
  dup scalar? if drop 0 exit then dup bx bx-names known if nip exit then
  dup 0 ctor-get recurse over name-new {: n pre in :} in pre n name-line in ;
: name. ( n -- ) name# drop ;
: name, ( n -- ) name# lrw-u ;

\ ---- Levels: zero (box 0), succ 1, max 2, imax 3, param 4; mvar 5 has no record.
defer level# ( l -- il )
: level-succ ( l -- il ) dup level-arg level# swap level-new tuck swap lrw-succ ;
: level-param ( l -- il ) dup level-arg name# swap level-new tuck swap lrw-param ;
: level-pair ( l -- il ) {: l :}
  l level-arg level# l level-rhs level# l level-new {: a b il :}
  il a b l level-kind 2 = if lrw-max else lrw-imax then il ;
: level-line ( l -- il )
  dup level-kind case 1 of level-succ endof 4 of level-param endof
    2 of level-pair endof 3 of level-pair endof nip no-record swap endcase ;
:noname ( l -- il )
  dup scalar? if drop 0 exit then dup bx bx-levels known if nip exit then level-line ;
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
  e const-name name# e const-levels ['] level. each e expr-new {: n ie :}
  ie s" const" lrw-expr-open n s" name" lrw-member
  s" us" lrw-list e const-levels ['] level, each lrw-list-end lrw-expr-close ie ;
: binder-line ( e c-addr u -- ie ) {: e key ku :}
  e binding-name name# e binding-domain expr# e binding-body expr# e expr-new
  {: n t b ie :}
  ie key ku lrw-expr-open e binding-info lrw-binder-info b s" body" lrw-member
  n s" name" lrw-member t s" type" lrw-member lrw-expr-close ie ;
: let-members ( n t v b -- )
  s" body" lrw-member 2>r s" name" lrw-member false s" nondep" lrw-flag
  2r> swap s" type" lrw-member s" value" lrw-member ;
: let-line ( e -- ie ) {: e :}
  e let-name name# e let-type expr# e let-value expr# e let-body expr# e expr-new {: ie :}
  ie s" letE" lrw-expr-open let-members lrw-expr-close ie ;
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
:noname ( e -- ie ) dup bx bx-exprs known if nip exit then expr-line ;
is expr#

\ ---- Declarations: a Val's names, levels and expressions first, then its line.
: val-parts ( val kind -- ) {: val kind :}
  val val-name name. val val-params ['] name. each val val-type expr# drop
  val kind val-value ?dup if expr# drop then
  val kind val-all ?dup if ['] name. each then ;
: m-all ( val kind -- ) val-all s" all" lrw-list ['] name, each lrw-list-end ;
: m-head ( val -- )
  dup val-params s" levelParams" lrw-list ['] name, each lrw-list-end
  val-name name# s" name" lrw-member ;
: m-type ( val -- ) val-type expr# s" type" lrw-member ;
: m-value ( val kind -- ) val-value expr# s" value" lrw-member ;
: m-unsafe ( val kind -- ) val-safety 0= lrw-unsafe ;
: axiom-line ( val -- )
  s" axiom" lrw-decl-open dup kind-axiom m-unsafe dup m-head m-type lrw-decl-close ;
: defn-line ( val -- ) {: v :}
  s" def" lrw-decl-open v kind-defn m-all v kind-defn val-hints lrw-hints v m-head
  v kind-defn val-safety lrw-safety v m-type v kind-defn m-value lrw-decl-close ;
: thm-line ( val -- ) {: v :}
  s" thm" lrw-decl-open v kind-thm m-all v m-head v m-type v kind-thm m-value
  lrw-decl-close ;
: opaque-line ( val -- ) {: v :}
  s" opaque" lrw-decl-open v kind-opaque m-all v kind-opaque m-unsafe v m-head v m-type
  v kind-opaque m-value lrw-decl-close ;
\ The line of a Val of a simple kind (0 .. 3: the callers ask simple-kind?).
: val-line ( val kind -- )
  case kind-axiom of axiom-line endof kind-defn of defn-line endof
    kind-thm of thm-line endof drop opaque-line 0 endcase ;
: bx-val ( val kind -- ) 2dup val-parts val-line 1 bx bx-decls +! ;
\ A ConstantInfo of tag 0 .. 3 holds the Val of the declaration kind of that tag.
: cinfo, ( cinfo -- )
  dup obj-tag dup simple-kind? if swap 0 ctor-get swap bx-val exit then
  2drop no-record drop ;
: cinfos, ( array -- ) dup array-size 0 ?do dup i array-uget-borrowed cinfo, loop drop ;
: defn, ( val -- ) kind-defn bx-val ;
: decl, ( decl -- )
  dup decl-kind dup simple-kind? if swap decl-val swap bx-val exit then
  kind-mutual = if decl-defs ['] defn, each else drop no-record drop then ;
lf-bridge set-current
: bx-export ( cinfos decl sink -- outcome )
  lrw-start bx-ready lrw-meta swap cinfos, decl, bx-empty lrw-outcome ;
: bx-records ( -- n ) bx bx-decls @ ;
bridge-close
base !
