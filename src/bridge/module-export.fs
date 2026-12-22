\ The constants of Lean 4.35.0's module files, written for LeanForth's kernel
\ (translation route slice 6d; docs/development/MODULE_FILES.md, "Constants
\ written for the kernel"). Untrusted: a writer, never a verdict. Every record
\ it writes is a lean4export record that the importer stage reads and the
\ kernel checks (bin/leanforth check --olean); a constant it leaves out is
\ counted and reported, never accepted.
\
\ mx-run ( c-addr u dir-addr dir-u sink -- outcome ) reads the module c-addr u
\ (a dotted name: Init) and every module it imports, each once, imports first,
\ as Lean's importModules at the private level reads them (Environment.lean
\ 2079-2240): from dir/Init/Prelude.olean and so on the main part, and for a
\ module (ModuleData.isModule) its server and private parts too
\ (rt/region.fs's compacted-region-read, each with the parts before it as
\ dependencies), its constants and imports those of its private part. Then
\ it writes, to the writer's sink ( c-addr u -- outcome ) (bridge/export.fs),
\ every constant that is neither unsafe nor partial (Lean's
\ ConstantInfo.isUnsafe, isPartial): module by module, in the order each
\ module holds them, each after the constants it uses, as lean4export's
\ dumpConstant orders them (LeanExport/Basic.lean 252-424): the constants of
\ its type and value first (getUsedConstants: a node's children in the
\ order domain, body, function, argument), Nat before a number literal and
\ Char.ofNat and String.ofList before a string literal; Eq before the
\ quotient's four constants, written together in the order Quot, Quot.mk,
\ Quot.lift, Quot.ind; an inductive type's whole block on one line (each type
\ of its "all" list with its constructors, then the recursors naming the type
\ in their "all", in Lean's NameSet order: by the name's hash, then the
\ constants of each type, constructor and recursor, then those of the
\ recursors' rules); a constructor or recursor by its block. Unlike
\ lean4export, the constants whose names are internal are written too (it
\ starts from the others), and partial definitions are left out (it writes
\ them; LeanForth's kernel, as Lean's, refuses a safe constant using one).
\
\ The outcome: ok; full when memory ran out; the writer's or the sink's
\ refusal; invalid when a module name has an empty or number part (Lean's
\ "ill-formed import"), a module file does not exist or its region is
\ refused, the imports go round in a cycle (Lean recurses without end), a
\ module's data, a ConstantInfo or a field the writer reads has another
\ shape, a ConstantInfo's name is not its module's name for it, a constant
\ used is in no module or is one of those left out (unsafe or partial), an
\ inductive block names a constant of another kind or an unsafe one, an
\ inductive type is named by no recursor (Lean makes one for every type), or a
\ safe constant is left unwritten (a constructor its type does not list, a
\ recursor of no inductive type); unsupported when a constant is in two
\ modules (Lean keeps one when it subsumes the other: plan 6b) or two
\ recursors of a block have the same hash. mx-reason ( -- s | 0 ) is why,
\ a Lean String (borrowed), 0 after an ok run.
\
\ mx-write ( datas sink -- outcome ) writes the constants of the ModuleData of the Lean
\ Array datas (borrowed), in its order, as mx-run writes those it read (no file is read;
\ the modules are not named): a caller that has the modules' data, and the tests.
\
\ After a run: mx-modules ( -- n ) the modules read, mx-constants ( -- n )
\ the constants of all of them, mx-written ( -- n ) those written,
\ mx-partial ( -- n ) the partial definitions left out and mx-unsafe
\ ( kind -- n ) the unsafe constants left out of each kind (ConstantInfo's
\ tag, 0 axiom .. 7 recursor), mx-duplicates ( -- n ) the theorems met in two modules
\ (Lean's import keeps the later, which is written; the earlier's proof is not);
\ mx-each-file ( x xt -- x' ) runs xt ( x s -- x' ) on each file read, in the order
\ read: its path (a Lean String, borrowed), dir/A/B.olean, for a module also
\ dir/A/B.olean.server and dir/A/B.olean.private.
\ mx-free ( -- ) lets every region and name go; the counts stay until the next run.
\
\ Example (rt/io.fs's mk-io-user-error set, as cli/olean.fs sets it):
\   s" Init" s" /path/lib/lean" ' stage-line mx-run .  mx-written .  mx-free
\
\ State: one context record, mx (the regions, the four name maps, the
\ counts), so that each context reads its own modules; one run at a time in
\ a context. Every region stays read until mx-free, which the writer's
\ pointer memos need (an object's number is its address). Recursion: a
\ constant's dumpConstant runs that of each constant it uses before it
\ writes, on the return stack, as lean4export recurses (Init's longest
\ chain is a few thousand constants deep); an expression is walked by
\ bridge/replace.fs's walk-each.

base @ decimal
require ../lib/sort.fs
require ../lib/bytes.fs
require ../lib/texts.fs
require ../lib/xt-table.fs
require ../rt/region.fs
require ./names.fs
require ./eq.fs
require ./kexc.fs
require ./export.fs
require ./closure.fs

bridge-open
lf-bridge-private set-current
begin-structure /mx
  2 cells +field mx-dir     \ the folder of the module files (the caller's text)
  field: mx-regions         \ every region read, a Lean List (0 before the first)
  field: mx-deps            \ the parts of the module being read: an Array of regions
  field: mx-files           \ the files read, in order: their paths (an Array of Strings)
  field: mx-datas           \ the modules, imports first: their ModuleData (the private
                            \ part's, or the main's; a Lean Array)
  /memo +field mx-mods      \ module name -> box 1 (being read) or box 2 (read)
  /memo +field mx-consts    \ constant name -> its ConstantInfo
  /memo +field mx-recs      \ inductive type's name -> List of the recursors naming it
  field: mx-read#  field: mx-total  field: mx-partials  field: mx-twins
  8 cells +field mx-unsafes \ the unsafe constants left out, by kind
end-structure
/mx context-record: mx
: maps-free ( -- )
  mx mx-mods nmap-free mx mx-consts nmap-free mx mx-recs nmap-free ;
: region-free ( region -- ) dup inc compacted-region-free dec ;
: regions-free ( list -- ) dup ['] region-free list-each dec ;
lf-bridge set-current
: mx-free ( -- )
  cl-free maps-free mx mx-files held-go mx mx-datas held-go mx mx-deps held-go
  mx mx-regions @ ?dup if regions-free then 0 mx mx-regions ! ;
' mx-free context-teardown

lf-bridge-private set-current
\ ---- Refusals: closure.fs's, the first one's reason kept (s consumed).
: malformed-in ( name -- ) s" the constant " s"  is malformed" said ;

\ ---- Names.
: plain? ( n -- flag )
  begin dup object? while dup obj-tag 1 <> if drop false exit then name-pre repeat
  0 box = ;

\ ---- Reading the modules: ModuleData (imports, constNames, constants, extraConstNames,
\ entries; isModule a byte).
: md-shaped? ( md -- flag ) 0 5 1 shaped? ;
: md-imports ( md -- a ) 0 ctor-get ;        : md-names ( md -- a ) 1 ctor-get ;
: md-constants ( md -- a ) 2 ctor-get ;
: module? ( md -- flag ) 5 cells ctor-get-uint8 0<> ;
\ dir/A/B.ext of the module A.B (modToFilePath).
: file ( mod c-addr u -- s )
  2>r mx mx-dir 2@ msg-new s" /" msg+ swap s" /" msg-parts+ 2r> msg+ ;
: there? ( s -- flag ) dup string-cstr swap string-size 1- file-status nip 0= ;
: region+ ( region -- ) mx mx-regions @ ?dup 0= if 0 box then list-cons mx mx-regions ! ;
: deps+ ( -- ) mx mx-regions @ hd dup inc mx mx-deps held+ ;
\ The text of an IO error that holds one (IO.userError: its String), or 0.
: error-string ( e -- s | 0 )
  dup object? if dup ctor-num-objs if 0 ctor-get dup string-shaped? if dup inc exit then
  then then drop 0 ;
: unread ( r mod -- 0 )
  over io-result-get-error error-string ?dup if nip else
  s" failed to read module " msg-new swap msg-name+ then invalid dec 0 ;
: taken ( r -- root )
  io-result-take-value dup 1 ctor-get dup inc region+ dup 0 ctor-get swap dec ;
: file+ ( s -- ) mx mx-files held+ ;
\ A part's root, its region and its file's path kept, read with the parts before it as its
\ dependencies; 0 when refused.
: read-part ( mod c-addr u -- root | 0 )
  2>r dup 2r> file dup mx mx-deps @ compacted-region-read
  dup io-result-is-ok if swap file+ nip taken else swap dec swap unread then ;
: no-file ( mod s -- 0 )
  s" object file '" msg-new over string-append s" ' of module " msg+ rot msg-name+
  s"  does not exist" msg+ invalid dec 0 ;
: of-module ( mod c-addr u -- ) msg-new swap msg-name+ invalid ;
: shaped-data ( mod md -- md | 0 )
  dup md-shaped? if nip exit then drop s" malformed module data of " of-module 0 ;
\ readModuleDataPartsOfMod: the main part, then for a module its server and private parts;
\ the module's data (the last part's), or 0 when refused.
: data-part ( mod c-addr u -- md | 0 )
  2>r dup 2r> read-part ?dup if shaped-data else drop 0 then ;
: main-part ( mod -- md | 0 ) mk-empty-array mx mx-deps ! s" .olean" data-part ;
: private-part ( mod -- md | 0 )
  deps+ dup s" .olean.server" read-part 0= if drop 0 exit then
  deps+ s" .olean.private" data-part ;
: module-data ( mod -- md | 0 )
  dup s" .olean" file dup there? 0= if no-file exit then dec
  dup main-part dup 0= if nip exit then dup module? if drop private-part else nip then ;

\ The modules, depth first: each import before the module (Lean's goRec, then the push).
\ A map's count of a name (state, mark), 0 when it holds none; set.
: count@ ( name map -- u ) nmap@ if unbox else 0 then ;
: count! ( u name map -- ) {: name map :} box name map nmap! ;
: state ( mod -- u ) mx mx-mods count@ ;
: state! ( u mod -- ) mx mx-mods count! ;
: import-of ( import -- name | 0 )
  dup 0 1 0 shaped? if 0 ctor-get dup name-shaped? if exit then then drop 0 ;
: module+ ( md -- ) mx mx-datas held+ ;
defer read-module ( mod -- )
: import ( import -- )
  import-of ?dup if read-module else s" malformed import" msg-new invalid then ;
: imported ( mod md -- )
  dup md-imports array-shaped? 0= if drop s" malformed imports of " of-module exit then
  nip dup md-imports ['] import ok-each module+ ;
: ill-formed ( mod -- ) s" ill-formed import " of-module ;
: cycle ( mod -- ) s" import cycle through " of-module ;
\ A module met again: a cycle while its imports are read (state 1), else read before.
: met-again ( mod state -- ) 1 = if cycle else drop then ;
: (read-module) ( mod -- )
  dup plain? 0= if ill-formed exit then dup state ?dup if met-again exit then
  1 over state! dup module-data mx mx-deps held-go ?dup if over swap imported then
  2 swap state! ;
' (read-module) is read-module

\ ---- The constants: every module's, by name; the recursors naming each inductive type.
: indexed ( name -- cinfo true | false ) mx mx-consts nmap@ ;
: recs-of ( name -- list | 0 ) mx mx-recs nmap@ if counted else 0 then ;
: count-left ( cinfo -- )
  dup cinfo-partial? if drop 1 mx mx-partials +! exit then
  dup cinfo-unsafe? if cinfo-kind cells mx mx-unsafes + 1 swap +! else drop then ;
\ The recursor rec-name put with those that name ind-name.
: rec+ ( rec-name ind-name -- )
  dup mx mx-recs nmap@ if dup inc else 0 box then rot dup inc swap list-cons swap
  mx mx-recs nmap! ;
: recs+ ( cinfo -- )
  dup cinfo-kind info-rec <> if drop exit then
  dup cinfo-val recv-all listed ?dup 0= if drop exit then
  swap info-name swap [: ( rec-name ind-name -- rec-name ) over swap rec+ ;] list-each drop ;
: twice ( name -- )
  s" the constant " about s"  is in two modules" msg+ outcome-unsupported cl-refuse ;
: named? ( cinfo name -- flag )
  dup name-shaped? 0= if 2drop false exit then over info-name dup name-shaped?
  if name-eq 0<> nip else 2drop drop false then ;
: well-named? ( cinfo name -- flag )
  over cinfo-shaped? 0= if nip malformed-in false exit then
  2dup named? if 2drop true else nip malformed-in false then ;

\ Lean's subsumesInfo of two theorems (Environment.lean 2269-2345): finalizeImport keeps
\ the later of two of one name whose types are equal (Expr's ==, expr-eqv), and their
\ universe parameters and "all" lists. Both types are walked for their shape first; a
\ free variable, a metavariable or an mdata value of a Syntax is not compared here.
defer level-sound? ( l -- flag )
: sides-sound? ( l -- flag ) dup level-arg level-sound? swap level-rhs level-sound? and ;
: kind-sound? ( l k -- flag ) case
    l-succ of level-arg level-sound? endof  l-max of sides-sound? endof
    l-imax of sides-sound? endof  l-param of level-id name-shaped? endof
    nip false swap endcase ;
: (level-sound?) ( l -- flag )
  dup level-shaped? 0= if drop false exit then dup scalar? if drop true exit then
  dup level-kind kind-sound? ;
' (level-sound?) is level-sound?
\ An MData's KVMap: pairs of a Name and a DataValue of a String, Bool, Name, Nat or Int
\ (eq.fs's data-value= compares those; a Syntax is not compared here).
: value-sound? ( v -- flag )
  dup object? 0= if drop false exit then dup ptr-tag {: v t :}
  t 1 = if v 1 0 1 shaped? exit then t 5 u< 0= if false exit then
  v t 1 0 shaped? 0= if false exit then v hd
  t case 0 of string-shaped? endof 2 of name-shaped? endof drop nat-shaped? 0 endcase ;
: entry-sound? ( p -- flag )
  dup 0 2 0 shaped? 0= if drop false exit then
  dup hd name-shaped? swap tl value-sound? and ;
: free-node? ( k -- flag ) dup k-fvar = swap k-mvar = or ;
: node-sound? ( e k -- flag ) dup free-node? if 2drop false exit then case
    k-const of const-levels ['] level-sound? list-of? endof
    k-sort of sort-level level-sound? endof
    k-mdata of mdata-data ['] entry-sound? list-of? endof nip true swap endcase ;
: sound-node? ( e -- flag )
  dup expr-shaped? if dup expr-kind node-sound? else drop false then ;
\ A walk's step: walk-n set when a node is not sound, and the walk stopped.
: sound-step ( e w -- flag ) {: e w :}
  w walk-n @ if false exit then e sound-node? if true exit then true w walk-n ! false ;
: sound? ( e -- flag )
  dup object? 0= if drop false exit then
  ['] sound-step walk-new walk-nodes walk-partial walk-each 0= ;
: thm? ( cinfo -- flag ) cinfo-kind kind-thm = ;
: name-lists= ( l1 l2 -- flag )
  2dup ['] names? 2each and if ['] name-eq lists= else 2drop false then ;
: thm-all ( val -- list ) kind-thm val-all ;
\ Two theorems' Vals of equal universe parameters and "all" lists, their types walkable.
: alike? ( v1 v2 -- flag ) {: v1 v2 :}
  v1 val-params v2 val-params name-lists= v1 thm-all v2 thm-all name-lists= and
  v1 val-type sound? and v2 val-type sound? and ;
: same-theorem? ( c1 c2 -- flag )
  2dup ['] thm? 2each and 0= if 2drop false exit then ['] cinfo-val 2each
  2dup alike? if ['] val-type 2each expr-eqv 0<> else 2drop false then ;
\ The constants are the caller's (a module's data): the maps count each once more.
: const! ( cinfo name -- ) over inc mx mx-consts nmap! ;
\ A constant of a name met before: the later kept when the two are one theorem.
: again ( cinfo name prev -- )
  2 pick swap same-theorem? if 1 mx mx-twins +! const! else nip twice then ;
: index-one ( cinfo name -- )
  2dup well-named? 0= if 2drop exit then dup const@ if again exit then
  1 mx mx-total +! over count-left over recs+ const! ;
: uneven ( names consts -- )
  2drop s" a module's constants and their names differ in number" msg-new invalid ;
: index-pairs ( names consts -- )
  dup array-size 0 ?do cl-ok? 0= ?leave
    dup i array-uget-borrowed 2 pick i array-uget-borrowed index-one loop 2drop ;
: index-module ( md -- )
  dup md-names swap md-constants 2dup ['] array-size 2each <>
  if uneven else index-pairs then ;
: arrays? ( md -- flag ) dup md-names array-shaped? swap md-constants array-shaped? and ;
: data? ( md -- flag ) dup md-shaped? if arrays? else drop false then ;
: index-data ( md -- )
  dup data? if index-module else drop s" malformed module data" msg-new invalid then ;
: index ( -- ) mx mx-datas @ ['] index-data ok-each ;

\ ---- The run: closure.fs writes each constant after what it needs.
: at-once ( i*x n xt -- outcome ) nip execute lrw-outcome ;
\ A module's own constant: one left out is only counted (count-left).
: own-dump ( name -- ) dup const@ if left-out? if drop exit then then cl-dump ;
: export-data ( md -- ) md-names ['] own-dump ok-each ;
: left ( -- n )
  mx mx-total @ mx mx-partials @ - 8 0 do mx mx-unsafes i cells + @ - loop ;
: unwritten? ( name -- flag )
  const@ 0= if false exit then dup left-out? if drop false else mark 2 <> then ;
: unwritten-in ( md -- name | 0 )
  md-names dup array-size 0 ?do dup i array-uget-borrowed dup unwritten?
    if nip unloop exit then drop loop drop 0 ;
: first-unwritten ( -- name | 0 )
  mx mx-datas @ dup array-size 0 ?do dup i array-uget-borrowed unwritten-in ?dup
    if nip unloop exit then loop drop 0 ;
: complete ( -- )
  cl-ok? 0= cl-done left = or if exit then
  first-unwritten ?dup if s" the constant " s"  was not written" said
  else s" constants left unwritten" msg-new invalid then ;
: arrays-new ( -- ) mk-empty-array mx mx-files ! mk-empty-array mx mx-datas ! ;
: reset ( dir-addr dir-u -- )
  mx-free mx /mx erase mx mx-dir 2! arrays-new
  ['] indexed ['] recs-of ['] at-once cl-start lrw-outcome refused ;
: root ( c-addr u -- )
  2dup dotted-gap? if 2drop s" ill-formed import" msg-new invalid exit then
  dotted dup read-module dec mx mx-datas @ array-size mx mx-read# ! ;
: datas! ( datas -- )
  mx mx-datas held-go dup inc dup mx mx-datas ! array-size mx mx-read# ! ;
\ A line the writer or its sink refused (an object of the wrong shape, a big number): the
\ reason says where, and the outcome.
: explained ( -- )
  cl-ok? cl-reason or if exit then cl-culprit ?dup 0= if exit then
  s" the constant " about s"  could not be written: " msg+
  cl-outcome outcome-text msg+ cl cl-why ! ;
: ended ( -- outcome ) explained cl-outcome bx-end outcome-and ;
: export-all ( -- )
  cl-ok? if index then cl-ok? if mx mx-datas @ ['] export-data ok-each then complete ;
lf-bridge set-current
: mx-run ( c-addr u dir-addr dir-u sink -- outcome )
  bx-start reset root export-all ended ;
: mx-write ( datas sink -- outcome ) bx-start 0 0 reset datas! export-all ended ;
: mx-reason ( -- s | 0 ) cl-reason ;
: mx-modules ( -- n ) mx mx-read# @ ;
: mx-constants ( -- n ) mx mx-total @ ;
: mx-written ( -- n ) cl-done ;
: mx-partial ( -- n ) mx mx-partials @ ;
: mx-duplicates ( -- n ) mx mx-twins @ ;
: mx-unsafe ( kind -- n ) cells mx mx-unsafes + @ ;
: mx-each-file ( x xt -- x' )
  mx mx-files @ ?dup if swap array-each else drop then ;
bridge-close
base !
