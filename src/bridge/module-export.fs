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
\ shape, a module's public or server part imports other modules than its private part or
\ has a constant that is not what the private part has of the name (compare.fs's
\ shown-as?: what an importer gets is then not what is written here; ADR 0024 R9), a
\ ConstantInfo's name is not its module's name for it, a constant used is in no
\ module or is one of those left out (unsafe or partial), an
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
\ State: one context record, mx (the recursors' map, the counts), and module-parts.fs's
\ (the regions, the index), so that each context reads its own modules; one run at a
\ time in a context. Every region stays read until mx-free, which the writer's pointer
\ memos need (an object's number is its address). Recursion: a constant's dumpConstant
\ runs that of each constant it uses before it writes, on the return stack, as
\ lean4export recurses (Init's longest chain is a few thousand constants deep); an
\ expression is walked by bridge/replace.fs's walk-each.

base @ decimal
require ../lib/sort.fs
require ../lib/bytes.fs
require ../lib/texts.fs
require ../lib/xt-table.fs
require ./names.fs
require ./export.fs
require ./closure.fs
require ./module-parts.fs
require ./compare.fs

bridge-open
lf-bridge-private set-current
begin-structure /mx
  2 cells +field mx-dir     \ the folder of the module files (the caller's text)
  /memo +field mx-recs      \ inductive type's name -> List of the recursors naming it
  field: mx-read#  field: mx-total  field: mx-partials  field: mx-twins
  8 cells +field mx-unsafes \ the unsafe constants left out, by kind
end-structure
/mx context-record: mx
lf-bridge set-current
: mx-free ( -- ) cl-free mx mx-recs nmap-free mp-free ;
' mx-free context-teardown

lf-bridge-private set-current
\ dir/A/B.olean of the module A.B (modToFilePath).
: in-folder ( mod -- s )
  mx mx-dir 2@ msg-new s" /" msg+ swap s" /" msg-parts+ s" .olean" msg+ ;

\ ---- The constants: what is counted of each, and the recursors naming each inductive
\ type.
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
  swap info-name swap
  [: ( rec-name ind-name -- rec-name ) over swap rec+ ;] list-each drop ;
: twice ( name number -- )
  drop s" the constant " about s"  is in two modules" msg+ outcome-unsupported cl-refuse ;
: counted-in ( cinfo name -- ) drop 1 mx mx-total +! dup count-left recs+ ;

\ ---- The parts of each module, before a constant is written: what an importer reads is
\ what is checked.
: real-in ( number name -- number cinfo | number 0 ) over mp-find-in 0= if 0 then ;
: unlike-in ( number name real|0 -- number )
  2>r dup mp-name@ 2r> unlike-refused drop ;
: other-imports ( number -- )
  s" the parts of the module " msg-new swap mp-name@ with-module
  s"  import different modules" msg+ malformed-parts drop ;
: outer-agrees ( number outer -- number )
  over md@ over ['] md-imports 2each <> if drop dup other-imports exit then
  ['] real-in ['] unlike-in unlike-each ;
: parts-agree ( -- ) mp-modules 0 ?do i dup md@ ['] outer-agrees outer-each drop loop ;

\ ---- The run: closure.fs writes each constant after what it needs.
\ A module's own constant: one left out is only counted (count-left).
: own-dump ( name -- ) dup const@ if left-out? if drop exit then then cl-dump ;
: export-data ( md -- ) md-names ['] own-dump ok-each ;
: left ( -- n )
  mx mx-total @ mx mx-partials @ - 8 0 do mx mx-unsafes i cells + @ - loop ;
: unwritten? ( name -- flag )
  const@ 0= if false exit then dup left-out? if drop false else mark 2 <> then ;
: unwritten-in ( md -- name | 0 )
  md-names [: ( name -- name | 0 ) dup unwritten? 0= if drop 0 then ;] array-first ;
: complete ( -- )
  cl-ok? 0= cl-done left = or if exit then
  ['] unwritten-in mp-first ?dup if s" the constant " s"  was not written" said
  else s" constants left unwritten" msg-new invalid then ;
: reset ( dir-addr dir-u -- )
  mx-free mx /mx erase mx mx-dir 2!
  ['] in-folder ['] counted-in ['] twice mp-start
  ['] mp-find ['] recs-of ['] cl-at-once cl-start lrw-outcome refused ;
: root ( c-addr u -- )
  2dup dotted-gap? if 2drop s" ill-formed import" msg-new invalid exit then
  dotted dup mp-read dec ;
: datas! ( datas -- ) [: ( md -- ) 0 swap mp-known ;] array-each ;
\ A line the writer or its sink refused (an object of the wrong shape, a big number): the
\ reason says where, and the outcome.
: explained ( -- )
  cl-ok? cl-reason or if exit then cl-culprit ?dup 0= if exit then
  s" the constant " about s"  could not be written: " msg+
  cl-outcome outcome-text msg+ cl cl-why ! ;
: tallied ( -- ) mp-modules mx mx-read# ! mp-twins mx mx-twins ! ;
: ended ( -- outcome ) tallied explained cl-outcome bx-end outcome-and ;
: export-all ( -- )
  cl-ok? if mp-index then  cl-ok? if parts-agree then
  cl-ok? if ['] export-data mp-each then complete ;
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
: mx-each-file ( x xt -- x' ) mp-each-file ;
bridge-close
base !
