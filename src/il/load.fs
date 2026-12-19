\ The loader: a whole seed file (seed-read.fs) compiled declaration by
\ declaration (emit.fs), module by module in the seed's order, and each
\ module initialised when its last record has been read, as the
\ initialiser that Lean 4.35.0 emits for a module does
\ (Lean/Compiler/LCNF/EmitC.lean, emitDeclInit): in declaration order, a
\ constant with an init function (an N record) gets that IO action's
\ value, an IO Unit init declaration is run, and every other constant is
\ evaluated; each value is marked persistent. Untrusted.
\
\ Records: M starts a module; Q makes a forward word or cell
\ (emit-forward); F and E are compiled (emit-decl); Y keeps a
\ declaration's signature for run (info-sig, the record's fields); N
\ sets an init fact; X (export names) and B (implemented_by, already
\ applied by Lean's compiler in the IR) are read and not needed.
\
\ load-new ( arena-size -- loader outcome ) a loader, its arena and its
\ emitter; load-free ( loader -- ). load-seed ( c-addr u init? loader --
\ outcome ) reads and compiles the seed file c-addr u, initialising each
\ module when init? is true: ok, or the reader's outcome (invalid with
\ load-line ( loader -- n ) the line, full, a file error); a declaration
\ that does not compile, or a constant whose initialisation THROWs, is
\ counted, not an error. load-emitter ( loader -- em ) for emit-stats and
\ emit-count; load-inits ( loader -- ok failed ) the initialisations.
\ With load-verbose ( loader -- ) set, each failure is printed with its
\ reason.
\
\ Example (tests/il/il.fs): load the fixture seed without initialising.
\   1000000 load-new drop constant ld
\   s" tests/il/fixtures/run.seed" false ld load-seed .   \ prints the ok outcome
\
\ State: a loader record per caller; what the declarations compile into
\ (decls.fs's word lists), which stays.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/module.fs
require ../lib/bounds.fs
require ../lib/outcome.fs
require ../lib/fields.fs
require ../lib/slab.fs
require ../lib/xt-table.fs
require ./il.fs
require ./seed-read.fs
require ./decls.fs
require ./emit.fs

lf-il-private module-open
begin-structure /loader
  /seed +field ld-seed
  /slab +field ld-module     \ the infos of the current module's declarations, in order
  field: ld-arena
  field: ld-em
  field: ld-init?
  field: ld-verbose
  field: ld-init-ok  field: ld-init-failed
end-structure
16777216 constant ld-module-limit
\ The next field of a record's rest, decoded; a number.
: rest-field ( c-addr u -- c-addr' u' f-addr f-u )
  field-next field-decode ok? 0= if outcome-invalid seed-fail then ;
: rest-number ( c-addr u -- c-addr' u' n )
  rest-field field-number 0= if outcome-invalid seed-fail then ;

\ ---- initialising a module (IO results as lean.h's: ctor 0 ok, 1 error, field 0)
rt-needs obj-tag ctor-get inc dec mark-persistent
\ The value of an ok result (taken: counted once more, the result let go).
: io-value ( r -- v ) dup [rt] obj-tag if decl-failed-throw throw then
  dup 0 [rt] ctor-get dup [rt] inc swap [rt] dec ;
\ The function of a record, or a THROW when it did not compile.
: callable ( info -- xt )
  dup info-kind @ info-function <> if decl-failed-throw throw then info-xt @ ;
\ An IO action run on the world (box 0): its value.
: io-run ( info -- v ) callable 1 swap execute io-value ;
: init-value ( info -- v )
  dup info-initfn @ ?dup if nip io-run exit then info-thunk @ execute ;
\ A constant's object value marked persistent (a scalar or unboxed one left).
: persistent ( info v -- v )
  swap info-obj @ if dup 1 and 0= if dup [rt] mark-persistent then then ;
: init-constant ( info -- ) dup init-value over swap persistent swap info-cell @ ! ;
: init-io ( info -- ) io-run [rt] dec ;
\ Initialise one declaration: true when it had something to initialise.
: init-one ( info -- flag )
  dup info-kind @ info-constant = if init-constant true exit then
  dup info-io @ if init-io true exit then drop false ;
: init-failed ( ld info code -- ld )
  drop over ld-verbose @ if ." initialisation failed: " dup info-name@ type cr then drop
  1 over ld-init-failed +! ;
: init-try ( ld info -- ld )
  dup ['] init-one catch ?dup if nip init-failed exit then
  nip if 1 over ld-init-ok +! then ;
: module-init ( ld -- )
  dup ld-init? @ 0= if drop exit then
  dup ld-module slab-data 0 ?do dup i cells + @ rot swap init-try swap loop 2drop ;
: module-end ( ld -- ) dup module-init ld-module slab-clear ;

\ ---- the records
create why-names s" a call of a name with no usable declaration" counted,
  s" a form without runtime words" counted, s" no room" counted,
  s" a malformed body" counted, 0 c, align
: failed-report ( ld -- ) dup ld-verbose @ 0= if drop exit then
  ." not compiled: " dup ld-seed seed-decl @ decl-name @ cell-count type ."  ("
  why-names swap ld-em @ emit-why 1- counted-nth count type ." )" cr ;
: note-decl ( ld -- )
  dup ld-seed seed-decl @ decl-name @ cell-count info-find over ld-module slab-push
  ok? 0= if outcome-full seed-fail then drop ;
: r-decl ( ld -- ld )
  dup ld-em @ over ld-seed seed-decl @ emit-decl dup outcome-invalid = if seed-fail then
  ok? 0= if dup failed-report then
  dup note-decl ;
: r-forward ( ld -- ld )
  dup ld-em @ over ld-seed seed-rest rest-field 2swap rest-number nip nip emit-forward ;
: r-module ( ld -- ld ) dup module-end ;
: sig-keep ( info c-addr u -- ) here -rot cell-counted, swap info-sig ! ;
: r-sig ( ld -- ld ) dup ld-seed seed-rest rest-field info-make -rot sig-keep ;
\ N KIND DECL FN: FN's info as DECL's init function, or DECL an IO Unit initialiser.
: r-init ( ld -- ld )
  dup ld-seed seed-rest rest-field 2drop rest-field info-make >r rest-field
  dup 0= if 2drop 2drop true r> info-io ! exit then info-make r> info-initfn ! 2drop ;
: r-skip ( ld -- ld ) ;
128 ' r-skip xt-table: record-readers
' r-decl char F record-readers xt-table!   ' r-decl char E record-readers xt-table!
' r-forward char Q record-readers xt-table! ' r-module char M record-readers xt-table!
' r-sig char Y record-readers xt-table!    ' r-init char N record-readers xt-table!
: records ( ld -- outcome )
  begin dup ld-seed seed-record ok-then? while
    ?dup 0= if module-end outcome-ok exit then record-readers xt-table@ execute
  repeat nip ;

\ The loader's parts, each kept in it when made; all given back on a failure.
: loader-arena ( ld size -- ld outcome )
  il-arena-new ok-then? if over ld-arena ! outcome-ok then ;
: loader-emitter ( ld -- ld outcome )
  dup ld-arena @ emit-new ok-then? if over ld-em ! outcome-ok then ;
: loader-module ( ld -- ld outcome ) dup ld-module >r cell ld-module-limit r> slab-init ;
\ The emitter is made last, so a failure gives back the arena alone.
: load-undo ( ld outcome -- 0 outcome )
  over ld-arena @ ?dup if il-arena-free then swap free drop 0 swap ;
lf-il set-current
: load-new ( arena-size -- loader outcome )
  /loader allocate if 2drop 0 outcome-full exit then dup /loader erase swap loader-arena
  dup ok? if drop loader-module then dup ok? if drop loader-emitter then
  dup ok? 0= if load-undo then ;
: load-free ( loader -- )
  dup ld-em @ emit-free dup ld-arena @ il-arena-free dup ld-module slab-free free drop ;
: load-seed ( c-addr u init? loader -- outcome )
  tuck ld-init? ! >r r@ ld-arena @ r@ ld-seed seed-open dup ok? if
    drop r@ ['] records catch ?dup if nip seed-caught then
    r@ ld-seed seed-close then r> drop ;
: load-line ( loader -- n ) ld-seed seed-line# ;
: load-emitter ( loader -- em ) ld-em @ ;
: load-inits ( loader -- ok failed ) dup ld-init-ok @ swap ld-init-failed @ ;
: load-verbose ( loader -- ) true swap ld-verbose ! ;
module-close
base !   \ the BASE this file was loaded with
