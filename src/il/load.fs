\ The loader: a whole seed file (seed-read.fs) compiled declaration by
\ declaration (emit.fs), module by module in the seed's order; then the
\ modules initialised in that order, as the initialiser that Lean 4.35.0
\ emits for a module does (Lean/Compiler/LCNF/EmitC.lean, emitDeclInit): in
\ declaration order, a constant with an init function (an N record) gets
\ that IO action's value, an IO Unit init declaration is run, and every
\ other constant but a closed term is evaluated (a closed term, an L record,
\ is computed at its first read: emit.fs); each value is marked persistent; the first
\ that fails ends the initialisation (withErrRet returns its error). As in Lean's
\ native code, where every module is linked before any initialiser runs,
\ all the code is compiled first: an initialiser may call an extern that a
\ later module implements (lean_string_contains, an export of
\ String.Internal.containsImpl, is called 180,000 lines before it is
\ compiled in Init's seed). Untrusted.
\
\ Records: M starts a module; L marks a closed term, computed at its first
\ read and never initialised (EmitC's lean_obj_once), before its F record; an L
\ of a function, of a name already known or never declared in its module, and an
\ N record of a closed term are malformed; Q makes a forward word or cell
\ (emit-forward); F and E are compiled (emit-decl); Y keeps a
\ declaration's signature for run (info-sig, the record's fields); N
\ sets an init fact; X binds a function exported under a C name
\ (`@[export]`) as the runtime word of that name, a hook set or a word lf-rt
\ lacks (decls.fs's rt-bind; an extern implemented in Lean, such as
\ lean_string_intercalate, is called through it), its trailing void
\ parameters given box 0 as Lean's C code gives them; B (implemented_by,
\ already applied by Lean's compiler in the IR) is read and not needed; I keeps the C
\ symbol of one of the module's initialisers as the image's (decls.fs's init-symbol-add,
\ for lean_run_mod_init_core); a symbol twice is malformed.
\
\ load-new ( arena-size -- loader outcome ) a loader, its arena and its
\ emitter; load-free ( loader -- ). load-seed ( c-addr u init? loader --
\ outcome ) reads and compiles the seed file c-addr u, then, when init? is
\ true, initialises every module read and not initialised yet (load-init
\ ( loader -- outcome ) does that alone, after several seeds compiled with
\ init? false): ok, or the reader's outcome (invalid with
\ load-line ( loader -- n ) the line, full, a file error); a declaration
\ that does not compile is counted, not an error, and so is a constant whose
\ initialisation THROWs, which ends that initialisation: the declarations after
\ it are not initialised, as EmitC's emitDeclInit returns at the first error.
\ Both refuse a sealed program (decls.fs's lean-code-seal): invalid, nothing
\ read or run. load-emitter ( loader -- em
\ ) for emit-stats and emit-count; load-inits ( loader -- ok failed ) the
\ initialisations; load-failed ( loader -- info | 0 ) the first declaration
\ whose initialisation failed, which a caller must not run past (Lean's
\ main stops before user code: EmitC's emitDeclInit returns the error);
\ load-bound ( loader -- n ) the exports bound as runtime words (a hook of lf-rt-hooks
\ set, or a not-yet word); load-shadowed ( loader -- n ) the exports whose runtime word
\ lf-rt writes by hand (listed with load-verbose); load-twice
\ ( loader -- info | 0 ) the name whose second declaration made a seed invalid.
\ With load-verbose ( loader -- ) set, each failure is printed with its
\ reason; with load-list-inits ( loader -- ), each failed initialisation alone
\ (its declaration, THROW code and, for rt-missing-throw, the runtime word not
\ written yet). load-keep-going ( loader -- ) is a development aid that departs
\ from Lean on purpose: every initialiser after a failed one still runs, so that
\ one run lists every failure; load-failed still gives the first, and a caller
\ must still not run past it (bin/leanforth run --keep-going exits 5).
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
  /slab +field ld-pending    \ the infos of the declarations not initialised yet, in order
  field: ld-arena
  field: ld-em
  field: ld-init?
  field: ld-verbose
  field: ld-list             \ each failed initialisation printed (load-list-inits)
  field: ld-keep-going       \ initialisers run on after a failure (load-keep-going)
  field: ld-init-ok  field: ld-init-failed
  field: ld-first-failed     \ the info of the first initialisation that failed, or 0
  field: ld-bound            \ the exports bound as runtime words
  field: ld-shadowed         \ the exports whose runtime name lf-rt's own word holds
  field: ld-twice            \ the info of a name declared a second time, or 0
  field: ld-lazy-open        \ the module's L records whose F record has not come yet
  255 +field ld-name        \ a runtime word's name being made (rt-name)
end-structure
16777216 constant ld-pending-limit
\ The next field of a record's rest, decoded; a number.
: rest-field ( c-addr u -- c-addr' u' f-addr f-u )
  field-next field-decode ok? 0= if outcome-invalid seed-fail then ;
: rest-number ( c-addr u -- c-addr' u' n )
  rest-field field-number 0= if outcome-invalid seed-fail then ;

\ ---- initialising a module (IO results as lean.h's: ctor 0 ok, 1 error, field 0)
rt-needs obj-tag ctor-get inc dec string-text
\ An error result's IO.Error printed as Lean's lean_io_result_show_error prints it
\ ("uncaught exception: TEXT" on standard error), by IO.Error.toString, which a seed
\ exports as lean_io_error_to_string (its X record binds the runtime word's name, found
\ when an error comes): nothing printed without it, or when it THROWs.
: to-string-xt ( -- xt | 0 ) s" io-error-to-string" il-find ;
: error-text ( r xt -- ) swap 0 [rt] ctor-get dup [rt] inc swap execute
  dup [rt] string-text s" uncaught exception: " err-labelled [rt] dec ;
\ By IO.Error.toString's xt, or nothing printed by 0; a THROW of it leaves r as it was.
: show-error-by ( r xt|0 -- ) ?dup if ['] error-text catch if 2drop then exit then drop ;
: show-error ( r -- ) to-string-xt show-error-by ;
\ The value of an ok result (taken: counted once more, the result let go).
: io-value ( r -- v ) dup [rt] obj-tag if show-error decl-failed-throw throw then
  dup 0 [rt] ctor-get dup [rt] inc swap [rt] dec ;
\ The function of a record, or a THROW when it did not compile.
: callable ( info -- xt )
  dup info-kind @ info-function <> if decl-failed-throw throw then info-xt @ ;
\ An IO action run on the world (box 0): its value.
: io-run ( info -- v ) callable 1 swap execute io-value ;
: init-value ( info -- v )
  dup info-initfn @ ?dup if nip io-run exit then info-thunk @ execute ;
: init-constant ( info -- ) dup init-value over swap persistent swap info-cell @ ! ;
: init-io ( info -- ) io-run [rt] dec ;
\ Initialise one declaration: true when it had something to initialise (a closed term
\ has not: it is computed at its first read, EmitC's emitDeclInit skips it).
: init-one ( info -- flag ) dup info-lazy @ if drop false exit then
  dup info-kind @ info-constant = if init-constant true exit then
  dup info-io @ if init-io true exit then drop false ;
\ A failed initialisation counted and the first one kept; with load-verbose or
\ load-list-inits, its name, THROW code and missing runtime word printed.
: .missing-word ( code -- )
  rt-missing-throw = if ." , runtime word not yet written: " rt-last-missing type then ;
: .init-failed ( info code -- ) ." initialisation failed: " swap info-name@ type
  ."  (THROW " dup 0 .r .missing-word ." )" cr ;
: listed? ( ld -- flag ) ld-verbose cell-pair@ or ;   \ ld-list follows ld-verbose
: first-failed ( ld info -- ld ) over ld-first-failed dup @ if 2drop else ! then ;
: init-failed ( ld info code -- ld ) 2>r dup listed? if 2r@ .init-failed then
  2r> drop first-failed 1 over ld-init-failed +! ;
\ Initialise one declaration; go? false when it failed: the rest are not run, as
\ EmitC's emitDeclInit returns at the first error (withErrRet) and Lean's main stops,
\ unless ld keeps going (load-keep-going).
: init-try ( ld info -- ld go? )
  dup ['] init-one catch ?dup if nip init-failed false exit then
  nip if 1 over ld-init-ok +! then true ;
: go-on? ( ld go? -- ld flag ) over ld-keep-going @ or ;
: inits ( ld -- ) dup ld-pending slab-data cells bounds
  ?do i @ init-try go-on? 0= if leave then cell +loop drop ;

\ ---- the records
create why-names s" a call of a name with no usable declaration" counted,
  s" a form without runtime words" counted, s" no room" counted,
  s" a malformed body" counted, 0 c, align
: failed-report ( ld -- ) dup ld-verbose @ 0= if drop exit then
  ." not compiled: " dup ld-seed seed-decl @ decl-name @ cell-count type ."  ("
  why-names swap ld-em @ emit-why 1- counted-nth count type ." )" cr ;
\ A declaration that is no constant: an extern, or an F record of parameters.
: no-constant? ( decl -- flag ) dup decl-kind @ il-extern = swap decl-xs @ items 0<> or ;
\ The F or E record of a name an L record marked: refused unless a constant, by the record
\ itself, before it is compiled (a function whose body did not compile was let through
\ when its compiled kind was asked: the done check of main, 2026-12-19).
: lazy-decl? ( decl -- flag )
  dup decl-name @ cell-count info-find dup if info-lazy @ then 0<> swap no-constant? and ;
\ An L record's declaration come: one fewer open in ld.
: lazy-closed ( ld info -- ld info ) 2dup info-lazy @ if -1 swap ld-lazy-open +! exit then
  drop ;
: note-decl ( ld -- )
  dup ld-seed seed-decl @ decl-name @ cell-count info-find lazy-closed
  over ld-pending slab-push ok? 0= if outcome-full seed-fail then drop ;
\ At a module's end: an L record whose F record never came is malformed (review tr-p3b
\ H1).
: lazies-closed ( ld -- ld ) dup ld-lazy-open @ ?bad ;
\ A name's second F or E record (emit-decl refuses it): kept for the caller's message,
\ the seed refused.
: twice ( ld -- ) dup ld-seed seed-decl @ decl-name @ cell-count info-find swap ld-twice !
  outcome-invalid seed-fail ;
\ A declaration kept for initialisation (one that failed to compile is kept as failed).
: decl-of ( ld -- ld decl ) dup ld-seed seed-decl @ ;
: r-decl ( ld -- ld ) decl-of lazy-decl? ?bad dup ld-em @ over decl-of nip emit-decl
  dup outcome-invalid = if drop dup twice then
  ok? 0= if dup failed-report then dup note-decl ;
: r-forward ( ld -- ld )
  dup ld-em @ over ld-seed seed-rest rest-field 2swap rest-number nip nip emit-forward ;
: r-module ( ld -- ld ) lazies-closed ;
\ L NAME: a closed term, named before any record uses it (EmitC's closed terms are static:
\ no other module reads one); a name already known is malformed (review tr-p3b H1: its
\ uses were compiled as plain reads, and its cell would never be written).
: fresh ( c-addr u -- info ) 2dup info-find ?bad info-make ;
: r-lazy ( ld -- ld ) 1 over ld-lazy-open +!
  dup ld-seed seed-rest rest-field fresh lazy-mark 2drop ;
\ The declaration an X, Y or N record names (seed-read.fs checked the record's fields):
\ refused, the seed malformed, when no F, E or Q record declared it.
: declared ( c-addr u -- info ) info-find dup 0= ?bad ;
\ The declaration of an N record: never a closed term, which nothing initialises.
: initialised ( c-addr u -- info ) declared dup info-lazy @ ?bad ;
: sig-keep ( info c-addr u -- ) here -rot cell-counted, swap info-sig ! ;
: r-sig ( ld -- ld ) dup ld-seed seed-rest rest-field declared -rot sig-keep ;
\ N KIND DECL FN: FN's info as DECL's init function, or DECL an IO Unit initialiser.
: r-init ( ld -- ld )
  dup ld-seed seed-rest rest-field 2drop rest-field initialised >r rest-field
  dup 0= if 2drop 2drop true r> info-io ! exit then declared r> info-initfn ! 2drop ;
\ X NAME CNAME: the function NAME as the runtime word of CNAME (an xt that
\ gives its trailing void parameters box 0 first, when it has any).
: voids, ( n -- ) 0 ?do 1 postpone literal loop ;
\ A function's count of trailing void parameters; a THROW for one with no C form
\ (-1, emit.fs's export-voids), which c-callable? keeps from export-xt: never a loop.
: c-voids ( info -- n ) info-voids @ dup 0< if decl-failed-throw throw then ;
: export-xt ( info -- xt ) dup c-voids 0= if info-xt @ exit then
  >r :noname r@ c-voids voids, r> info-xt @ compile, postpone ; ;
\ rt-bind's outcome n counted; a shadowed export's runtime name listed with load-verbose
\ (review tr-p3b M2: never kept silently).
: bound+ ( ld n -- ld ) bind-bound = if 1 over ld-bound +! then ;
: .shadowed ( c-addr u -- ) ." export shadowed by a runtime word of lf-rt: " type cr ;
: shadowed+ ( ld c-addr u -- ld ) {: a u :} dup ld-verbose @ if a u .shadowed then
  1 over ld-shadowed +! ;
\ xt bound as the runtime word of C name c-addr u (its name made in ld's buffer).
: bind ( xt c-addr u ld -- ld ) {: ld :} ld ld-name rt-name 0= if drop ld exit then
  {: xt a u :} ld xt a u rt-bind dup bind-shadowed = if drop a u shadowed+ exit then
  bound+ ;
\ Whether an exported function binds: not when it did not compile to a function or has
\ no C form (a void parameter before another one: emit.fs's export-voids).
: c-callable? ( info -- flag )
  dup info-kind @ info-function = swap info-voids @ 0< 0= and ;
\ An exported function's info (declared), 0 when it does not bind (c-callable?).
: exported ( c-addr u -- info | 0 ) declared dup c-callable? 0= if drop 0 then ;
\ X NAME CNAME: the rest's next field, the first one dropped.
: export-cname ( c-addr u -- f-addr f-u ) rest-field 2swap 2drop ;
: r-export ( ld -- ld ) >r
  r@ ld-seed seed-rest rest-field exported ?dup
  if export-xt -rot export-cname r> bind exit then 2drop r> ;
\ I SYMBOL: the C symbol of one of the module's initialisers (runtime_, meta_ or plain
\ initialize_, EmitC's names), which the image holds from now on; P SYMBOL: one its seed
\ cut (--reached); a symbol twice is malformed (a module's initialiser is defined once).
: symbol-field ( ld -- ld c-addr' u' c-addr u ) dup ld-seed seed-rest rest-field ;
: symbol-add ( ld c-addr' u' c-addr u n -- ld ) init-symbol-add 0= ?bad 2drop ;
: r-symbol ( ld -- ld ) symbol-field init-held symbol-add ;
: r-cut ( ld -- ld ) symbol-field init-cut symbol-add ;
: r-skip ( ld -- ld ) ;
128 ' r-skip xt-table: record-readers
' r-decl char F record-readers xt-table!   ' r-decl char E record-readers xt-table!
' r-forward char Q record-readers xt-table! ' r-module char M record-readers xt-table!
' r-sig char Y record-readers xt-table!    ' r-init char N record-readers xt-table!
' r-export char X record-readers xt-table!  ' r-lazy char L record-readers xt-table!
' r-symbol char I record-readers xt-table!  ' r-cut char P record-readers xt-table!
: records ( ld -- outcome )
  begin dup ld-seed seed-record ok-then? while
    ?dup 0= if lazies-closed drop outcome-ok exit then record-readers xt-table@ execute
  repeat nip ;

\ The loader's parts, each kept in it when made; all given back on a failure.
: loader-arena ( ld size -- ld outcome )
  il-arena-new ok-then? if over ld-arena ! outcome-ok then ;
: loader-emitter ( ld -- ld outcome )
  dup ld-arena @ emit-new ok-then? if over ld-em ! outcome-ok then ;
: loader-pending ( ld -- ld outcome )
  dup ld-pending >r cell ld-pending-limit r> slab-init ;
\ The emitter is made last, so a failure gives back the arena alone.
: load-undo ( ld outcome -- 0 outcome )
  over ld-arena @ ?dup if il-arena-free then swap free drop 0 swap ;
lf-il set-current
: load-new ( arena-size -- loader outcome )
  /loader allocate if 2drop 0 outcome-full exit then dup /loader erase swap loader-arena
  dup ok? if drop loader-pending then dup ok? if drop loader-emitter then
  dup ok? 0= if load-undo then ;
: load-free ( loader -- )
  dup ld-em @ emit-free dup ld-arena @ il-arena-free dup ld-pending slab-free free drop ;
\ Run before the seeds compiled so far are initialised: another layer binds its
\ imports of them there (src/load/run.fs, the kernel bridge's bridge-bind); set
\ at load time only.
defer load-bind ( -- )  ' noop is load-bind
: load-init ( loader -- outcome ) lean-code-sealed? if drop outcome-invalid exit then
  load-bind dup inits ld-pending slab-clear outcome-ok ;
lf-il-private set-current
\ The records of the seed open in ld read, a THROW of the reader caught; the seed closed.
: read-records ( ld -- outcome )
  dup ['] records catch ?dup if nip seed-caught then swap ld-seed seed-close ;
lf-il set-current
: load-seed ( c-addr u init? loader -- outcome )
  lean-code-sealed? if 2drop 2drop outcome-invalid exit then
  tuck ld-init? ! >r 0 r@ ld-lazy-open ! r@ ld-arena @ r@ ld-seed seed-open
  dup ok? if drop r@ read-records then
  dup ok? r@ ld-init? @ and if drop r@ load-init then r> drop ;
: load-line ( loader -- n ) ld-seed seed-line# ;
: load-emitter ( loader -- em ) ld-em @ ;
: load-inits ( loader -- ok failed ) dup ld-init-ok @ swap ld-init-failed @ ;
: load-failed ( loader -- info | 0 ) ld-first-failed @ ;
: load-bound ( loader -- n ) ld-bound @ ;
: load-shadowed ( loader -- n ) ld-shadowed @ ;
: load-twice ( loader -- info | 0 ) ld-twice @ ;
: load-verbose ( loader -- ) true swap ld-verbose ! ;
: load-list-inits ( loader -- ) true swap ld-list ! ;
\ A development aid, not Lean's behaviour: the initialisers after a failed one run too.
: load-keep-going ( loader -- ) true swap ld-keep-going ! ;
module-close
base !   \ the BASE this file was loaded with
