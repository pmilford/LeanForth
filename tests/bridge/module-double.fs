\ A world of modules for the tests of the second check of a file with a `module` header
\ (recheck.fs, ../cli/elab.fs): module data, the regions they lie in and Lean's header of a
\ final environment, built here; doubles of the Lean functions that bridge/recheck.fs asks
\ for a constant's module and a module's file; env-double.fs's Environment. Included after
\ support.fs and the module under test.
\ ---- The doubles: Lean's Environment is the one its kernel has, an object with the fields that
\ recheck reads (1 the constants, as env-double.fs wants it; 5 the header).
variable homes      \ a List of pairs, a name and the number of the first module that shows it
variable missing    \ true: Lean.findOLean finds nothing
: homed ( n pair -- n opt | n 0 )
  tuck 0 ctor-get over name-eq if swap 1 ctor-get option-some else nip 0 then ;
: field-of ( n -- opt ) homes @ ['] homed list-first nip ?dup 0= if 0 box then ;
: olean-of ( mod -- c-addr u )   \ KeptModule its own, any other the plain one
  s" KeptModule" dotted name-eq if s" tests/bridge/fixtures/KeptModule.olean"
  else s" tests/bridge/fixtures/PlainModule.olean" then ;
get-current lean-code set-current
: IO.Error.toString ( e -- s ) dup 0 ctor-get dup inc swap dec ;
: Lean.Environment.getModuleIdxFor? ( env n -- opt ) nip field-of ;
: Lean.findOLean ( mod w -- r )
  drop missing @ if drop s" no such module" mk-string 18 ctor-1 1 ctor-1 else
    olean-of mk-string 0 ctor-1 then ;
set-current
include env-double.fs

\ ---- A world: its modules, what the file sees of them (env), then the file's own.
variable env
variable imports'   variable regions'   variable modules'   variable datas'
variable whole'     \ true: every import was read whole (EnvironmentHeader.importAllModules)
variable flagged'   \ EnvironmentHeader.isModule
: names-of ( consts -- names )
  mk-empty-array swap [: ( a cinfo -- a' ) cinfo-nm dup inc array-push ;] array-each ;
: md-of ( imports consts module? -- md ) {: i c m :}
  i c names-of c mk-empty-array mk-empty-array 0 5 1 alloc-ctor
  4 field! 3 field! 2 field! 1 field! 0 field! 5 cells m flag-at ;
mk-empty-array constant no-imports   \ (one Array for all parts of a module, as Lean writes them)
: md-part ( c1 .. cn n -- md ) exprs no-imports counted swap 1 md-of ;   \ a part of a `module`
: import-of ( mod -- import ) 0 1 3 alloc-ctor 0 field! ;
: held, ( x a-addr -- ) dup >r @ swap array-push r> ! ;
: region+ ( md -- ) s" r" mk-string swap 0 2 0 alloc-ctor 1 field! 0 field! regions' held, ;
: listed+ ( mod data? data -- )
  datas' held, >r import-of 0 1 2 alloc-ctor 0 field! 1 cells 1+ r> flag-at modules' held, ;
: number ( -- n ) modules' @ array-size 1- ;
: home+ ( name -- )
  dup field-of scalar? 0= if drop exit then
  dup inc number box 0 ctor-2 homes @ list-cons homes ! ;
: sees ( cinfo -- ) dup inc dup cinfo-nm home+ env @ list-cons env ! ;
\ The one module of a file without the header: it holds what env has now.
: env-array ( -- a )
  mk-empty-array env @ begin dup scalar? 0= while
    dup >r hd dup inc array-push r> tl repeat drop ;
: imported ( -- )
  0 box homes !  mk-empty-array imports' !  mk-empty-array regions' !  mk-empty-array modules' !  mk-empty-array datas' !
  mk-empty-array env-array 0 md-of {: md :}  md ref region+  s" M" nm 1 md listed+
  md md-constants [: ( cinfo -- ) cinfo-nm home+ ;] array-each ;
\ The view of a `module` file (after world{), and that of any other.
: exported-view' ( -- ) false whole' !  1 flagged' ! ;
: full-view' ( -- ) true whole' !  0 flagged' ! ;
: world{ ( -- )
  exported-view'  0 box env !  0 box homes !  missing off
  mk-empty-array imports' !
  mk-empty-array regions' !  mk-empty-array modules' !  mk-empty-array datas' ! ;
\ A module, by its main and its private part; the file sees what the main part has.
: module+ ( mod main private -- ) {: m main p :}
  main ref region+  no-imports counted mk-empty-array 1 md-of region+  p region+
  m 1 main listed+  main md-constants ['] sees array-each ;
\ Lean's map of the modules' numbers without a name, or with another number for it.
variable kept
: homes-without ( name -- )
  0 box kept !  homes @ [: ( name pair -- name )
    2dup 0 ctor-get name-eq if drop else dup inc kept @ list-cons kept ! then ;] list-each drop
  kept @ homes ! ;
: home-is ( number c-addr u -- )
  nm dup homes-without  swap box 0 ctor-2 homes @ list-cons homes ! ;
: header' ( -- header )
  0 box imports' @ ref regions' @ ref modules' @ ref 0 box
  whole' @ if modules' @ ref else mk-empty-array then
  datas' @ ref 0 7 5 alloc-ctor
  6 field! 5 field! 4 field! 3 field! 2 field! 1 field! 0 field!
  7 cells 4 + flagged' @ flag-at ;
