\ One index over many modules, and views of it (ADR 0025, "Stage B", B-c): every module
\ that the files of a run import is indexed once, by module-parts.fs; for a file, or for a
\ module, only the constants of the modules that its imports reach are then found, as if
\ those alone had been read. On the trust boundary: which constant a name means to a file
\ is answered here.
\
\ A name of several modules keeps each of its places. For each module a row of bits says
\ which modules it reaches, by any kind of import, itself included. A module that was not
\ read, whose constants were refused, or that reaches such a one has no row, and can be in
\ no view.
\
\ Words (lf-bridge), after mp-start and mp-read (module-parts.fs), in a closure:
\   mp-index-all ( -- )  every module known put in the index, and the rows made. Without a
\       view all of them are found, the first of a name's constants
\   mp-view ( imports clash -- flag )  from now on only what a Lean Array of Imports
\       (borrowed) reaches is found; of a name's constants the last. clash ( name number -- ),
\       as mp-start's, for each name of which the view has two constants that are not one
\       theorem. False: one of the modules can be in no view; then nothing is found
\   mp-sees? ( number -- flag )  that module is in the view (true without one)
\   mp-seen-each ( i*x name xt -- j*x )  xt ( i*x cinfo number -- j*x ) on each constant that
\       the view has for a name, with its module
\   mp-view-free ( -- )  the rows and places let go (mp-free does not); no view
\
\ Example (one module more than the file imports):
\   mp-closure  mod-a mp-read  mod-b mp-read  mp-index-all
\   imports-of-a ' clash! mp-view if name mp-find ... then
\
\ State: one context record, vw, beside module-parts.fs's index, whose two hooks it sets.
\ Cost: n * n bits for n modules (15 MB for 11,000); a view, one pass over the rows of the
\ imports and one over the names of several modules.

base @ decimal
require ../lib/bits.fs
require ../lib/slab.fs
require ./names.fs
require ./module-parts.fs

bridge-open
lf-bridge-private set-current
begin-structure /vw
  /memo +field vw-numbers   \ a module's name -> its number
  /memo +field vw-others    \ a name of several modules -> its places, a List, the last first
  /slab +field vw-rows      \ by module: its row; its own bit is off when it has none
  field: vw-row             \ the cells of a row
  /slab +field vw-now       \ the view, a row
end-structure
/vw context-record: vw
lf-bridge set-current
: mp-view-free ( -- )
  vw vw-numbers nmap-free  vw vw-others nmap-free  vw vw-rows slab-free  vw vw-now slab-free
  0 mp mp-sight !  vw /vw erase ;
' mp-view-free context-teardown
lf-bridge-private set-current

\ ---- The places of a name.
: place-module ( place -- number ) place-parts nip ;
: places-of ( name -- list | 0 ) vw vw-others nmap-of ;
\ (The first place is module-parts.fs's until there is a second.)
: places-so-far ( name -- list )
  dup places-of ?dup if nip counted else mp mp-places nmap-of 0 box list-cons then ;
: place+ ( name k number -- )
  place-of over places-so-far list-cons swap vw vw-others nmap! ;

\ ---- The rows. A module's imports are known before it.
: row@ ( number -- a-addr ) vw vw-rows slab-at ;
: viewable? ( number -- flag ) dup row@ bit@ ;
: module-in ( mod -- number | -1 ) vw vw-numbers number-in ;
\ What an import reaches, joined to a row; false when it can be in no view.
: import-joined ( import row -- flag )
  swap import-of dup if module-in else drop -1 then
  dup 0< if 2drop false exit then  dup viewable? 0= if 2drop false exit then
  row@ swap vw vw-row @ bits-join true ;
: imports-joined ( imports row -- flag )
  over array-shaped? 0= if 2drop false exit then
  true -rot swap [: ( flag row import -- flag' row ) over import-joined rot and swap ;]
  array-each drop ;
: row-made ( number -- ) {: m :}
  m md@ md-shaped? 0= if exit then
  m md@ md-imports m row@ imports-joined if m m row@ bit-on then ;
\ One module's constants in the index: true unless something of it is refused.
: indexed? ( number -- flag ) index-module cl-ok? cl-again ;
: module-viewed ( number -- )
  dup dup mp-name@ vw vw-numbers number-put!  dup indexed? if row-made else drop then ;
: rows-new ( -- )
  mp-modules bits>cells 1 max dup vw vw-row !
  cells dup slab-limit-max 2dup vw vw-rows slab-init ?room  vw vw-now slab-init ?room
  mp-modules vw vw-rows slab-zeroed ?room  1 vw vw-now slab-zeroed ?room ;
lf-bridge set-current
: mp-index-all ( -- )
  mp-view-free rows-new  ['] place+ mp mp-more !
  mp-modules 0 ?do i module-viewed loop  mp-modules mp mp-indexed ! ;
lf-bridge-private set-current

\ ---- A view.
: view-row ( -- a-addr ) 0 vw vw-now slab-at ;
lf-bridge set-current
: mp-sees? ( number -- flag ) mp mp-sight @ if view-row bit@ else drop true then ;
lf-bridge-private set-current
: seen-place ( place -- place | 0 ) dup place-module mp-sees? 0= if drop 0 then ;
: place-seen ( name place -- place' true | false )
  over places-of ?dup if nip ['] seen-place list-first else seen-place then
  nip dup if true then ;
lf-bridge set-current
: mp-seen-each ( i*x name xt -- j*x )
  {: n xt :}  n places-of ?dup 0= if
    n mp-find if n mp-home xt execute then exit then
  begin dup scalar? 0= while dup >r hd seen-place ?dup if
    dup placed swap place-module xt execute then r> tl repeat drop ;
lf-bridge-private set-current
\ The first one given stays, beside which each other is asked.
: beside-first ( first|0 cinfo number -- first ) {: f c m :}
  f 0= if c exit then
  f c same-theorem? 0= if c info-name m mp mp-clash @ execute then f ;
: clash-asked ( pair -- ) hd 0 swap ['] beside-first mp-seen-each drop ;
: clashes-told ( -- ) [: @ ['] clash-asked list-each ;] vw vw-others memo-each ;
: view-emptied ( -- ) view-row vw vw-row @ cells erase  ['] place-seen mp mp-sight ! ;
lf-bridge set-current
: mp-view ( imports clash -- flag )
  mp mp-clash !  view-emptied  view-row imports-joined
  if clashes-told true else view-emptied false then ;
bridge-close
base !
