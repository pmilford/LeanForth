\ One index over many modules, and views of it (ADR 0025, "Stage B", B-c): every module
\ that the files of a run import is indexed once, by module-parts.fs; for a file, or for a
\ module, only the constants of the modules that its imports reach are then found, as if
\ mp-imports had read those alone. On the trust boundary: which constant a name means to a
\ file is answered here.
\
\ A name of several modules keeps each of its places. A view is one walk over the imports,
\ depth first, in the order in which mp-read reads: a module's rank in it is the number
\ that it would have had, so that of two equal theorems the same one is found. A module
\ that was not read, whose constants were refused, or of which a part does not agree with
\ the private one (compare.fs's module-agrees; and each constant of the main part agrees?,
\ as recheck.fs asks of those that a file sees) can be in no view, nor can one that
\ reaches it. mp-find, mp-home, mp-find-in and mp-sees? (module-parts.fs) go by the view; a module's
\ number still gives its data and its name, whatever the view.
\
\ Words (lf-bridge), after mp-start and mp-read, in a closure:
\   mp-index-all ( -- )  every module known put in the index. Without a view all of them
\       are found, the first of a name's constants
\   mp-many? ( -- flag )  there is such an index: no mp-view-free, mp-start or mp-free since
\   mp-view ( imports -- flag )  from now on only what a Lean Array of Imports (borrowed)
\       reaches is found; mp-start's clash hook is run for each name of which the view has
\       two constants that are not one theorem. False: one of the modules can be in no
\       view; then nothing is found
\   mp-view-again ( path met clash -- )  mp-start's hooks for the views to come: mp-start
\       itself when there is no such index
\   mp-imports-only ( imports -- )  mp-view, refused when it is false; without such an
\       index mp-imports
\   mp-number ( mod -- number | -1 )  the number of a module of the index
\   mp-seen-each ( i*x name xt -- j*x )  xt ( i*x cinfo number -- j*x ) on each constant that
\       the view has for a name, with its module
\   mp-view-free ( -- )  no view, and what this file holds let go (mp-free ends the view,
\       but leaves that)
\
\ Example (one module more than the file imports):
\   mp-closure  mod-a mp-read  mod-b mp-read  mp-index-all
\   imports-of-a mp-view if name mp-find ... then
\
\ State: one context record, vw, beside module-parts.fs's index, whose hooks it sets.
\ Cost: a view, a map look-up for each import of the modules in it, and one pass over the
\ names of several modules that are not one theorem. Recursion: as deep as the longest chain
\ of imports.

base @ decimal
require ../lib/slab.fs
require ./words.fs
require ./names.fs
require ./module-parts.fs
require ./compare.fs

bridge-open
lf-bridge-private set-current
begin-structure /vw
  /memo +field vw-numbers   \ a module's name -> its number
  /memo +field vw-others    \ a name of several modules -> its places, a List, the last first
  field: vw-odd             \ those of them that are not one theorem, an Array, or 0
  /slab +field vw-fit       \ by module: true when it can be in a view
  /slab +field vw-ranks     \ by module: its rank in the view, from 1; 0: not in it
  field: vw-last            \ the last rank given
end-structure
/vw context-record: vw
lf-bridge set-current
: mp-many? ( -- flag ) mp mp-more @ 0<> ;
: mp-view-free ( -- )
  vw vw-numbers nmap-free  vw vw-others nmap-free  vw vw-odd held-go
  vw vw-fit slab-free  vw vw-ranks slab-free
  0 mp mp-sight !  0 mp mp-seen !  0 mp mp-more !  vw /vw erase ;
' mp-view-free context-teardown
: mp-number ( mod -- number | -1 ) vw vw-numbers number-in ;
lf-bridge-private set-current

\ ---- The places of a name.
: place-module ( place -- number ) place-parts nip ;
: places-of ( name -- list | 0 ) vw vw-others nmap-of ;
\ (The first place is module-parts.fs's until there is a second.)
: places-so-far ( name -- list )
  dup places-of ?dup if nip counted else mp mp-places nmap-of 0 box list-cons then ;
: odd+ ( name -- )
  dup vw vw-odd @ named-in? if drop else counted vw vw-odd held+ then ;
: ?odd ( name place -- )   \ beside the first one of the name
  placed over mp mp-places nmap-of placed same-theorem? if drop else odd+ then ;
: place+ ( name k number -- )
  place-of 2dup ?odd
  over places-so-far list-cons swap vw vw-others nmap! ;

\ ---- The index.
: fit ( number -- a-addr ) vw vw-fit slab-at ;
: rank ( number -- a-addr ) vw vw-ranks slab-at ;
\ What the main part shows, asked once here and of no file again.
: shown-real ( number cinfo name k -- number )
  drop {: m c n :}  m
  n m mp-find-in if c swap agrees? else false then
  0= if n m mp-name@ parts-differ drop then ;
: main-agrees ( number -- ) dup mp-main ['] shown-real md-each drop ;
\ One module's constants in the index: true unless something of it is refused.
: indexed? ( number -- flag )
  dup index-module  cl-ok? if dup module-agrees then  cl-ok? if main-agrees else drop then
  cl-ok? cl-again ;
: module-viewed ( number -- )
  {: m :}  m m mp-name@ vw vw-numbers number-put!
  m md@ md-shaped? if m indexed? m fit ! then ;
lf-bridge set-current
: mp-index-all ( -- )
  mp-view-free  mk-empty-array vw vw-odd !  ['] place+ mp mp-more !
  mp-modules dup vw vw-fit cells-zeroed  vw vw-ranks cells-zeroed
  mp-modules 0 ?do i module-viewed loop  mp-modules mp mp-indexed ! ;
lf-bridge-private set-current

\ ---- A view.
: ranked? ( number -- flag ) rank @ 0<> ;
defer module-ranked ( flag import -- flag' )
: imports-ranked ( flag imports -- flag' )
  dup array-shaped? if ['] module-ranked array-each else 2drop false then ;
: ranked-new ( flag number -- flag' )
  dup fit @ 0= if 2drop false exit then
  tuck md@ md-imports imports-ranked  1 vw vw-last +!  vw vw-last @ rot rank ! ;
: import-number ( import -- number | -1 ) import-of dup if mp-number else drop -1 then ;
:noname ( flag import -- flag' )
  over 0= if drop exit then
  import-number dup 0< if 2drop false exit then
  dup ranked? if drop else ranked-new then ;
is module-ranked
\ Of a name's places the one of the highest rank; none when the view has none.
: higher ( place|0 place' -- place|place'|0 )
  dup place-module rank @ ?dup 0= if drop exit then
  2 pick if 2 pick place-module rank @ > if nip else drop then else drop nip then ;
: place-seen ( name place -- place' true | false )
  0 swap rot places-of ?dup if nip ['] higher list-each else higher then
  dup if true then ;
lf-bridge set-current
: mp-seen-each ( i*x name xt -- j*x )
  {: n xt :}  n places-of ?dup 0= if
    n mp-find if n mp-home xt execute then exit then
  begin dup scalar? 0= while dup >r hd dup place-module dup mp-sees?
    if swap placed swap xt execute else 2drop then r> tl repeat drop ;
lf-bridge-private set-current
\ The first one given stays, beside which each other is asked.
: beside-first ( first|0 cinfo number -- first ) {: f c m :}
  f 0= if c exit then
  f c same-theorem? 0= if c info-name m mp mp-clash @ execute then f ;
: clash-asked ( name -- ) 0 swap ['] beside-first mp-seen-each drop ;
: view-emptied ( -- )
  mp-modules vw vw-ranks cells-zeroed  0 vw vw-last !
  ['] place-seen mp mp-sight !  ['] ranked? mp mp-seen ! ;
lf-bridge set-current
: mp-view ( imports -- flag )
  view-emptied  true swap imports-ranked
  dup if vw vw-odd @ ['] clash-asked array-each else view-emptied then ;
: mp-view-again ( path met clash -- )
  mp-many? if mp mp-clash ! 2drop else mp-start then ;
: mp-imports-only ( imports -- )
  mp-many? 0= if mp-imports exit then
  mp-view 0= if s" a module that the file imports is not in this run's index" msg-new
    outcome-unsupported cl-refuse then ;
bridge-close
base !
