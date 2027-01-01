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
\ reaches it. mp-find, mp-home, mp-find-in and mp-sees? (module-parts.fs) go by the view;
\ a module's number still gives its data and its name, whatever the view.
\
\ Words (lf-bridge), after mp-start and mp-read, in a closure:
\   mp-meanwhile! ( xt | 0 -- )  xt ( -- ) after each module that mp-index-all puts in the
\       index and each name that mp-proofs-compared looks at (seconds in all): for a
\       caller with somebody to look after. It asks nothing of the index
\   mp-index-all ( -- )  every module known put in the index. Without a view all of them
\       are found, the first of a name's constants
\   mp-many? ( -- flag )  there is one: no mp-view-free, mp-start or mp-free since
\   mp-view ( imports -- flag )  from now on only what a Lean Array of Imports (borrowed)
\       reaches is found; mp-start's clash hook is run for each name of which the view has
\       two constants that are not one theorem. False: one of the modules can be in no
\       view; then nothing is found
\   mp-view-again ( path met clash -- )  mp-start's hooks for the views to come: mp-start
\       itself when there is no such index
\   mp-imports-only ( imports -- )  mp-view, refused when it is false; without such an
\       index mp-imports
\   mp-number ( mod -- number | -1 )  the number of a module of the index
\   mp-seen-each ( i*x name xt -- j*x )  xt ( i*x cinfo place -- j*x ) on each constant
\       that the view has for a name, with its place: place-module ( place -- number ) is
\       its module's
\   mp-proofs-compared ( -- )  notes, once after mp-index-all, of which theorems two
\       modules have proofs that rest on other axioms (in a closure of its own)
\   mp-two-proofs? ( -- flag )  the view has two modules with such a theorem (also when
\       the proof over other axioms is a third one, which it does not have). For a file
\       with a `module` header Lean leaves out modules that a view has, so which of the
\       two proofs Lean has is then not known here
\   mp-view-free ( -- )  no view, and what this file holds let go (mp-free ends the view,
\       but leaves that)
\   mp-view-left ( -- )  the same, and the modules and their index forgotten, in a copy of
\       the process that ends soon: their memory stays taken (session.fs's ks-left)
\
\ Example (one module more than the file imports):
\   mp-closure  mod-a mp-read  mod-b mp-read  mp-index-all
\   imports-of-a mp-view if name mp-find ... then
\
\ State: one context record, vw, beside module-parts.fs's index, whose hooks it sets.
\ Cost: a view, a map look-up for each import of the modules in it, and one pass over the
\ names of several modules that are not one theorem; mp-proofs-compared, a walk over all
\ that two unlike proofs rest on. Recursion: as deep as the longest line of imports.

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
  /memo +field vw-others    \ a name of several modules -> its places, last first (a List)
  field: vw-odd             \ those of them that are not one theorem, an Array, or 0
  field: vw-proofs          \ those that are one, but with another proof, an Array, or 0
  field: vw-unlike          \ and of these those whose proofs rest on other axioms
  field: vw-axioms          \ while they are looked for: the axioms of one proof
  /slab +field vw-fit       \ by module: true when it can be in a view
  /slab +field vw-ranks     \ by module: its rank in the view, from 1; 0: not in it
  field: vw-last            \ the last rank given
  field: vw-meanwhile       \ mp-meanwhile!'s
end-structure
/vw context-record: vw
lf-bridge set-current
: mp-many? ( -- flag ) mp mp-more @ 0<> ;
: mp-view-free ( -- )
  vw vw-numbers nmap-free  vw vw-others nmap-free  vw vw-odd 4 cells bounds held-all-go
  vw vw-fit slab-free  vw vw-ranks slab-free
  0 mp mp-sight !  0 mp mp-seen !  0 mp mp-more !  vw /vw erase ;
' mp-view-free context-teardown
: mp-view-left ( -- ) vw /vw erase  mp-left ;
: mp-number ( mod -- number | -1 ) vw vw-numbers number-in ;
lf-bridge-private set-current

\ ---- The places of a name.
lf-bridge set-current
: place-module ( place -- number ) place-parts nip ;
lf-bridge-private set-current
: places-of ( name -- list | 0 ) vw vw-others nmap-of ;
\ (The first place is module-parts.fs's until there is a second.)
: places-so-far ( name -- list )
  dup places-of ?dup if nip counted else mp mp-places nmap-of 0 box list-cons then ;
: noted-in ( name a-addr -- )
  2dup @ named-in? if 2drop else swap counted swap held+ then ;
: place-compared ( name place earlier -- name place ) {: n p q :}
  p placed q placed  2dup same-theorem? 0= if 2drop n vw vw-odd noted-in n p exit then
  one-constant? 0= if n vw vw-proofs noted-in then  n p ;
\ (Beside each: two that are one theorem can both be another than the first.)
: ?odd ( name place -- )   \ beside each one of the name that was met before
  over places-so-far dup >r ['] place-compared list-each r> dec 2drop ;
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
: meanwhile ( -- ) vw vw-meanwhile @ ?execute ;
lf-bridge set-current
: mp-meanwhile! ( xt | 0 -- ) vw vw-meanwhile ! ;
lf-bridge-private set-current
: lists-anew ( -- )
  mk-empty-array vw vw-odd !  mk-empty-array vw vw-proofs !
  mk-empty-array vw vw-unlike ! ;
lf-bridge set-current
: mp-index-all ( -- )
  vw vw-meanwhile @ mp-view-free mp-meanwhile!  lists-anew  ['] place+ mp mp-more !
  mp-modules dup vw vw-fit cells-zeroed  vw vw-ranks cells-zeroed
  mp-modules 0 ?do i module-viewed meanwhile loop  mp-modules mp mp-indexed ! ;
lf-bridge-private set-current

\ ---- Two proofs of one theorem that rest on other axioms. The walk is closure.fs's: its
\ hook does all, and nothing is written. A theorem of two proofs met on the way counts
\ as an axiom: it is judged for itself, and which of its proofs is meant is not known. So
\ does a name of several constants that are not one theorem.
: odd? ( name -- flag ) vw vw-odd @ named-in? ;
: ends-walk? ( cinfo -- flag ) info-name dup odd? swap vw vw-proofs @ named-in? or ;
\ Below a constant is all that closure.fs has the kernel check for it, and the value of a
\ theorem always: what its type and its value use; of an inductive type the constructors
\ and the other types of its block; of a constructor its type; of a recursor the types of
\ its block. (A block's recursors use nothing that its types and constructors do not, and
\ Quot rests on Eq alone, which no session assumes (session.fs): ADR 0029, "Why the walk
\ is complete".)
: block-below ( val -- ) dup ind-ctors all-dumped  ind-all all-dumped ;
: kin-below ( cinfo -- )
  dup cinfo-kind case info-induct of cinfo-val block-below endof
    info-ctor of ctor endof  info-rec of rec endof  nip endcase ;
: gone-below ( cinfo -- )
  dup cinfo-val over cinfo-kind {: val kind :}  val val-type cl-deps
  val kind val-value ?dup if cl-deps then  kin-below ;
: passed ( cinfo -- true )
  dup cl-hold  dup axiom? over ends-walk? or if dup info-name vw vw-axioms noted-in then
  dup ends-walk? if drop else gone-below then true ;
: walk-begun ( -- )
  ['] mp-find ['] none-pass ['] cl-at-once cl-start  ['] passed cl-had!
  vw vw-axioms held-go  mk-empty-array vw vw-axioms ! ;
: axioms-below ( place -- names | 0 )   \ a new Array; 0: something of it is refused
  walk-begun  placed cinfo-val kind-thm val-value cl-deps
  cl-ok? if vw vw-axioms @ counted else 0 then ;
: each-in? ( names names' -- flag )
  {: a b :} a array-size 0 ?do
    i a swap array-uget-borrowed b named-in? 0= if false unloop exit then loop true ;
: same-set? ( names names' -- flag )
  2dup ['] array-size 2each = if each-in? else 2drop false then ;
: as-first ( names flag place -- names flag' )
  over 0= if drop exit then  nip axioms-below dup 0= if exit then
  2dup same-set? swap dec ;
: axioms-differ? ( name -- flag )   \ (one of an odd name's places may be no theorem)
  dup odd? if drop true exit then
  places-of dup hd axioms-below dup 0= if 2drop true exit then
  true rot ['] as-first list-each  swap dec 0= ;
: ?unlike ( name -- )
  dup axioms-differ? if vw vw-unlike noted-in else drop then  meanwhile ;
lf-bridge set-current
: mp-proofs-compared ( -- ) vw vw-proofs @ ['] ?unlike array-each  mp-closure ;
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
    n place@ if dup placed swap xt execute then exit then
  begin dup scalar? 0= while dup >r hd dup place-module mp-sees?
    if dup placed swap xt execute else drop then r> tl repeat drop ;
lf-bridge-private set-current
: one-more ( n cinfo place -- n+1 ) 2drop 1+ ;
: seen-twice ( name -- name | 0 )
  dup 0 swap ['] one-more mp-seen-each 2 < if drop 0 then ;
lf-bridge set-current
: mp-two-proofs? ( -- flag )
  mp-many? if vw vw-unlike @ ['] seen-twice array-first 0<> else false then ;
lf-bridge-private set-current
\ The first one given stays, beside which each other is asked.
: beside-first ( first|0 cinfo place -- first ) {: f c p :}
  f 0= if c exit then
  f c same-theorem? 0= if c info-name p place-module mp mp-clash @ execute then f ;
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
  mp-view 0= if
    s" a module that the file imports is not in this run's index, or its parts differ"
    msg-new outcome-unsupported cl-refuse then ;
bridge-close
base !
