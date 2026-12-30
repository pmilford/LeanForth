\ The module files behind an import, as LeanForth's own side reads them (translation route
\ slices 6d and K3; docs/development/MODULE_FILES.md, "The real constants"): for each
\ module the data of its private part (a file with a `module` header is stored in three
\ parts: .olean, .olean.server, .olean.private; one without in one), and an index from a
\ constant's name to its place there. Untrusted: it says which ConstantInfo the kernel is
\ given, never that one is right. Its callers are the module files' writer
\ (bridge/module-export.fs, a whole library read from files), the check of a file with
\ a `module` header (bridge/recheck.fs, over the parts Lean has read already) and the
\ comparison with a file's own module (bridge/compare.fs).
\
\ Words (lf-bridge):
\   mp-start ( path met clash -- )  nothing read; the caller's three hooks:
\       path ( mod -- s | 0 )  the file of a module's main part, a new String; 0 after a
\           refusal of its own (cl-refuse); mp-in-path ( mod c-addr u -- s ) is one: the
\           module's file in the first of the folders c-addr u, parted by colons as Lean's
\           LEAN_PATH, that has it (in none: its name in the first);
\       met ( cinfo name -- )  a constant put in the index, its name met first;
\       clash ( name number -- )  a constant of a name met before, in the module of that
\           number, when the two are not one theorem;
\   mp-read-named ( c-addr u -- )  the module of a dotted name, by mp-read
\   mp-last? ( c-addr u -- flag )  the module of that dotted name is the newest known
\   mp-met? ( mod -- flag )  mp-read was asked for that module, whether it could be read
\   mp-read ( mod -- )  the module mod, after every module it imports, by any kind of
\       import, that is not known yet: its files read as Lean's readModuleDataPartsOfMod
\       reads them (Environment.lean 2079-2097);
\   mp-known ( mod|0 md|0 -- )  a module's data the caller has already (borrowed; they
\       live as long as the index); 0 for a module without data; its number is the next;
\   mp-file ( mod s -- md | 0 )  the data of the one module whose main part is the file s
\       (a new String, consumed), read as mp-read reads it but for its imports, and
\       not put in the index (bridge/compare.fs); 0 after a refusal; it lives until
\       mp-free;
\   mp-rest ( -- )  mp-read of every module that a module known so far imports; the
\       second time nothing;
\   mp-index ( -- )  the constants of the modules not indexed yet put in the index;
\   mp-each-read! ( xt -- )  xt ( -- ) after each module that mp-read reads, its data the
\       newest known: for a caller that uses a module before the next is read (it may
\       refuse, which ends the reading);
\   mp-first-kept ( -- )  of two equal theorems mp-find keeps the one met first: for a
\       caller that has used it before the second is read;
\   mp-find ( name -- cinfo true | false )  the constant of a name, borrowed; of two
\       equal theorems (same-theorem?) in two modules the later, as Lean keeps it;
\       mp-found ( name -- cinfo | 0 ) the same in one cell;
\   mp-find-in ( name number -- cinfo true | false )  the one that module holds;
\   mp-sees? ( number -- flag )  that module may be asked for: false for one that a view
\       of the index (module-view.fs) does not have; then mp-find-in finds nothing in it;
\   mp-main ( number -- md )  the data of that module's main part, what a file with a
\       `module` header sees of it (of a module read here; else its data)
\   mp-imports ( imports -- )  mp-read of each of a Lean Array of Imports (borrowed)
\   mp-closure ( -- )  a closure (closure.fs) begins, over what mp-find finds;
\   md-find ( name md -- cinfo true | false )  the one that a module's data md has;
\   mp-home ( name -- number )  the module of the constant that mp-find finds;
\   mp-name@ ( number -- mod )  a module's name, borrowed (box 0 without one);
\   mp-modules ( -- n ), mp-twins ( -- n )  the modules known, and the theorems met again;
\   same-theorem? ( cinfo1 cinfo2 -- flag )  Lean's subsumesInfo of two theorems: one
\       type, one list of universe parameters and one "all" list;
\   same-type? ( val1 val2 -- flag )  its first two parts;
\   same-by? ( e1 e2 xt -- flag )  two expressions that can be walked, equal as eq.fs's
\       xt ( e1 e2 -- u8 ) says, expr-eqv (Lean's ==) or expr-equal;
\   md-each ( i*x md xt -- i*x )  xt ( i*x cinfo name k -- i*x ) on constant k of a
\       module's data while nothing is refused; data of another shape is;
\   well-named? ( cinfo name -- flag )  a ConstantInfo of that name; else refused;
\   theorems? ( cinfo1 cinfo2 -- flag )  both are theorems;
\   mp-each ( xt -- )  xt ( md -- ) on each module's data in order while nothing is
\       refused;
\   mp-each-file ( x xt -- x' )  xt ( x s n -- x' ) on the path s of each file read, in
\       order; its first n characters are the folder it was found in and a slash;
\   left+ ( cinfo left -- )  counted in the record left (/left) when it is one that a
\       writer leaves out: left-unsafes by kind (ConstantInfo's tag), left-partial;
\       left# ( left -- n ) all of them, left-unsafe# ( left -- n ) the unsafe ones;
\   mp-files-of ( md -- k n )  which of these files are the module's of that data: n of
\       them from the k-th on; 0 0 for data that no file gave;
\   outer-each ( i*x md xt -- i*x )  xt ( i*x outer -- i*x ) on the data of the public and
\       of the server part of the module whose private part's data is md, as they were
\       read here, while nothing is refused; none for a file without a `module` header;
\   md@ ( number -- md )  a module's data, borrowed;
\   parts-differ ( name mod -- 0 ), part-lacks ( name mod -- 0 )  the refusal of two parts
\       of the module mod that do not agree on a constant: another one behind it, or none;
\   clash-text ( name number -- s )  the reason of a clash hook's refusal, both modules
\       named;
\   mp-free ( -- )  every region read here and every name let go.
\ A refusal is bridge/closure.fs's (cl-refuse, cl-reason): invalid for a module name with
\ an empty or number part (Lean's "ill-formed import"), a file that does not exist or
\ whose region is refused, imports that go round in a cycle (Lean recurses without end),
\ module data, names or a ConstantInfo of another shape.
\
\ Example (bridge/module-export.fs, a module and all it imports):
\   ' in-folder ' counted-in ' twice mp-start  mod mp-read  mp-index  name mp-find
\
\ State: one context record, mp; one index at a time in a context. A region stays read
\ until mp-free, which every address the closure and the writer keep needs. Cost: a map
\ entry for each constant (all of Init, 49,516, about 0.4 s).

base @ decimal
require ../lib/bytes.fs
require ../lib/find.fs
require ../lib/xt-table.fs   \ ?execute
require ../rt/region.fs
require ./names.fs
require ./eq.fs
require ./kexc.fs
require ./export.fs
require ./closure.fs

bridge-open
lf-bridge-private set-current
begin-structure /mp
  field: mp-path  field: mp-met  field: mp-clash   \ the caller's hooks
  field: mp-regions         \ every region read here, a Lean List (0 before the first)
  field: mp-deps            \ the parts of the module being read: an Array of regions
  field: mp-files           \ the files read, in order: their paths (an Array of Strings)
  field: mp-folders         \ and how long the folder of each is, its slash with it, boxed
  field: mp-folder          \ that length for the module being read
  field: mp-datas           \ by number: a module's ModuleData (its private part's, or
                            \ the only one's), or box 0
  field: mp-mods            \ and its name, or box 0
  /duo +field mp-outers     \ private part's data -> an Array of the other two parts' data
  /memo +field mp-firsts    \ a module's data -> 1 + the number of its first file
  /memo +field mp-states    \ module name -> box 1 (being read) or box 2 (known)
  /memo +field mp-places    \ constant name -> its place, boxed
  field: mp-indexed         \ the modules indexed
  field: mp-again           \ the theorems met in two modules
  field: mp-after           \ xt after each module read, or 0
  field: mp-first?          \ true: the first of two equal theorems keeps its place
  field: mp-more            \ ( name k number -- ) for each further place of a name, or 0
  field: mp-sight           \ ( name place -- place' true | false ), the place that a view
                            \ has for it, or 0
  field: mp-seen            \ ( number -- flag ), the view has that module, or 0 (these
                            \ three are module-view.fs's)
end-structure
/mp context-record: mp
lf-bridge set-current
\ ---- What is left out: unsafe constants and partial definitions.
begin-structure /left
  8 cells +field left-unsafes   \ the unsafe ones, by kind
  field: left-partial
end-structure
: left+ ( cinfo left -- )
  over cinfo-partial? if nip 1 swap left-partial +! exit then
  over cinfo-unsafe? if left-unsafes swap cinfo-kind cells + 1 swap +! else 2drop then ;
: left-kind ( left kind -- n ) cells swap left-unsafes + @ ;
: left-unsafe# ( left -- n ) 0 swap left-unsafes 8 cells bounds do i @ + 1 cells +loop ;
: left# ( left -- n ) dup left-partial @ swap left-unsafe# + ;
lf-bridge-private set-current
: region-free ( region -- ) dup inc compacted-region-free dec ;
: regions-free ( list -- ) dup ['] region-free list-each dec ;
lf-bridge set-current
: mp-free ( -- )
  mp mp-states nmap-free mp mp-places nmap-free
  mp mp-outers cache-free mp mp-firsts memo-free
  mp mp-files held-go mp mp-folders held-go mp mp-datas held-go mp mp-mods held-go
  mp mp-deps held-go  mp mp-regions @ ?dup if regions-free then mp /mp erase ;
' mp-free context-teardown
: mp-left ( -- ) mp /mp erase ;
: mp-start ( path met clash -- )
  mp-free mp mp-clash ! mp mp-met ! mp mp-path !
  mk-empty-array mp mp-files !  mk-empty-array mp mp-folders !
  mk-empty-array mp mp-datas !  mk-empty-array mp mp-mods ! ;
: mp-each-read! ( xt -- ) mp mp-after ! ;
: mp-first-kept ( -- ) true mp mp-first? ! ;
lf-bridge-private set-current
: listed# ( list | 0 -- n ) dup if array-size then ;
lf-bridge set-current
: mp-modules ( -- n ) mp mp-datas @ listed# ;
: mp-twins ( -- n ) mp mp-again @ ;
: mp-name@ ( number -- mod ) mp mp-mods @ swap array-uget-borrowed ;
: mp-each ( xt -- ) mp mp-datas @ swap ok-each ;
lf-bridge-private set-current
: file@ ( k -- s n )
  mp mp-files @ over array-uget-borrowed
  swap mp mp-folders @ swap array-uget-borrowed unbox ;
lf-bridge set-current
: mp-files# ( -- n ) mp mp-files @ listed# ;
: mp-each-file ( x xt -- x' )
  mp-files#
  0 ?do i swap >r file@ r@ execute r> loop drop ;
lf-bridge-private set-current

\ ---- Refusals: closure.fs's, the first one's reason kept (s consumed).
: malformed-in ( name -- ) s" the constant " s"  is malformed" said ;
: of-module ( mod c-addr u -- ) msg-new swap msg-name+ invalid ;
: with-module ( s mod -- s' ) msg-name+ ;
: malformed-parts ( s -- 0 )
  s" ; rebuild the module, and if this stays do not trust it" msg+ invalid 0 ;
: parts-differ ( name mod -- 0 )
  >r s" the exported and the private part of " about s"  (module " msg+
  r> with-module s" ) differ" msg+ malformed-parts ;
: part-lacks ( name mod -- 0 )
  >r s" the private part of its module " msg-new r> with-module s"  lacks " msg+
  swap msg-name+ malformed-parts ;

\ ---- Reading the modules: ModuleData (imports, constNames, constants, extraConstNames,
\ entries; isModule a byte).
: md-shaped? ( md -- flag ) 0 5 1 shaped? ;
: md-imports ( md -- a ) 0 ctor-get ;        : md-names ( md -- a ) 1 ctor-get ;
: md-constants ( md -- a ) 2 ctor-get ;
: module? ( md -- flag ) 5 cells ctor-get-uint8 0<> ;
: there? ( s -- flag ) dup string-cstr swap string-size 1- file-status nip 0= ;
: regions-read ( -- list ) mp mp-regions @ ?dup 0= if 0 box then ;
: region+ ( region -- ) regions-read list-cons mp mp-regions ! ;
: deps+ ( -- ) mp mp-regions @ hd dup inc mp mp-deps held+ ;
\ The text of an IO error that holds one (IO.userError: its String), or 0.
: error-string ( e -- s | 0 )
  dup object? if dup ctor-num-objs if 0 ctor-get dup string-shaped? if dup inc exit then
  then then drop 0 ;
: unread ( r mod -- 0 )
  over io-result-get-error error-string ?dup if nip else
  s" failed to read module " msg-new swap msg-name+ then invalid dec 0 ;
: taken-root ( r -- root )
  io-result-take-value dup 1 ctor-get dup inc region+ dup 0 ctor-get swap dec ;
: file+ ( s -- ) mp mp-files held+  mp mp-folder @ box mp mp-folders held+ ;
\ The root of the part in the file s (consumed) of the module, its region and path kept,
\ read with the parts before it as its dependencies; 0 when refused.
: read-part ( mod s -- root | 0 )
  dup mp mp-deps @ compacted-region-read
  dup io-result-is-ok if swap file+ nip taken-root
  else swap dec swap unread then ;
: no-file ( mod s -- 0 )
  s" object file '" msg-new over string-append s" ' of module " msg+ rot msg-name+
  s"  does not exist" msg+ invalid dec 0 ;
: shaped-data ( mod md -- md | 0 )
  dup md-shaped? if nip exit then drop s" malformed module data of " of-module 0 ;
\ A module's data in the part s; the file beside its main part s with the ending c-addr u.
: data-part ( mod s -- md | 0 )
  over swap read-part ?dup if shaped-data else drop 0 then ;
: beside ( s c-addr u -- s s' ) 2>r dup string-text msg-new 2r> msg+ ;
: outers! ( main server private -- )
  >r mk-empty-array rot counted array-push swap counted array-push
  dup r> 0 mp mp-outers cache-put dec ;
: private-part ( mod s main -- md | 0 ) {: mod s main :}
  deps+ mod s s" .server" beside nip data-part dup 0= if exit then {: server :}
  deps+ mod s s" .private" beside nip data-part
  dup if main server 2 pick outers! then ;
\ readModuleDataPartsOfMod: the main part, then for a module its server and private parts;
\ the module's data (the last part's), or 0 when refused.
: parts-once ( mod s -- md | 0 ) {: mod s :}
  mk-empty-array mp mp-deps !  mod s counted data-part
  dup if dup module? if mod s rot private-part then then  mp mp-deps held-go ;
\ The files from the k-th on, and the regions before the list old, let go: what is known
\ of them is as it was before the module. (A list of files shorter than that is a fault.)
: files-cut ( k -- )
  begin mp-files# over > while  mp mp-files held-pop  mp mp-folders held-pop repeat
  mp-files# <> if slab-bad-cut throw then ;
: region-back ( -- )   \ the newest region let go
  regions-read dup hd dup inc swap tl dup inc  mp mp-regions held!  region-let-go ;
: regions-cut ( old -- )
  mp mp-deps held-go  begin regions-read over <> while region-back repeat drop ;
\ A part that must be walked over one that was believed (region.fs, ADR 0039): the whole
\ module is let go, read anew and walked.
: parts-data ( mod s -- md | 0 )
  mp-files# regions-read {: k old :}
  2dup ['] parts-once catch ?dup 0= if nip nip exit then
  dup region-unlooked <> if throw then  drop 2drop
  old regions-cut  k files-cut  k regions-anew  parts-once ;
\ A/B.olean, of the module A.B (modToFilePath), on s; and how much of its main part's path
\ s is the folder that it was found in.
: module-path+ ( s mod -- s' ) s" /" msg-parts+ s" .olean" msg+ ;
: folder# ( mod s -- n )
  string-size s" " msg-new rot module-path+ dup string-size swap dec - 0 max ;
: first-noted ( md|0 k -- md|0 )
  over if 1 1 mp mp-firsts memo-once ?room  1+ over 0 mp mp-firsts memo! ?room
  else drop then ;
: file-data ( mod s -- md | 0 )
  dup there? 0= if no-file exit then
  2dup folder# mp mp-folder !  mp-files# {: k :}
  tuck parts-data swap dec  k first-noted ;
: module-data ( mod -- md | 0 )
  dup mp mp-path @ execute ?dup if file-data else drop 0 then ;
\ dir/A/B.olean of the module A.B, the folder dir borrowed.
: in-folder ( mod c-addr u -- s ) msg-new s" /" msg+ swap module-path+ ;
: folder-first ( c-addr u -- c-addr' u' ) [char] : before-char ;
lf-bridge set-current
: mp-files-of ( md -- k n )
  dup 0 mp mp-firsts memo-or-0 ?dup 0= if drop 0 0 exit then 1-
  swap 0 mp mp-outers duo@ if array-size 1+ else 1 then ;
: outer-each ( i*x md xt -- i*x )
  swap 0 mp mp-outers duo@ 0= if drop exit then {: xt a :}
  a array-size 0 ?do cl-ok? 0= ?leave a i array-uget-borrowed xt execute loop ;
: mp-in-path ( mod c-addr u -- s ) {: mod a u :}
  a u begin dup while
    2dup folder-first mod -rot in-folder dup there? if nip nip exit then
    dec [char] : after-char
  repeat 2drop  mod a u folder-first in-folder ;
: mp-file ( mod s -- md | 0 ) mp mp-files @ 0= if 0 0 0 mp-start then file-data ;
lf-bridge-private set-current

\ The modules, depth first: each import before the module (Lean's goRec, then the push).
: state ( mod -- u ) mp mp-states nmap-number ;
: state! ( u mod -- ) swap box swap mp mp-states nmap! ;
\ A name of strings alone, as an import's is.
: plain? ( n -- flag )
  begin dup object? while dup obj-tag 1 <> if drop false exit then name-pre repeat
  0 box = ;
: import-of ( import -- name | 0 )
  dup 0 1 0 shaped? if 0 ctor-get dup name-shaped? if exit then then drop 0 ;
: datum+ ( mod md -- ) counted mp mp-datas held+ counted mp mp-mods held+ ;
lf-bridge set-current
defer mp-read ( mod -- )
lf-bridge-private set-current
: import ( import -- )
  import-of ?dup if mp-read else s" import" bad-shape then ;
lf-bridge set-current
: mp-imports ( imports -- ) ['] import ok-each ;
lf-bridge-private set-current
: imports-read ( mod md -- )
  md-imports dup array-shaped? if nip mp-imports
  else drop s" malformed imports of " of-module then ;
: after-read ( -- ) mp mp-after @ ?execute ;
: imported ( mod md -- )
  2dup imports-read cl-ok? if datum+ after-read else 2drop then ;
\ A module met again: a cycle while its imports are read (state 1), else known.
: met-again ( mod state -- )
  1 = if s" import cycle through " of-module else drop then ;
:noname ( mod -- )
  dup plain? 0= if s" ill-formed import " of-module exit then
  dup state ?dup if met-again exit then
  1 over state! dup module-data ?dup if over swap imported then 2 swap state! ;
is mp-read
lf-bridge set-current
: mp-met? ( mod -- flag ) state 0<> ;
\ The module c-addr u, a dotted name from the command line, and all it imports.
: mp-read-named ( c-addr u -- )
  2dup dotted-gap? if 2drop s" ill-formed import" msg-new invalid exit then
  dotted dup mp-read dec ;
\ Whether the module c-addr u, a dotted name, is the newest known: then all it imports
\ is known.
: mp-last? ( c-addr u -- flag )
  mp-modules ?dup if 1- mp-name@ -rot name-is? else 2drop false then ;
: mp-known ( mod|0 md|0 -- )
  over if 2 2 pick state! then  swap ?dup 0= if 0 box then swap ?dup 0= if 0 box then
  datum+ ;
\ (Each module read here has its imports read; the count is taken before.)
: mp-rest ( -- )
  mp-modules 0 ?do cl-ok? 0= ?leave
    mp mp-datas @ i array-uget-borrowed dup md-shaped?
    if i mp-name@ swap imports-read else drop then loop ;
lf-bridge-private set-current

\ ---- The index: a constant's place is its module's number and its own there.
32 constant place-bits
: place-of ( k number -- place ) place-bits lshift or 1+ box ;
: place-parts ( place -- k number )
  unbox 1- dup 1 place-bits lshift 1- and swap place-bits rshift ;
lf-bridge set-current
: md@ ( number -- md ) mp mp-datas @ swap array-uget-borrowed ;
\ (The main part is the first of the outer ones, outers!.)
: mp-main ( number -- md )
  md@ dup 0 mp mp-outers duo@ if nip 0 array-uget-borrowed then ;
lf-bridge-private set-current
: placed ( place -- cinfo ) place-parts md@ md-constants swap array-uget-borrowed ;
lf-bridge set-current
: mp-sees? ( number -- flag ) mp mp-seen @ ?dup if execute else drop true then ;
lf-bridge-private set-current
: place@ ( name -- place true | false )
  dup mp mp-places nmap@ 0= if drop false exit then
  mp mp-sight @ ?dup if execute else nip true then ;
\ Whether a name stands for the k-th constant of the module of that number.
: placed-at? ( name k number -- flag ) place-of swap place@ if = else drop false then ;
lf-bridge set-current
: mp-find ( name -- cinfo true | false ) place@ dup if swap placed swap then ;
: mp-found ( name -- cinfo | 0 ) mp-find 0= if 0 then ;
: mp-lacks? ( name -- flag ) mp-found 0= ;
: mp-home ( name -- number ) place@ if place-parts nip else -1 then ;
\ (A name is in two modules only when it is a theorem's made on demand, or by a mistake:
\ the search is rare.)
: named-one ( name cinfo -- name cinfo | name 0 ) dup 2 pick named? 0= if drop 0 then ;
: md-find ( name md -- cinfo true | false )
  dup md-shaped? if md-constants ['] named-one array-first else drop 0 then
  nip dup if true then ;
: shown-in ( name md -- cinfo | 0 ) md-find 0= if 0 then ;   \ the same in one cell
lf-bridge-private set-current
\ Texts of a refusal: a module's name by its number; two constants of one name, in the
\ module of the one mp-find finds and in that number.
: in-module ( s number -- s' ) mp-name@ with-module ;
: two-of ( name -- s ) s" two constants named " about s" , in " msg+ ;
: clash-text ( name number -- s )
  >r dup two-of swap mp-home in-module s"  and " msg+ r> in-module ;
: search-in ( name number -- cinfo true | false )
  dup mp-sees? 0= if 2drop false exit then  md@ md-find ;
lf-bridge set-current
: mp-find-in ( name number -- cinfo true | false )
  over mp-home over = if drop mp-find else search-in then ;
lf-bridge-private set-current
\ ---- Two constants of one name.
\ Lean's subsumesInfo of two theorems (Environment.lean 2269-2345): finalizeImport keeps
\ the later of two of one name whose types are equal (Expr's ==, expr-eqv), and their
\ universe parameters and "all" lists. Both types are walked for their shape first; a
\ free variable or a metavariable is not compared here.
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
\ A Syntax (Init/Prelude.lean 5119), as far as Lean's == of two reads it (structEq,
\ Init/Meta/Defs.lean 520): missing, a node of a kind and an Array of Syntax, an atom of a
\ String, an identifier of a Substring, a Name and a List of Preresolved. The first field,
\ where in a source text it stood, is not read.
defer syntax-sound? ( s -- flag )
: substring-sound? ( s -- flag )
  dup 0 3 0 shaped? 0= if drop false exit then
  dup hd string-shaped? over tl nat-shaped? and swap 2 ctor-get nat-shaped? and ;
\ A namespace's Name, or a declaration's Name and a List of field names.
: preresolved-sound? ( p -- flag )
  dup 0 1 0 shaped? if hd name-shaped? exit then
  dup 1 2 0 shaped? 0= if drop false exit then
  dup hd name-shaped? swap tl ['] string-shaped? list-of? and ;
: syntaxes-sound? ( a -- flag )
  dup array-shaped? if [: syntax-sound? 0= ;] array-first 0= else drop false then ;
: node-syntax? ( s -- flag )
  dup 1 ctor-get name-shaped? swap 2 ctor-get syntaxes-sound? and ;
: ident-syntax? ( s -- flag )
  dup 1 ctor-get substring-sound? over 2 ctor-get name-shaped? and
  swap 3 ctor-get ['] preresolved-sound? list-of? and ;
:noname ( s -- flag )
  dup scalar? if 0 box = exit then
  dup 1 3 0 shaped? if node-syntax? exit then
  dup 2 2 0 shaped? if 1 ctor-get string-shaped? exit then
  dup 3 4 0 shaped? if ident-syntax? else drop false then ;
is syntax-sound?
\ An MData's KVMap: pairs of a Name and a DataValue of a String, Bool, Name, Nat, Int or
\ Syntax, as eq.fs's data-value= compares them: a Syntax by Lean's own code, so not in a
\ command that has none of it (the module files' reader), where two are never equal.
: field-sound? ( x tag -- flag ) case
    0 of string-shaped? endof  2 of name-shaped? endof
    5 of syntax-sound? ['] data-value-beq import-bound? and endof
    4 of int-shaped? endof
    drop nat-shaped? 0 endcase ;
: value-sound? ( v -- flag )
  dup object? 0= if drop false exit then dup ptr-tag {: v t :}
  t 1 = if v 1 0 1 shaped? exit then t 6 u< 0= if false exit then
  v t 1 0 shaped? if v hd t field-sound? else false then ;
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
  ['] sound-step walked 0= ;
: thm? ( cinfo -- flag ) cinfo-kind kind-thm = ;
: name-lists= ( l1 l2 -- flag )
  2dup ['] names? 2each and if ['] name-eq lists= else 2drop false then ;
: thm-all ( val -- list ) kind-thm val-all ;
lf-bridge set-current
\ Two expressions equal, both walkable.
: same-by? ( e1 e2 xt -- flag )
  >r 2dup sound? swap sound? and if r> execute 0<> else r> 3drop false then ;
\ Two Vals of equal universe parameters and equal types.
: same-type? ( v1 v2 -- flag )
  2dup ['] val-params 2each name-lists= 0= if 2drop false exit then
  ['] val-type 2each ['] expr-eqv same-by? ;
: theorems? ( c1 c2 -- flag ) ['] thm? 2each and ;
: same-theorem? ( c1 c2 -- flag )
  2dup theorems? 0= if 2drop false exit then ['] cinfo-val 2each
  2dup ['] thm-all 2each name-lists= if same-type? else 2drop false then ;
lf-bridge-private set-current

\ ---- The index made: each module's constants, a met-again theorem's place the later.
lf-bridge set-current
: well-named? ( cinfo name -- flag )
  over cinfo-shaped? 0= if nip malformed-in false exit then
  2dup named? if 2drop true else nip malformed-in false then ;
lf-bridge-private set-current
: place! ( name k number -- ) place-of swap mp mp-places nmap! ;
: again ( cinfo name k number prev -- ) {: c name k m prev :}
  mp mp-more @ ?dup if >r name k m r> execute exit then
  c prev same-theorem? if 1 mp mp-again +!
    mp mp-first? @ 0= if name k m place! then
  else name m mp mp-clash @ execute then ;
: index-new ( cinfo name k number -- )
  2over mp mp-met @ execute place! drop ;
: index-one ( cinfo name k number -- )
  2over well-named? 0= if 2drop 2drop exit then
  2 pick mp-find if again else index-new then ;
: uneven ( -- )
  s" a module's constants and their names differ in number" msg-new invalid ;
: arrays? ( md -- flag ) dup md-names array-shaped? swap md-constants array-shaped? and ;
: data? ( md -- flag ) dup md-shaped? if arrays? else drop false then ;
: even? ( names consts -- flag ) ['] array-size 2each = ;
: pairs-each ( i*x names consts xt -- i*x ) {: names consts xt :}
  names array-size 0 ?do cl-ok? 0= ?leave
    consts i array-uget-borrowed names i array-uget-borrowed i xt execute loop ;
lf-bridge set-current
: md-each ( i*x md xt -- i*x )
  over data? 0= if 2drop s" module data" bad-shape exit then
  >r dup md-names swap md-constants 2dup even?
  if r> pairs-each else r> 3drop uneven then ;
lf-bridge-private set-current
: index-module ( number -- )
  dup md@ dup scalar? if 2drop exit then
  [: ( m cinfo name k -- m ) 3 pick index-one ;] md-each drop ;
lf-bridge set-current
: mp-index ( -- )
  begin mp mp-indexed @ mp-modules < cl-ok? and while
    mp mp-indexed @ index-module 1 mp mp-indexed +! repeat ;
: mp-closure ( -- ) ['] mp-find ['] none-pass ['] cl-at-once cl-start ;
bridge-close
base !
