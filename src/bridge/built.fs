\ A module made in this run, judged (`bin/leanforth build`; ADR 0025, the amendment "a
\ module file written in the run is the message", W2 to W5b): the process that ran a
\ file's code hands over the bytes of its module file's parts, and this one, in which no
\ file's code ever runs, reads them from memory, holds them against the file's own header,
\ has the kernel check every constant in the library's session, and only then gives the
\ module to the files that import it, from that same memory. On the trust boundary:
\ "accepted" is said here of a whole module.
\
\ Modules are judged one after another, each after all that it imports. A name means to a
\ module's constants what the view of that module has under it (module-view.fs): the
\ modules that it reaches by its imports, and itself. The kernel's session has one slot a
\ name for all modules, so after the check each slot that a step used or looked up is
\ asked for its module: one that this module does not reach refuses it.
\
\ A module that is refused leaves nothing: its slots serve no later step, and its names
\ are free. Its bytes stay in memory until the end, as the closure knows them by address.
\
\ Words (lf-bridge):
\   /made   a module handed over, the caller's record (all borrowed until built-judged
\       ends): made-name, its Name; made-module?, whether its file has a `module` header;
\       made-imports, that header's imports, a Lean Array of Import; made-files, the names
\       that its parts will have, an Array of Strings in the order of Lean's writer
\       (elab-output.fs's output-names); made-parts, how many came; made-bytes, the
\       address and the length of each, two cells
\   built-begin ( -- outcome )  no module yet, the session opened over its own base
\   built-judged ( made -- outcome )  ok: every constant of it is accepted, or passed
\       Lean's relaxed check if it is unsafe or partial. Else all of it is refused, and
\       built-why ( -- s )  says why (borrowed until the next)
\   built-looked ( made -- )  only the bytes are gone through, as built-judged does before
\       its checks: for a copy of this process, which ends then (nothing is taken back). A
\       fault of the reader ends that copy and not this process
\   built-given ( -- flag )  the module judged last, accepted: from now on its parts are
\       what a reading of their names gives (region.fs); false: one of the names has a
\       region
\   built-back ( -- )  or it is taken back
\   built-each ( i*x xt -- j*x )  xt ( i*x name d -- j*x ) on each safe constant of it, d
\       its slot (of a block, the first), and on each second proof
\   built-relaxed# ( -- n )  its unsafe and partial ones; built-seconds# ( -- n )
\   built-broken? ( -- flag )  a check threw: no module can be judged any more
\   built-free ( -- )
\
\ Example (cli/build.fs):
\   built-begin drop   item made-of built-judged ok? if built-given then
\
\ State: one context record, mj, and those of session.fs, second-proofs.fs and
\ module-view.fs.

base @ decimal
require ../lib/slab.fs
require ../lib/bits.fs
require ./compare.fs
require ./module-view.fs
require ./second-proofs.fs
require ./session.fs

bridge-open
lf-bridge set-current
5 constant most-parts
begin-structure /made
  field: made-name  field: made-module?  field: made-imports
  field: made-files  field: made-parts
  most-parts 2* cells +field made-bytes
end-structure
lf-bridge-private set-current
begin-structure /mj
  field: mj-made            \ the one being judged
  field: mj-regions         \ its parts' regions, an Array
  field: mj-datas           \ and their data
  field: mj-number          \ its number in the index, or -1
  field: mj-from            \ the first slot made for it
  /memo +field mj-names     \ the names that it had so far
  field: mj-outcome
  field: mj-why
  /slab +field mj-homes     \ by slot: the number of its module, -1 for the base's
end-structure
/mj context-record: mj
: mod# ( -- n ) mj mj-number @ ;
: judging ( -- made ) mj mj-made @ ;
: refuse-text ( c-addr u outcome -- ) >r msg-new r> cl-refuse ;

\ ---- The parts, read from memory in Lean's order; the regions that each points into.
\ (Five bits a part, the first part's last: the second points into the first, the third
\ into both, the fifth into the fourth.)
: part-deps ( k -- bits ) %0100000000000110000100000 swap 5 * rshift %11111 and ;
: region# ( k -- region ) mj mj-regions @ swap array-uget-borrowed ;
: data# ( k -- md ) mj mj-datas @ swap array-uget-borrowed ;
: deps-of ( k -- a )
  part-deps {: bits :}  mk-empty-array
  most-parts 0 do bits i mask-bit? if i region# counted array-push then loop ;
: part-root ( k -- r )
  dup deps-of {: k a :}
  judging made-files @ k array-uget-borrowed a
  k 2* cells judging made-bytes + 2@ region-from  a dec ;
: data+ ( root -- )
  mp mp-regions @ hd counted mj mj-regions held+
  judging made-name @ swap shaped-data ?dup if counted mj mj-datas held+ then ;
: part-got ( k -- )
  cl-ok? 0= if drop exit then
  part-root dup io-result-is-ok if taken-root data+ exit then
  judging made-name @ unread drop ;
\ (As many as Lean writes for such a header.)
: right-number? ( -- flag )
  judging made-parts @  judging made-module? @ if 5 else 1 then = ;
: all-parts-read ( -- )
  mk-empty-array mj mj-regions held!  mk-empty-array mj mj-datas held!
  right-number? 0= if
    s" its parts are not those that Lean writes" outcome-invalid refuse-text exit then
  judging made-parts @ 0 ?do i part-got loop ;

\ ---- The module is the file's: its header, and no constant beside the private part's.
: as-header? ( md -- flag )
  dup md-imports dup imports-shaped?
  if judging made-imports @ in-one-order? else drop false then
  swap module? judging made-module? @ 0<> = and ;
: none-in? ( md k -- md flag )
  over swap ctor-get dup array-shaped? if array-size 0= else drop false then ;
\ (.ir.sig: all five lists empty. .ir: no constant and no name of one.)
: none-held? ( md -- flag ) 5 ['] none-in? all? nip ;
: code-only? ( md -- flag ) 1 none-in? >r 2 none-in? nip r> and ;
: part-fits? ( md k -- flag )
  dup 3 = if drop none-held? exit then
  4 = if dup code-only? 0= if drop false exit then then  as-header? ;
: ?fits ( k -- )
  dup data# over part-fits? if drop exit then
  judging made-files @ swap array-uget-borrowed string-text msg-new
  s"  does not have the imports of the file's header, or has constants of its own" msg+
  outcome-invalid cl-refuse ;
: header-kept ( -- ) judging made-parts @ 0 ?do cl-ok? if i ?fits then loop ;

\ ---- Its names. (The index goes by a name's stored hash, which a file could have wrong.)
: remade ( name -- name' )
  dup name-pre counted  over name-last counted
  rot obj-tag 1 = if name-mk-str else name-mk-num then ;
: right-hash? ( name -- flag )
  dup scalar? if drop true exit then
  dup name-pre recurse 0= if drop false exit then
  dup remade tuck name-hash swap name-hash = swap dec ;
: right-name? ( name -- flag ) dup name-shaped? if right-hash? else drop false then ;
: once? ( name -- flag ) dup mj mj-names nmap-has? 0=  1 rot mj mj-names nmap-number! ;
: ?once ( name -- )
  dup once? if drop exit then
  s" it has two constants '" msg-new swap msg-name+ s" '" msg+ outcome-invalid cl-refuse ;
: ?right-name ( cinfo name k -- )
  drop nip dup right-name? if ?once exit then  drop
  s" a name in it has another hash than Lean gives it" outcome-invalid refuse-text ;

\ ---- The index and the view: the module after all that are there.
: main-data ( -- md ) judging made-module? @ if 2 else 0 then data# ;
: view-none ( -- ) 0 mp mp-sight !  0 mp mp-seen ! ;
: view-room ( -- ) true vw vw-fit slab-push ?room  0 vw vw-ranks slab-push ?room ;
: known-numbered ( md -- )
  judging made-name @ {: md name :}  name md mp-known  mp-modules 1- mj mj-number !
  mod# name vw vw-numbers number-put!  view-room ;
: module-added ( -- )
  judging made-module? @ if 0 data# 1 data# main-data outers! then
  main-data known-numbered ;
: ?one-each ( -- )   \ no name of it is another constant's
  vw vw-odd @ dup array-size 0= if drop exit then
  0 array-uget-borrowed mod# clash-text outcome-unsupported cl-refuse ;
: indexed ( -- )
  module-added  mj mj-names nmap-free  main-data ['] ?right-name md-each  view-none
  cl-ok? if mod# index-module then  mp-modules mp mp-indexed !
  cl-ok? if mod# module-agrees then  cl-ok? if mod# main-agrees then
  cl-ok? if ?one-each then ;
: viewed ( -- )
  view-emptied  true mod# ranked-new if exit then
  s" it imports a module that this build has not accepted" outcome-invalid refuse-text ;

\ ---- What the view does not have, no step may rest on.
: slot-home ( d -- number ) mj mj-homes slab-at @ ;
\ (A theorem of a module that is not reached may stand for its twin in one that is.)
: in-reach? ( d -- flag )
  dup mj mj-from @ < 0= if drop true exit then
  dup slot-home dup 0< if 2drop true exit then
  ranked? if drop true exit then
  ks-owner dup if info-name mp-found 0<> then ;
: slot-said ( d -- s ) lf-input-name lean-name dup s" " msg-new swap msg-name+ swap dec ;
: ?reached ( d -- )
  dup in-reach? cl-ok? 0= or if drop exit then
  slot-said s"  is of a module that this one does not import" msg+
  outcome-rejected cl-refuse ;
: slot-reached ( d -- ) dup ['] ?reached ks-deps  ['] ?reached ks-looked ;
: all-reached ( -- )
  ks-slots# mj mj-from @ ?do cl-ok? 0= ?leave i slot-reached loop ;

\ ---- The check: each constant a step, or its name's slot when an equal theorem has it.
: slot-finds ( name -- cinfo | 0 )
  dup mp-found dup 0= if nip exit then  swap ks-library-of ?dup if nip then ;
: twin-here? ( cinfo name -- flag ) ks-library-of dup if <> else nip then ;
\ (With the first's own proof it has the first's step; with another, one of its own.)
: twin-met ( name k -- )
  seconds-met# >r mod# second-met
  seconds-met# r> = if ks-slot-of slot-reached else drop then ;
: constant-checked ( cinfo name k -- )
  {: c n k :}  c n twin-here? if n k twin-met exit then
  n c left-out? ks-dump-for  cl-ok? if c must-be-written then ;
\ The first refusal, told once; then the closure goes on.
: first-refusal ( -- s )
  s" " msg-new  cl-culprit ?dup if msg-name+ s" : " msg+ then
  cl-reason ?dup if string-text msg+ exit then
  cl-outcome outcome-text msg+
  ks-code ?dup if swap s"  (" msg+ swap lf-diag-name msg+ s" )" msg+ then ;
: ?noted ( -- )
  cl-ok? if exit then
  mj mj-why @ 0= if first-refusal mj mj-why !  cl-outcome mj mj-outcome ! then
  kss-ready? if cl-again then ;
: proof-told ( name flag -- ) if drop else blame ?noted then ;
: fine? ( -- flag ) cl-ok? mj mj-why @ 0= and ;

\ ---- Nothing overlooked: each constant has its slot, in the state that it should have.
: judged? ( cinfo name -- flag )
  ks-slot-of dup 0< if 2drop false exit then
  swap left-out? if lf-env-relaxed 0<> else ks-accepted? then ;
: ?verdict ( cinfo name k -- )
  drop tuck judged? if drop exit then
  s" the constant " s"  has no verdict" said ;
: all-judged ( -- )
  lf-env-view ok? 0= if
    s" the kernel's slots cannot be read" outcome-invalid refuse-text exit then
  main-data ['] ?verdict md-each  lf-env-clear ;
: homes+ ( -- )
  ks-slots# mj mj-homes slab-count ?do mod# mj mj-homes slab-push ?room loop ;
: all-checked ( -- )
  seconds-begin  main-data ['] constant-checked md-each
  fine? if ['] proof-told seconds-judged then
  fine? if all-judged then  fine? if all-reached then ;

\ ---- Taken back: its slots serve nothing any more, and its names are free.
: slots-back ( -- )
  ks-slots# mj mj-from @ ?do 0 i owner-put loop
  ks ks-library-set @ ?dup if kss-set-free 0 ks ks-library-set ! then ;
: its-place? ( place -- flag ) place-module mod# = ;
: others-back ( name -- )
  dup places-of ?dup 0= if drop exit then
  begin dup scalar? 0= while dup hd its-place? while tl repeat then
  counted swap vw vw-others nmap! ;
: name-back ( name -- )
  dup others-back
  dup mp mp-places nmap-of dup if its-place? then
  if 0 box swap mp mp-places nmap! else drop then ;
: constant-back ( cinfo name k -- )
  drop tuck ks-library-of = if 0 box over ks ks-known nmap! then
  dup name-shaped? if name-back else drop then ;
: names-back ( -- ) [: main-data ['] constant-back md-each ;] cl-quietly ;
: view-back ( -- )
  false mod# fit !  vw vw-odd held-go  mk-empty-array vw vw-odd ! ;
lf-bridge set-current
: built-back ( -- ) mod# 0< if exit then  slots-back names-back view-back ;
lf-bridge-private set-current

\ ---- One module.
: read-in ( -- )
  all-parts-read  fine? if header-kept then  fine? if indexed then ;
: judge ( -- )
  read-in  fine? 0= if exit then  viewed  fine? if all-checked then ;
: judge-begun ( made -- )
  mj mj-made !  -1 mj mj-number !  ks-slots# mj mj-from !
  mj mj-why held-go  outcome-ok mj mj-outcome ! ;
lf-bridge set-current
: built-broken? ( -- flag ) ks-broken? ;
: built-why ( -- s ) mj mj-why @ ;
: built-looked ( made -- ) judge-begun read-in ;
: built-judged ( made -- outcome )
  judge-begun judge ?noted homes+
  mj mj-outcome @ dup ok? 0= if built-back then ;
: built-given ( -- flag ) mj mj-regions @ regions-kept-all ;
: built-free ( -- )
  mj mj-regions held-go  mj mj-datas held-go  mj mj-why held-go  mj mj-homes slab-free
  mj mj-names nmap-free
  mj /mj erase ;
' built-free context-teardown
\ (Lean's Quot and Eq are steps like any others, once the first module brings them.)
: built-begin ( -- outcome )
  built-free  0 ['] 2drop 0 mp-start  mp-closure mp-index-all  view-emptied
  ['] slot-finds ['] ks-library? 0 ks-over!  0 ks-enter
  dup ok? 0= if exit then  ks-own-base? 0= if drop outcome-invalid exit then
  0 mj mj-homes cells-zeroed  -1 mj mj-number !  homes+ ;
: built-seconds# ( -- n ) seconds-met# sp sp-new @ - ;
: built-relaxed# ( -- n )
  0 main-data [: ( n cinfo name k -- n' ) 2drop left-out? - ;] md-each ;
lf-bridge-private set-current
: own-proof? ( k -- flag )   \ constant k is a theorem met again, with a proof of its own
  false [: ( k flag second -- k flag' ) sd-at @ 2 pick = or ;] new-each nip ;
: each-one ( xt cinfo name k -- xt )
  {: xt c n k :}  c left-out? k own-proof? or 0= if n n ks-slot-of xt execute then  xt ;
: each-second ( xt second -- xt )
  {: xt s :}  s second-name s sd-own @ xt execute  xt ;
lf-bridge set-current
: built-each ( i*x xt -- j*x )
  main-data ['] each-one md-each  ['] each-second new-each  drop ;
bridge-close
base !
