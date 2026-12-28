\ The file that keeps kept.fs's rows between runs (ADR 0029 K11 to K16). On the trust
\ boundary: a row that it gives is believed. So a file that is not whole, sound and
\ written by this very LeanForth gives none, whatever is wrong with it; that is no
\ failure of a run. (Nobody is kept from writing such a file by hand: no check in it could
\ tell.)
\
\ A file of sections.fs, whose header field 0 is kept-format and which has three sections:
\   1  32 bytes: whose rows they are, the caller's SHA-256 over this LeanForth
\   2  for each module that has a row, 36 bytes: its key and how many rows follow for it
\   3  the rows, 32 bits each, the modules' one after the other
\ Numbers have their lowest byte first.
\
\ Words (lf-bridge):
\   kept-read ( path-addr path-u digest -- why-addr why-u )  after kept-keys: the file's
\       rows for the modules of this run, put; why none is, else an empty text; so also
\       when there is no such file. digest is this LeanForth's
\   kept-write ( path-addr path-u digest -- why-addr why-u )  the rows of this run's
\       modules, joined with those that the file has now, written beside it and put in its
\       place at once; its folder made if need be, for this user alone. Why it was not
\       done, or an empty text. Nothing that the file has now is believed in this run: a
\       Lean file's own code could have written it since kept-read. Rows of other modules stay until the file would pass
\       kept-most bytes. Of two runs that write at once the later one's file stays: at
\       worst rows of the other are lost
\   kept-most! ( u -- )  that limit, 64 MB at first
\ The texts returned stay as they are.
\
\ Example (cli/kept-run.fs):
\   s" k.bin" own-digest kept-read type  ... rows-taken
\   s" k.bin" own-digest kept-write type
\
\ State: one context record, ksf, and kept.fs's.

base @ decimal
require ../lib/bounds.fs
require ../lib/memo.fs
require ../lib/sections.fs
require ../lib/slab.fs
require ../lib/u32.fs
require ../rt/io.fs     \ io-process-get-pid
require ./kept.fs

bridge-open
lf-bridge-private set-current
1 constant kept-format
1 constant owner-kind   2 constant modules-kind   3 constant rows-kind
sha-digest-bytes 4 chars + constant /stored     \ a module in the file
begin-structure /ksf
  /slab +field st-owner     \ the three sections, as read
  /slab +field st-modules
  /slab +field st-rows
  /memo +field st-known     \ the first two cells of a module's key -> its number
  2 cells +field st-key
  /slab +field st-found     \ by module of this run: its first row in the file, and 1; 0
  /slab +field st-modules-out   /slab +field st-rows-out
  field: st-most            \ kept-most!'s, or 0
  /sections +field st-file
end-structure
/ksf context-record: ksf
: parts-each ( xt -- )   \ ( slab -- )
  {: xt :}  ksf st-owner xt execute  ksf st-modules xt execute  ksf st-rows xt execute ;
: stored-free ( -- ) ['] slab-free parts-each ;
: st-free ( -- )
  stored-free  ksf st-known memo-free  ksf st-found slab-free
  ksf st-modules-out slab-free  ksf st-rows-out slab-free  ksf /ksf erase ;
' st-free context-teardown
lf-bridge set-current
: kept-most! ( u -- ) ksf st-most ! ;
lf-bridge-private set-current
: kept-most ( -- u ) ksf st-most @ ?dup 0= if 64 20 lshift then ;

\ ---- What was read.
: stored# ( -- n ) ksf st-modules slab-count /stored / ;
: stored-key ( k -- c-addr ) /stored * ksf st-modules slab-at ;
: stored-rows# ( k -- n ) stored-key sha-digest-bytes chars + u32-le@ ;
: stored-row ( i -- row ) /row * ksf st-rows slab-at u32-le@ ;
\ xt ( i*x k from -- j*x ) on each module of the file, from the number of its first row.
: stored-each ( i*x xt -- j*x )
  0 stored# 0 ?do {: xt from :}  i from xt execute  xt  from i stored-rows# + loop 2drop ;

\ ---- This run's modules by their keys.
: key-cells ( c-addr -- x1 x2 ) ksf st-key 2 cells move  ksf st-key 2@ ;
: key-known ( m -- )
  dup kept-key ?dup if key-cells ksf st-known memo! ?room else drop then ;
: keys-known ( -- )
  ksf st-known memo-free  2 1 ksf st-known memo-init ?room
  mp-modules 0 ?do i key-known loop ;
: same-key? ( digest1 digest2 -- flag )
  sha-digest-bytes tuck compare 0= ;
\ The module of this run whose key the file's k-th has, or -1.
: stored-module ( k -- m | -1 )
  stored-key dup key-cells ksf st-known memo@ 0= if drop -1 exit then
  tuck kept-key same-key? 0= if drop -1 then ;

\ ---- Sound: as many rows as the modules say, each a row or none, and for a module of
\ this run as many as it has constants.
: module-sound ( flag total k from -- flag' total' )
  drop {: flag total k :}  k stored-module {: m :}
  k stored-rows# m 0< if true else dup m module-rows# = then flag and
  swap total + ;
: row-sound? ( i -- flag ) stored-row dup 0= swap row-good? or ;
: whole-rows? ( -- flag )
  ksf st-rows slab-count /row / {: n :}
  true 0 ['] module-sound stored-each  n = and
  dup if drop n ['] row-sound? all? then ;

\ ---- Reading.
: section-room ( length slab -- outcome )
  {: slab :} slab slab-free  1 dup slab-limit-max slab slab-init ?dup if nip exit then
  slab slab-zeroed ;
: section-taken ( i kind unit slab -- flag )
  {: i kind unit slab :}  i ksf st-file sections-info {: k u n length :}
  k kind = u unit = and 0= if false exit then
  length slab section-room ok? 0= if false exit then
  slab slab-data i ksf st-file sections-read ok? ;
: sections-taken ( -- flag )
  ksf st-file sections-count 3 = if
    0 owner-kind sha-digest-bytes ksf st-owner section-taken
    1 modules-kind /stored ksf st-modules section-taken and
    2 rows-kind /row ksf st-rows section-taken and else false then ;
: owned-by? ( digest -- flag )
  ksf st-owner slab-count sha-digest-bytes = if 0 ksf st-owner slab-at same-key?
  else drop false then ;
: of-format? ( -- flag )
  0 ksf st-file sections-field@ dup if drop kept-format = then ;
: damaged ( -- c-addr u ) s" its file is damaged" ;
: other-format ( -- c-addr u ) s" its file is of another format" ;
\ The file open: why its rows cannot be used, or an empty text.
: sections-used ( digest -- c-addr u )
  of-format? 0= if drop other-format exit then
  sections-taken 0= if drop damaged exit then
  owned-by? 0= if s" another LeanForth, or other seeds, wrote its file" exit then
  whole-rows? if s" " else damaged then ;
: file-read ( path-addr path-u digest -- c-addr u )
  stored-free  {: digest :}  2dup file-status nip if 2drop s" " exit then
  ksf st-file sections-init  ksf st-file sections-open dup ok? 0= if
    outcome-unsupported = if other-format else damaged then exit then  drop
  digest sections-used  ksf st-file sections-close drop ;
\ Its rows put where this run has none.
: row-joined ( i row m -- )
  {: i row m :}  i m kept-row@ 0= row 0<> and if i m row row-put drop then ;
: module-joined ( k from -- )
  swap stored-module {: from m :}  m 0< if exit then
  m module-rows# 0 ?do i from i + stored-row m row-joined loop ;
: rows-joined ( path-addr path-u digest -- c-addr u )
  keys-known  file-read dup 0= if ['] module-joined stored-each then ;
lf-bridge set-current
: kept-read ( path-addr path-u digest -- why-addr why-u ) rows-joined stored-free ;

\ ---- Writing.
lf-bridge-private set-current
: store+ ( c-addr u slab -- ) slab-append ?room ;
: number-out ( u slab -- )
  swap ksf st-key u32-le!  ksf st-key 4 chars rot store+ ;
: found-at ( m -- a-addr ) ksf st-found slab-at ;
: module-found ( k from -- )
  1+ swap stored-module dup 0< if 2drop else found-at ! then ;
: modules-found ( -- )
  mp-modules ksf st-found cells-zeroed  ['] module-found stored-each ;
\ This run's row, or else the file's.
: joined-row ( k m -- row )
  2dup kept-row@ ?dup if nip nip exit then
  found-at @ ?dup if 1- + stored-row else drop 0 then ;
: any-row? ( m -- flag )
  false over module-rows# 0 ?do over i swap joined-row 0<> or loop nip ;
: module-out ( m -- )
  {: m :}  m any-row? 0= if exit then
  m kept-key sha-digest-bytes ksf st-modules-out store+
  m module-rows# ksf st-modules-out number-out
  m module-rows# 0 ?do i m joined-row ksf st-rows-out number-out loop ;
\ One of the file's that this run has not, while there is room.
: room-for? ( u -- flag )
  ksf st-modules-out slab-count + ksf st-rows-out slab-count + kept-most u> 0= ;
: entry-out ( k from size -- )
  {: k from size :}  k stored-key /stored ksf st-modules-out store+
  from /row * ksf st-rows slab-at size ksf st-rows-out store+ ;
: other-out ( k from -- )
  over stored-module 0< 0= if 2drop exit then
  over stored-rows# /row * dup /stored + room-for? over 0<> and
  if entry-out else 2drop drop then ;
: all-out ( -- )
  1 ksf st-modules-out units-anew  1 ksf st-rows-out units-anew
  modules-found  mp-modules 0 ?do i module-out loop  ['] other-out stored-each ;
: section+ ( addr u unit kind -- outcome )
  {: a u unit kind :}  a unit u unit / kind ksf st-file sections-add ;
: file-filled ( digest -- outcome )
  ksf st-file sections-init  kept-format 0 ksf st-file sections-field!
  swap sha-digest-bytes dup owner-kind section+  outcome-and
  ksf st-modules-out slab-data /stored modules-kind section+  outcome-and
  ksf st-rows-out slab-data /row rows-kind section+  outcome-and ;
\ Written under a name with this process's number and then renamed. (sections.fs renames
\ too, but its own name for the unfinished file is one for all processes.)
: unfinished-name ( c-addr u -- s ) msg-new s" ." msg+ io-process-get-pid msg-u+ ;
: renamed ( from-addr from-u path-addr path-u -- outcome )
  2over 2swap rename-file if delete-file drop outcome-invalid
  else 2drop outcome-ok then ;
: file-written ( path-addr path-u -- outcome )
  2dup unfinished-name {: s :}  s string-text ksf st-file sections-write dup ok?
  if drop s string-text 2swap renamed else nip nip then  s dec ;
\ The folders on the way, each that is not there yet, for the user alone (octal 700).
\ (Never by Gforth's mkdir-parents: it deletes a file that is where a folder should be.
\ Here that file stays, and the writing fails.)
: make-folder ( c-addr u -- )   \ (Gforth 1.0's; else none is made)
  [defined] =mkdir [if] 448 =mkdir drop [else] 2drop [then] ;
: folder-made ( path-addr path-u -- )
  [char] / before-last-char  dup if 2dup recurse make-folder else 2drop then ;
: put-out ( path-addr path-u digest -- outcome )
  {: digest :}  2dup folder-made  digest file-filled dup ok?
  if drop file-written else nip nip then ;
lf-bridge set-current
: kept-write ( path-addr path-u digest -- why-addr why-u )
  {: digest :}  keys-known  2dup digest file-read 2drop  all-out
  ksf st-rows-out slab-count 0= if 2drop outcome-ok else digest put-out then
  st-free  ok? if s" " else s" its file could not be written" then ;
bridge-close
base !
