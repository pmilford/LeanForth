\ The file that keeps kept.fs's rows between runs (ADR 0029 K11 to K16). On the trust
\ boundary: a row that it gives is believed. So a file that is not whole, sound and
\ written by this very LeanForth gives none, whatever is wrong with it; that is no
\ failure of a run. (Nobody is kept from writing such a file by hand: no check in it could
\ tell.)
\
\ A file of sections.fs, whose header field 0 is kept-format, field 1 kept-mark, by which
\ even a damaged one is known, and which has five sections:
\   1  32 bytes: whose rows they are, the caller's SHA-256 over this LeanForth
\   2  for each module that has a row, 36 bytes: its key and how many rows follow for it
\   3  the rows, 32 bits each, the modules' one after the other
\   4  the parts of module files found good (good-parts.fs), 40 bytes each: a key, a day,
\      how many numbers
\   5  these numbers, 32 bits each
\ Numbers have their lowest byte first.
\
\ Words (lf-bridge):
\   kept-read ( path-addr path-u digest -- why-addr why-u )  after kept-keys: the file's
\       rows for the modules of this run, put; why none is, else an empty text; so also
\       when there is no such file. digest is this LeanForth's. None is read from a file
\       that is another user's or that others can write
\   kept-fetch ( path-addr path-u digest -- ), kept-taken ( -- why-addr why-u )  the same
\       in two steps: the file read into memory, as it is now, before kept-keys and before
\       any code of a Lean file runs; and its rows put, after kept-keys. Nothing looks at
\       the file in between or in the second. kept-dropped ( -- ) in place of the second:
\       what was read is not wanted
\   kept-place? ( path-addr path-u -- flag )  nothing is there, or an empty file, or one
\       of these files, damaged or not; false: something else, which kept-write lets be
\   kept-store? ( path-addr path-u -- flag )  such a file is there, not empty, by this
\       name or a link
\   kept-part ( key -- row | 0 ), kept-numbers ( row -- a-addr n )  between kept-fetch and
\       kept-taken: what that file says of a part (good-parts.fs), while it can be used
\   kept-write ( path-addr path-u digest good -- why-addr why-u )  the rows of this run's
\       modules and its good parts, a table or 0, joined with those that the file has now,
\       written beside it and put in its
\       place at once; file and folder made for this user alone. Why it was not done, or
\       an empty text. Nothing that the file has now is believed in this run: a Lean
\       file's own code could have written it since kept-read. Rows of other modules stay
\       until the file would pass kept-most bytes: of these the proofs' before the parts'.
\       Of two runs that write at once the
\       later one's file stays: at worst rows of the other are lost
\   kept-most! ( u -- )  that limit, 64 MB at first
\ The texts returned stay as they are. Neither throws, but for the user's Ctrl-C: a lack
\ of memory is one more reason.
\
\ Example (cli/kept-run.fs):
\   s" k.bin" own-digest kept-read type  ... rows-taken
\   s" k.bin" own-digest good-ones kept-write type
\
\ State: one context record, ksf, and kept.fs's.

base @ decimal
require ../lib/bounds.fs
require ../lib/memo.fs
require ../lib/folders.fs
require ../lib/partial.fs
require ../lib/process.fs   \ name-stat
require ../lib/sections.fs
require ../lib/slab.fs
require ../lib/u32.fs
require ./good-parts.fs
require ./kept.fs

bridge-open
lf-bridge-private set-current
4 constant kept-format       \ (2: a row could say too few axioms; 3: no good parts)
1414546763 constant kept-mark                 \ the letters KEPT
1 constant owner-kind   2 constant modules-kind   3 constant rows-kind
4 constant parts-kind   5 constant numbers-kind
sha-digest-bytes 4 chars + constant /stored     \ a module in the file
begin-structure /ksf
  /slab +field st-owner     \ the three sections, as read
  /slab +field st-modules
  /slab +field st-rows
  /good +field st-good
  /memo +field st-known     \ the first two cells of a module's key -> its number
  2 cells +field st-key
  /slab +field st-found     \ by module of this run: its first row in the file, and 1; 0
  /slab +field st-modules-out   /slab +field st-rows-out
  /good +field st-good-out
  field: st-mine            \ this run's good parts, or 0
  field: st-most            \ kept-most!'s, or 0
  field: st-short           \ true: there was no memory to read the file
  2 cells +field st-why     \ why what kept-fetch read cannot be used, or an empty text
  /sections +field st-file
end-structure
/ksf context-record: ksf
: parts-each ( xt -- )   \ ( slab -- )
  {: xt :}  ksf st-owner xt execute  ksf st-modules xt execute  ksf st-rows xt execute ;
: stored-free ( -- ) ['] slab-free parts-each  ksf st-good good-free ;
: st-free ( -- )
  ksf st-file sections-close drop  stored-free
  ksf st-known memo-free  ksf st-found slab-free
  ksf st-modules-out slab-free  ksf st-rows-out slab-free
  ksf st-good-out good-free  ksf /ksf erase ;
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
: key-known ( m -- )
  dup kept-key ?dup if digest-cells ksf st-known memo! ?room else drop then ;
: keys-known ( -- )
  ksf st-known memo-free  2 1 ksf st-known memo-init ?room
  mp-modules 0 ?do i key-known loop ;
: same-key? ( digest1 digest2 -- flag )
  sha-digest-bytes tuck compare 0= ;
\ The module of this run whose key the file's k-th has, or -1.
: stored-module ( k -- m | -1 )
  stored-key dup digest-cells ksf st-known memo@ 0= if drop -1 exit then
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

\ ---- What is in the file's place.
18 constant others-write      \ octal 022: the group, and everybody
: mine-alone? ( a-addr -- flag )
  dup stat-owner process-user =  swap stat-mode others-write and 0= and ;
32 constant head-most
: head-ours? ( c-addr u -- flag )   \ the first bytes of such a file; or none
  dup 0= if 2drop true exit then  head-most < if drop false exit then
  dup 8 s" SECTFILE" compare 0=  swap 28 + u32-le@ kept-mark = and ;
\ (What cannot be read counts as one byte: no such file.)
: begins-ours? ( path-addr path-u -- flag )
  r/o bin open-file if drop false exit then {: fid | head[ head-most ] :}
  head[ dup head-most fid read-file 0<> -  fid close-file drop  head-ours? ;
lf-bridge set-current
: kept-place? ( path-addr path-u -- flag )
  ['] begins-ours? -rot may-place? ;
: kept-store? ( path-addr path-u -- flag )
  {: a u | st[ /stat ] :}  a u st[ true name-stat if false exit then
  st[ stat-mode stat-plain?  st[ stat-size 0<>  and if a u begins-ours? else false then ;
lf-bridge-private set-current

\ ---- Reading.
: section-room ( n unit slab -- outcome )
  {: slab :} slab slab-free  slab slab-open ?dup if nip exit then
  slab slab-zeroed ;
\ The bytes of the i-th section, which must be of that kind and unit size; or -1.
: section-length ( i kind unit -- length | -1 )
  {: kind unit :}  ksf st-file sections-info {: k u n length :}
  k kind = u unit = and if length else -1 then ;
\ Read into a slab of n units.
: section-got ( i n unit slab -- flag )
  {: slab :}  slab section-room ok? 0= if drop true ksf st-short ! false exit then
  slab slab-base slab slab-used-bytes rot ksf st-file sections-read ok? ;
\ ... of bytes; of the section's own units.
: section-taken ( i kind unit slab -- flag )
  {: i kind unit slab :}  i kind unit section-length
  dup 0< if drop false exit then  i swap 1 slab section-got ;
: records-taken ( i kind unit slab -- flag )
  {: i kind unit slab :}  i kind unit section-length
  dup 0< if drop false exit then  i swap unit / unit slab section-got ;
: proofs-taken ( -- flag )
  0 owner-kind sha-digest-bytes ksf st-owner section-taken
  1 modules-kind /stored ksf st-modules section-taken and
  2 rows-kind /row ksf st-rows section-taken and ;
: parts-taken ( -- flag )
  3 parts-kind /good-row ksf st-good good-rows records-taken
  4 numbers-kind 4 ksf st-good good-cells records-taken and ;
: sections-taken ( -- flag )
  ksf st-file sections-count 5 = if proofs-taken parts-taken and else false then ;
: owned-by? ( digest -- flag )
  ksf st-owner slab-count sha-digest-bytes = if 0 ksf st-owner slab-at same-key?
  else drop false then ;
: of-format? ( -- flag )
  0 ksf st-file sections-field@ dup if drop kept-format = then ;
: damaged ( -- c-addr u ) s" its file is damaged" ;
: untaken ( -- c-addr u )
  ksf st-short @ if s" there is no memory to read its file" else damaged then ;
: other-format ( -- c-addr u ) s" its file is of another format" ;
\ The file open: why its sections cannot be used, or an empty text.
: sections-used ( digest -- c-addr u )
  of-format? 0= if drop other-format exit then
  sections-taken 0= if drop untaken exit then
  ksf st-good good-taken 0= if drop damaged exit then
  owned-by? if s" " else s" another LeanForth, or other seeds, wrote its file" then ;
: others'-file ( -- c-addr u ) s" its file is another user's, or others can write it" ;
\ True: a file to read; else why not, or an empty text when nothing is there.
: may-read ( path-addr path-u -- true | c-addr u false )
  {: | st[ /stat ] :}  st[ true name-stat if s" " false exit then
  st[ stat-mode stat-plain? 0= if damaged false exit then
  st[ mine-alone? dup 0= if others'-file rot then ;
: rows-of-file ( path-addr path-u digest -- c-addr u )
  {: digest :}  ksf st-file sections-init  ksf st-file sections-open dup ok? 0= if
    outcome-unsupported = if other-format else damaged then exit then  drop
  digest sections-used  ksf st-file sections-close drop ;
: file-held ( path-addr path-u digest -- c-addr u )
  stored-free  false ksf st-short !
  {: a u digest :}  a u may-read if a u digest rows-of-file then ;
\ ... and, by this run's keys, whether what is held is sound.
: held-sound ( c-addr u -- c-addr' u' )
  dup if exit then  whole-rows? 0= if 2drop damaged then ;
\ (What cannot be used is let go: a writer would join it to this run's rows, as this
\ LeanForth's own.)
: file-read ( path-addr path-u digest -- c-addr u )
  file-held held-sound  dup if stored-free then ;
\ Its rows put where this run has none.
: row-joined ( i row m -- )
  {: i row m :}  i m kept-row@ 0= row 0<> and if i m row row-put drop then ;
: module-joined ( k from -- )
  swap stored-module {: from m :}  m 0< if exit then
  m module-rows# 0 ?do i from i + stored-row m row-joined loop ;
: st-left ( -- ) ksf st-file sections-close drop  stored-free ;
: unreadable-file ( -- c-addr u ) s" its file could not be read" ;
: rows-joined ( -- c-addr u )
  keys-known  ksf st-why 2@ held-sound dup 0= if ['] module-joined stored-each then ;
lf-bridge set-current
: kept-fetch ( path-addr path-u digest -- )
  ['] file-held catches? if 2drop drop unreadable-file then  ksf st-why 2! ;
: kept-part ( key -- row | 0 )
  ksf st-why 2@ nip if drop 0 else ksf st-good good-row then ;
: kept-numbers ( row -- a-addr n ) ksf st-good row-numbers ;
: kept-taken ( -- why-addr why-u )
  ['] rows-joined catches? if unreadable-file then  st-left ;
: kept-dropped ( -- ) st-left ;
: kept-read ( path-addr path-u digest -- why-addr why-u ) kept-fetch kept-taken ;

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
: good-bytes ( good -- u )
  dup good# /good-row *  swap good-numbers# 4 * + ;
: room-for? ( u -- flag )
  ksf st-modules-out slab-count + ksf st-rows-out slab-count +
  ksf st-good-out good-bytes + kept-most u> 0= ;
: entry-out ( k from size -- )
  {: k from size :}  k stored-key /stored ksf st-modules-out store+
  from /row * ksf st-rows slab-at size ksf st-rows-out store+ ;
: other-out ( k from -- )
  over stored-module 0< 0= if 2drop exit then
  over stored-rows# /row * dup /stored + room-for? over 0<> and
  if entry-out else 2drop drop then ;
\ This run's good parts; and the file's others, while there is room.
: part-out ( row good -- )
  {: row good :}  row good-key  row row-found  row good row-numbers
  ksf st-good-out good-put ;
: my-part-out ( row -- ) ksf st-mine @ part-out ;
: my-parts-out ( -- )
  ksf st-good-out good-free  ksf st-good-out good-open
  ksf st-mine @ ?dup if ['] my-part-out swap good-each then ;
: other-part-out ( row -- )
  dup good-key ksf st-good-out good-row if drop exit then
  dup ksf st-good row-numbers nip 4 * /good-row + room-for?
  if ksf st-good part-out else drop then ;
: all-out ( -- )
  1 ksf st-modules-out units-anew  1 ksf st-rows-out units-anew
  my-parts-out
  modules-found  mp-modules 0 ?do i module-out loop  ['] other-out stored-each
  ['] other-part-out ksf st-good good-each ;
: section+ ( addr u unit kind -- outcome )
  {: a u unit kind :}  a unit u unit / kind ksf st-file sections-add ;
: head-filled ( -- outcome )
  ksf st-file sections-init  kept-format 0 ksf st-file sections-field!
  kept-mark 1 ksf st-file sections-field! outcome-and ;
: good-filled ( -- outcome )
  ksf st-good-out good-rows slab-data /good-row * /good-row parts-kind section+
  ksf st-good-out good-cells slab-data 4 * 4 numbers-kind section+  outcome-and ;
: file-filled ( digest -- outcome )
  head-filled  swap sha-digest-bytes dup owner-kind section+  outcome-and
  ksf st-modules-out slab-data /stored modules-kind section+  outcome-and
  ksf st-rows-out slab-data /row rows-kind section+  outcome-and
  good-filled outcome-and ;
: nothing-out? ( -- flag ) ksf st-rows-out slab-count ksf st-good-out good# or 0= ;
: put-out ( path-addr path-u digest -- outcome )
  {: digest :}  2dup folders-made if 2drop outcome-invalid exit then
  digest file-filled dup ok? 0= if nip nip exit then  drop
  ['] begins-ours? -rot ksf st-file sections-write-if ;
\ File and folders for this user alone, else no later run would believe the file.
63 constant mine-only         \ octal 077: no rights for the group and for others
: put-mine ( path-addr path-u digest -- outcome )
  mine-only file-rights! >r  ['] put-out catch  r> file-rights! drop  throw ;
: joined-out ( path-addr path-u digest -- outcome )
  {: digest :}  keys-known  2dup digest file-read 2drop
  ksf st-short @ if 2drop outcome-exhausted exit then  all-out
  nothing-out? if 2drop outcome-ok else digest put-mine then ;
: write-why ( path-addr path-u digest -- why-addr why-u )
  ['] joined-out catches? if 2drop drop outcome-full then
  st-free  ok? if s" " else s" its file could not be written" then ;
lf-bridge set-current
: kept-write ( path-addr path-u digest good -- why-addr why-u )
  ksf st-mine !
  2 pick 2 pick kept-place? if write-why
  else 2drop drop s" there is another file in its place" then ;
bridge-close
base !
