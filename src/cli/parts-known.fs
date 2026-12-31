\ Module files that an earlier run walked and found good are not walked again (ADR 0039),
\ in an ordinary run of elab. On the trust boundary: nobody looks at the objects of a part
\ that this file believes. For kept-run.fs, which says when. THIS FILE ALONE may set
\ rt/region.fs's known-good! (tests/core/check_believing.py): every reading but the one
\ between parts-on and parts-off walks.
\
\ A part is believed when the kept file (bridge/kept-store.fs) has a row for it, by the
\ SHA-256 of its bytes and of those of the parts before it, all made in this run; when
\ these are the very ones that it is read over; and when the row is of the last 30 days.
\ One module in a hundred, by the clock, is walked all the same. Whenever a part with a
\ row is walked, the walk must find what the row says: else the list is wrong, and with it
\ perhaps every verdict that went by it.
\
\ Words (lf-bridge-private):
\   parts-on ( believe? sums -- )  after kept-fetch, before the modules are read. sums is
\       the record that bytes-used! fills (file-sums.fs). False: each part is walked, and
\       only noted
\   parts-off ( -- flag )  they are read. False: the list was wrong, and no verdict may
\       follow; parts-doubted ( -- s )  the file of which it was, a String, borrowed
\   parts-good ( -- good )  the parts found good in this run, and those believed with
\       their old day: what is to be kept
\   modules-believed ( -- n ), believed-from ( -- day )  how many modules have a part
\       that was not walked, and the oldest day on which one of their parts was
\   one-in! ( n -- )  one module in n is walked all the same (tests)
\
\ State: one context record, pn.

base @ decimal
require ../lib/dates.fs
require ../lib/file-sums.fs
require ../lib/process.fs
require ../lib/slab.fs
require ../lib/span-sha256.fs
require ../lib/u32.fs
require ../rt/region.fs
require ../bridge/kept-store.fs

bridge-open
lf-bridge-private set-current
begin-structure /pn
  /good +field pn-good
  field: pn-sums
  field: pn-believes        \ parts-on's flag
  \ The module being read:
  /slab +field pn-buffers   \ where each of its parts lies
  /slab +field pn-digests   \ and the SHA-256 of each
  field: pn-walk            \ true: it is walked, whatever the list says
  field: pn-counted         \ true: it was counted as believed
  \ The part being read:
  sha-digest-bytes +field pn-key
  field: pn-row             \ what the list says of it, not yet seen to be right; or 0
  field: pn-old             \ true: that is believed
  field: pn-file            \ its number in the sums
  field: pn-again           \ true: the next module is read anew
  field: pn-modules
  field: pn-doubted         \ a String, or 0
  field: pn-one-in
end-structure
/pn context-record: pn
: pn-free ( -- )
  pn pn-good good-free  pn pn-buffers slab-free  pn pn-digests slab-free
  pn pn-doubted held-go  pn /pn erase ;
' pn-free context-teardown
: one-in! ( n -- ) pn pn-one-in ! ;
: parts-good ( -- good ) pn pn-good ;
: parts-doubted ( -- s | 0 ) pn pn-doubted @ ;
: modules-believed ( -- n ) pn pn-modules @ ;
: believed-from ( -- day )
  today [: ( day row -- day' ) row-found min ;] parts-good good-each ;

\ ---- The module: its first part has none before it.
: one-in ( -- n ) pn pn-one-in @ ?dup 0= if 100 then ;
: picked? ( -- flag ) steady-us one-in mod 0= ;
: parts-none ( -- ) pn pn-buffers slab-clear  pn pn-digests slab-clear ;
: module-new ( -- )
  parts-none  false pn pn-counted !
  pn pn-again @ picked? or pn pn-walk !  false pn pn-again ! ;
: lies-there? ( flag k region -- flag' k' )
  region-buffer over pn pn-buffers slab-at @ = rot and swap 1+ ;
\ The parts before it are the ones that were hashed last, and lie where they lay.
: parts-follow? ( deps -- flag )
  dup array-size pn pn-buffers slab-count <> if drop false exit then
  true 0 rot ['] lies-there? array-each drop ;
: part-hashed ( buffer digest -- )
  sha-digest-bytes pn pn-digests slab-claim-one ?room swap move
  pn pn-buffers slab-push ?room ;
: key-made ( -- )
  pn pn-digests dup slab-base swap slab-used-bytes pn pn-key span-sha256 ;

\ ---- The part.
30 constant good-days
: fresh? ( day -- flag )   \ (a day to come, or none, is not)
  dup 0= if exit then  today swap - 0 good-days 1+ within ;
: fresh-row? ( row -- flag )
  row-found fresh?  pn pn-believes @ and  pn pn-walk @ 0= and ;
\ A row that no walk has borne out by now: the walk refused what the list called good.
: ?doubt ( -- )
  pn pn-row @ 0= if exit then  0 pn pn-row !  parts-doubted ?exit
  pn pn-file @ pn pn-sums @ sum-file msg-new pn pn-doubted ! ;
: row-asked ( -- a-addr n true | false )
  pn pn-key kept-part dup pn pn-row !  dup if dup fresh-row? else false then
  dup pn pn-old !  if kept-numbers true else drop false then ;
: part-begins ( -- )
  ?doubt  false pn pn-old !  pn pn-sums @ sums# 1- pn pn-file ! ;
\ region.fs's three. (No sum yet, or parts that are not this module's: the chain ends, and
\ no part after it has a row, nor gets one.)
: part-asked ( deps buffer -- a-addr n true | false )
  {: deps buffer :}  part-begins  deps array-size 0= if module-new then
  pn pn-sums @ sum-now dup 0<> deps parts-follow? and 0= if
    drop parts-none false exit then
  buffer swap part-hashed  key-made row-asked ;
: same-numbers? ( a-addr n -- flag )
  u32s pn pn-row @ kept-numbers u32s compare 0= ;
: day-of-part ( -- day ) pn pn-old @ if pn pn-row @ row-found else today then ;
\ (Any part counts, not only the first: a run that believed one is no final one.)
: ?counted ( -- )
  pn pn-old @ 0= pn pn-counted @ or ?exit
  1 pn pn-modules +!  true pn pn-counted ! ;
: part-kept ( a-addr n -- )
  day-of-part {: a n day :}
  day if pn pn-key day a n parts-good good-put then  ?counted  0 pn pn-row ! ;
: part-told ( deps buffer a-addr n -- )
  {: deps buffer a n :}
  pn pn-buffers slab-count deps array-size 1+ <> if exit then
  pn pn-row @ if a n same-numbers? 0= if ?doubt exit then then  a n part-kept ;
: parts-anew ( k -- )
  pn pn-sums @ sums-cut  0 pn pn-row !  true pn pn-again !
  pn pn-counted @ if -1 pn pn-modules +! then ;

: parts-on ( believe? sums -- )
  pn pn-sums !  pn pn-believes !
  1 cells pn pn-buffers units-anew  sha-digest-bytes pn pn-digests units-anew
  ['] part-asked ['] part-told ['] parts-anew known-good! ;
: parts-off ( -- flag )
  0 0 0 known-good!  ?doubt  parts-doubted 0= ;
bridge-close
base !
