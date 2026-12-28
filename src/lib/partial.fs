\ A file written whole or not at all: its bytes go to a new file beside it, NAME.partial
\ (or NAME.N.partial), which is flushed and closed and only then renamed over NAME, so
\ that an old NAME survives every failure and nobody ever opens half a file by its name.
\ The one way in which LeanForth writes a file that may stand in the place of another: no
\ file that is not its own is written over, written through a link, renamed or deleted. A
\ standalone library for a Forth-2012 system with the File word sets; no Lean knowledge.
\ Untrusted.
\
\ Interface: on a record of /partial address units that the caller makes (all zero, or
\ partial-init ( pt -- )); each ior is the system's, 0 when all went well:
\   partial-suffix ( -- c-addr u )            what NAME.partial adds to NAME
\   partial-run! ( n pt -- )                  from now on, for every name that the record
\       gets, NAME.N.partial is meant where NAME.partial stands here, and only that: a
\       partial that another process adopts needs such a number; 0: no number again
\   partial-open ( c-addr u pt -- ior )       NAME.partial made and open, a new file. When
\       anything has that name already, a link too, it stays: the file is NAME.1.partial
\       then, and so on to 99, so two runs that write one NAME do not mix their bytes; or
\       with a run's number the ior says so. Not 0: nothing is open and the record holds
\       nothing
\   partial-named ( c-addr u pt -- ior )      the first half of partial-open: the record
\       holds the name NAME.partial, no file yet (not 0: no memory for the name)
\   partial-made ( pt -- ior )                its second half: the file made and open
\   partial-write ( c-addr u pt -- ior )      more bytes at its end
\   partial-close ( pt -- ior )               flushed and closed; its bytes can be no less
\       than written once this gave 0
\   partial-place ( pt -- ior )               renamed over NAME, whatever has the name,
\       the record empty again (not 0: NAME is as it was, and the partial is deleted)
\   partial-place-if ( xt pt -- ior )         the same, but only when nothing has the name
\       NAME or a plain file which xt ( c-addr u -- flag ), given NAME, says may go; never
\       over a link. The ior is that of a file that exists when it may not
\   may-place? ( xt c-addr u -- flag )        that question alone, for a caller that asks
\       before its work, and that asks again by partial-place-if
\   may-write? ( xt c-addr u -- flag )        for a text that LeanForth only writes:
\       as may-place?, and also yes for a stream; stream? ( c-addr u -- flag )  whether
\       it is one: a name that leads, through links too, to a device of characters
\       (/dev/null, a terminal) or a pipe. Nothing can be lost there, so it is written to
\       as it is
\   text-written ( c-addr u xt name-addr name-u -- ior )   such a text, u bytes at
\       c-addr, whole: into the stream, or as a partial placed if xt lets it. A pipe is
\       waited for until somebody reads it
\   rename-new ( c-addr u c-addr2 u2 -- ior ) a file renamed, never over anything
\   partial-drop ( pt -- )                    closed if open, deleted by its name, the
\       record empty; nothing for an empty record
\   partial-name partial-final ( pt -- c-addr u )   NAME.partial and NAME, until the
\       record is empty
\   partial-filled ( c-addr u name-addr name-u pt -- ior )   opened, u bytes of memory
\       written, closed: ready to be placed (not 0: no partial is left)
\   partial-leave ( pt -- )                   a closed one left for another process to
\       adopt: the record is empty again, the file stays
\   partial-adopt ( c-addr u pt -- n ior )    NAME.partial that another process closed,
\       of n bytes, now this record's, to be placed or dropped (not 0: there is none, or
\       it cannot be read, which only the ior tells: the record is empty)
\
\ A caller of several files that belong together closes all their partials first (a full
\ disk shows then) and places them after that. A caller that can THROW between open and
\ place drops the partial itself. "Flushed" is Forth's FLUSH-FILE: the system has the
\ bytes; that they are on the disk when the power fails is not asked.
\
\ What remains: partial-place-if asks xt directly before the rename. A file that is put
\ under NAME in the moment between the two, in place of the one that xt saw, is lost;
\ where nothing had the name there is no such moment, as the system then renames only if
\ that is still so. A partial is made by one call that makes a new file or none, and then
\ opened by its name: who can rename files in that folder could put a link there between
\ the two. On a host without these calls (Gforth 0.7.3), and for the rename on a file
\ system without them, it is asked first whether the name is taken, and a link that leads
\ nowhere counts as none.
\
\ Example:
\   create pt /partial allot  pt partial-init
\   s" hello" s" greeting.txt" pt partial-filled .  pt partial-place .
\   s" old" s" no-such-folder/x" pt partial-filled 0<> .   \ refused, nothing left
\   \ prints: 0 0 -1
\
\ State: none of its own. A record owns its name's block and its open file until placed or
\ dropped; separate records are independent, also two for one NAME. Requires
\ portability.fs, module.fs, bounds.fs, decimal.fs and process.fs.

base @ decimal
require ./portability.fs
require ./module.fs
require ./bounds.fs
require ./decimal.fs
require ./process.fs

lf-lib-private module-open
lf-lib set-current
begin-structure /partial
lf-lib-private set-current
  field: pt-fid        \ the open file, or 0
  field: pt-block      \ NAME.partial in a block of its own, or 0
  field: pt-length     \ NAME's length
  field: pt-used       \ and NAME.partial's
  field: pt-run        \ N, as the caller gave it, or 0
end-structure
29 constant pt-more    \ a point, 20 digits and the suffix
lf-lib set-current
: partial-suffix ( -- c-addr u ) s" .partial" ;
: partial-init ( pt -- ) /partial erase ;
: partial-final ( pt -- c-addr u ) dup pt-block @ swap pt-length @ ;
: partial-name ( pt -- c-addr u ) dup pt-block @ swap pt-used @ ;
: partial-run! ( n pt -- ) pt-run ! ;
lf-lib-private set-current
: pt-emptied ( pt -- ) dup pt-run @ over partial-init swap partial-run! ;
: pt-forget ( pt -- ) dup pt-block @ ?dup if free drop then pt-emptied ;
: pt-put ( c-addr u pt -- )   \ a piece of NAME.partial, after the last
  {: a u pt :}  a pt partial-name + u move  u pt pt-used +! ;
: pt-number ( n pt -- )
  over 0= if 2drop exit then  s" ." 2 pick pt-put  >r n>decimal r> pt-put ;
: pt-numbered ( n pt -- )   \ NAME.n.partial from now on, or NAME.partial
  {: n pt :}  pt pt-length @ pt pt-used !  n pt pt-number  partial-suffix pt pt-put ;
\ The name kept, and the run and the suffix after it.
: pt-name! ( c-addr u pt -- ior )
  {: a u pt :}  u pt-more + allocate dup if nip exit then drop pt pt-block !
  a u pt pt-put  u pt pt-length !  pt pt-run @ pt pt-numbered  0 ;
: pt-shut ( pt -- ior ) pt-fid cell-take ?dup if close-file else 0 then ;
errno-no-room errno>ior constant ior-no-room   \ no memory for a copy of the name
\ The answer of a host without the calls is asked for with the File words.
: named-there ( c-addr u -- errno | 0 ) file-status nip if 0 else errno-there then ;
: pt-claimed ( pt -- errno | 0 )
  dup partial-name name-claimed dup errno-no-call =
  if drop partial-name named-there else nip then ;
99 constant pt-tries
\ The next names, while the one before is taken.
: pt-others ( pt -- errno | 0 )
  {: pt :}  pt-tries 1+ 1 do
    i pt pt-numbered  pt pt-claimed  dup errno-there <> if unloop exit then  drop
  loop errno-there ;
: pt-free ( pt -- errno | 0 )
  {: pt :}  pt pt-claimed
  dup errno-there = pt pt-run @ 0= and if drop pt pt-others then ;
lf-lib set-current
: partial-named ( c-addr u pt -- ior ) dup pt-emptied pt-name! ;
: partial-drop ( pt -- )
  dup pt-block @ 0= if drop exit then
  dup pt-shut drop  dup partial-name delete-file drop  pt-forget ;
: partial-made ( pt -- ior )
  dup pt-free ?dup if errno>ior swap pt-forget exit then
  dup partial-name w/o bin create-file ?dup if nip swap partial-drop exit then
  swap pt-fid ! 0 ;
: partial-open ( c-addr u pt -- ior )
  {: pt :}  pt partial-named ?dup if exit then  pt partial-made ;
: partial-write ( c-addr u pt -- ior ) pt-fid @ write-file ;
: partial-close ( pt -- ior ) dup pt-fid @ flush-file swap pt-shut first-nonzero ;
: partial-place ( pt -- ior )
  dup partial-name 2 pick partial-final rename-file
  dup if swap partial-drop else swap pt-forget then ;
lf-lib-private set-current
20 constant errno-no-folder   \ a part of the way there is a file
: nothing-there? ( errno -- flag ) dup errno-none = swap errno-no-folder = or ;
\ The File words' answer, on a host that makes no system call.
: may-place-asked? ( xt c-addr u -- flag )
  {: xt a u :}  a u named-there if a u xt execute else true then ;
: may-place-over? ( xt c-addr u a-addr -- flag )   \ the file of that /stat
  {: xt a u st :}  st stat-mode stat-plain? if a u xt execute else false then ;
lf-lib set-current
: may-place? ( xt c-addr u -- flag )
  {: xt a u | st[ /stat ] :}  a u st[ false name-stat
  case 0 of xt a u st[ may-place-over? endof
    errno-no-call of xt a u may-place-asked? endof  nothing-there? dup endcase ;
lf-lib-private set-current
errno-there errno>ior constant ior-there
: never ( c-addr u -- false ) 2drop false ;
: rename-asked ( c-addr u c-addr2 u2 -- ior )
  {: a u b v :}  ['] never b v may-place? if a u b v rename-file else ior-there then ;
\ (errno-invalid: this file system has no such rename.)
: cannot-so? ( errno -- flag ) dup errno-no-call = swap errno-invalid = or ;
lf-lib set-current
: rename-new ( c-addr u c-addr2 u2 -- ior )
  {: a u b v :}  a u b v name-placed
  dup cannot-so? if drop a u b v rename-asked exit then  dup if errno>ior then ;
lf-lib-private set-current
: place-asked ( xt pt -- ior )   \ something has the name NAME
  {: xt pt :}  xt pt partial-final may-place?
  if pt partial-place else pt partial-drop ior-there then ;
lf-lib set-current
: partial-place-if ( xt pt -- ior )
  {: xt pt :}  pt partial-name pt partial-final rename-new
  dup 0= if pt pt-forget exit then
  dup ior-there = if drop xt pt place-asked else pt partial-drop then ;
: partial-filled ( c-addr u name-addr name-u pt -- ior )
  {: pt :}  pt partial-open ?dup if nip nip exit then
  pt partial-write  pt partial-close first-nonzero  dup if pt partial-drop then ;
: stream? ( c-addr u -- flag )
  {: a u | st[ /stat ] :}
  a u st[ true name-stat if false else st[ stat-mode stat-stream? then ;
: may-write? ( xt c-addr u -- flag )
  2dup stream? if 2drop drop true else may-place? then ;
lf-lib-private set-current
\ (Asked of the open file: a plain one that took the name since `stream?` loses
\ nothing. Opening alone changes no file.)
: open-stream? ( fid -- flag )
  {: fid | st[ /stat ] :}
  fid st[ fid-stat if false else st[ stat-mode stat-stream? then ;
: stream-written ( c-addr u name-addr name-u -- ior )
  w/o open-file ?dup if nip nip nip exit then {: fid :}
  fid open-stream? if fid write-file else 2drop ior-there then
  fid close-file first-nonzero ;
lf-lib set-current
: text-written ( c-addr u xt name-addr name-u -- ior )
  {: a u xt n m | pt[ /partial ] :}  n m stream? if a u n m stream-written exit then
  pt[ partial-init  a u n m pt[ partial-filled
  ?dup 0= if xt pt[ partial-place-if then ;
lf-lib-private set-current
\ (Read from, as a folder can be opened too.)
: file-bytes# ( c-addr u -- n ior )
  r/o bin open-file ?dup if nip 0 swap exit then {: fid :}
  fid file-size 2drop  pad 1 fid read-file nip  fid close-file drop ;
lf-lib set-current
: partial-leave ( pt -- ) pt-forget ;
: partial-adopt ( c-addr u pt -- n ior )
  {: pt :}  pt partial-named ?dup if 0 swap exit then
  pt partial-name file-bytes#  dup if pt pt-forget then ;
lf-lib-private set-current
module-close
base !
