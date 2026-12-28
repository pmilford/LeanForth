\ A file written whole or not at all: its bytes go to NAME.partial, or NAME.N.partial for
\ the run N (two runs that write one NAME then do not mix their bytes), which is flushed
\ and closed and only then renamed over NAME, so that an old NAME survives every failure
\ and nobody ever opens half a file by its name. A standalone library for any Forth-2012
\ system with the File word sets; no Lean knowledge. Untrusted.
\
\ Interface: on a record of /partial address units that the caller makes (all zero, or
\ partial-init ( pt -- )); each ior is the system's, 0 when all went well:
\   partial-suffix ( -- c-addr u )            what NAME.partial adds to NAME
\   partial-run! ( n pt -- )                  from now on, for every name that the record
\       gets, NAME.N.partial is meant where NAME.partial stands here; 0: no number again
\   partial-open ( c-addr u pt -- ior )       NAME.partial made (an old one deleted: a
\       link that lies there is not written through), open; not 0: nothing is open and the
\       record holds nothing
\   partial-named ( c-addr u pt -- ior )      the first half of partial-open: the record
\       holds the name NAME.partial, no file yet (not 0: no memory for the name)
\   partial-made ( pt -- ior )                its second half: the file made and open
\   partial-write ( c-addr u pt -- ior )      more bytes at its end
\   partial-close ( pt -- ior )               flushed and closed; its bytes can be no less
\       than written once this gave 0
\   partial-place ( pt -- ior )               renamed over NAME, the record empty again
\       (not 0: NAME is as it was, and the partial is deleted)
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
\ Example:
\   create pt /partial allot  pt partial-init
\   s" hello" s" greeting.txt" pt partial-filled .  pt partial-place .
\   s" old" s" no-such-folder/x" pt partial-filled 0<> .   \ refused, nothing left
\   \ prints: 0 0 -1
\
\ State: none of its own. A record owns its name's block and its open file until placed or
\ dropped; separate records are independent, two for one NAME at a time are not unless
\ their runs differ (they would share the partial). Requires portability.fs, module.fs,
\ bounds.fs and decimal.fs.

base @ decimal
require ./portability.fs
require ./module.fs
require ./bounds.fs
require ./decimal.fs

lf-lib-private module-open
lf-lib set-current
begin-structure /partial
lf-lib-private set-current
  field: pt-fid        \ the open file, or 0
  field: pt-block      \ NAME.partial in a block of its own, or 0
  field: pt-length     \ NAME's length
  field: pt-used       \ and NAME.partial's
  field: pt-run        \ N, or 0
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
: pt-number ( pt -- )
  dup pt-run @ ?dup 0= if drop exit then
  s" ." 3 pick pt-put  n>decimal rot pt-put ;
\ The name kept, and the run and the suffix after it.
: pt-name! ( c-addr u pt -- ior )
  {: a u pt :}  u pt-more + allocate dup if nip exit then drop pt pt-block !
  a u pt pt-put  u pt pt-length !  pt pt-number  partial-suffix pt pt-put  0 ;
: pt-shut ( pt -- ior ) pt-fid cell-take ?dup if close-file else 0 then ;
lf-lib set-current
: partial-named ( c-addr u pt -- ior ) dup pt-emptied pt-name! ;
: partial-made ( pt -- ior )
  dup partial-name delete-file drop
  dup partial-name w/o bin create-file ?dup if nip swap pt-forget exit then
  swap pt-fid ! 0 ;
: partial-open ( c-addr u pt -- ior )
  {: pt :}  pt partial-named ?dup if exit then  pt partial-made ;
: partial-write ( c-addr u pt -- ior ) pt-fid @ write-file ;
: partial-close ( pt -- ior ) dup pt-fid @ flush-file swap pt-shut first-nonzero ;
: partial-drop ( pt -- )
  dup pt-block @ 0= if drop exit then
  dup pt-shut drop  dup partial-name delete-file drop  pt-forget ;
: partial-place ( pt -- ior )
  dup partial-name 2 pick partial-final rename-file
  dup if swap partial-drop else swap pt-forget then ;
: partial-filled ( c-addr u name-addr name-u pt -- ior )
  {: pt :}  pt partial-open ?dup if nip nip exit then
  pt partial-write  pt partial-close first-nonzero  dup if pt partial-drop then ;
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
