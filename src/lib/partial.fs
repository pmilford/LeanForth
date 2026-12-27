\ A file written whole or not at all: its bytes go to NAME.partial, which is flushed and
\ closed and only then renamed over NAME, so that an old NAME survives every failure and
\ nobody ever opens half a file by its name. A standalone library for any Forth-2012
\ system with the File word sets; no Lean knowledge. Untrusted.
\
\ Interface: on a record of /partial address units that the caller makes (all zero, or
\ partial-init ( pt -- )); each ior is the system's, 0 when all went well:
\   partial-suffix ( -- c-addr u )            what NAME.partial adds to NAME
\   partial-open ( c-addr u pt -- ior )       NAME.partial made (an old one emptied),
\       open; not 0: nothing is open and the record holds nothing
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
\       of n bytes, now this record's, to be placed or dropped (not 0: there is none)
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
\ dropped; separate records are independent, two for one NAME at a time are not (they
\ would share the partial). Requires portability.fs, module.fs and bounds.fs.

base @ decimal
require ./portability.fs
require ./module.fs
require ./bounds.fs

lf-lib-private module-open
lf-lib set-current
begin-structure /partial
lf-lib-private set-current
  field: pt-fid        \ the open file, or 0
  field: pt-block      \ NAME.partial in a block of its own, or 0
  field: pt-length     \ NAME's length
end-structure
lf-lib set-current
: partial-suffix ( -- c-addr u ) s" .partial" ;
: partial-init ( pt -- ) /partial erase ;
: partial-final ( pt -- c-addr u ) dup pt-block @ swap pt-length @ ;
: partial-name ( pt -- c-addr u ) partial-final partial-suffix nip + ;
lf-lib-private set-current
: pt-forget ( pt -- ) dup pt-block @ ?dup if free drop then partial-init ;
\ The name kept, and the suffix after it.
: pt-name! ( c-addr u pt -- ior )
  {: a u pt :}  u partial-suffix nip + allocate dup if nip exit then drop
  dup pt pt-block !  u pt pt-length !  a over u move
  partial-suffix 2 pick u + swap move  drop 0 ;
: pt-shut ( pt -- ior ) pt-fid cell-take ?dup if close-file else 0 then ;
lf-lib set-current
: partial-named ( c-addr u pt -- ior ) dup partial-init pt-name! ;
: partial-made ( pt -- ior )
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
: file-bytes# ( c-addr u -- n ior )
  r/o bin open-file ?dup if nip 0 swap exit then {: fid :}
  fid file-size nip  fid close-file drop ;
lf-lib set-current
: partial-leave ( pt -- ) pt-forget ;
: partial-adopt ( c-addr u pt -- n ior )
  {: pt :}  pt partial-named ?dup if 0 swap exit then
  pt partial-name file-bytes#  dup if pt pt-forget then ;
lf-lib-private set-current
module-close
base !
