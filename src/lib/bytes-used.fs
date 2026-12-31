\ Who wants to know which bytes a program works with: a reader of files tells the name and
\ the bytes that it has just read, before it changes them, and one word of the caller's
\ gets them. So a hash of a file can be that of the bytes used, without a second reading
\ in which the file may be another. A general tool with no Lean knowledge.
\
\ Interface (lf-lib):
\   bytes-used! ( xt | 0 -- )  xt ( name-addr name-u c-addr u -- ) gets what is told from
\       now on; 0, as at first: nobody does. It must not throw: the reader is in the
\       middle of its work
\   bytes-used ( name-addr name-u c-addr u -- )  told by a reader
\   bytes-summed ( name-addr name-u u digest -- )  told by a reader that has the SHA-256 of
\       the u bytes, and has changed them since: xt gets 0 for their address
\   bytes-known@ ( -- digest | 0 )  asked by xt: that SHA-256; 0: it has the bytes
\   told-sha256 ( c-addr u digest -- )  used by xt: that SHA-256, or the one of the bytes,
\       at digest
\   bytes-asked? ( -- flag )  somebody gets what is told
\   bytes-wanted! ( xt | 0 -- )  xt ( name-addr name-u -- ) gets the name of each file
\       that is about to be opened, to be read or written: for a listener that asks the
\       system about it before and after, or that lists the files. The same rules
\   bytes-wanted ( name-addr name-u -- )  told by who opens it, before that
\   bytes-sum! ( digest -- )  said by xt: this is the SHA-256 (32 bytes) of the bytes it
\       was just told, for a teller that has a use for it
\   bytes-sum@ ( -- digest | 0 )  asked by the teller, right after bytes-used; 0: nobody
\       made one. Valid until the next bytes-used
\
\ Example:
\   : seen ( name-addr name-u c-addr u -- ) nip -rot type ."  has " . ;
\   ' seen bytes-used!  s" a.txt" s" hello" bytes-used  0 bytes-used!
\   \ prints: a.txt has 5
\
\ State: four cells of the context.

base @ decimal
require ./portability.fs
require ./context.fs
require ./sha256.fs
require ./span-sha256.fs
require ./module.fs

lf-lib-private module-open
1 cells context-record: used-xt  1 cells context-record: wanted-xt
1 cells context-record: used-sum  1 cells context-record: known-sum
lf-lib set-current
: bytes-wanted! ( xt | 0 -- ) wanted-xt ! ;
: bytes-wanted ( name-addr name-u -- ) wanted-xt @ ?dup if execute else 2drop then ;
: bytes-used! ( xt | 0 -- ) used-xt ! ;
: bytes-sum! ( digest -- ) used-sum ! ;
: bytes-sum@ ( -- digest | 0 ) used-sum @ ;
: bytes-used ( name-addr name-u c-addr u -- )
  0 used-sum !  used-xt @ ?dup if execute else 2drop 2drop then ;
: bytes-known@ ( -- digest | 0 ) known-sum @ ;
: told-sha256 ( c-addr u digest -- )
  bytes-known@ ?dup if swap sha-digest-bytes move 2drop else span-sha256 then ;
: bytes-asked? ( -- flag ) used-xt @ 0<> ;
: bytes-summed ( name-addr name-u u digest -- )
  known-sum !  0 swap bytes-used  0 known-sum ! ;
module-close
base !
