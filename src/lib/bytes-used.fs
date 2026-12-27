\ Who wants to know which bytes a program works with: a reader of files tells the name and
\ the bytes that it has just read, before it changes them, and one word of the caller's gets
\ them. So a hash of a file can be that of the bytes used, without a second reading in
\ which the file may be another. A general tool with no Lean knowledge.
\
\ Interface (lf-lib):
\   bytes-used! ( xt | 0 -- )  xt ( name-addr name-u c-addr u -- ) gets what is told from now
\       on; 0, as at first: nobody does. It must not throw: the reader is in the middle of
\       its work
\   bytes-used ( name-addr name-u c-addr u -- )  told by a reader
\
\ Example:
\   : seen ( name-addr name-u c-addr u -- ) nip -rot type ."  has " u>decimal type ;
\   ' seen bytes-used!  s" a.txt" s" hello" bytes-used  0 bytes-used!
\   \ prints: a.txt has 5
\
\ State: one cell of the context.

base @ decimal
require ./portability.fs
require ./context.fs
require ./module.fs

lf-lib-private module-open
1 cells context-record: used-xt
lf-lib set-current
: bytes-used! ( xt | 0 -- ) used-xt ! ;
: bytes-used ( name-addr name-u c-addr u -- )
  used-xt @ ?dup if execute else 2drop 2drop then ;
module-close
base !
