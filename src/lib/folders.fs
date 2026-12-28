\ The folders above a file, made when they are not there: `A/B/C.txt` gets A and A/B. A
\ standalone library for a Forth with OPEN-DIR and =MKDIR (Gforth 0.7.3 and 1.0); no Lean
\ knowledge. Untrusted.
\
\ Interface:
\   folder? ( c-addr u -- flag )        whether a folder has that name (a link to one too)
\   folders-made ( c-addr u -- ior )    every folder on the way to the file c-addr u, from
\       the first on; 0 when all are there now, else the system's answer for the first
\       that cannot be, and nothing is made below it
\
\ Not Gforth's mkdir-parents: that deletes a file which stands where a folder is to be.
\ Here it stays, and the answer is that something is there. Another process may make the
\ same folders meanwhile: one that is there when it is to be made is as good. The rights
\ are the system's default (umask), as mkdir's.
\
\ Example:
\   s" new-folder/in-it/x.txt" folders-made .  s" new-folder/in-it" folder? .
\   \ prints: 0 -1
\
\ State: none. Requires portability.fs and module.fs.

base @ decimal
require ./portability.fs
require ./module.fs

lf-lib-private module-open
lf-lib set-current
: folder? ( c-addr u -- flag ) open-dir if drop false else close-dir drop true then ;
lf-lib-private set-current
511 constant folder-rights   \ rwx for all, less the umask
: folder-made ( c-addr u -- ior )
  {: a u :}  a u folder-rights =mkdir ?dup 0= if 0 exit then  a u folder? 0= and ;
lf-lib set-current
: folders-made ( c-addr u -- ior )
  0 ?do dup i + c@ [char] / = i 0<> and if   \ (the root is there)
    dup i folder-made ?dup if nip unloop exit then then loop drop 0 ;
module-close
base !
