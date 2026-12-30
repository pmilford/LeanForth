\ The folders above a file, made when they are not there: `A/B/C.txt` gets A and A/B. A
\ standalone library for a Forth with OPEN-DIR and =MKDIR (Gforth 0.7.3 and 1.0); no Lean
\ knowledge. Untrusted.
\
\ Interface:
\   folder? ( c-addr u -- flag )        whether a folder has that name (a link to one too)
\   folder-any? ( xt c-addr u -- flag )  what xt ( name-addr name-u -- flag ) says of one
\       of the names in it, but . and .., in the system's order until it says true; the
\       name is borrowed. A folder that cannot be read: THROW, the system's answer
\   folders-made ( c-addr u -- ior )    every folder on the way to the file c-addr u, from
\       the first on; 0 when all are there now, else the system's answer for the first
\       that cannot be, and nothing is made below it
\   folder-new ( c-addr u -- ior )  this one folder, made now by this process: one that is
\       there already, even if just made by another, is an error
\   folder-of ( c-addr u -- c-addr' u' )  the folder of a file's name, with the / at its
\       end; "." for a name without one
\   same-place? ( c-addr u c-addr2 u2 -- flag )  the two names are of one file, there or
\       not: process.fs's same-file?, or one last part in one folder
\   up-from-none? ( c-addr u -- flag )  its folder is not there and the name goes up again
\       by `..`: which file it will be is known only when that folder is made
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
\ State: none. Requires portability.fs, bytes.fs, process.fs and module.fs.

base @ decimal
require ./portability.fs
require ./bytes.fs       \ before-last-char after-char
require ./process.fs     \ same-file?
require ./module.fs

lf-lib-private module-open
lf-lib set-current
: folder? ( c-addr u -- flag ) open-dir if drop false else close-dir drop true then ;
lf-lib-private set-current
256 constant longest-name   \ of a name in a folder, and one more
: itself? ( c-addr u -- flag ) {: a u :}  a u s" ." compare 0=  a u s" .." compare 0= or ;
: name-asked ( c-addr u xt -- flag )
  {: a u xt :}  a u itself? if false else a u xt execute then ;
: any-listed? ( xt dir buffer -- flag )
  {: xt dir b :}  begin b longest-name dir read-dir throw while
    b swap xt name-asked if true exit then repeat drop false ;
lf-lib set-current
: folder-any? ( xt c-addr u -- flag )
  longest-name allocate throw {: b :}  open-dir ?dup if b free drop throw then
  {: dir :}  dir b ['] any-listed? catch  dir close-dir drop  b free drop
  dup if >r 2drop drop r> throw else drop then ;
lf-lib-private set-current
511 constant folder-rights   \ rwx for all, less the umask
: folder-made ( c-addr u -- ior )
  {: a u :}  a u folder-rights =mkdir ?dup 0= if 0 exit then  a u folder? 0= and ;
lf-lib set-current
: folders-made ( c-addr u -- ior )
  0 ?do dup i + c@ [char] / = i 0<> and if   \ (the root is there)
    dup i folder-made ?dup if nip unloop exit then then loop drop 0 ;
: folder-new ( c-addr u -- ior ) folder-rights =mkdir ;
: folder-of ( c-addr u -- c-addr' u' )
  2dup [char] / byte-index over = if 2drop s" ." else [char] / before-last-char 1+ then ;
lf-lib-private set-current
: same-last? ( c-addr u c-addr2 u2 -- flag )
  {: a u b v :}  a u [char] / after-last-char  b v [char] / after-last-char  compare 0= ;
: goes-up? ( c-addr u -- flag )   \ one of its parts is ..
  begin dup while
    2dup [char] / before-char s" .." compare 0= if 2drop true exit then
    [char] / after-char repeat  2drop false ;
lf-lib set-current
: same-place? ( c-addr u c-addr2 u2 -- flag )
  {: a u b v :}  a u b v same-file? if true exit then
  a u b v same-last?  a u folder-of b v folder-of same-file? and ;
: up-from-none? ( c-addr u -- flag )
  2dup folder-of folder? if 2drop false else goes-up? then ;
module-close
base !
