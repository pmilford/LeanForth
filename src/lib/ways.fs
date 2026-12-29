\ The names through which the system goes to a file: each folder on the way, each symbolic
\ link, what the link names, and last the file, there or not. A standalone library for
\ programs that must know where a name leads before they open it; no Lean knowledge.
\ Untrusted, but a guard may rest on it.
\
\ Interface:
\   way-any? ( i*x c-addr u xt -- i*x flag )  xt ( i*x c-addr u -- i*x flag ) on each of
\       those names, a whole one from / on, in the order of the way, until one gives true;
\       true also when there is no memory to go on, or the system names no working folder:
\       who asks for leave to write gets none.
\       After 40 links the way ends, as the system's does
\   plain-name ( c-addr u -- c-addr u' )  the name as the system reads it, up to a 0
\       inside, without the / at its end
\
\ A name that does not begin with / begins in the working folder, whose own way comes
\ first. The parts . and .. are gone through and not given. A link of /proc (self/fd/3)
\ gives the name of its file. The way is that of the moment: who changes a link while
\ another process goes by it is not found out.
\
\ Example:
\   : shown ( c-addr u -- false ) type space false ;
\   s" /proc/none/../x" ' shown way-any? .
\   \ prints: /proc /proc/none /proc/none/../x 0
\
\ State: none. Cost: two calls of the system for each name. On a host that lets Forth make
\ no system call (process.fs) links are not seen. Requires portability.fs, outcome.fs,
\ bounds.fs, bytes.fs, slab.fs, process.fs and module.fs.

base @ decimal
require ./portability.fs
require ./outcome.fs
require ./bounds.fs      \ finally
require ./bytes.fs       \ before-char after-char
require ./slab.fs
require ./process.fs     \ link-text
require ./module.fs

lf-lib-private module-open
begin-structure /way
  /slab +field way-name     \ as far as it has come
  field: way-folder         \ how long the name was before its last part
  field: way-links          \ how many links it went by
  field: way-asks           \ xt
end-structure
4096 constant name-most     \ bytes of a name, the system's most
40 constant links-most
: way-text ( way -- c-addr u ) way-name slab-data ;
: way+ ( c-addr u way -- flag ) way-name slab-append ok? ;   \ false: no memory
: slash-wanted? ( way -- flag ) way-text dup if + 1- c@ [char] / <> else 2drop true then ;
: part+ ( c-addr u way -- flag )
  {: a u w :}  w slash-wanted? if s" /" w way+ 0= if false exit then then  a u w way+ ;
: no-name? ( c-addr u -- flag )   \ of a part: none, or .
  dup 0= if 2drop true exit then  s" ." compare 0= ;
: up? ( c-addr u -- flag ) s" .." compare 0= ;
: asked ( i*x way -- i*x flag ) dup way-text rot way-asks @ execute ;
\ A name that begins with / begins anew.
: from-root? ( c-addr u -- flag ) if c@ [char] / = else drop false then ;
\ The link where the way stands, if it is one: its text goes on from its folder.
defer way-along ( i*x c-addr u way -- i*x flag )
: link-gone ( i*x way text -- i*x flag )
  {: w text :}  w way-text text name-most link-text dup 0> 0= if drop false exit then
  1 w way-links +!  w way-links @ links-most > if drop false exit then
  w way-folder @ w way-name slab-cut  text swap w way-along ;
: here-gone ( i*x way text -- i*x flag )   \ true: the system names no working folder
  name-most get-dir dup if rot way-along else 2drop drop true then ;
\ xt ( i*x way text -- i*x flag ) with room for a name; true: no memory.
: with-text ( i*x way xt -- i*x flag )
  {: xt :}  name-most allocate if 2drop true exit then  xt [: free drop ;] finally ;
: part-gone ( i*x c-addr u way -- i*x flag )
  {: a u w :}  w way-name slab-count w way-folder !
  a u w part+ 0= if true exit then  a u up? if false exit then
  w asked if true exit then  w ['] link-gone with-text ;
: part-tried ( i*x c-addr u way -- i*x flag )
  {: a u w :}  a u no-name? if false else a u w part-gone then ;
: parts-gone ( i*x c-addr u way -- i*x flag )
  {: a u w :}  begin u while
    a u [char] / before-char w part-tried if true exit then
    a u [char] / after-char to u to a  repeat false ;
:noname ( i*x c-addr u way -- i*x flag )
  {: a u w :}  a u from-root? if w way-name slab-clear then  a u w parts-gone ;
is way-along
: way-gone ( i*x c-addr u way -- i*x flag )
  {: a u w :}  a u from-root? 0= if w ['] here-gone with-text if true exit then then
  a u w way-along ;
: way-free ( way -- ) dup way-name slab-free free drop ;
: way-new ( xt -- way true | false )
  /way allocate if 2drop false exit then  {: xt w :}
  w /way erase  xt w way-asks !
  1 w way-name slab-open drop  w true ;   \ (it takes no memory yet)
lf-lib set-current
: way-any? ( i*x c-addr u xt -- i*x flag )
  way-new 0= if 2drop true exit then  ['] way-gone ['] way-free finally ;
: plain-name ( c-addr u -- c-addr u' )
  0 before-char  begin dup 1 > while 2dup + 1- c@ [char] / = while 1- repeat then ;
module-close
base !
