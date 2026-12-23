\ A text as one word of a command line of the POSIX shell, whatever bytes it has: between
\ single quotes, each single quote of its own written as '\'' . A general tool with no
\ Lean knowledge.
\
\ Interface: shell-word ( c-addr u slab -- outcome ), the word at the end of a slab of
\ bytes (slab.fs's outcomes). A text with a zero byte cannot be a word: invalid, nothing
\ added. Requires slab.fs, outcome.fs, bounds.fs and module.fs.
\
\ Example:
\   create line /slab allot   1 1000 line slab-init drop
\   s" it's" line shell-word .  line slab-data type  line slab-free
\   \ prints: 0 'it'\''s'
\
\ State: none.

base @ decimal
require ./portability.fs
require ./bounds.fs
require ./outcome.fs
require ./bytes.fs
require ./slab.fs
require ./module.fs

lf-lib-private module-open
: quoted-char ( char -- c-addr u )
  dup [char] ' = if drop s" '\''" else pad c! pad 1 then ;
: quoted-text ( c-addr u slab -- outcome )
  {: slab :} bounds ?do i c@ quoted-char slab slab-append ?dup if unloop exit then loop
  outcome-ok ;
lf-lib set-current
: shell-word ( c-addr u slab -- outcome )
  {: a u slab :}  a u 0 byte-index u < if outcome-invalid exit then
  s" '" slab slab-append ?dup if exit then
  a u slab quoted-text ?dup if exit then  s" '" slab slab-append ;
module-close
base !
