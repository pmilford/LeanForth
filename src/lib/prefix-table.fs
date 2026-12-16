\ Longest-prefix tables: a set of byte strings (tokens), each with a
\ number, and the longest of them that a text starts with, as a lexer
\ needs it (the Lean-source lexer, syntax/lexer.fs, finds Lean's tokens
\ so, as Lean's token trie does). A general tool with no Lean knowledge;
\ untrusted.
\
\ A table keeps its tokens' bytes in a byte slab, one record (offset,
\ length, number) per token in a record slab, and finds them through a
\ hash table (htab.fs) by their bytes (hash32.fs's hash-bytes); it
\ remembers the longest token's length. prefix-longest tries each length
\ from that one (or the text's, if shorter) down to 1 and gives the first
\ that is a token: n lookups for tokens of at most n bytes, each hashing
\ its prefix, so O(n^2) bytes read for one lookup, independent of the
\ number of tokens. Profile: docs/development/FORTH_LIBRARY.md,
\ "Prefix tables".
\
\ prefix-new ( -- t outcome ) a new empty table, on the heap (0 and full
\ when there is no room). prefix-add ( c-addr u id t -- outcome ) adds the
\ token c-addr u (not empty) with the number id; a token added again
\ keeps its first number (ok); invalid for an empty token, full when the
\ heap has no room (the table then unchanged). prefix-longest ( c-addr u t
\ -- n id | 0 0 ) the longest token c-addr u starts with: its length and
\ number, or 0 0 when it starts with none. prefix-find ( c-addr u t -- id
\ true | false ) the number of the token c-addr u itself. prefix-count
\ ( t -- n ) the tokens; prefix-text ( n t -- c-addr u ) the n-th one
\ added (from 0), so that a table whose numbers are 0, 1, 2, ... in the
\ order added is also a table of interned names. prefix-free ( t -- )
\ frees the table and everything it holds.
\
\ Example:
\   prefix-new drop constant tokens
\   s" <" 1 tokens prefix-add drop  s" <=" 2 tokens prefix-add drop
\   s" <= x" tokens prefix-longest . .   s" <x" tokens prefix-longest . .
\   s" x" tokens prefix-longest . .  tokens prefix-free
\   \ prints: 2 2 1 1 0 0
\
\ Interface: prefix-new prefix-add prefix-longest prefix-find prefix-count
\ prefix-text prefix-free.
\ State: none of its own; a table is single-threaded (a lookup writes the
\ key into the table's record and the hash table counts its finds), so
\ each task uses its own. Loads in decimal whatever BASE is, then
\ restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./portability.fs
require ./outcome.fs
require ./slab.fs
require ./htab.fs
require ./hash32.fs
require ./module.fs

lf-lib-private module-open
begin-structure /prefix
  /htab +field pt-table      \ first: the hooks get the table's address
  /slab +field pt-records    \ ( offset length id ) per token
  /slab +field pt-bytes      \ the tokens' bytes
  field: pt-longest          \ the longest token's length
  2 cells +field pt-key      \ the text looked up: c-addr u
end-structure
3 cells constant /pt-record
create pt-hooks /htab-hooks allot

: pt-record ( n t -- addr ) pt-records slab-at ;
: pt-id ( n t -- id ) pt-record 2 cells + @ ;
: pt-text ( n t -- c-addr u ) tuck pt-record 2@ swap rot pt-bytes slab-at swap ;
: pt-rehash ( n t -- h ) pt-text hash-bytes ;
: pt-same ( n key t -- flag ) rot swap pt-text rot 2@ compare 0= ;
' pt-rehash ' pt-same pt-hooks htab-hooks!
: pt-find ( c-addr u t -- n true | i false )
  >r r@ pt-key 2! r@ pt-key 2@ hash-bytes r@ pt-key swap r> pt-table htab-find ;

\ Making a table: its slabs and hash table (prefix-new gives the record).
: pt-slab ( unit slab -- outcome ) over slab-limit-max swap slab-init ;
: pt-made ( t -- t outcome )
  /pt-record over pt-records pt-slab  1 chars 2 pick pt-bytes pt-slab outcome-and
  dup ok? if drop 4 pt-hooks 2 pick pt-table htab-init then ;
\ Adding the token pt-key holds: its bytes, then its record (the bytes
\ given back when there is no room for it), then its entry in slot i.
: pt-fail3 ( x1 x2 x3 outcome -- -1 outcome ) nip nip nip no-result ;
: pt-keep-bytes ( c-addr u t -- offset outcome )
  pt-bytes >r dup r@ slab-claim dup ok? 0= if pt-fail3 r> drop exit then
  drop dup r@ slab-at swap >r swap move r> r> drop outcome-ok ;
: pt-keep-record ( offset u id t -- n outcome )
  pt-records >r r@ slab-claim-one dup ok? 0= if nip pt-fail3 r> drop exit then
  drop tuck 2 cells + ! 2! r> slab-count 1- outcome-ok ;
: pt-longer ( u t -- ) pt-longest dup @ rot max swap ! ;
: pt-insert ( i id t -- outcome )
  >r r@ pt-key 2@ r@ pt-keep-bytes dup ok? 0= if nip nip nip r> drop exit then drop
  tuck r@ pt-key @ rot r@ pt-keep-record
  dup ok? 0= if nip swap r> pt-bytes slab-cut nip exit then drop
  nip r@ pt-key @ r@ pt-longer swap r> pt-table htab-put outcome-ok ;

lf-lib set-current
: prefix-free ( t -- )
  dup pt-table htab-free dup pt-records slab-free dup pt-bytes slab-free free drop ;
: prefix-new ( -- t outcome )
  /prefix allocate if drop 0 outcome-full exit then
  dup /prefix erase pt-made dup ok? 0= if swap prefix-free 0 swap then ;
: prefix-count ( t -- n ) pt-records slab-count ;
: prefix-add ( c-addr u id t -- outcome )
  2 pick 0= if 2drop 2drop outcome-invalid exit then
  >r r@ pt-table htab-ready dup ok? 0= if nip nip nip r> drop exit then drop
  -rot r@ pt-find if 2drop r> drop outcome-ok exit then swap r> pt-insert ;
: prefix-find ( c-addr u t -- id true | false )
  dup >r pt-find if r> pt-id true else r> 2drop false then ;
: prefix-text ( n t -- c-addr u ) pt-text ;
: prefix-longest ( c-addr u t -- n id | 0 0 )
  >r r@ pt-longest @ min begin dup while
    2dup r@ pt-find if rot drop r> pt-id exit then drop 1-
  repeat 2drop r> drop 0 0 ;

module-close
base !   \ the BASE this file was loaded with
