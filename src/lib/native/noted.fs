\ Which primitive each compiled cell stands for, noted while Gforth compiles. A general
\ tool with no Lean knowledge; untrusted.
\
\ gforth-fast lays down the address of a piece of machine code for each primitive of a
\ colon body. From that address the primitive can only be found by a slow search. Its
\ compiler tells a hook, prim-check, of each primitive just before the cell is laid
\ down; this file keeps what the hook is told: the cell's address and the primitive.
\
\ Load it before every file whose words are to be translated (translate.fs): words
\ compiled before it have no notes and stay threaded. So it requires nothing but
\ module.fs, whose words only load files; it runs on Gforth 1.0 alone, which has every
\ word that it uses.
\
\ Interface: noted-each ( xt -- ) runs xt ( prim addr -- ) on every note, oldest first;
\ of two notes of one address the later one holds, as compiled code can be taken back.
\ notes-count ( -- n ) how many. noted-end ( -- ) stops noting and gives the memory back.
\ native-host? ( -- flag ) whether this Gforth has the hook, its assembler and an x86-64
\ processor: only then does this file note anything, and the other files here may load.
\
\ State: one heap block, from loading to noted-end. The compiler is single-threaded.
\ Example:
\   : square ( n -- n*n ) dup * ;
\   : names ( prim addr -- ) drop >name name>string type space ;
\   ' names noted-each noted-end   \ prints: dup * ;s ...

base @ decimal
require ../module.fs

lf-lib-private module-open
lf-lib set-current
[defined] prim-check [defined] abi-code and [defined] machine and dup [if]
drop machine s" amd64" compare 0= [then] constant native-host?

native-host? [if]
lf-lib-private set-current
begin-structure /notes
  field: notes-base      \ the block, pairs of cells: address, primitive
  field: notes-used      \ bytes of it in use
  field: notes-size
end-structure
create notes /notes allot
1048576 constant notes-first   \ bytes: LeanForth's own words fill four times that
: notes-begun ( -- )
  notes-first allocate throw notes notes-base !  0 notes notes-used !
  notes-first notes notes-size ! ;
: notes-doubled ( -- )
  notes notes-base @ notes notes-size @ 2* tuck resize throw
  notes notes-base ! notes notes-size ! ;
: note-room ( -- addr )
  notes notes-used @ notes notes-size @ = if notes-doubled then
  notes notes-base @ notes notes-used @ + ;
: note-primitive ( prim -- prim )
  dup here note-room 2!  2 cells notes notes-used +! ;
lf-lib set-current
: notes-count ( -- n ) notes notes-used @ 2 cells / ;
: noted-each ( xt -- )
  notes notes-base @ notes notes-used @ bounds ?do
    i 2@ 2 pick execute 2 cells +loop drop ;
: noted-end ( -- )
  ['] noop is prim-check  notes notes-base @ ?dup if free throw then  notes /notes erase ;
notes-begun  ' note-primitive is prim-check
[then]
module-close
base !
