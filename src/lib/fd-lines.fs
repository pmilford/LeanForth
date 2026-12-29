\ Lines read from a descriptor of the system's: a pipe or a file by its number, for which
\ Gforth has no fileid. A general tool with no Lean knowledge. Untrusted.
\
\ Interface: /fd-lines fd-lines-begin fd-line fd-line-cut? fd-lines-end. Requires
\ process.fs, slab.fs, bytes.fs and module.fs.
\   fd-lines-begin ( fd n lines -- )  lines from fd, of at most n bytes. The record is one
\       of zero bytes, or was ended. Memory refused THROWs slab.fs's outcome
\   fd-line ( lines -- c-addr u true | false )  waits for the next one, without its line
\       feed; the text may be changed, and lies there until the next call. A last one
\       without a line feed is a line; false: the end, or an error
\   fd-line-cut? ( lines -- flag )  the line just given is only the first n bytes of one:
\       the next call passes over the rest of it
\   fd-lines-end ( lines -- )  the descriptor stays open
\
\ Example (two lines through a pipe, the second cut at four bytes):
\   create ls /fd-lines allot  ls /fd-lines erase
\   pipe-open drop constant to constant from
\   s\" one\nsecond\n" to fd-write-all drop  to fd-close  from 4 ls fd-lines-begin
\   : shown ( -- ) begin ls fd-line while type space repeat ls fd-lines-end ;
\   shown   \ prints: one seco
\
\ State: the caller's record. Helpers are private in lf-lib-private. Cost: each piece read
\ is searched for its line feed again when more comes, so a line of n bytes that comes in
\ pieces of 64 KB costs n/64K searches of what is there.

base @ decimal
require ./portability.fs
require ./bytes.fs
require ./slab.fs
require ./process.fs
require ./module.fs

lf-lib-private module-open
65536 constant fl-piece     \ bytes read at once
lf-lib set-current
begin-structure /fd-lines
lf-lib-private set-current
  field: fl-fd   field: fl-most
  field: fl-cut             \ true: the rest of a line is to be passed over
  field: fl-used            \ how much of fl-came was given
  /slab +field fl-came
  fl-piece +field fl-buffer
end-structure
: fl-rest ( lines -- c-addr u ) dup fl-came slab-data rot fl-used @ /string ;
\ What was given is let go, and the rest is at the beginning.
: fl-moved ( lines -- )
  {: l :}  l fl-rest {: a u :}  a l fl-came slab-base u move
  u l fl-came slab-cut  0 l fl-used ! ;
: fl-more ( lines -- flag )
  {: l :}  l fl-moved  l fl-buffer fl-piece l fl-fd @ fd-read
  dup 0> 0= if drop false exit then  l fl-buffer swap l fl-came slab-append throw true ;
: fl-size ( lines -- u ) fl-rest 10 byte-index ;        \ up to a line feed, or all
: fl-whole? ( lines -- flag ) dup fl-size swap fl-rest nip < ;
: fl-given ( u lines -- c-addr u )
  {: u l :}  l fl-rest drop u  u l fl-used +! ;
\ What is there of the line is passed over, piece after piece, to its end.
: fl-passed ( lines -- )
  {: l :}  begin l fl-size l fl-given 2drop  l fl-rest nip 0= while
    l fl-more 0= if exit then repeat  1 l fl-used +! ;
: fl-too-long? ( lines -- flag ) dup fl-size swap fl-most @ > ;
\ Until a line is there, or more of one than is wanted, or no more comes.
: fl-filled ( lines -- )
  {: l :}  begin l fl-whole? l fl-too-long? or if exit then  l fl-more 0= until ;
lf-lib set-current
: fd-lines-begin ( fd n lines -- )
  {: l :}  l fl-most !  l fl-fd !  0 l fl-cut !  0 l fl-used !
  1 l fl-came slab-open throw ;
: fd-line-cut? ( lines -- flag ) fl-cut @ ;
: fd-line ( lines -- c-addr u true | false )
  {: l :}  l fl-cut @ if l fl-passed  false l fl-cut ! then  l fl-filled
  l fl-rest nip 0= if false exit then
  l fl-too-long? if true l fl-cut !  l fl-most @ l fl-given true exit then
  l fl-size l fl-given  l fl-rest nip if 1 l fl-used +! then  true ;
: fd-lines-end ( lines -- ) fl-came slab-free ;
module-close
base !
