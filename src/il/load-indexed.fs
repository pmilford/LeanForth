\ The seeds loaded by the index beside them (docs/adr/0036-seed-index.md, seed-index.fs):
\ their texts are read into memory as load.fs does, but of the functions nothing until one
\ is asked for by its name (decls.fs's info-find): then the first line of its record makes
\ its declaration, and its body is compiled at its first use, as ever. The seeds' other
\ records are read now, from the index. A constant without an initialiser is computed at
\ its first read (emit.fs's lazy-late), one with an initialiser when the modules are
\ initialised, in Lean's order. Untrusted.
\
\ load-indexed ( xt c-addr u loader -- why | 0 outcome ) the seeds whose names xt ( k --
\ c-addr u ) gives, loaded by the index file c-addr u into a loader that has read nothing
\ yet. why (seed-index.fs's index-why): the index cannot be used, the loader is as it was,
\ and the seeds can be loaded whole; the outcome is then ok. Else 0 and load-seed's
\ outcomes, of the index's records. Before any of that the size of each seed is compared
\ with the index's, and its SHA-256 where whoever is told the bytes makes one
\ (lib/bytes-used.fs); the index is told as its header, which has all its SHA-256s. The
\ system's hash socket is shut after it: Lean code that runs next finds no file open.
\
\ Later, in the middle of a run: a name whose place in the seed holds no record of that
\ name, or whose text has another hash when its body is read, means that the seeds are not
\ those of the index: said on standard error, and that use THROWs as the reader does.
\
\ Example:
\   : seed-name ( k -- c-addr u ) case 0 of s" a.seed" endof 1 of s" b.seed" endof
\     drop s" c.seed" 0 endcase ;
\   ' seed-name s" seeds.index" ld load-indexed
\ State: the image's index (decls.fs), one for the process, which stays.

base @ decimal
require ../lib/module.fs
require ../lib/bounds.fs
require ../lib/bytes-used.fs
require ../lib/outcome.fs
require ../lib/span-sha256.fs
require ./load.fs
require ./seed-index.fs

lf-il-private module-open
1000000 constant head-room   \ for the first line of a record: its parameters, its name
begin-structure /by-index
  /seed-index +field by-file
  seeds# cells +field by-sources
  field: by-arena   \ of the first line that is being read
end-structure
: by-source ( k by -- a-addr ) by-sources swap cells + ;

\ ---- A name asked for.
: misplaced ( c-addr u -- )
  s" leanforth: the index beside the seeds has another place for: " err-labelled
  outcome-invalid seed-fail ;
: row-source ( row by -- src ) swap row-place @ place-seed swap by-source @ ;
\ The declaration at a row's place, or 0; the one of that name, or a THROW.
: head-at ( row by -- decl | 0 )
  {: row by :}  row row-place @ dup place-seed dup seeds# u< 0= if 2drop 0 exit then
  drop place-offset  by by-arena @  row by row-source src-seed  seed-head
  0= if drop 0 then ;
: named? ( decl | 0 c-addr u -- flag )
  {: a u :}  dup if decl-name @ cell-count a u compare 0= then ;
: decl-at ( c-addr u row by -- decl )
  {: a u row by :}  row by head-at  dup a u named? 0= if a u misplaced then ;
: constant-marked ( row info -- )
  dup info-kind @ info-constant <> if 2drop exit then
  swap row-place @ place-closed? if lazy-mark else late-mark then ;
: row-info ( c-addr u row by -- info )
  {: a u row by :}  a u row by decl-at {: decl :}
  a u info-new drop  decl emit-later {: info :}
  row row-place @ place-offset  row row-text @  row by row-source  info body-at
  row info constant-marked  info ;
: name-asked ( c-addr u by -- info | 0 )
  {: by :}  2dup by by-file index-row dup 0= if nip nip exit then  by row-info ;
' name-asked is index-asked

\ ---- The seeds and the index opened.
: by-free ( by -- )
  dup by-arena @ ?dup if il-arena-free then  dup by-file index-free  free drop ;
: by-new ( -- by true | false )
  /by-index allocate if drop false exit then  dup /by-index erase
  head-room il-arena-new ok? 0= if drop by-free false exit then  over by-arena !  true ;
: size-of ( c-addr u -- ud )   \ -1 -1 of none
  r/o open-file if drop -1 -1 exit then
  dup >r file-size if 2drop -1 -1 then  r> close-file drop ;
: sizes-right? ( xt by -- flag )
  {: xt by :}  seeds# 0 do i xt execute size-of i by by-file index-size? 0= if
    false unloop exit then loop true ;
: told-right? ( k by -- flag )
  bytes-sum@ dup 0= if nip nip 0= exit then  -rot by-file index-sum? ;
: source-kept ( ld k by -- ) by-source swap ld-sources @ swap ! ;
: source-read ( c-addr u k by ld -- why | 0 )
  {: k by ld :}  ld source-open ok? 0= if why-no-room exit then
  k by told-right? 0= if why-other-seeds exit then  ld k by source-kept 0 ;
: sources-read ( xt by ld -- why | 0 )
  {: xt by ld :}  seeds# 0 do i xt execute i by ld source-read ?dup if unloop exit then
  loop 0 ;
: index-told ( c-addr u by -- ) by-file index-header bytes-used ;
\ All that can say no, in order.
: opened ( xt c-addr u by ld -- why | 0 )
  {: xt a u by ld :}  a u by by-file index-open ?dup if exit then
  xt by sizes-right? 0= if why-other-seeds exit then
  xt by ld sources-read ?dup if ld sources-free exit then
  a u by index-told 0 ;

\ ---- The other records.
: others-read ( by ld k -- outcome )
  {: by ld k :}  k by by-file index-others ld ld-arena @ ld ld-seed seed-open-text
  dup ok? if drop ld read-records then ;
: all-others ( by ld -- outcome )
  outcome-ok seeds# 0 do drop 2dup i others-read dup ok? 0= if leave then loop nip nip ;
: by-index ( by ld -- outcome )
  over image image-index !  true over ld-indexed !  0 over ld-lazy-open !  all-others ;
lf-il set-current
: load-indexed ( xt c-addr u loader -- why | 0 outcome )
  {: xt a u ld :}  lean-code-sealed? if 0 outcome-invalid exit then
  by-new 0= if why-no-room outcome-ok exit then {: by :}
  xt a u by ld opened  hasher-shut  ?dup if by by-free outcome-ok exit then
  0 by ld by-index ;
module-close
base !
