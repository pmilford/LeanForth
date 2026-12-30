\ Module files that lie in memory as the system maps them, at the address they were saved
\ for, and not as a copy (ADR 0038). For region.fs. Untrusted, but for one promise that a
\ verdict rests on: regions-same? is false when a mapped file was changed on the disk.
\
\ A page of a mapped file follows the file until this process writes to the page. So what
\ the system says of the file when it is opened is noted, and whoever is about to tell a
\ verdict, or to keep one, asks regions-same? first. That finds a change only where the
\ system notes each one, so a file is mapped only on a file system on which that was tried
\ (ext4), and only after what others wrote to it is on the disk: a page that a program has
\ mapped and written to is otherwise written to again without a new time.
\
\ regions-map ( flag -- ): from now on files may be mapped, or not any more (as at first).
\ maps? ( -- flag ): files may be mapped now, and this host can. Asked before map-made.
\ map-made ( fname fid u base -- flag ): the open file fname (a String, borrowed) of u
\ bytes lies at base, with an object map (region.fs's) of its own, all 0. False, and
\ nothing done: base is no address that Lean gives, the file is not u bytes long, was
\ changed in the last seconds or is on another file system, or the system refused.
\ map-bits ( addr -- a-addr | 0 ): the object map of the file mapped at addr, 0 for any
\ other address.
\ map-end ( addr -- flag ): that file is let go, true; false for any other address.
\ regions-same? ( -- flag ): every file mapped so far is the one it was, by its name.
\ region-align, region-top: the addresses that Lean gives are multiples of the one, below
\ the other.
\
\ State: one context record, maps. Requires object.fs, string.fs, memo.fs, dates.fs and
\ process.fs (on a host without its calls no file is mapped).

base @ decimal
require ./string.fs
require ../lib/dates.fs
require ../lib/memo.fs
require ../lib/process.fs

rt-open
lf-rt-private set-current
begin-structure /maps
  /memo +field maps-files   \ a /mapped by its address
  field: maps-wanted        \ true: files may be mapped
  field: maps-changed       \ true, for good: a file let go was another by then
end-structure
/maps context-record: maps
begin-structure /mapped
  field: mapped-bits        \ its object map; 0 once it is let go
  field: mapped-size
  field: mapped-name        \ a String, counted
  /stat +field mapped-stat  \ what the system said of it when it was opened
end-structure
\ Address units of the object map of a file of size bytes: a bit for each cell.
: map-bytes ( size -- u ) 7 + 3 rshift bits>cells cells ;
\ The addresses that lean_compacted_region_save gives (region.fs's region-base): multiples
\ of region-align under region-top.
lf-rt set-current
65536 constant region-align   $7f 40 lshift constant region-top
lf-rt-private set-current
: leans-base? ( base -- flag )
  dup region-align 1- and 0=  over region-top u< and  swap 0<> and ;
\ The time of a change has the system clock's steps: a file changed just now could be
\ changed once more within the same one.
2 constant young   \ seconds
: old-enough? ( st -- flag ) stat-changed drop young + epoch-seconds < ;
\ What the system says of the open file; from then on any change gives it another time.
\ (In this order: a write in between makes the file too young.)
: file-noted ( fid st -- flag )
  {: fid st :}  fid fid-system ext4-system <> if false exit then
  fid file-settled if fid st fid-stat 0= else false then ;
: right-file? ( u fid st -- flag )
  {: u fid st :}  fid st file-noted
  st stat-size u = and  st old-enough? and ;
: map-noted ( fname u base st -- )
  {: fname u base st :}
  base 0 maps maps-files memo-claim ok? 0= if out-of-memory then {: m :}
  st m mapped-stat /stat move  u m mapped-size !  fname dup inc m mapped-name !
  u map-bytes dup allocated tuck swap erase m mapped-bits ! ;
: map-at ( addr -- mapped | 0 )
  0 maps maps-files memo-at dup if dup mapped-bits @ 0= if drop 0 then then ;
: same-still? ( mapped -- flag )
  {: m | st[ /stat ] :}
  m mapped-name @ string-text st[ true name-stat 0=
  if st[ m mapped-stat stat-unchanged? else false then ;
: ?mapped-same ( flag mapped -- flag' )
  dup mapped-bits @ if same-still? and else drop then ;
: maps-free ( -- ) maps maps-files memo-free ;
' maps-free context-teardown
lf-rt set-current
: regions-map ( flag -- )
  1 /mapped 1 cells / maps maps-files memo-once ok? 0= if out-of-memory then
  maps maps-wanted ! ;
: maps? ( -- flag ) maps maps-wanted @ process-copies? and ;
: map-made ( fname fid u base -- flag )
  {: fname fid u base | st[ /stat ] :}
  base leans-base? 0= if false exit then
  u fid st[ right-file? 0= if false exit then
  base u fid file-mapped dup if fname u base st[ map-noted then ;
: map-bits ( addr -- a-addr | 0 ) map-at dup if mapped-bits @ then ;
: map-end ( addr -- flag )
  dup map-at dup 0= if nip exit then  {: addr m :}
  m same-still? 0= if true maps maps-changed ! then
  addr m mapped-size @ file-unmapped  m mapped-bits dup @ free throw off
  m mapped-name @ dec  true ;
: regions-same? ( -- flag )
  maps maps-changed @ if false exit then
  true ['] ?mapped-same maps maps-files memo-each ;
rt-close
base !
