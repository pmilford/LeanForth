\ Module files that lie in memory as the system maps them, at the address they were saved
\ for, and not as a copy (ADR 0038). For region.fs. Untrusted, but for one promise that a
\ verdict rests on: regions-same? is false when a mapped file was changed on the disk.
\
\ A page of a mapped file follows the file until this process writes to the page. So what
\ the system says of the file when it is opened is noted, and whoever is about to tell a
\ verdict, or to keep one, asks regions-same? first. That finds a change only where the
\ system notes each one, so a file is mapped only on a file system on which that was tried
\ (ext4). And only when nobody has it open for writing: a write gives the file its new
\ time when it begins, and its last bytes can come seconds later; and a page that a
\ program has mapped and written to is written to again without a new time.
\
\ regions-map ( flag -- ): from now on files may be mapped, or not any more (as at first).
\ maps? ( -- flag ): files may be mapped now, and this host can. Asked before map-made.
\ map-made ( fname fid u base -- flag ): the open file fname (a String, borrowed) of u
\ bytes lies at base, with an object map (region.fs's) of its own, all 0. False, and
\ nothing done: base is no address that Lean gives, the file is not u bytes long, was
\ changed in the last seconds, is open for writing or on another file system, or the
\ system refused.
\ map-bits ( addr -- a-addr | 0 ): the object map of the file mapped at addr, 0 for any
\ other address.
\ map-end ( addr -- flag ): that file is let go, true; false for any other address.
\ regions-same? ( -- flag ): every file mapped so far is the one it was, by its name (a
\ link is followed). Asked in the context that mapped them: another knows of none, and
\ says true. The end of the context lets go of all.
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
  field: mapped-at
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
: old-enough? ( now st -- flag ) stat-changed drop young + > ;
\ What the system says of the open file, and then whether nobody writes to it. What was
\ written up to that question is all there when the file is mapped, and any later change
\ began after it: with a time of its own, which the record does not have.
: file-noted ( fid st -- flag )
  {: fid st :}  fid fid-system ext4-system <> if false exit then
  fid st fid-stat if false else fid nobody-writes? then ;
\ (The clock is read first: this process can be held up for seconds between any two steps,
\ and a file that was young at the record would then pass for an old one.)
: right-file? ( u fid st -- flag )
  epoch-seconds {: u fid st now :}  fid st file-noted
  st stat-size u = and  now st old-enough? and ;
\ The record for a file at base, where none lies, and its object map.
: map-record ( u base -- mapped a-addr )
  0 maps maps-files memo-claim ok? 0= if out-of-memory then
  swap map-bytes zeroed ;
: map-noted ( fname base st a-addr mapped -- )
  {: m :}  m mapped-bits !  m mapped-stat /stat move  m mapped-at !
  dup inc m mapped-name ! ;
: map-at ( addr -- mapped | 0 )
  0 maps maps-files memo-at dup if dup mapped-bits @ 0= if drop 0 then then ;
: same-still? ( mapped -- flag )
  {: m | st[ /stat ] :}
  m mapped-name @ string-text st[ true name-stat 0=
  if st[ m mapped-stat stat-unchanged? else false then ;
: ?mapped-same ( flag mapped -- flag' )
  dup mapped-bits @ if same-still? and else drop then ;
: unmapped ( mapped -- )
  {: m :}  m mapped-at @ m mapped-stat stat-size file-unmapped
  m mapped-bits block-free throw  m mapped-name @ dec ;
: ?let-go ( mapped -- ) dup mapped-bits @ if unmapped else drop then ;
: maps-free ( -- )
  ['] ?let-go maps maps-files memo-each  maps maps-files memo-free ;
' maps-free context-teardown
lf-rt set-current
: regions-map ( flag -- )
  1 /mapped 1 cells / maps maps-files memo-once ok? 0= if out-of-memory then
  maps maps-wanted ! ;
: maps? ( -- flag ) maps maps-wanted @ process-copies? and ;
lf-rt-private set-current
\ (The memory first, so that none is wanting once the file is there.)
: map-tried ( fname fid u base st -- flag )
  {: fname fid u base st :}  u base map-record {: m bits :}
  base u fid file-mapped dup
  if fname base st bits m map-noted else bits free throw then ;
lf-rt set-current
: map-made ( fname fid u base -- flag )
  {: fname fid u base | st[ /stat ] :}
  base leans-base? 0= if false exit then
  u fid st[ right-file? 0=  base map-at 0<> or if false exit then
  fname fid u base st[ map-tried ;
: map-bits ( addr -- a-addr | 0 ) map-at dup if mapped-bits @ then ;
: map-end ( addr -- flag )
  map-at dup 0= if exit then
  dup same-still? 0= if true maps maps-changed ! then  unmapped true ;
: regions-same? ( -- flag )
  maps maps-changed @ if false exit then
  true ['] ?mapped-same maps maps-files memo-each ;
rt-close
base !
