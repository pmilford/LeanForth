\ Maps from Lean Names (equal as Lean's Name equality says, found by the
\ Name's cached hash) to Lean objects, as the C++'s name_set and
\ name_hash_map hold them (instantiate_mvars.cpp). Untrusted.
\
\ A map is a memo (lib/memo.fs) from a name's hash to its bucket, a Lean
\ List of pairs (name, x), newest first; a pair's x box 0 is an absent
\ entry (so an entry can be taken out and put back without rebuilding the
\ bucket). nmap@ ( name map -- x true | false ) finds x (borrowed);
\ nmap! ( x name map -- ) puts x (consumed; the name, borrowed, counted
\ once more for a new pair), box 0 to take the entry out; nmap-free
\ ( map -- ) lets every bucket go. Making cells (cell2 ( a b tag -- o ), a
\ constructor of two fields) is public for the other files of the bridge.
\
\ Example (with the runtime loaded):
\   create m /memo allot  m /memo erase
\   7 box  s" x" mk-string 0 box swap name-mk-str  dup >r  m nmap!
\   r> m nmap@ . unbox .    \ -1 7
\
\ State: none (each map is its caller's record). Requires replace.fs.

base @ decimal
require ./replace.fs

bridge-open
lf-bridge set-current
: cell2 ( a b tag -- o ) 2 0 alloc-ctor >r r@ 1 rot ctor-set r@ 0 rot ctor-set r> ;
lf-bridge-private set-current
: bucket ( name map -- list ) swap name-hash 0 rot memo@ 0= if 0 box then ;
: entry-of ( name list -- pair | 0 )
  begin dup scalar? 0= while 2dup hd hd name-eq if nip hd exit then tl repeat 2drop 0 ;
: nmap-entry ( name map -- pair | 0 ) over >r bucket r> swap entry-of ;
: bucket! ( list map -- ) >r dup hd hd name-hash 0 2 1 r@ memo-once ?room r> memo! ?room ;
lf-bridge set-current
: present? ( x -- flag ) 0 box <> ;
: nmap@ ( name map -- x true | false )
  nmap-entry dup if tl dup present? dup 0= if nip then then ;
: nmap! ( x name map -- )
  2dup nmap-entry ?dup if nip nip dup tl dec 1 rot ctor-set exit then
  >r dup inc swap 0 cell2 dup hd r@ bucket 1 cell2 r> bucket! ;
: nmap-free ( map -- ) cache-free ;
bridge-close
base !
