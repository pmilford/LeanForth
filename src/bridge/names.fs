\ Maps from Lean Names (equal as Lean's Name equality says, found by the
\ Name's cached hash) to Lean objects, as the C++'s name_set and
\ name_hash_map hold them (instantiate_mvars.cpp). Untrusted.
\
\ A map is a memo (lib/memo.fs) from a name's hash to its bucket, a Lean
\ List of pairs (name, x), newest first; a pair's x box 0 is an absent
\ entry (so an entry can be taken out and put back without rebuilding the
\ bucket). nmap@ ( name map -- x true | false ) finds x (borrowed),
\ nmap-of ( name map -- x | 0 ) too, nmap-number ( name map -- n | 0 ) as a number;
\ nmap! ( x name map -- ) puts x (consumed; the name, borrowed, counted
\ once more for a new pair), box 0 to take the entry out; nmap-free
\ ( map -- ) lets every bucket go. A number from 0 on by a name: number-put!
\ ( k name map -- ), number-in ( name map -- k | -1 ).
\ named-in? ( name a -- flag )  a name in a Lean Array of them, one after another.
\
\ Example (with the runtime loaded):
\   create m /memo allot  m /memo erase
\   7 box  s" x" mk-string 0 box swap name-mk-str  dup >r  m nmap!
\   r> m nmap@ . unbox .    \ -1 7
\
\ State: none (each map is its caller's record). Requires replace.fs.

base @ decimal
require ../lib/memo.fs
require ./replace.fs

bridge-open
lf-bridge-private set-current
: bucket ( name map -- list ) {: name map :} name name-hash 0 map memo@ 0= if 0 box then ;
: keyed ( name pair -- name pair | name 0 ) 2dup hd name-eq 0= if drop 0 then ;
: entry-of ( name list -- pair | 0 ) ['] keyed list-first nip ;
: nmap-entry ( name map -- pair | 0 ) {: name map :} name name map bucket entry-of ;
: bucket! ( list map -- ) {: list map :}
  list  list hd hd name-hash 0  2 1 map memo-once ?room  map memo! ?room ;
lf-bridge set-current
: present? ( x -- flag ) 0 box <> ;
: nmap@ ( name map -- x true | false )
  nmap-entry dup if tl dup present? dup 0= if nip then then ;
: nmap-of ( name map -- x | 0 ) nmap@ 0= if 0 then ;
: nmap-has? ( name map -- flag ) nmap@ dup if nip then ;
: nmap-number ( name map -- n | 0 ) nmap-of dup if unbox then ;   \ of a boxed number
: nmap! ( x name map -- ) {: x name map :}
  name map nmap-entry ?dup if dup tl dec 1 x ctor-set exit then
  name dup inc x 0 ctor-2  name map bucket 1 ctor-2 map bucket! ;
: nmap-number! ( n name map -- ) rot box -rot nmap! ;   \ for nmap-number
: nmap-free ( map -- )
  dup memo-live? 0= if drop exit then ['] let-go over memo-each memo-free ;
\ (Kept as one more than it in a box: box 0 is no entry.)
: number-put! ( k name map -- ) 2>r 1+ box 2r> nmap! ;
: number-in ( name map -- k | -1 ) nmap-number 1- ;
: named-same ( name1 name2 -- name1 name2 | name1 0 ) 2dup name-eq 0= if drop 0 then ;
: named-in? ( name a -- flag ) ['] named-same array-first nip 0<> ;
bridge-close
base !
