\ Unit tests of src/cli/parts-known.fs (ADR 0039): when a part of a module file is believed
\ and when it is walked, what is noted of it, and how a wrong list is found out. The reader
\ is played here: it asks and tells as rt/region.fs does. (Real files, read by the real
\ reader: tests/rt/region-mapped.fs; whole runs: tests/elab/elab_checked.py.)
include ../bridge/support.fs
require ../../src/lib/dates.fs
1000 value that-day
get-current  lf-lib set-current
: today ( -- day ) that-day ;
set-current
require ../../src/cli/parts-known.fs
lf-rt order+ lf-rt-private order+ lf-lib order+ lf-lib-private order+
lf-bridge order+ lf-bridge-private order+
wordlist dup order+ set-current
create sums /sums allot   sums /sums erase
\ A region whose file lies at buffer. (Never let go: its root is no object.)
: region-at ( buffer -- region )
  0 2 cr-scalars alloc-ctor {: buffer r :}
  r cr-root buffer ctor-set  r cr-offset 0 ctor-set-usize  r ;
\ Part k lies at 100 * k, and its bytes are its name. The parts before it: none 1 on 2 on.
: place ( k -- buffer ) 100 * ;
: none ( -- deps ) mk-empty-array ;
: on ( deps k -- deps' ) place region-at array-push ;
: text ( k -- c-addr u ) s>d <# #s [char] p hold #> ;
: hashed ( k -- ) text 2dup sums sums+ ;
\ The sums begun, by a way that knows each at once; no module picked by the clock.
: begun-with ( believe? -- )
  sums sums-begin throw  0 0 sums sums-program 2!  sums parts-on  max-n one-in! ;
: begun ( -- ) true begun-with ;
: ended ( -- flag ) parts-off  sums sums-free ;
: afresh ( -- ) pn-free ksf st-good good-free ;
create list 2 4 * allot   5 list u32-le!   9 list 4 + u32-le!
create other-list 2 4 * allot   5 other-list u32-le!   10 other-list 4 + u32-le!
: ask-of ( deps k -- known? )   \ hashed first
  dup hashed  place part-asked dup if nip nip then ;
: tell-of ( deps k a-addr n -- ) 2>r place 2r> part-told ;
: part ( deps k -- known? ) 2dup ask-of >r  list 2 tell-of  r> ;
: refused ( deps k -- ) ask-of drop ;   \ the walk came to no end
\ What was noted of the module's part whose key was made last.
: noted-day ( -- day | -1 ) pn pn-key parts-good good-row dup if row-found else drop -1 then ;
\ The list as an earlier run left it: what was found good so far, all of that day.
: as-list ( day -- )
  ksf st-good good-free
  [: ( day row -- day )
    2dup good-key swap  2 pick parts-good row-numbers ksf st-good good-put drop ;]
  parts-good good-each drop  pn-free ;

\ ---- Without a list: each is walked and noted, today, with its numbers.
T{ afresh begun none 1 part noted-day none 1 on 2 part noted-day  none 1 on 2 on 3 part
   parts-good good# modules-believed ended -> false 1000 false 1000 false 3 0 true }T
T{ 990 as-list -> }T
T{ begun none 1 part none 1 on 2 part none 1 on 2 on 3 part  noted-day
   modules-believed believed-from ended -> true true true 990 1 990 true }T
\ The three words are region.fs's only between the two.
T{ kn kn-ask @ kn kn-told @ kn kn-anew @ -> 0 0 0 }T
T{ begun kn kn-ask @ 0<> ended -> true true }T
\ Not to believe: walked, though the list knows them, and noted anew.
T{ pn-free false begun-with none 1 part noted-day modules-believed ended -> false 1000 0 true }T
T{ parts-doubted -> 0 }T

\ ---- How old a row may be: 30 days; a day to come, or none, is not believed. What is
\ walked then gets today's day.
: of-day ( day -- known? day' )
  afresh  begun none 1 part drop ended drop  as-list
  begun none 1 part noted-day ended drop ;
T{ 1000 of-day 970 of-day 969 of-day 1001 of-day 0 of-day
   -> true 1000 true 970 false 1000 false 1000 false 1000 }T
\ Without a clock nothing is noted.
T{ afresh 0 to that-day begun none 1 part parts-good good# ended 1000 to that-day -> false 0 true }T

\ ---- The parts before it: the very ones, hashed in this run, one after the other.
: list-made ( -- )   \ of a module of three parts, and one of a single part
  afresh begun none 1 part drop none 1 on 2 part drop none 1 on 2 on 3 part drop
  none 4 part drop ended drop  990 as-list ;
: known? ( xt -- flag ) pn-free begun execute ended drop ;
: alone ( -- known? ) none 2 part ;
: one-left-out ( -- known? ) none 1 part drop none 1 on 3 part ;
: one-not-named ( -- known? ) none 1 part drop none 1 on 2 part drop none 1 on 3 part ;
: other-region ( -- known? ) none 1 part drop none 2 on 2 part ;
: other-hashed ( -- known? ) none 4 part drop none 1 on 2 part ;
: other-order ( -- known? ) none 1 part drop none 1 on 2 part drop none 2 on 1 on 3 part ;
: none-hashed ( -- known? ) none 1 on 2 part ;
: in-order ( -- known? ) none 1 part drop none 1 on 2 part drop none 1 on 2 on 3 part ;
T{ list-made  ' alone known?  ' one-left-out known?  ' one-not-named known?
   ' other-region known?
   ' other-hashed known?  ' other-order known?  ' none-hashed known?
   -> false false false false false false false }T
T{ ' in-order known? -> true }T
\ After such a part none of its module is noted either.
T{ pn-free begun none 1 on 2 part none 1 on 2 on 3 part parts-good good# ended
   -> false false 0 true }T
\ Other bytes at the place of a part: walked, and so is what comes after it.
: changed-second ( -- flag flag )
  none 1 part drop  none 1 on 7 hashed 2 place part-asked  none 1 on 2 place list 2 part-told
  none 1 on 2 on 3 part ;
T{ pn-free begun changed-second ended -> false false true }T
\ A sum that is not known at once (sha256sum is asked at the end): walked, not noted.
: unknown-sum ( -- known? )
  1 hashed  sum-asked sums last-sum sum-state !
  none 1 place part-asked dup if nip nip then  none 1 place list 2 part-told ;
T{ pn-free begun unknown-sum parts-good good# ended -> false 0 true }T

\ A row of the first part that is too old: it is walked, the other two are believed, and
\ the module counts all the same, once, with the day of those.
: first-old ( -- ) list-made  969 0 ksf st-good good-at good-day u32-le! ;
T{ first-old pn-free begun none 1 part none 1 on 2 part none 1 on 2 on 3 part
   modules-believed believed-from ended -> false true true 1 990 true }T

\ ---- A module read anew, as one of its parts is to be walked: all of it is walked, the
\ next one not; the sums are those of the second reading alone.
T{ list-made pn-free begun none 4 part  none 1 part modules-believed
   1 parts-anew sums sums# modules-believed  none 1 part none 1 on 2 part modules-believed
   -> true true 2 1 1 false false 1 }T
T{ noted-day parts-good good# sums sums# -> 1000 3 3 }T
T{ none 4 part modules-believed ended -> true 2 true }T
\ A module that was walked is not counted out.
T{ list-made pn-free begun none 7 part 0 parts-anew modules-believed ended -> false 0 true }T

\ ---- One module in so many is walked all the same, and with it its other parts.
T{ pn-free begun 1 one-in! none 1 part none 1 on 2 part noted-day modules-believed ended
   -> false false 1000 0 true }T

T{ pn-free one-in -> 100 }T

\ ---- The list was wrong. Whatever is walked must be as its row says.
: doubt-of ( -- c-addr u ) parts-doubted ?dup if string-text else s" " then ;
: is? ( c-addr u c-addr' u' -- flag ) compare 0= ;
: walked-as ( a-addr n -- flag c-addr u )   \ the first part walked, with these numbers
  pn-free begun 1 one-in!  none 1 ask-of drop  none 1 2swap tell-of
  parts-good good# 0= ended and doubt-of ;
T{ list 2 walked-as nip -> false 0 }T   \ (noted, and nothing doubted)
T{ other-list 2 walked-as s" p1" is? -> false true }T   \ another number
T{ list 1 walked-as s" p1" is? -> false true }T         \ one that the row has besides
T{ list 0 walked-as s" p1" is? -> false true }T
\ The walk refused what the list calls good: seen at the next part, or at the end.
T{ pn-free begun 1 one-in!  none 1 refused  none 4 part doubt-of s" p1" is? ended
   -> false true false }T
T{ pn-free begun 1 one-in!  none 4 part none 1 refused ended doubt-of s" p1" is?
   -> false false true }T
\ So with one that was believed and whose numbers do not fit, and one that is too old.
T{ pn-free begun none 1 refused ended doubt-of s" p1" is? -> false true }T
T{ afresh begun none 1 part drop ended drop 900 as-list  begun none 1 refused ended -> false }T
\ The first such file is the one named.
T{ pn-free begun none 1 refused none 4 refused ended doubt-of s" p1" is? -> false true }T
\ Read anew, as an earlier part was believed: that is no doubt.
T{ list-made pn-free begun none 1 refused 0 parts-anew ended -> true }T
\ And one that the list does not know may be refused.
T{ afresh begun none 1 refused ended -> true }T
afresh pn-free
cr .( src/cli/parts-known.fs: all tests passed) cr bye
