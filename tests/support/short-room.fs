\ Memory that is short, at the request of a test's choice. Needs Gforth 1.0's replace-word: a
\ test includes this file between [defined] replace-word [if] and [then], after the module
\ under test. The word that every request goes through (?room) is replaced.
\   requests ( -- a-addr )  store n: the n-th request from now on throws rt-internal-panic,
\                           and those after it are granted; 0: all are granted
\ Example (bridge/recheck.fs):  3 requests !  ['] parts-ready catch  0 requests !
variable requests
: ?granted ( outcome -- )
  -1 requests +!  ok? 0= requests @ 0= or if rt-internal-panic throw then ;
' ?granted ' ?room replace-word
