\ The shape of a command that was read: which tokens Lean's text of it has, and which of
\ them the words put together. Two texts of one shape say the same, but for parentheses,
\ which say nothing that the shape does not. Untrusted, as all that reads a text.
\
\   shape-of ( shape -- )   the shape of the command that was read last, once command-text
\       has made its text; shape: a zeroed record of /shape bytes
\   shape-none ( shape -- )   no token, for a text that was not read
\   first-apart ( shape1 shape2 -- place | -1 )   the first token of shape1 that shape2
\       has not there, by its number in the table of places; -1 when the two are the same
\
\ A shape is a row of marks: one for each token, with its sort and its text, and one
\ where what the words put together begins and ends. The sorts tell the sign of a
\ notation from a name and from a sign of Lean's own that a word stands for, the →
\ behind a variable from Lean's plain one, and a Lean text from words with its tokens.
\ Names in a row, x y, are no group: they may be one variable or two. And a function
\ applied twice is applied once to all.
\
\ Example:  s" def f 1 2 + 3 * end f" 0 command-read  command-text 2drop  sh shape-of
\
\ State: the caller's records. Recursion as deep as the pieces.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./read.fs

text-open
lf-text-private set-current
begin-structure /shape
  /slab +field sh-marks   \ a /mark for each
  /slab +field sh-texts   \ the texts of the tokens, one behind the other
end-structure
begin-structure /mark
  field: mk-sort
  field: mk-from          \ the token's text: where it begins in sh-texts,
  field: mk-size          \ and its length, 0 where something begins or ends
  field: mk-place         \ the token's number in the table of places
end-structure
0 constant ends
24 constant raw-sorts     \ of a Lean text, in whose other bits is what a sign is
: sort-of ( p -- sort )   \ of a token or a piece
  piece dup piece-sign @ 0 max 1+  swap piece-raw @ raw-sorts and or ;

\ ---- What a piece comes to without what says nothing.
: empty? ( p -- flag ) dup first-part if drop false else piece-text nip 0= then ;
: is-made? ( p c-addr u -- flag )   \ a token of that text, and of no notation
  {: p a u :}  p 0= if false exit then  p first-part p empty? or if false exit then
  p piece piece-sign @ of-notation = if false exit then
  p made-token a u compare 0= ;
: closes-pair? ( p|0 -- flag ) s" )" is-made? ;
: in-pair ( p -- p' | 0 )   \ what stands between ( and )
  first-part dup s" (" is-made? 0= if drop 0 exit then
  next-part dup if dup next-part closes-pair? 0= if drop 0 then then ;
: bare-name? ( p -- flag )
  dup first-part if drop false exit then
  dup piece piece-sign @ if drop false else made-token name? then ;
: only-names? ( p -- flag )   \ x y, no f x
  dup piece piece-applied @ if drop false exit then
  first-part begin dup while dup bare-name? while next-part repeat then 0= ;
: row? ( p -- flag )   \ x y, as a piece of its own
  dup first-part if only-names? else drop false then ;
: wraps-one ( p -- p' | 0 )   \ what `apart` puts a piece around, a Lean text too; not x y
  first-part dup 0= if exit then
  dup next-part over row? or if drop 0 then ;
: plain ( p -- p' )
  dup in-pair  dup 0= if drop dup wraps-one then  ?dup if nip recurse then ;

\ ---- Its marks. The shape stays on the stack.
: mark+ ( place from size sort shape -- )
  sh-marks slab-claim-one ?room >r
  r@ mk-sort !  r@ mk-size !  r@ mk-from !  r> mk-place ! ;
: edge-mark+ ( shape sort -- shape ) over 2>r 0 0 0 2r> mark+ ;
: token-mark+ ( shape p -- shape )
  {: s p :}  p made-token s sh-texts {: a u texts :}
  p piece piece-made @  texts slab-count  u  p sort-of  s mark+
  a u texts slab-append ?room  s ;
defer shape+ ( shape p -- shape )
: parts-from+ ( shape p|0 -- shape )
  begin dup while tuck shape+ swap next-part repeat drop ;
: application? ( p -- flag ) dup first-part 0<> swap piece piece-applied @ and ;
: applied+ ( shape p -- shape )   \ f x of f x y without a piece of its own
  recursive  first-part dup >r plain
  dup application? if applied+ else shape+ then  r> next-part parts-from+ ;
: parts-shape+ ( shape p -- shape )
  dup application? if applied+ else first-part parts-from+ then ;
:noname ( shape p -- shape )
  plain dup empty? if drop exit then  dup first-part 0= if token-mark+ exit then
  dup only-names? if first-part parts-from+ exit then
  tuck sort-of edge-mark+  swap parts-shape+  ends edge-mark+ ;
is shape+
lf-text set-current
: shape-none ( shape -- )
  /mark over sh-marks slab-ready  1 chars over sh-texts slab-ready
  dup sh-marks swap sh-texts 2 slabs-clear ;
: shape-of ( shape -- ) dup shape-none  rd rd-command @ shape+ drop ;

lf-text-private set-current
: nth-mark ( shape n -- mark ) swap sh-marks slab-at ;
: mark-text ( shape mark -- c-addr u )
  dup mk-size @ swap mk-from @ rot sh-texts slab-data drop + swap ;
: marks-alike? ( shape1 shape2 n -- flag )
  {: s t n :}  s n nth-mark  t n nth-mark {: a b :}
  a mk-sort @ b mk-sort @ =  s a mark-text t b mark-text compare 0=  and ;
: marks# ( shape -- n ) sh-marks slab-count ;
: first-other ( shape1 shape2 -- n )   \ how many marks are alike from the first on
  {: s t :}  s marks# t marks# min 0 ?do
    s t i marks-alike? 0= if i unloop exit then loop  s marks# t marks# min ;
: no-token? ( shape n -- flag )   \ there is a mark, and it is none
  2dup swap marks# < if nth-mark mk-size @ 0= else 2drop false then ;
: token-from ( shape n -- n' ) begin 2dup no-token? while 1+ repeat nip ;
: token-back ( shape n -- n' | -1 )
  begin 1- dup 0< 0= while 2dup no-token? 0= until then nip ;
: place-of-mark ( shape n -- place )   \ of the token there, else the next, else the last
  2dup token-from  2 pick marks# over = if drop 2dup token-back then  nip
  dup 0< if 2drop 0 else nth-mark mk-place @ then ;
lf-text set-current
: first-apart ( shape1 shape2 -- place | -1 )
  2dup first-other {: s t n :}  s marks# n = t marks# n = and if -1 exit then
  s n place-of-mark ;
text-close
base !   \ the BASE this file was loaded with
