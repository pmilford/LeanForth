\ Replays tests/rt/lean-values.txt, pinned Lean 4.35.0's values of the runtime's words
\ (made by tests/rt/lean_values.py, make reference-rt): each line of it is Forth, a kind word
\ below, the runtime word, the arguments and Lean's result. A line whose result differs is
\ shown, and the run fails at the end.
require ../../src/rt/float.fs
require ../../src/lib/decimal.fs

variable failures
variable lines
\ The line shown when the result differs.
: check ( flag -- ) 1 lines +! 0= if 1 failures +! ." differs from Lean: " source type cr then ;
\ Arguments and results: a Nat or Int in decimal, a pattern or 0/1 in decimal.
: n# ( "digits" -- x ) parse-name cstr-to-nat ;
: i# ( "digits" -- x ) parse-name cstr-to-int ;
: u# ( "digits" -- u ) parse-name decimal>u ;
: nat= ( x "digits" -- flag ) nat>decimal parse-name compare 0= ;
: int= ( x "digits" -- flag ) int>decimal parse-name compare 0= ;
: w= ( u "digits" -- flag ) u# = ;
\ The kinds: n Nat, i Int, w a fixed-width pattern, f a Float pattern, b a 0/1 result.
: nn-n ( "word a b r" -- ) ' n# n# rot execute nat= check ;
: nn-b ( "word a b r" -- ) ' n# n# rot execute w= check ;
: n-n ( "word a r" -- ) ' n# swap execute nat= check ;
: ii-i ( "word a b r" -- ) ' i# i# rot execute int= check ;
: ii-b ( "word a b r" -- ) ' i# i# rot execute w= check ;
: i-i ( "word a r" -- ) ' i# swap execute int= check ;
: i-n ( "word a r" -- ) ' i# swap execute nat= check ;
: ww-w ( "word a b r" -- ) ' u# u# rot execute w= check ;
: ww-b ( "word a b r" -- ) ' u# u# rot execute w= check ;
: w-w ( "word a r" -- ) ' u# swap execute w= check ;
: ff-f ( "word a b r" -- ) ww-w ;
: f-w ( "word a r" -- ) w-w ;

include lean-values.txt
lines @ . .( values of pinned Lean replayed, ) failures @ . .( differ) cr
failures @ [if] 1 (bye) [then]
.( src/rt: pinned Lean's values agree) cr
bye
