\ Marks on the numbers 0 .. n-1 that are all taken off at once, whatever n is: for a pass
\ made again and again over a large numbered set of which it reaches little. A general
\ tool with no Lean knowledge; on the trust boundary of a caller that believes a mark.
\
\ The method. Each number has a cell, the number of the pass that marked it last (0:
\ none); marked is what the present pass has marked. So a new pass clears nothing: it
\ takes the next number, and pays only for numbers there were not before. Pass numbers
\ never repeat; after max-n of them there is no other pass (full).
\
\ Interface: /marks marks-start marks-free mark-on mark-on?
\   marks-start ( n marks -- outcome )  the numbers below n may be asked for, none is
\       marked. Full: no room for them, or no further pass; the marks stay as they were.
\       The record is all zero bytes before its first use, and after marks-free
\   mark-on ( i marks -- ), mark-on? ( i marks -- flag )  0 <= i < n, not checked
\   marks-free ( marks -- )  its memory given back
\
\ Example:
\   create seen /marks allot  seen /marks erase
\   10 seen marks-start drop  7 seen mark-on  7 seen mark-on? .  8 seen mark-on? .
\   20 seen marks-start drop  7 seen mark-on? .  seen marks-free
\   \ prints: -1 0 0
\
\ State: the caller's record. Helpers are private in lf-lib-private.

base @ decimal
require ./portability.fs
require ./bounds.fs     \ epoch+
require ./outcome.fs
require ./slab.fs
require ./module.fs

lf-lib-private module-open
lf-lib set-current
begin-structure /marks
lf-lib-private set-current
  /slab +field marks-passes   \ by number: the pass that marked it last
  field: marks-pass           \ the present one; -1: none any more
end-structure
: marks-made ( marks -- )   \ (its slab: of a sound shape, and still without memory)
  marks-passes {: passes :}  passes slab-live? if exit then
  1 cells dup slab-limit-max passes slab-init throw ;
\ k more numbers, none of them marked by any pass.
: marks-more ( k marks -- outcome )
  marks-passes 2dup slab-claim ok-then? if swap slab-at swap cells erase outcome-ok
  else nip nip then ;
: marks-room ( n marks -- outcome )
  tuck marks-passes slab-count - dup 0> if swap marks-more else 2drop outcome-ok then ;
: marks-up-to ( n marks -- outcome ) dup marks-made marks-room ;
: marks-next ( marks -- outcome )
  marks-pass dup @ epoch+ over !  @ 0> if outcome-ok else outcome-full then ;
: mark-at ( i marks -- a-addr ) marks-passes slab-at ;
lf-lib set-current
: marks-start ( n marks -- outcome ) tuck marks-up-to ['] marks-next ok-with nip ;
: mark-on ( i marks -- ) tuck mark-at swap marks-pass @ swap ! ;
: mark-on? ( i marks -- flag ) tuck mark-at @ swap marks-pass @ = ;
: marks-free ( marks -- ) dup marks-passes slab-free  /marks erase ;
module-close
base !
