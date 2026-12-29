\ Lean's replace memo (replace_fn.cpp 16-40, at the referee commit
\ eb6cafb7: m_cache, a node's result per offset, kept for the rest of one
\ call) as ADR 0016 C4's substitution memo (compact-store plan step S6,
\ plan task 6.5.5): one record per pass kind and context, reused by every
\ call. [kernel] code: not through the
\ review gate (AGENTS.md).
\
\ A pass begins a call with a stamp (lf-rmemo-begin), finds (lf-rmemo@) and
\ keeps (lf-rmemo!) results by a node and the offset it was met at, and
\ ends the call (lf-rmemo-end). A stamp names the substitution: a caller
\ stamps only calls whose result for a node and offset the stamp alone
\ fixes (mixed-open.fs: closing a term with the free variables of an
\ inference scope, named by its innermost one; a new binder always makes a
\ new free variable, and identities never repeat).
\
\ An unstamped call (stamp 0) is numbered, and its number is part of its
\ entries' key: no other call ever finds them, so it starts as Lean's does,
\ with no entry. Its keys are the nodes themselves, for no node goes while a
\ call runs. They are in a scratch table, emptied in one step when an
\ unstamped call begins with more than lf-rmemo-scratch-most in it; the
\ numbers begin again then. A stamp below 0, or one too large for a key, is
\ taken as 0.
\ A stamped call's entries stay in the main table for later calls of that
\ stamp, in which nodes may have gone and their indices been taken again. So
\ the key is the node's identity, and a result is kept with its own and given
\ only while it still has it: a miss then, never a wrong result. A stamped
\ call that fails has its entries taken out. The table is emptied by
\ lf-rmemo-empty (inference does when a job starts) and when a stamped call
\ begins with more than lf-rmemo-cap entries, which bounds the memory.
\
\ Both are tables of lib/duo.fs: exact, so that what is found, and with it
\ the number of steps a check takes, depends on the calls alone, never on
\ where a key falls. The second cell of a key is the call's stamp or number
\ above lf-rmemo-offset-bits bits of offset; a larger offset, as many
\ binders deep, is not kept: more work, which the pass's fuel bounds, never
\ another result. A table the heap refuses to grow keeps nothing more.
\ Lean keeps only shared nodes' results (is_likely_unshared); the memo
\ keeps every result its pass gives it, which changes the work, never the
\ result. The memo costs no fuel (Lean's hash lookups cost no steps either).
\ A call that THROWs leaves its entries: an unstamped call's no later call
\ finds; the passes' recovery (lf-open-reset, lf-mixed-rebuild-reset,
\ lf-mls-reset) empties both tables.
\
\ Interface: /lf-rmemo (all zero bytes before its first use), lf-rmemo-begin
\ ( stamp memo -- ), lf-rmemo@ ( node offset memo -- result true | false ),
\ lf-rmemo! ( result node offset memo -- ), lf-rmemo-end ( outcome memo -- ),
\ lf-rmemo-empty ( memo -- ), lf-rmemo-release ( memo -- ), lf-rmemo-count
\ ( memo -- n ), lf-rmemo-recall ( node stamp memo -- result true | false ),
\ and Lean's update rule lf-replace-update ( r1 node r2 -- result outcome ).
\ Example (mixed-open.fs): /lf-rmemo context-record: lf-open-memo, then
\ in a pass 0 lf-open-memo lf-rmemo-begin, node offset lf-open-memo
\ lf-rmemo@ before a visit, result node offset lf-open-memo lf-rmemo!
\ after it, and outcome lf-open-memo lf-rmemo-end when the pass ends.
\ State: none of its own; every word takes a memo record, a member of
\ the checker context that its pass declares.

require ../lib/lib.fs
require ../lib/bits.fs
require ../lib/duo.fs
require ../core/terms.fs
require ./mixed-rebuild.fs

begin-structure /lf-rmemo
  /duo +field lf-rmemo-table    \ stamped calls: a result and its identity
  /duo +field lf-rmemo-scratch  \ unstamped calls: a result
  field: lf-rmemo-stamp         \ of the call in progress; minus its number, unstamped
  field: lf-rmemo-place         \ the second cell of its keys at offset 0
  field: lf-rmemo-base          \ the table's entries before it
  field: lf-rmemo-calls         \ unstamped calls since the scratch table was emptied
  field: lf-rmemo-held          \ its entries that no call finds any more
end-structure
1 20 lshift constant lf-rmemo-cap
512 constant lf-rmemo-scratch-most
20 constant lf-rmemo-offset-bits
1 lf-rmemo-offset-bits lshift constant lf-rmemo-offsets
1 cell-bits 1- lf-rmemo-offset-bits - lshift constant lf-rmemo-stamps
macro: lf-rmemo-placed ( u -- x ) lf-rmemo-offset-bits lshift ;macro

\ A kept value, a node and its identity (two cells at a-addr), holds while
\ the node has that identity (also caches.fs's check of its results).
: lf-kept-node? ( a-addr -- flag )
  dup @ lf-term-identity if swap cell+ @ = else drop false then ;

\ The entries a call may still find: the table's, and the scratch table's
\ from the start of the unstamped call in progress (or of one that threw).
: lf-rmemo-unheld ( memo -- n ) dup lf-rmemo-scratch duo-count swap lf-rmemo-held @ - ;
: lf-rmemo-count ( memo -- n ) dup lf-rmemo-table duo-count swap lf-rmemo-unheld + ;
: lf-rmemo-restart ( memo -- ) 0 over lf-rmemo-calls ! 0 swap lf-rmemo-held ! ;
: lf-rmemo-swept ( memo -- ) dup lf-rmemo-scratch duo-empty lf-rmemo-restart ;
: lf-rmemo-empty ( memo -- ) dup lf-rmemo-table duo-empty lf-rmemo-swept ;
: lf-rmemo-release ( memo -- )
  dup lf-rmemo-table duo-free dup lf-rmemo-scratch duo-free lf-rmemo-restart ;

\ A call begins.
: lf-rmemo-stamped ( stamp memo -- )
  dup lf-rmemo-table duo-count lf-rmemo-cap > if dup lf-rmemo-empty then
  2dup lf-rmemo-stamp ! 1 over lf-rmemo-table duo-more!
  dup lf-rmemo-table duo-count over lf-rmemo-base !
  swap lf-rmemo-placed swap lf-rmemo-place ! ;
: lf-rmemo-spent? ( memo -- flag )
  dup lf-rmemo-scratch duo-count lf-rmemo-scratch-most >
  swap lf-rmemo-calls @ 1+ lf-rmemo-stamps = or ;
: lf-rmemo-held! ( memo -- ) dup lf-rmemo-scratch duo-count swap lf-rmemo-held ! ;
: lf-rmemo-number ( memo -- )
  1 over lf-rmemo-calls +! dup lf-rmemo-calls @
  2dup negate swap lf-rmemo-stamp ! lf-rmemo-placed swap lf-rmemo-place ! ;
: lf-rmemo-unstamped ( memo -- )
  dup lf-rmemo-spent? if dup lf-rmemo-swept then dup lf-rmemo-held! lf-rmemo-number ;
macro: lf-rmemo-stamp? ( x -- flag ) 1 lf-rmemo-stamps within ;macro
: lf-rmemo-begin ( stamp memo -- )
  over lf-rmemo-stamp? if lf-rmemo-stamped else nip lf-rmemo-unstamped then ;
\ It ends with its outcome: a stamped call that failed leaves nothing; an
\ unstamped call's entries are left where no other call finds them.
macro: lf-rmemo-scratch? ( memo -- flag ) lf-rmemo-stamp @ 0< ;macro
: lf-rmemo-end ( outcome memo -- )
  dup lf-rmemo-scratch? if nip lf-rmemo-held! exit then
  swap ok? if drop exit then dup lf-rmemo-base @ swap lf-rmemo-table duo-cut ;

\ Finding and keeping, by the key of the call in progress.
macro: lf-rmemo-far? ( offset -- flag ) lf-rmemo-offsets u< 0= ;macro
macro: lf-rmemo-second ( offset memo -- k2 memo ) tuck lf-rmemo-place @ + swap ;macro
: lf-rmemo-stamped@ ( node k2 memo -- result true | false )
  rot lf-term-identity 0= if 2drop false exit then
  -rot lf-rmemo-table duo-find dup if
    dup lf-kept-node? if @ true else drop false then then ;
: lf-rmemo@ ( node offset memo -- result true | false )
  over lf-rmemo-far? if 2drop drop false exit then
  lf-rmemo-second dup lf-rmemo-scratch?
  if lf-rmemo-scratch duo@ else lf-rmemo-stamped@ then ;
\ A node's result at offset 0 in the calls of a stamp, with no call begun.
: lf-rmemo-recall ( node stamp memo -- result true | false )
  over lf-rmemo-stamp? if swap lf-rmemo-placed swap lf-rmemo-stamped@
  else 2drop drop false then ;
\ A result without an identity leaves the cells as they are: 0 and 0 in a
\ new entry, which no node has.
: lf-rmemo-stamped! ( result node k2 memo -- )
  >r swap lf-term-identity 0= if r> 2drop drop exit then
  swap r> lf-rmemo-table duo-claim ok? 0= if 2drop exit then
  over lf-term-identity if swap cell-pair! else 2drop then ;
: lf-rmemo! ( result node offset memo -- )
  over lf-rmemo-far? if 2drop 2drop exit then
  lf-rmemo-second dup lf-rmemo-scratch? 0= if lf-rmemo-stamped! exit then
  lf-rmemo-scratch duo-claim ok? if ! else 2drop then ;

\ Lean's update_app and update_binding (expr.cpp): the node itself when
\ both children came back unchanged, otherwise a new node of its tag (a
\ full store is full).
: lf-replace-update ( r1 node r2 -- result outcome )
  >r 2dup lf-term-first@ = over lf-term-second@ r@ = and
  if nip r> drop outcome-ok else r> lf-rebuild-build then ;
\ A visit's step (lib/frame.fs) that returns a result the memo gave.
: lf-replace-recall ( node frames result -- result outcome frames 0 )
  rot drop outcome-ok rot 0 ;
\ A visit's step that returns its node unchanged.
: lf-replace-same ( node frames -- node outcome frames 0 ) dup >r lf-rebuild-keep r> 0 ;
