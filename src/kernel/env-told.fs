\ A verdict found in a copy of this process, told and published here (ADR 0031). On the
\ trust boundary: what is told is a check's candidate (environment.fs), and it reaches a
\ slot only through the publisher that every check goes through (env-publish.fs), which
\ asks again that each dependency is accepted here and forms the axioms from them.
\
\ The two processes had the same memory when the copy was made, with slots that
\ kss-add-open left open. The copy checks some of them and tells; this one publishes them,
\ in slot order. A check sees only slots below its own, so what it saw in the copy is what
\ it would see here, once those are published with the same outcomes. A slot that is not
\ accepted here cannot be used: a told dependency on it is refused below, and a look-up
\ that found it, by the set's rule (iv), when the caller lets the set grow by the step
\ (kss-set-grow), whose outcome it must ask.
\
\ What is told, in cells: the /told record, the shapes, the dependencies, and the
\ look-ups, each its key and its answer. Only a candidate that is accepted, without a
\ warning, whose look-ups name no name that the check itself made (its number means
\ nothing here).
\ The print is a hash of the candidate, begun with a seed that both processes know and
\ nobody tells: its slot, outcome and all that is told of it. It is made of the candidate
\ in the copy, and again of the one filled in here, so it finds what a mistake in telling
\ or filling loses. It is no signature. (The axioms and the provenance are not in it: the
\ copy may have taken slots below unchecked and does not know theirs.)
\
\ Words:
\   kss-telling ( xt d set -- flag )  the check of slot d in the set, as kss-checks makes
\       it, and before its candidate is published here, in the copy: xt ( flag -- ), true
\       when it can be told, by candidate-tell then. True when the slot is accepted
\   candidate-tell ( seed slab -- outcome )  at the end of a slab of bytes
\   told-size ( c-addr u -- u' | 0 )  how many of the bytes the candidate that they begin
\       with has; 0 when they begin with none
\   kss-told ( seed c-addr d set -- flag )  slot d published with the candidate at c-addr
\       (told-size is not 0). False, and nothing published, when it does not fit: another
\       print, a dependency not accepted here, a slot that is not open. True only when the
\       slot is accepted without a warning; else false, and the slot is final or open
\ State: none of its own.

base @ decimal
require ../lib/lib.fs
require ../lib/slab.fs
require ../lib/hash64.fs
require ./environment.fs
require ./env-publish.fs
require ./env-session.fs

begin-structure /told
  field: told-print
  field: told-span          \ what the candidate has, by the names of /lf-cand
  field: told-recipe
  field: told-shaped         \ (the three counts in this order: told-part)
  field: told-count
  field: told-looked
end-structure

\ ---- The candidate, and its print.
: cand-shapes ( -- a-addr n ) 0 lf-cand-shapes slab-at lf-cand-shaped@ ;
: cand-deps ( -- a-addr n ) 0 lf-cand-dep lf-cand-count@ ;
: cand-looks ( -- a-addr n ) 0 lf-look-at lf-cand-looked@ 2* ;
: cells-hashed ( h a-addr n -- h' ) cells rot murmur64a ;
: field-hashed ( h a-addr -- h' ) @ mix-hash ;
: candidate-print ( seed -- h )
  lf-env-limit mix-hash  lf-cand-span@ mix-hash
  lf-env-cand lf-cand-outcome field-hashed  lf-env-cand lf-cand-warnings field-hashed
  lf-env-cand lf-cand-recipe field-hashed  lf-env-cand lf-cand-mode field-hashed
  cand-shapes cells-hashed  cand-deps cells-hashed  cand-looks cells-hashed ;
\ Accepted, and nothing said of it for which /told has no place.
: marked-otherwise? ( -- flag )
  lf-env-cand lf-cand-warnings @  lf-env-cand lf-cand-lost @ or
  lf-env-cand lf-cand-added @ or  lf-env-cand lf-cand-skipped @ or
  lf-env-cand lf-cand-saved @ or  lf-env-early? or 0<> ;
: plainly-accepted? ( -- flag )
  lf-env-cand lf-cand-outcome @ ok? marked-otherwise? 0= and ;

\ ---- In the copy.
: named-below? ( n k -- n flag ) lf-look-at @ lf-look-name over < ;
: known-names? ( n -- flag )   \ the look-ups name none that is number n or above
  lf-cand-looked@ ['] named-below? all? nip ;
: head-told ( seed told -- )
  tuck swap candidate-print swap told-print !  lf-cand-span@ over told-span !
  lf-env-cand lf-cand-recipe @ over told-recipe !  lf-cand-shaped@ over told-shaped !
  lf-cand-count@ over told-count !  lf-cand-looked@ swap told-looked ! ;
: cells-told ( a-addr n slab -- outcome ) swap cells swap slab-append ;
: candidate-tell ( seed slab -- outcome )
  {: slab :}  /told slab slab-claim dup ok? 0= if nip nip exit then drop
  slab slab-at head-told
  cand-shapes slab cells-told  cand-deps slab cells-told outcome-and
  cand-looks slab cells-told outcome-and ;
\ The slot is begun as lf-env-step-in begins it, and ended so.
: step-begun? ( d set -- flag ) kss-admitted lf-env-begin-in ok? ;
: step-ended ( outcome fault? -- flag )   \ (a fault breaks the session, as kss-checked's)
  lf-env-logged-publish lf-input-rollback ok? 0= or
  if drop true kss kss-broken ! false else ok? then ;
: kss-telling ( xt d set -- flag )
  {: xt d set :}  lf-name-numbers d set step-begun? 0= if drop false exit then
  d kss kss-check @ lf-env-run-check
  known-names? plainly-accepted? and xt execute  d lf-env-hand-over-at step-ended ;

\ ---- Here.
: below-size? ( u n -- flag ) 0 rot within ;
: told-cells ( told -- n )
  dup told-shaped @ over told-count @ + swap told-looked @ 2* + ;
: counts-fit? ( n told -- flag )   \ (each alone first: a sum could pass the largest cell)
  2dup told-shaped @ below-size? >r  2dup told-count @ below-size? r> and >r
  told-looked @ below-size? r> and ;
: told-size ( c-addr u -- u' | 0 )
  dup /told < if 2drop 0 exit then
  2dup swap counts-fit? 0= if 2drop 0 exit then
  swap told-cells cells /told + tuck < if drop 0 then ;
: shape-filled ( a-addr k -- a-addr outcome ) 2dup cells + @ swap lf-env-shape! ;
: dep-filled ( a-addr k -- a-addr outcome ) over swap cells + @ lf-env-depend ;
: look-filled ( a-addr k -- a-addr ok ) 2* cells over + 2@ lf-env-look! outcome-ok ;
: counts-before ( told k -- n ) 0 swap 0 ?do over told-shaped i cells + @ + loop nip ;
\ Part k behind the record: 0 the shapes, 1 the dependencies, 2 the look-ups.
: told-part ( told k -- a-addr n )
  2dup counts-before cells /told + 2 pick +  -rot cells swap told-shaped + @ ;
: head-filled ( told -- )
  dup told-span @ lf-env-span!  told-recipe @ lf-env-recipe!
  lf-recheck-own lf-env-axiom! ;
: told-filled ( told -- outcome )
  dup head-filled  dup 0 told-part ['] shape-filled ok-each nip
  over 1 told-part ['] dep-filled ok-each nip outcome-and
  swap 2 told-part ['] look-filled ok-each nip outcome-and ;
: told-fits? ( seed told -- flag )   \ filled in, and the same candidate as there
  dup told-filled lf-env-finish  plainly-accepted?
  if told-print @ swap candidate-print = else 2drop false then ;
: not-told ( -- false )
  lf-env-clear lf-input-rollback ok? 0= if true kss kss-broken ! then false ;
: accepted-plain? ( d -- flag )
  lf-env lf-env-slot dup lf-slot-accepted? swap lf-slot-warnings @ 0= and ;
: kss-told ( seed c-addr d set -- flag )
  {: d set :}  d set step-begun? 0= if 2drop not-told exit then
  told-fits? 0= if not-told exit then
  d lf-env-hand-over-at step-ended if d accepted-plain? else false then ;
base !
