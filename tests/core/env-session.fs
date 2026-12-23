\ Tests of the kernel's session (plan 8.2.1g, slice 6a1; kernel/env-session.fs,
\ ADR 0012 E1, E3-E5 and ADR 0016 C3 as amended 2026-12-19): a base export
\ (tests/cli/inductive.ndjson: Two, its constructors and recursor,
\ Two.cases, Two.swap) staged, sealed, fed and checked; then steps of one
\ declaration each (tests/core/session/*.ndjson), each added with kss-add
\ and checked at once, in the visible set the test chooses:
\ - every outcome of an add: accepted, rejected, exhausted (fuel), invalid
\   (a malformed step, a set of another environment, no session) and full
\   (a heap refusal), the session exactly as before a refused add (input
\   count, fingerprint, environment length, an intact input);
\ - the four rules of kss-set, one case each, and the design review's
\   attacks (Q1 a-f): a backed-out branch re-added (a), two forks combined
\   (b), many `_example`s (c), a base name shadowed (d), a missing
\   dependency (f), each refused by the rule named;
\ - the stepwise verdicts of the dependent fixture's declarations, each
\   in the set of those before it, equal those of its whole run;
\ (More of the sets, and what may not be one: tests/core/session-sets.fs.)
\ - a heap refusal sweep of kss-add: every refused allocation gives full,
\   never another outcome, and a refusal before the checks leaves the
\   session as before.
\ Test-only.

include ../support/heap-watch.fs
require ../../src/load/checker.fs
include ../support/tester.fs
include ../support/session-steps.fs
decimal

variable failures  0 failures !
: must ( flag c-addr u -- ) rot if 2drop else ." failed: " type cr 1 failures +! then ;

\ The session's shape, to show a refused add changed nothing.
: shape ( -- count fp len intact? )
  lf-input-count lf-input-fingerprint lf-env lf-env-length lf-input-intact? ;
: same-shape? ( count fp len intact? count' fp' len' intact'? -- flag )
  4 roll = >r 3 roll = >r rot = >r = r> and r> and r> and ;
: slot-outcome ( d -- outcome ) lf-env lf-env-slot lf-slot-outcome@ ;

\ ---- The whole run of the dependent fixture, for the stepwise one at
\ the end: per declaration, its outcome, axiom set, number of
\ dependencies and of lookups.
create whole /stage allot  whole /stage erase
create whole-feed /feed allot  whole-feed /feed erase
create facts 13 4 * cells allot
: fact ( k d -- addr ) 4 * + cells facts + ;
: slot-facts ( d -- outcome axioms deps looks )
  lf-env lf-env-slot dup lf-slot-outcome@ over lf-slot-axioms @ 2 pick lf-slot-count @
  3 roll lf-slot-looked @ ;
: keep-facts ( d -- ) dup >r slot-facts 3 r@ fact ! 2 r@ fact ! 1 r@ fact ! 0 r> fact ! ;
: fact@ ( k j -- x ) swap fact @ ;
: same-facts? ( d k -- flag )
  swap slot-facts 4 pick 3 fact@ = >r 3 pick 2 fact@ = >r 2 pick 1 fact@ = >r
  over 0 fact@ = r> and r> and r> and nip ;
T{ 12 whole stage-init -> outcome-ok }T
T{ s" tests/cli/dependent.ndjson" whole stage-load-unchecked -> outcome-ok }T
T{ whole whole-feed lf-feed -> outcome-ok }T
T{ 20000000 64 lf-check-input nip -> outcome-ok }T
T{ lf-input-count -> 13 }T
13 0 [do] [i] keep-facts [loop]
lf-env lf-env-free drop lf-name-detach whole-feed feed-free whole stage-free

\ ---- Before a session: refused.
T{ s" c1" 0 add -> -1 0 outcome-invalid }T
T{ 0 0 0 kss-set -> 0 outcome-invalid }T

\ ---- The base.
create base-stage /stage allot  base-stage /stage erase
T{ 12 base-stage stage-init -> outcome-ok }T
T{ s" tests/cli/inductive.ndjson" base-stage stage-load-unchecked -> outcome-ok }T
create unsealed /stage allot  unsealed /stage erase
T{ unsealed kss-open -> outcome-invalid }T
T{ base-stage kss-open -> outcome-ok }T
T{ base-stage kss-open -> outcome-invalid }T
T{ lf-input-count -> 6 }T
T{ 20000000 64 lf-check-input nip -> outcome-ok }T
20000000 lf-check-budget
T{ ' lf-check-declaration kss-ready -> outcome-ok }T
T{ kss-base# -> 6 }T
: base-ok? ( -- flag ) true 6 0 do i slot-accepted? and loop ;
base-ok? s" every base slot accepted" must

\ ---- The set of every step before: c (Two.first), then t := c, u := t.
T{ s" c1" every add -> 6 1 outcome-ok }T
T{ s" t" every add -> 7 1 outcome-ok }T
T{ s" u" every add -> 8 1 outcome-ok }T
T{ lf-input-count -> 9 }T
lf-input-intact? s" intact after three steps" must
\ A second c with every slot visible: N2 sees the first c, rejected.
T{ s" c2" every add -> 9 1 outcome-rejected }T
9 lf-env lf-env-slot lf-slot-final? s" a rejected slot stays final" must

\ ---- A malformed step and a wrong one.
shape
T{ s" bad" every add -> 10 0 outcome-invalid }T
shape same-shape? s" a refused step leaves the session as before" must
T{ s" wrong" every add -> 10 1 outcome-rejected }T

\ ---- Sets. Slots: 6 c, 7 t, 8 u, 9 c (rejected), 10 w (rejected).
create slots 8 cells allot
: slots! ( x1 .. xn n -- addr n ) dup >r 0 ?do slots i cells + ! loop slots r> ;
variable set-base   variable set-ctu
T{ 0 0 0 kss-set swap set-base ! -> outcome-ok }T
T{ 8 7 6 3 slots! 0 kss-set swap set-ctu ! -> outcome-ok }T
\ Not a session slot, out of range, not accepted, twice: invalid.
T{ 3 1 slots! 0 kss-set -> 0 outcome-invalid }T
T{ 99 1 slots! 0 kss-set -> 0 outcome-invalid }T
T{ 9 1 slots! 0 kss-set -> 0 outcome-invalid }T
\ w (slot 10), rejected, its lookups the same in any set: still refused.
T{ 10 1 slots! 0 kss-set -> 0 outcome-invalid }T
T{ 6 6 2 slots! 0 kss-set -> 0 outcome-invalid }T
\ (f) a missing dependency: t without c, u without t; rule (iv).
T{ 7 1 slots! 0 kss-set -> 0 outcome-invalid }T
T{ 8 6 2 slots! 0 kss-set -> 0 outcome-invalid }T
T{ 7 6 2 slots! 0 kss-set nip -> outcome-ok }T

\ ---- Steps in a set. c2 in the base-only set: N2 over the set sees no
\ c, accepted (slot 11).
T{ s" c2" set-base @ add -> 11 1 outcome-ok }T
\ (b) two forks combined: both c's; rule (i).
T{ 11 6 2 slots! 0 kss-set -> 0 outcome-invalid }T
\ Rule (i) alone, on a set made without the others (rule iv refuses the
\ two c's too: c' recorded no c): c and c' are not alone, t is.
kss-set-new drop constant raw
6 raw kss-join drop  11 raw kss-join drop  7 raw kss-join drop
T{ 6 raw kss-alone? 11 raw kss-alone? 7 raw kss-alone? -> false false true }T
raw kss-set-dropped
\ (a) the branch of c backed out, c' re-added: t's recorded c is slot 6,
\ the set's is 11; rule (iv).
T{ 7 11 2 slots! 0 kss-set -> 0 outcome-invalid }T
T{ 11 1 slots! 0 kss-set nip -> outcome-ok }T
\ t checked again in {c'}: a new slot, accepted, its lookup the set's c.
variable set-c'
T{ 11 1 slots! 0 kss-set swap set-c' ! -> outcome-ok }T
T{ s" t" set-c' @ add -> 12 1 outcome-ok }T
T{ 12 11 2 slots! 0 kss-set nip -> outcome-ok }T
\ u in {c'}: t is not visible, the check rejects (unknown constant), and
\ every answer its check recorded is a slot of the set, or none.
T{ s" u" set-c' @ add nip nip outcome-ok = -> false }T
: answer-in? ( set k slot -- set flag )
  lf-slot-look nip lf-look-slot+1 ?dup 0= if true exit then 1- over lf-vset-has? ;
: answers-in? ( d set -- flag )
  swap lf-env lf-env-slot dup kss-looked 0 ?do
    2dup i swap answer-in? nip 0= if 2drop false unloop exit then
  loop 2drop true ;
13 set-c' @ kss-admitted answers-in? s" a check in a set records answers of the set only" must
12 set-c' @ kss-admitted answers-in? s" t' recorded answers of its set only" must
\ (c) many `_example`s, each in the base-only set: each accepted, a new
\ slot; two in one set: rule (i).
T{ s" example" set-base @ add -> 14 1 outcome-ok }T
T{ s" example" set-base @ add -> 15 1 outcome-ok }T
T{ 15 14 2 slots! 0 kss-set -> 0 outcome-invalid }T
T{ 15 1 slots! 0 kss-set nip -> outcome-ok }T
\ (d) a base name shadowed: the base is in every set (rule ii), so the
\ check sees Two.swap and rejects; forged accepted, rule (iii) refuses.
T{ s" swap" set-base @ add -> 16 1 outcome-rejected }T
: forge-accepted ( d -- ) outcome-ok swap lf-env lf-env-slot lf-slot-outcome ! ;
16 forge-accepted
T{ 16 1 slots! 0 kss-set -> 0 outcome-invalid }T
outcome-rejected 16 lf-env lf-env-slot lf-slot-outcome !

\ No set, one never made, or an address: refused, nothing changed.
create forged /kss-set allot  forged /kss-set erase
lf-env-id forged lf-vset-env !  6 forged lf-vset-base !  6 forged lf-vset-length !
shape
T{ s" c1" 0 add s" c1" kss-set-last @ 1+ add s" c1" forged add
   -> -1 0 outcome-invalid -1 0 outcome-invalid -1 0 outcome-invalid }T
shape same-shape? s" no set, or none of the session's, changes nothing" must

\ ---- Fuel: one unit, exhausted, the slot final.
1 lf-check-budget
T{ s" c1" set-base @ add -> 17 1 outcome-exhausted }T
20000000 lf-check-budget

\ ---- The dependent fixture stepwise, each step in the set of the
\ fixture's steps before it: Eq's block, rfl, Two.swap_swap,
\ Two.swap_swap_first, Two.cases_first, each with the facts of its whole
\ run (whole slots 4-6, 8, 9, 10, 12).
create deps 8 cells allot  variable deps#  0 deps# !
variable dep-set  set-base @ dep-set !
: dep+ ( first n -- )   \ the slots join the list, and its set is made from the last
  bounds ?do i deps deps# @ cells + ! 1 deps# +! loop
  deps deps# @ dep-set @ kss-set 0= s" the fixture's steps are one set" must dep-set ! ;
variable dep-first
T{ s" dep-eq" set-base @ add rot dep-first ! -> 3 outcome-ok }T
dep-first @ 4 same-facts? dep-first @ 1+ 5 same-facts? and dep-first @ 2 + 6 same-facts? and
s" Eq's block as in the whole run" must
: step-as-whole ( c-addr u k -- )
  >r dep-set @ add ok? >r over swap dep+ r> swap r> same-facts? and s" a dependent step as in the whole run" must ;
\ Rule (iv)'s replay of Eq's block asks for names its check made beyond
\ the base's (published in the environment's own tier, copied into the
\ session's tier for the replay): its scratch is thrown away, the
\ session's names as before.
: names# ( -- n ) lf-name-tier tier-names cons-numbers ;
names#
T{ dep-first @ 2 + dep-first @ 1+ dep-first @ 3 slots! 0 kss-set nip -> outcome-ok }T
\ A block split: refused.
T{ dep-first @ 1+ 1 slots! 0 kss-set -> 0 outcome-invalid }T
T{ dep-first @ 1+ dep-first @ 2 slots! 0 kss-set -> 0 outcome-invalid }T
names# = s" a set's replay leaves no name in the session" must
\ One's block leaves its recursor out (Lean's add_inductive makes it): only
\ the check looks for the name One.rec, so the replay makes it, and gives
\ it back.
variable one-first
names# value names-before
T{ s" one" set-base @ add rot one-first ! -> 2 outcome-ok }T
\ The session keeps the step's two names, One and One.mk, and none of its
\ check's; so after a rejected check and an exhausted one, of a block of
\ the same names.
T{ names# names-before - -> 2 }T
one-first @ 1+ one-first @ 2 slots! 0 kss-set drop constant one-set
T{ s" one" one-set add nip -> lf-input-count 2 - outcome-rejected }T
1 lf-check-budget
T{ s" one" set-base @ add nip -> lf-input-count 2 - outcome-exhausted }T
20000000 lf-check-budget
T{ names# names-before - -> 2 }T
names#
T{ one-first @ 1+ one-first @ 2 slots! 0 kss-set nip -> outcome-ok }T
names# = s" a name only a replay makes is given back" must
dep-first @ 3 dep+
s" dep-rfl" 8 step-as-whole  s" dep-swap-swap" 9 step-as-whole
s" dep-swap-swap-first" 10 step-as-whole  s" dep-cases-first" 12 step-as-whole

\ ---- A heap refusal sweep of kss-add: c1, the first step of a session
\ made afresh for each run (its slabs, maps and pools empty, so that the
\ step's claims allocate), the k-th allocation refused, k = 1, 2, ...
\ until a run reaches no refusal.
: session-with ( room -- )   \ the room its base's pools begin with
  lf-env lf-env-free drop kss-close base-stage stage-free base-stage /stage erase
  12 base-stage stage-init drop s" tests/cli/inductive.ndjson" base-stage stage-load-unchecked drop
  base-stage kss-open drop 20000000 swap lf-check-input 2drop 20000000 lf-check-budget
  ['] lf-check-declaration kss-ready drop ;
: fresh-session ( -- ) 64 session-with ;
variable sweep-fulls  variable sweep-bad  variable sweep-k  variable sweep-left
variable sweep-trace  false sweep-trace !  variable sweep-set
create sweep-before 4 cells allot
: shape! ( -- ) shape sweep-before 3 cells + ! sweep-before 2 cells + ! sweep-before cell+ ! sweep-before ! ;
: shape@ ( -- count fp len intact? ) sweep-before 4 cells bounds do i @ cell +loop ;
: bad+ ( -- ) 1 sweep-bad +! ;
: sweep-show ( first n outcome -- first n outcome )
  sweep-trace @ 0= if exit then sweep-k @ . 2 pick . over . dup . lf-input-count .
  lf-input-intact? . lf-env-current dup if nip then . kss kss-broken @ . lf-input-stepping? .
  kss kss-stage stage-sealed? . sweep-bad @ . cr ;
\ A run that added no slot gave full and changed nothing; one that added
\ the slot gave ok, or full from its check.
: sweep-judged ( first n outcome -- )
  dup outcome-ok = over outcome-full = or 0= if bad+ then
  swap if 2drop exit then outcome-full <> if bad+ then drop
  shape@ shape same-shape? 0= if bad+ then 1 sweep-fulls +! ;
: sweep-one ( -- more? )
  fresh-session shape! every sweep-set ! sweep-k @ heap-refusals ! s" c1" sweep-set @ add
  heap-refusals @ sweep-left ! 0 heap-refusals ! sweep-show sweep-judged sweep-left @ 0= ;
: sweep ( -- )
  0 sweep-fulls ! 0 sweep-bad ! 1 sweep-k !
  begin sweep-one while 1 sweep-k +! repeat ;
sweep
sweep-bad @ 0= s" a refused allocation gives full, the session as before" must
sweep-fulls @ 0> s" the sweep refused some allocation before the checks" must
.( heap sweep of kss-add: ) sweep-k @ . .( runs, ) sweep-fulls @ . .( refused before the checks) cr

\ ---- The environment's two pools in a session: when one grows, its old blocks are freed at
\ once, and nothing reads them afterwards. The current block is watched (heap-spoil: its
\ cells are overwritten when it is freed) while c1 is added to the base until the pool has
\ another: the old one was freed, nothing wrote to it, the new one links none, and every
\ slot has the dependencies and lookups it had.
variable read-sum
: summed ( x -- ) read-sum @ 31 * + read-sum ! ;
: slot-summed ( d -- )
  lf-env lf-env-slot dup lf-slot-count @ 0 ?do i over lf-dep-at summed loop
  dup lf-slot-looked @ 0 ?do i over lf-slot-look summed summed loop drop ;
: slots-sum ( n -- x ) 0 read-sum ! 0 ?do i slot-summed loop read-sum @ ;
: block-now ( field -- block ) lf-env swap execute @ ;
: watched ( block -- ) dup cell+ store-capacity @ lf-pool-size heap-spoil ;
: c1-again ( -- ) s" c1" 0 0 0 kss-set drop dup >r add 3drop r> kss-set-free ;
: until-grown ( field -- same? written link )
  {: field :} field block-now {: old :} lf-input-count dup slots-sum {: n sum :} old watched
  begin field block-now old = while c1-again repeat
  n slots-sum sum = heap-spoiled field block-now @ ;
1 session-with
T{ ' lf-envh-pool until-grown ' lf-envh-looks until-grown -> true 0 0 true 0 0 }T
\ And again, a block of the session's own growth; and the recorded lookups still
\ answer (rule (iv) asked of the first c1).
T{ ' lf-envh-pool until-grown ' lf-envh-looks until-grown -> true 0 0 true 0 0 }T
T{ 6 1 slots! 0 kss-set nip -> outcome-ok }T

\ ---- A set grown by the last step (kss-set-grow): slots 6 c, 7 t, 8 u, 9 wrong.
fresh-session
0 value g   0 value h
T{ 0 0 0 kss-set swap to g -> outcome-ok }T
T{ s" c1" g add -> 6 1 outcome-ok }T
\ No slot, one more than there are, one of the base, one past the last: the set as it was.
T{ g 6 0 kss-set-grow -> g outcome-invalid }T
T{ g 6 2 kss-set-grow -> g outcome-invalid }T
T{ g 5 1 kss-set-grow -> g outcome-invalid }T
T{ g 7 1 kss-set-grow g -1 2 kss-set-grow -> g outcome-invalid g outcome-invalid }T
T{ g 6 1 kss-set-grow swap to h -> outcome-ok }T
T{ h g <> g kss-admitted 6 h kss-admitted lf-vset-has? -> true 0 true }T
\ Its old number, 0 and one never given: no set.
T{ g 6 1 kss-set-grow 0 6 1 kss-set-grow -> g outcome-invalid 0 outcome-invalid }T
T{ s" t" h add h 7 1 kss-set-grow swap to h -> 7 1 outcome-ok outcome-ok }T
T{ s" u" h add -> 8 1 outcome-ok }T
\ A slot below one the set was made over: refused, though it would pass the rules.
T{ 6 1 slots! 0 kss-set swap to g -> outcome-ok }T
T{ g 7 1 kss-set-grow -> g outcome-invalid }T
T{ 7 6 2 slots! 0 kss-set nip -> outcome-ok }T
\ Rule (iv): u without t. The set was over 8 slots before u; now it is made so again.
8 g kss-admitted lf-vset-length !
T{ g 8 1 kss-set-grow g kss-admitted dup lf-vset-length @ 8 rot lf-vset-has?
   -> g outcome-invalid 8 false }T
T{ h 8 1 kss-set-grow swap to h -> outcome-ok }T
T{ s" wrong" h add h 9 1 kss-set-grow -> 9 1 outcome-rejected h outcome-invalid }T
\ Rule (i): a second c, right on its own branch.
T{ s" c2" 0 0 0 kss-set drop add nip nip h 10 1 kss-set-grow -> outcome-ok h outcome-invalid }T
\ The bits move to a larger block and stay; refused by the heap, the set is as it was.
: bits@ ( set -- x ) kss-admitted lf-vset-bits @ @ ;
0 h kss-admitted kss-set-room !
T{ h bits@ 1 heap-refusals ! h 10 1 kss-set-grow 0 heap-refusals ! h bits@ 3 pick =
   -> h bits@ h outcome-full true }T
: roomy ( set -- x ) kss-admitted dup 5 kss-widened drop kss-set-room @ ;
T{ h bits@ 1 h kss-admitted kss-set-room ! h roomy h bits@ 2 pick = -> h bits@ 5 true }T
\ A refused slot stays out when the set grows past it: the second c, slot 10, was refused
\ above by rule (i), and no rule is asked of it at the next growth, as it lies below. (Two
\ slots of one name in a set gave a proof of False once: ADR 0012 Amendment 3, B1.)
T{ s" one" h add -> 11 2 outcome-ok }T
T{ h 11 2 kss-set-grow swap to h 10 h kss-admitted lf-vset-has? 12 h kss-admitted lf-vset-has?
   -> outcome-ok false true }T
\ A first slot that is not there, and more slots than there are: the set as it was.
T{ s" example" h add nip nip h 5000 1 kss-set-grow h 13 max-n kss-set-grow
   13 h kss-admitted lf-vset-has? -> outcome-ok h outcome-invalid h outcome-invalid false }T
\ The new room is zeroed whatever the block holds there; the old room is left alone.
: dirty ( vset -- ) lf-vset-bits @ 5 cells bounds do -1 i ! 1 cells +loop ;
: cells-now ( vset -- x0 .. x4 ) lf-vset-bits @ 5 cells bounds do i @ 1 cells +loop ;
T{ h kss-admitted dup dirty 2 over kss-set-room ! dup 5 kss-cleared cells-now
   -> -1 -1 0 0 0 }T

kss-close
T{ kss-ready? -> false }T
T{ 1 6 1 kss-set-grow -> 1 outcome-invalid }T
base-stage stage-free

failures @ 0= [if] ." env-session: all passed" cr [else] ." env-session: FAILURES" cr 1 (bye) [then]
bye
