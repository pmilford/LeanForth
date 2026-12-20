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
\ - the default set (0) is every slot: the stepwise verdicts of the
\   dependent fixture's declarations equal those of its whole run;
\ - a heap refusal sweep of kss-add: every refused allocation gives full,
\   never another outcome, and a refusal before the checks leaves the
\   session as before.
\ Test-only.

include ../support/heap-watch.fs
require ../../src/load/checker.fs
include ../support/tester.fs
decimal

variable failures  0 failures !
: must ( flag c-addr u -- ) rot if 2drop else ." failed: " type cr 1 failures +! then ;

\ ---- A step's lines from a file, handed to the session stage.
2variable step-path
create step-line 4096 allot
: step-file ( -- fileid ) step-path 2@ r/o open-file throw ;
: step-get ( fileid -- u more? ) step-line 4096 rot read-line throw ;
: step-lines ( fileid -- outcome )
  begin dup step-get while
    step-line swap kss-session-stage stage-line dup ok? 0= if nip exit then drop
  repeat drop drop outcome-ok ;
: step-produce ( -- outcome ) step-file dup step-lines swap close-file throw ;
create step-name 128 allot  variable step-len
: step+ ( c-addr u -- ) tuck step-name step-len @ + swap move step-len +! ;
: step! ( c-addr u -- )
  0 step-len ! s" tests/core/session/" step+ step+ s" .ndjson" step+
  step-name step-len @ step-path 2! ;
\ Add the step named c-addr u in set: ( first n outcome ).
: add ( c-addr u set -- first n outcome ) >r step! ['] step-produce r> kss-add ;

\ The session's shape, to show a refused add changed nothing.
: shape ( -- count fp len intact? )
  lf-input-count lf-input-fingerprint lf-env lf-env-length lf-input-intact? ;
: same-shape? ( count fp len intact? count' fp' len' intact'? -- flag )
  4 roll = >r 3 roll = >r rot = >r = r> and r> and r> and ;
: slot-outcome ( d -- outcome ) lf-env lf-env-slot lf-slot-outcome@ ;
: slot-accepted? ( d -- flag ) lf-env lf-env-slot lf-slot-accepted? ;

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
T{ 0 0 kss-set -> 0 outcome-invalid }T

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

\ ---- The default set: every slot. c (Two.first), then t := c, u := t.
T{ s" c1" 0 add -> 6 1 outcome-ok }T
T{ s" t" 0 add -> 7 1 outcome-ok }T
T{ s" u" 0 add -> 8 1 outcome-ok }T
T{ lf-input-count -> 9 }T
lf-input-intact? s" intact after three steps" must
\ A second c with every slot visible: N2 sees the first c, rejected.
T{ s" c2" 0 add -> 9 1 outcome-rejected }T
9 lf-env lf-env-slot lf-slot-final? s" a rejected slot stays final" must

\ ---- A malformed step and a wrong one.
shape
T{ s" bad" 0 add -> 10 0 outcome-invalid }T
shape same-shape? s" a refused step leaves the session as before" must
T{ s" wrong" 0 add -> 10 1 outcome-rejected }T

\ ---- Sets. Slots: 6 c, 7 t, 8 u, 9 c (rejected), 10 w (rejected).
create slots 8 cells allot
: slots! ( x1 .. xn n -- addr n ) dup >r 0 ?do slots i cells + ! loop slots r> ;
variable set-base   variable set-ctu
T{ 0 0 kss-set swap set-base ! -> outcome-ok }T
T{ 8 7 6 3 slots! kss-set swap set-ctu ! -> outcome-ok }T
\ Not a session slot, out of range, not accepted, twice: invalid.
T{ 3 1 slots! kss-set -> 0 outcome-invalid }T
T{ 99 1 slots! kss-set -> 0 outcome-invalid }T
T{ 9 1 slots! kss-set -> 0 outcome-invalid }T
\ w (slot 10), rejected, its lookups the same in any set: still refused.
T{ 10 1 slots! kss-set -> 0 outcome-invalid }T
T{ 6 6 2 slots! kss-set -> 0 outcome-invalid }T
\ (f) a missing dependency: t without c, u without t; rule (iv).
T{ 7 1 slots! kss-set -> 0 outcome-invalid }T
T{ 8 6 2 slots! kss-set -> 0 outcome-invalid }T
T{ 7 6 2 slots! kss-set nip -> outcome-ok }T

\ ---- Steps in a set. c2 in the base-only set: N2 over the set sees no
\ c, accepted (slot 11).
T{ s" c2" set-base @ add -> 11 1 outcome-ok }T
\ (b) two forks combined: both c's; rule (i).
T{ 11 6 2 slots! kss-set -> 0 outcome-invalid }T
\ Rule (i) alone, on a set made without the others (rule iv refuses the
\ two c's too: c' recorded no c): c and c' are not alone, t is.
kss-set-new drop constant raw
6 raw kss-join drop  11 raw kss-join drop  7 raw kss-join drop
T{ 6 raw kss-alone? 11 raw kss-alone? 7 raw kss-alone? -> false false true }T
raw kss-set-free
\ (a) the branch of c backed out, c' re-added: t's recorded c is slot 6,
\ the set's is 11; rule (iv).
T{ 7 11 2 slots! kss-set -> 0 outcome-invalid }T
T{ 11 1 slots! kss-set nip -> outcome-ok }T
\ t checked again in {c'}: a new slot, accepted, its lookup the set's c.
variable set-c'
T{ 11 1 slots! kss-set swap set-c' ! -> outcome-ok }T
T{ s" t" set-c' @ add -> 12 1 outcome-ok }T
T{ 12 11 2 slots! kss-set nip -> outcome-ok }T
\ u in {c'}: t is not visible, the check rejects (unknown constant), and
\ every answer its check recorded is a slot of the set, or none.
T{ s" u" set-c' @ add nip nip outcome-ok = -> false }T
: answer-in? ( set k slot -- set flag )
  lf-slot-look nip lf-look-slot+1 ?dup 0= if true exit then 1- over lf-vset-has? ;
: answers-in? ( d set -- flag )
  swap lf-env lf-env-slot dup kss-looked 0 ?do
    2dup i swap answer-in? nip 0= if 2drop false unloop exit then
  loop 2drop true ;
13 set-c' @ answers-in? s" a check in a set records answers of the set only" must
12 set-c' @ answers-in? s" t' recorded answers of its set only" must
\ (c) many `_example`s, each in the base-only set: each accepted, a new
\ slot; two in one set: rule (i).
T{ s" example" set-base @ add -> 14 1 outcome-ok }T
T{ s" example" set-base @ add -> 15 1 outcome-ok }T
T{ 15 14 2 slots! kss-set -> 0 outcome-invalid }T
T{ 15 1 slots! kss-set nip -> outcome-ok }T
\ (d) a base name shadowed: the base is in every set (rule ii), so the
\ check sees Two.swap and rejects; forged accepted, rule (iii) refuses.
T{ s" swap" set-base @ add -> 16 1 outcome-rejected }T
: forge-accepted ( d -- ) outcome-ok swap lf-env lf-env-slot lf-slot-outcome ! ;
16 forge-accepted
T{ 16 1 slots! kss-set -> 0 outcome-invalid }T
outcome-rejected 16 lf-env lf-env-slot lf-slot-outcome !

\ A set of another environment, or one made before slots it does not
\ cover: kss-add refuses one of another environment.
create forged /lf-vset allot  forged /lf-vset erase
lf-env-id 1+ forged lf-vset-env !  6 forged lf-vset-base !  6 forged lf-vset-length !
shape
T{ s" c1" forged add -> -1 0 outcome-invalid }T
shape same-shape? s" a set of another environment changes nothing" must

\ ---- Fuel: one unit, exhausted, the slot final.
1 lf-check-budget
T{ s" c1" set-base @ add -> 17 1 outcome-exhausted }T
20000000 lf-check-budget

\ ---- Room: an input store at its limit refuses the step, full, and the
\ session is as before; the limit put back, the step is added.
: limited-add ( store -- first n outcome )
  dup store-limit @ >r dup store-count @ over store-limit! drop
  s" c1" set-base @ add 3 roll r> swap store-limit! drop ;
shape
T{ lf-inputs limited-add -> 18 0 outcome-full }T
shape same-shape? s" a declaration store at its limit changes nothing" must
T{ s" c1" set-base @ add -> 18 1 outcome-ok }T

\ ---- A heap refusal sweep of kss-add: c1 in the base-only set, the
\ k-th allocation refused, k = 1, 2, ... until a run reaches no refusal.
variable sweep-fulls  variable sweep-bad  variable sweep-k  variable sweep-left
variable sweep-trace  false sweep-trace !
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
  shape! sweep-k @ heap-refusals ! s" c1" set-base @ add
  heap-refusals @ sweep-left ! 0 heap-refusals ! sweep-show sweep-judged sweep-left @ 0= ;
: sweep ( -- )
  0 sweep-fulls ! 0 sweep-bad ! 1 sweep-k !
  begin sweep-one while 1 sweep-k +! repeat ;
sweep
sweep-bad @ 0= s" a refused allocation gives full, the session as before" must
sweep-fulls @ 0> s" the sweep refused some allocation before the checks" must
.( heap sweep of kss-add: ) sweep-k @ . .( runs, ) sweep-fulls @ . .( refused before the checks) cr

\ ---- The dependent fixture stepwise in the default set: Eq's block,
\ rfl, Two.swap_swap, Two.swap_swap_first, Two.cases_first, each with
\ the facts of its whole run (whole slots 4-6, 8, 9, 10, 12).
variable dep-first
T{ s" dep-eq" 0 add rot dep-first ! -> 3 outcome-ok }T
dep-first @ 4 same-facts? dep-first @ 1+ 5 same-facts? and dep-first @ 2 + 6 same-facts? and
s" Eq's block as in the whole run" must
: step-as-whole ( c-addr u k -- ) >r 0 add nip ok? swap r> same-facts? and s" a dependent step as in the whole run" must ;
\ Rule (iv)'s replay of Eq's block asks for names its check made beyond
\ the base's (published in the environment's own tier, copied into the
\ session's tier for the replay): its scratch is thrown away, the
\ session's names as before.
: names# ( -- n ) lf-name-tier tier-names cons-numbers ;
names#
T{ dep-first @ 2 + dep-first @ 1+ dep-first @ 3 slots! kss-set nip -> outcome-ok }T
\ A block split: refused.
T{ dep-first @ 1+ 1 slots! kss-set -> 0 outcome-invalid }T
T{ dep-first @ 1+ dep-first @ 2 slots! kss-set -> 0 outcome-invalid }T
names# = s" a set's replay leaves no name in the session" must
s" dep-rfl" 8 step-as-whole  s" dep-swap-swap" 9 step-as-whole
s" dep-swap-swap-first" 10 step-as-whole  s" dep-cases-first" 12 step-as-whole

kss-close
T{ kss-ready? -> false }T
base-stage stage-free

failures @ 0= [if] ." env-session: all passed" cr [else] ." env-session: FAILURES" cr 1 (bye) [then]
bye
