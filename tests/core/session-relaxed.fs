\ Tests of Lean's relaxed declarations in the kernel's session (ADR 0023
\ R10, R12; kernel/env-session.fs): steps that are unsafe or partial
\ groups (tests/core/session_steps.py writes them), and the sets that may
\ hold them.
\ - A relaxed step ends rejected, never ok; kss-relaxed? tells it from a
\   refusal, a safe step, a step partly refused and no step.
\ - A set holds a group whole or not at all, one slot per name whatever
\   its class, and a slot checked against one u only with that u.
\ - No safe step is accepted by way of a relaxed one, in any set.
\ - A group refused leaves the session as it was and its names free.
\ Test-only.
require ../../src/load/checker.fs
include ../support/tester.fs
include ../support/session-steps.fs
decimal
: ready ( -- ) base-read session outcome-and abort" session-relaxed: no session" ;
ready
\ The set of the n slots on the stack, compared with none.
: set-of ( d1 .. dn n -- set outcome )
  dup >r 0 ?do slot-list i cells + ! loop slot-list r> 0 kss-set ;
: set! ( d1 .. dn n -- set ) set-of abort" session-relaxed: no set" ;
: refused ( d1 .. dn n -- flag ) set-of outcome-invalid = swap 0= and ;
\ Add a step: its first slot, count, outcome and whether it is relaxed.
: step ( c-addr u set -- first n outcome relaxed? ) add >r 2dup kss-relaxed? r> swap ;
0 set! constant base-set
: class ( d -- class ) lf-env lf-env-slot lf-slot-relaxed @ ;

T{ s" un-u" base-set step -> 6 1 outcome-rejected true }T
6 constant un-u   un-u 1 set! constant with-u
T{ s" un-v" with-u step -> 7 1 outcome-rejected true }T
7 constant un-v
T{ s" un-v" base-set step -> 8 1 outcome-rejected false }T       \ u is not in the set
T{ s" un-wrong" with-u step -> 9 1 outcome-rejected false }T
\ Safe steps that name u: refused, for u's class where the set holds it.
T{ s" sa-false-u" with-u step lf-diag-code@ -> 10 1 outcome-rejected false lf-diag-uses-unsafe }T
T{ s" sa-false-u" base-set step lf-diag-code@ -> 11 1 outcome-rejected false lf-diag-unknown-constant }T
T{ s" sa-hidden" with-u step lf-diag-code@ -> 12 1 outcome-rejected false lf-diag-uses-unsafe }T

\ A safe u: refused where the relaxed one holds the name, accepted on
\ another branch; no set holds both.
T{ s" sa-u" with-u step lf-diag-code@ -> 13 1 outcome-rejected false lf-diag-already-declared }T
T{ s" sa-u" base-set step -> 14 1 outcome-ok false }T
14 constant sa-u   sa-u 1 set! constant with-safe
T{ un-u sa-u 2 refused sa-u un-u 2 refused 13 1 refused 9 1 refused -> true true true true }T
\ What was checked against one u goes only with that u.
T{ s" sa-two" with-safe step -> 15 1 outcome-ok false }T
T{ s" un-two" with-safe step -> 16 1 outcome-rejected true }T
T{ s" un-two" with-u step -> 17 1 outcome-rejected false }T
T{ 15 un-u 2 refused 15 1 refused 16 un-u 2 refused un-v sa-u 2 refused un-v 1 refused
   -> true true true true true }T
T{ 15 sa-u 2 set-of nip 16 sa-u 2 set-of nip un-v un-u 2 set-of nip
   -> outcome-ok outcome-ok outcome-ok }T

\ A group: published whole, in a set whole or not at all.
T{ s" pa-pq" base-set step -> 18 2 outcome-rejected true }T
T{ 18 class 19 class -> lf-safety-partial lf-safety-partial }T
T{ 18 1 refused 19 1 refused 19 18 2 set-of nip -> true true outcome-ok }T
18 19 2 set! constant with-pq
T{ s" pa-r" with-pq step -> 20 1 outcome-rejected true }T
T{ 20 19 18 3 set-of nip 20 19 2 refused 20 1 refused -> outcome-ok true true }T
T{ s" sa-false-q" with-pq step lf-diag-code@ -> 21 1 outcome-rejected false lf-diag-uses-partial }T
T{ s" sa-q" with-pq step -> 22 1 outcome-rejected false }T
T{ s" sa-q" base-set step -> 23 1 outcome-ok false }T
T{ 23 18 19 3 refused -> true }T
\ Unsafe and partial slots with accepted ones, in one set.
T{ un-u un-v 18 19 20 23 drop 5 set-of nip -> outcome-ok }T
\ A group refused in its second value: neither slot is relaxed, no set
\ holds one, and its names are free on the same branch.
T{ s" pa-half" base-set step -> 24 2 outcome-rejected false }T
T{ 24 25 2 refused 24 1 refused -> true true }T
T{ s" sa-p" base-set step -> 26 1 outcome-ok false }T
\ kss-relaxed? of no slot, and of slots of two kinds.
T{ 0 0 kss-relaxed? 6 2 kss-relaxed? 7 2 kss-relaxed? -> false true false }T
\ The user's word: a relaxed step's slots are never accepted.
: none-accepted? ( -- flag )
  true lf-input-count 0 ?do i class if i slot-accepted? 0= and then loop ;
T{ none-accepted? kss-ready? -> true true }T
\ Safe declarations of the other kinds that rest on a relaxed one: refused for its class
\ (review N1); the same inductive type over a safe definition of that name is accepted.
: verdict ( c-addr u set -- outcome relaxed? ) step 2swap 2drop ;
T{ s" sa-opaque" with-u verdict lf-diag-code@ -> outcome-rejected false lf-diag-uses-unsafe }T
T{ s" un-sort" base-set verdict -> outcome-rejected true }T
lf-input-count 1- constant un-sort
T{ s" sa-block-un" un-sort 1 set! verdict lf-diag-code@ -> outcome-rejected false lf-diag-uses-unsafe }T
T{ s" pa-sort" base-set verdict -> outcome-rejected true }T
lf-input-count 1- constant pa-sort
T{ s" sa-block-pa" pa-sort 1 set! verdict lf-diag-code@ -> outcome-rejected false lf-diag-uses-partial }T
T{ s" sa-sort" base-set verdict -> outcome-ok false }T
T{ s" sa-block-un" lf-input-count 1- 1 set! verdict -> outcome-ok false }T
\ An unsafe inductive block (Amendment 1): three slots, all relaxed, in a set whole or not at
\ all. Unsafe steps use it; a safe one never, with it in the set or without; a safe constant
\ of its name is another branch's.
T{ s" un-block" base-set step 2swap nip -> outcome-rejected true 3 }T
lf-input-count 3 - constant uk
T{ uk class uk 1+ class uk 2 + class -> lf-safety-unsafe lf-safety-unsafe lf-safety-unsafe }T
T{ uk 1 refused uk uk 1+ 2 refused uk uk 1+ uk 2 + 3 set-of nip -> true true outcome-ok }T
uk uk 1+ uk 2 + 3 set! constant with-uk
T{ s" un-of-block" with-uk verdict  s" un-of-block" base-set verdict
   -> outcome-rejected true outcome-rejected false }T
T{ s" sa-of-block" with-uk verdict lf-diag-code@ -> outcome-rejected false lf-diag-uses-unsafe }T
T{ s" sa-of-mk" with-uk verdict lf-diag-code@ -> outcome-rejected false lf-diag-uses-unsafe }T
T{ s" sa-of-block" base-set verdict lf-diag-code@
   -> outcome-rejected false lf-diag-unknown-constant }T
T{ s" sa-UK" with-uk verdict lf-diag-code@ -> outcome-rejected false lf-diag-already-declared }T
T{ s" sa-UK" base-set verdict -> outcome-ok false }T
T{ uk uk 1+ uk 2 + lf-input-count 1- 4 refused -> true }T
\ With a wrong recursor nothing of it is there, for a safe step or an unsafe one: no set
\ holds its slots, as it holds those of a safe block of which Lean's kernel has the names.
T{ s" un-block-wrong" base-set step 2swap nip lf-diag-code@
   -> outcome-rejected false 3 lf-diag-invalid-recursor }T
lf-input-count 3 - constant wrong
T{ wrong 1 refused wrong wrong 1+ wrong 2 + 3 refused -> true true }T
T{ none-accepted? kss-ready? -> true true }T
T{ depth -> 0 }T
bye
