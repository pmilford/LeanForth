\ Tests of Lean's relaxed check of unsafe and partial declarations (ADR
\ 0023; src/kernel/check-mutual.fs, and the parts of environment.fs,
\ env-publish.fs, env-signature.fs, whnf.fs and defeq.fs it needs). The
\ verdicts against pinned Lean are tests/core/relaxed.py's, on the files
\ this test reads too; here are what a file cannot show or say:
\ - what a relaxed slot keeps, and what every reader of accepted slots
\   says of it; nothing of the mode, the member or the own names shown is
\   left after a check;
\ - the lookup and the publisher apart, each by itself (a fault of one is
\   hidden by the other when only verdicts are read): the table of modes,
\   a check whose mode is forced, candidates made by hand;
\ - records that are no group: each kind of lie, and files with one;
\ - a group refused in its second phase, stopped by memory, by fuel or by
\   any refused allocation is never marked, and frees its names;
\ - a constant of a built-in's name; a skipped constant's name; unfolding
\   without end;
\ - removing every relaxed declaration changes no accepted one.
\ Test-only.

include ../support/heap-watch.fs
include ../support/tester.fs
require ../../src/load/checker.fs
require ../../src/import/checker-input.fs
require ../../src/cli/tally.fs
decimal

20000000 constant fuel
create cs /stage allot  cs /stage erase
create cf /feed allot
variable env
2variable path
create path-buf 128 allot
: file! ( c-addr u -- ) path-buf swap 2dup path 2! move ;
: must ( flag -- ) 0= abort" check-mutual: refused" ;
: must-ok ( outcome -- ) ok? must ;
: loaded ( -- outcome ) 12 cs stage-init ok? must path 2@ cs stage-load-unchecked ;
: fed ( -- outcome ) loaded dup ok? if drop cs cf lf-feed then ;
: unread ( -- ) lf-name-detach cs stage-free ;
: env-made ( -- ) 64 lf-env-new ok? must dup env ! lf-env-use ok? must ;
: opened ( c-addr u -- ) file! fed ok? must fuel lf-check-budget env-made ;
: closed ( -- ) env @ lf-env-free ok? must unread ;
: slot ( d -- slot ) lf-env lf-env-slot ;
: class ( d -- class ) slot lf-slot-relaxed @ ;
\ Check declaration d with xt; the slot's outcome and class.
: by ( xt d -- outcome class ) tuck lf-env-step 2drop dup slot lf-slot-outcome@ swap class ;
: checked ( d -- outcome class ) ['] lf-check-declaration swap by ;
: check-to ( d -- )   \ every opened slot below d
  0 ?do i lf-env-done? 0= if i checked 2drop then loop ;
: all-checked ( -- ) lf-input-count check-to ;
\ Declaration k of the file's own, those after its base (inductive types).
: own ( k -- d ) >r lf-input-count begin dup 1- lf-input-decl lf-ind-member? 0= while 1- repeat r> + ;
\ ---- The table of modes (R3), the whole of it: class by mode.
: sees ( mode -- unsafe? partial? )
  lf-safety-unsafe over lf-mode-sees? swap lf-safety-partial swap lf-mode-sees? ;
T{ lf-safety-safe sees lf-safety-partial sees lf-safety-unsafe sees
   -> false false false true true true }T
\ The mode of a declaration (R2): its kind by its safety, given alone, in
\ a mutual group and without a record.
: mode-of ( kind safety -- mode )
  0 own lf-input-decl tuck lf-idecl-safety ! tuck lf-idecl-kind ! lf-decl-mode ;
: modes ( safety -- def axiom opaque )
  >r lf-kind-definition r@ mode-of lf-kind-axiom r@ mode-of lf-kind-opaque r> mode-of ;
s" tests/core/relaxed/unsafe-self.ndjson" opened
T{ lf-safety-unsafe modes lf-safety-partial modes lf-safety-safe modes
   -> lf-safety-unsafe lf-safety-unsafe 0  0 0 0  0 0 0 }T
0 0 own lf-input-decl lf-idecl-block !
T{ lf-safety-unsafe modes lf-safety-partial modes -> 0 0 0  0 0 0 }T
closed
s" tests/core/relaxed/partial-two.ndjson" opened
T{ lf-kind-definition lf-safety-unsafe mode-of lf-kind-definition lf-safety-partial mode-of
   -> lf-safety-unsafe lf-safety-partial }T
closed
\ Every kind without a group record is checked as a safe declaration, whatever its safety
\ field says; a block's members too, each by its own record (review N1).
: kind-modes ( -- modes )   \ or-ed over the kinds, the safeties and the file's declarations
  0 lf-kind-block 1+ lf-kind-definition do
    lf-safety-partial 1+ 0 do j i mode-of or loop loop ;
\ The same of the file's blocks: the members' modes, or-ed, and how many of kind.
: member-modes ( -- modes )
  0 lf-input-count 0 do
    i lf-input-decl dup lf-ind-member? if lf-decl-mode or else drop then loop ;
: members# ( kind -- n )
  0 lf-input-count 0 do over i lf-input-decl lf-idecl-kind @ = - loop nip ;
s" tests/core/relaxed/block-uses.ndjson" opened
T{ member-modes lf-kind-inductive members# 0> lf-kind-constructor members# 0>
   lf-kind-recursor members# 0> -> 0 true true true }T
closed
s" tests/core/relaxed/unsafe-self.ndjson" opened
0 0 own lf-input-decl lf-idecl-block !
T{ kind-modes -> 0 }T
closed
\ In a relaxed group alone: a theorem, a quotient and a block's kinds stay safe.
s" tests/core/relaxed/unsafe-self.ndjson" opened
T{ lf-kind-theorem lf-safety-unsafe mode-of lf-kind-quotient lf-safety-unsafe mode-of -> 0 0 }T
T{ lf-kind-inductive lf-safety-unsafe mode-of lf-kind-constructor lf-safety-unsafe mode-of
   lf-kind-recursor lf-safety-unsafe mode-of -> 0 0 0 }T
closed

\ ---- What a relaxed slot keeps (review H1): unsafe-chain's own are u, v :=
\ u, w := fun _ => v, then two theorems that use w and v.
s" tests/core/relaxed/unsafe-chain.ndjson" opened
0 own constant u  1 own constant v  2 own constant w  3 own constant t
u check-to
T{ u lf-input-decl lf-decl-mode -> lf-safety-unsafe }T
T{ u checked -> outcome-rejected lf-safety-unsafe }T
T{ lf-env-shown lf-env-mode@ -> 1 lf-safety-unsafe }T   \ the check's own, until the next
T{ lf-env-view -> outcome-ok }T
T{ lf-env-shown lf-env-mode@ lf-env-member lf-input-count = -> 0 0 true }T
T{ v checked w checked t checked -> outcome-rejected lf-safety-unsafe
   outcome-rejected lf-safety-unsafe outcome-rejected 0 }T
T{ lf-env-shown lf-env-mode@ -> 0 0 }T
T{ lf-env-view -> outcome-ok }T
T{ v slot lf-slot-decl lf-idecl-name @ v lf-input-name = -> true }T
T{ v slot lf-slot-count @ v slot lf-slot-deps @ lf-env lf-env-pool store-slot @ -> 2 0 }T
T{ v slot lf-slot-looked @ 0> v slot lf-slot-axioms @ -> true 0 }T
T{ v slot lf-slot-accepted? v slot lf-slot-usable? v slot lf-slot-skipped? -> false false false }T
T{ v lf-env-outcome v lf-env-relaxed v lf-env-axioms v lf-env-handle nip nip
   -> outcome-rejected lf-safety-unsafe 0 outcome-invalid outcome-invalid }T
T{ t lf-env-relaxed u 1+ lf-env-skipped? -> 0 false }T
\ The lookup by itself, in each mode (faults 1 and 2 are hidden behind the
\ publisher when only a verdict is read).
: in-mode ( mode name -- outcome code )
  lf-env-view drop lf-diag-clear swap lf-env-cand lf-cand-mode !
  lf-env-lookup-pass nip lf-diag-code@ lf-env-view drop ;
T{ lf-safety-safe u lf-input-name in-mode -> outcome-rejected lf-diag-uses-unsafe }T
T{ lf-safety-partial u lf-input-name in-mode -> outcome-rejected lf-diag-uses-unsafe }T
T{ lf-safety-unsafe u lf-input-name in-mode -> outcome-ok 0 }T
\ Is the name taken: in every mode, by every query (R4, H2).
: taken ( mode xt -- outcome )
  lf-env-view drop swap lf-env-cand lf-cand-mode ! >r u lf-input-name lf-env-limit r> execute ;
T{ 0 ' lf-env-fresh taken 1 ' lf-env-fresh taken 2 ' lf-env-fresh taken
   -> outcome-rejected outcome-rejected outcome-rejected }T
T{ 0 ' lf-env-fresh-generated taken 0 ' lf-env-unheld taken 0 ' lf-env-unused taken
   -> outcome-rejected outcome-rejected outcome-rejected }T
closed

\ ---- The publisher by itself: candidates no check of LeanForth makes.
: claim ( -- ) outcome-ok lf-env-finish ;
: part ( -- code part ) lf-diag@ nip rot drop swap ;
s" tests/core/relaxed/unsafe-chain.ndjson" opened
\ An unsafe declaration claimed ok is relaxed, never accepted, whatever ran.
u check-to
T{ ' claim u by -> outcome-rejected lf-safety-unsafe }T
\ What the publisher answers its caller is what it wrote.
T{ ' lf-check-declaration v lf-env-step -> outcome-rejected false }T
\ The mode forced: the lookup then finds u for the theorem; the publisher
\ computes the mode again.
w checked 2drop
: forced ( mode -- ) lf-env-cand lf-cand-mode ! ;
: loose-claim ( -- ) lf-safety-unsafe forced claim ;
T{ ' loose-claim t by part -> outcome-invalid 0 lf-diag-recheck 6 }T
\ The mode put back: the answer the lookup gave aside is still in the log,
\ though no dependency was recorded (review M2).
: aside ( -- )
  lf-safety-unsafe forced u lf-input-name lf-env-lookup-pass 2drop lf-safety-safe forced claim ;
T{ ' aside t 1+ by part -> outcome-invalid 0 lf-diag-recheck 6 }T
closed
\ The same through the other lookup that answers aside (lf-env-find).
: aside-find ( -- )
  lf-safety-unsafe forced u lf-input-name lf-env-limit lf-env-find 2drop
  lf-safety-safe forced claim ;
s" tests/core/relaxed/unsafe-chain.ndjson" opened
t check-to
T{ ' aside-find t by part -> outcome-invalid 0 lf-diag-recheck 6 }T
closed
\ A declaration whose dependency is relaxed: refused as no usable one.
s" tests/core/relaxed/unsafe-chain.ndjson" opened
t check-to
: depends ( -- ) lf-safety-unsafe forced u lf-env-depend drop lf-safety-safe forced claim ;
T{ ' depends t by part -> outcome-invalid 0 lf-diag-env-handle u }T   \ part 1's own note comes first
\ An unsafe declaration without a group record claimed ok: invalid.
t 1+ lf-input-decl dup lf-idecl-safety lf-safety-unsafe swap ! drop
T{ ' claim t 1+ by part -> outcome-invalid 0 lf-diag-recheck 5 }T
closed
\ A safe declaration of a relaxed one's name, claimed ok: the publisher's
\ own name test (part 4) sees the relaxed holder (H2).
s" tests/core/relaxed/taken-safe.ndjson" opened
4 own check-to
T{ ' claim 4 own by part -> outcome-invalid 0 lf-diag-recheck 4 }T
closed
\ A group's span: half of it, too much, and lies about its members.
: two ( -- ) s" tests/core/relaxed/partial-two.ndjson" opened 0 own check-to ;
: spans ( n -- ) lf-env-span! claim ;
: one-of ( -- ) 1 spans ;  : both ( -- ) 2 spans ;  : three ( -- ) 3 spans ;
: even ( -- d ) 0 own ;
: odd ( -- decl ) 1 own lf-input-decl ;
: fails-kind? ( xt -- flag )
  even by 0= swap outcome-invalid = and part 5 = swap lf-diag-recheck = and and ;
T{ two ' one-of fails-kind? closed -> true }T
T{ two ' three fails-kind? closed -> true }T
T{ two ' both even by 1 own class closed -> outcome-rejected lf-safety-partial lf-safety-partial }T
: lied ( x field-xt -- flag ) two odd swap execute ! ['] both fails-kind? closed ;
T{ lf-safety-safe ' lf-idecl-safety lied -> true }T
T{ lf-safety-unsafe ' lf-idecl-safety lied -> true }T
T{ lf-kind-theorem ' lf-idecl-kind lied -> true }T
T{ lf-kind-opaque ' lf-idecl-kind lied -> true }T
T{ 0 ' lf-idecl-block lied -> true }T
T{ -1 ' lf-idecl-value lied -> true }T
: twin ( -- flag )   \ the second member of the first's name (review L4)
  two even lf-input-name odd lf-idecl-name ! ['] both even by drop closed outcome-invalid = ;
T{ twin -> true }T

\ Both safe: a group of safe ones, however alike, has no mark to get and
\ must not be accepted (review M1).
: all-safe ( -- outcome class class )
  two lf-safety-safe even lf-input-decl lf-idecl-safety !
  lf-safety-safe odd lf-idecl-safety !  ['] both even by 1 own class closed ;
T{ all-safe -> outcome-invalid 0 0 }T
\ Claimed from its second member, the record saying one.
: from-second ( -- outcome class code part )
  two 1 even lf-input-decl lf-idecl-header lf-grp-members cells + !
  ['] one-of 1 own by part closed ;
T{ from-second -> outcome-invalid 0 lf-diag-recheck 5 }T
\ Members with other universe parameters, which the check would refuse.
: levels-lied ( -- outcome class code part )
  s" tests/core/relaxed/group-params.ndjson" opened even check-to
  ['] both even by part closed ;
T{ levels-lied -> outcome-invalid 0 lf-diag-recheck 5 }T
\ A group said to be rejected by B3 alone, which only a block can be.
: added ( -- ) 2 lf-env-span! true lf-env-added! outcome-rejected lf-env-finish ;
: group-added ( -- outcome class code part ) two ['] added even by part closed ;
T{ group-added -> outcome-invalid 0 lf-diag-recheck 5 }T
\ A block's member marked unsafe: no block is relaxed (R1); as it is, the
\ same claim passes.
: block-as ( safety -- outcome class )
  s" tests/core/relaxed/unsafe-self.ndjson" opened
  0 lf-input-decl lf-idecl-safety ! ['] both 0 by closed ;
T{ lf-safety-safe block-as lf-safety-unsafe block-as -> outcome-ok 0 outcome-invalid 0 }T

\ The check's own four rules, each with Lean's reason (the publisher after
\ it would only call the claim invalid).
: ruled ( c-addr u -- outcome class code ) opened 0 own check-to 0 own checked lf-diag-code@ closed ;
T{ s" tests/core/relaxed/group-safe.ndjson" ruled -> outcome-rejected 0 lf-diag-group-safe }T
T{ s" tests/core/relaxed/group-mixed.ndjson" ruled -> outcome-rejected 0 lf-diag-group-mixed }T
T{ s" tests/core/relaxed/group-params.ndjson" ruled -> outcome-rejected 0 lf-diag-group-params }T
T{ s" tests/core/relaxed/group-twice.ndjson" ruled -> outcome-rejected 0 lf-diag-group-twice }T

\ ---- Records that are no group: invalid by the check itself, nothing marked.
: group-head ( -- addr ) even lf-input-decl lf-idecl-header ;
\ The check itself says so (bad-argument), not the publisher after it.
: head-lied ( x k -- outcome class code )
  two cells group-head + ! even checked lf-diag-code@ closed ;
T{ 0 lf-grp-members head-lied -> outcome-invalid 0 lf-diag-bad-argument }T
T{ -1 lf-grp-members head-lied -> outcome-invalid 0 lf-diag-bad-argument }T
T{ 100 lf-grp-members head-lied -> outcome-invalid 0 lf-diag-bad-argument }T
T{ 3 lf-grp-members head-lied -> outcome-invalid 0 lf-diag-bad-argument }T     \ third is another group's
T{ 0 lf-hdr-first head-lied -> outcome-invalid 0 lf-diag-bad-argument }T
T{ 0 lf-grp-mutual head-lied -> outcome-invalid 0 lf-diag-bad-argument }T      \ two given alone
: alone-lied ( x field-xt -- outcome class )
  s" tests/core/relaxed/unsafe-self.ndjson" opened even check-to
  even lf-input-decl swap execute ! even checked closed ;
T{ lf-kind-theorem ' lf-idecl-kind alone-lied -> outcome-invalid 0 }T
T{ lf-kind-quotient ' lf-idecl-kind alone-lied -> outcome-invalid 0 }T
T{ lf-safety-safe ' lf-idecl-safety alone-lied -> outcome-invalid 0 }T
T{ -1 ' lf-idecl-value alone-lied -> outcome-invalid 0 }T
\ Without the record it is skipped, as a file of lean4export's is (R11); its
\ name stays taken, for a member of a group too: refused, not invalid (H5).
T{ 0 ' lf-idecl-block alone-lied -> outcome-rejected 0 }T
: skipped-name ( -- skipped? outcome class code )
  s" tests/core/relaxed/taken.ndjson" opened 3 own check-to closed
  s" tests/core/relaxed/taken.ndjson" opened 0 own check-to
  0 0 own lf-input-decl lf-idecl-block ! 3 own check-to
  0 own slot lf-slot-skipped? 3 own checked lf-diag-code@ closed ;
T{ skipped-name -> true outcome-rejected 0 lf-diag-already-declared }T
\ Files: a group broken off, or marks that do not follow each other.
: refused ( c-addr u -- outcome ) file! fed unread ;
T{ s" tests/core/relaxed-bad/broken-off.ndjson" refused -> outcome-invalid }T
T{ s" tests/core/relaxed-bad/unmarked.ndjson" refused -> outcome-invalid }T
T{ s" tests/core/relaxed-bad/alone-inside.ndjson" refused -> outcome-invalid }T
T{ s" tests/core/relaxed-bad/unknown-word.ndjson" refused -> outcome-invalid }T
T{ s" tests/core/relaxed-bad/forward.ndjson" refused -> outcome-ok }T

\ ---- Stopped checks are never marked. By memory: every limit from 1 on,
\ until the group passes; by fuel: likewise; by a refused allocation.
variable passed  variable stopped  variable wrong
: tally ( outcome class expected-xt -- )
  >r dup if 2drop 1 passed +! r> drop else drop r> execute if 1 stopped +! else 1 wrong +! then then ;
: tally0 ( -- ) 0 passed ! 0 stopped ! 0 wrong ! ;
: is-full? ( outcome -- flag ) outcome-full = ;
: is-spent? ( outcome -- flag ) outcome-exhausted = ;
: half-marked? ( -- flag ) even class 0<> 1 own class 0<> <> ;
: marked-check ( -- outcome class ) even checked half-marked? if 1 wrong +! then ;
: by-memory ( -- )
  tally0 1 begin two dup lf-meter-limit! marked-check 0 lf-meter-limit!
    ['] is-full? tally closed 2* passed @ until drop ;
T{ by-memory passed @ wrong @ stopped @ 5 > -> 1 0 true }T
: by-fuel ( -- )
  tally0 0 begin two dup lf-check-budget marked-check ['] is-spent? tally closed
    1+ passed @ until drop ;
T{ by-fuel passed @ wrong @ stopped @ 20 > -> 1 0 true }T
\ The members share one budget: what the first's type left is what the
\ second begins with, and less than was given.
variable fuel-given  variable fuel-left
: heads ( -- )
  lf-mut-restart must-ok 2 lf-env-span! lf-check-left @ fuel-given !
  0 lf-mut-head must-ok lf-check-left @ fuel-left !
  lf-minfer-fuel @ fuel-left @ = fuel-left @ fuel-given @ < and
  if outcome-ok else outcome-invalid then lf-env-finish ;
: shared ( -- outcome class ) two ['] heads even by closed ;
T{ shared -> outcome-rejected lf-safety-partial }T
\ After a member's header the scratch is what it was before it, and the
\ tables are empty: the first value cannot find what was kept while the
\ names were hidden.
variable head-left  variable head-kept
: left-over ( -- )
  lf-mut-restart must-ok 2 lf-env-span!  lf-check-stores
  0 lf-mut-head must-ok  lf-check-stores swap - head-left !  lf-caches-entries head-kept !
  outcome-invalid lf-env-finish ;
T{ two ' left-over even by closed 2drop  head-left @ head-kept @ -> 0 0 }T
\ A member's steps begin with empty tables, whatever the ones before kept.
variable filled
: member-anew ( -- )
  lf-mut-restart must-ok 2 lf-env-span!
  2 ['] lf-mut-head ok-each must-ok  2 lf-env-shown!  0 lf-mut-body must-ok
  lf-caches-entries filled !  1 lf-mut-member lf-caches-entries head-kept !
  outcome-invalid lf-env-finish ;
T{ two ' member-anew even by closed 2drop  filled @ 0> head-kept @ -> true 0 }T
\ A name the group shows is in Lean's environment by then, so one at the
\ head of what a projection projects from is not unknown; while the types
\ are checked it is hidden, and is (iota.fs, lf-iota-proj-known).
: own-constant ( -- node )
  even lf-input-decl lf-idecl-name @ lf-name-generation @ 0 0 lf-cref-new must
  lf-cterm-new must drop ;
variable head-shown  variable head-hidden
: own-heads ( -- )
  2 lf-env-span!  own-constant lf-iota-proj-known head-hidden !
  2 lf-env-shown! own-constant lf-iota-proj-known head-shown !
  outcome-invalid lf-env-finish ;
T{ two ' own-heads even by closed 2drop  head-hidden @ head-shown @
   -> outcome-rejected outcome-ok }T
\ The slabs a check of a group grows, given back before each run: a warm
\ context allocates nothing.
: anew ( slab -- )
  dup slab-unit over slab-limit rot dup slab-free slab-init ok? must ;
: chilled ( -- ) lf-cand-deps anew  lf-cand-looks anew  lf-whnf-args anew  lf-whnf-pairs anew ;
: by-heap ( -- )
  tally0 1 begin two chilled dup heap-refusals ! marked-check heap-refusals @ >r 0 heap-refusals !
    ['] is-full? tally closed 1+ r> until drop ;
T{ by-heap passed @ 0> wrong @ stopped @ 0> -> true 0 true }T

\ A group whose second value is refused: no mark, no record; both names are
\ free again (A4; refused-frees, whose verdicts Lean gave).
s" tests/core/relaxed/refused-frees.ndjson" opened
0 own check-to
T{ 0 own checked 1 own slot lf-slot-outcome@ 1 own class
   -> outcome-rejected 0 outcome-rejected 0 }T
T{ 0 own slot lf-slot-decl lf-idecl-name @ 1 own slot lf-slot-decl lf-idecl-name @ -> 0 0 }T
T{ 2 own checked 3 own checked -> outcome-ok 0 outcome-rejected lf-safety-partial }T
closed

\ ---- Unfolding without end (A8): p := p, asked for its value by a
\ comparison: never marked. Its name's holder is undecided, so a later safe
\ p is unknown, not accepted.
: endless ( -- outcome class outcome )
  s" tests/core/relaxed/endless.ndjson" opened 100000 lf-check-budget
  0 own check-to 0 own checked fuel lf-check-budget 2 own checked drop closed ;
T{ endless -> outcome-exhausted 0 outcome-unknown }T

\ ---- A constant with a built-in's name (A5): an unsafe Nat, then a safe
\ literal of it.
: built-in ( -- outcome class outcome code )
  s" tests/core/relaxed/builtin-name.ndjson" opened
  0 checked 1 checked drop lf-diag-code@ closed ;
T{ built-in -> outcome-rejected lf-safety-unsafe outcome-rejected lf-diag-uses-unsafe }T

\ ---- T1: without the relaxed declarations (their group records taken off,
\ so that they are skipped) every accepted one is accepted alike: the
\ same outcome, axioms, dependencies and lookups.
\ (A name a relaxed one took stays taken by the skipped one.)
64 constant most
create kept-facts most 4 * cells allot
: facts ( d -- outcome axioms deps looks )
  slot dup lf-slot-outcome@ over lf-slot-axioms @ 2 pick lf-slot-count @ 3 roll lf-slot-looked @ ;
: kept-at ( d -- addr ) 4 * cells kept-facts + ;
: keep ( d -- ) dup >r facts r> kept-at tuck 3 cells + ! tuck 2 cells + ! cell-pair! ;
: as-kept? ( d -- flag )
  dup >r facts r> kept-at tuck 3 cells + @ = >r tuck 2 cells + @ = >r cell-pair@ d= r> r> and and ;
create was-relaxed most cells allot   \ by declaration, in the first run
variable relaxed#
: keep-all ( -- )
  lf-input-count dup most > throw 0 ?do i keep
    i class dup was-relaxed i cells + ! 0<> 1 and relaxed# +! loop ;
: ungrouped ( -- )
  lf-input-count 0 ?do was-relaxed i cells + @ if 0 i lf-input-decl lf-idecl-block ! then loop ;
: same-accepted? ( d -- flag )
  dup kept-at @ ok? over slot lf-slot-accepted? <> if drop false exit then
  dup slot lf-slot-accepted? if as-kept? else drop true then ;
\ Every declaration LeanForth accepts in a file, with the relaxed ones and
\ without: slots accepted in one run and not alike in the other.
: apart ( c-addr u -- n )
  2dup opened all-checked keep-all closed
  opened ungrouped all-checked 0 lf-input-count 0 ?do i same-accepted? 0= 1 and + loop closed ;
T{ 0 relaxed# ! s" tests/core/relaxed/taken.ndjson" apart s" tests/core/relaxed/mode-back.ndjson" apart
   s" tests/core/relaxed/unsafe-dropped.ndjson" apart s" tests/core/relaxed/unsafe-type.ndjson" apart
   s" tests/core/relaxed/taken-safe.ndjson" apart s" tests/core/relaxed/generated-free.ndjson" apart
   s" tests/core/relaxed/group-mixed.ndjson" apart relaxed# @ 8 > -> 0 0 0 0 0 0 0 true }T

\ ---- The readers around the kernel: none says accepted.
\ A verdict as reports count, name and exit with it.
: told ( -- verdict verdict' ) s" tests/core/relaxed/unsafe-chain.ndjson" opened all-checked
  0 own verdict-of 3 own verdict-of closed ;
T{ told -> relaxed outcome-rejected }T
T{ relaxed verdict-name s" relaxed" compare relaxed verdict>code -> 0 exit-accepted }T
\ What is printed, unsafe and partial, compared with what it must say; the
\ line itself where the host can give a word's output (Gforth 1.0).
: worded? ( c-addr u class -- flag ) lf-relaxed-text compare 0= ;
T{ s" relaxed (unsafe); proves nothing" lf-safety-unsafe worded?
   s" relaxed (partial); proves nothing" lf-safety-partial worded? -> true true }T
[undefined] >string-execute 0= [if]
: printed ( d -- c-addr u ) ['] lf-check-verdict. >string-execute ;
: said? ( c-addr u file-addr file-u -- flag )
  opened all-checked 0 own printed 2swap compare 0= closed ;
T{ s" relaxed (unsafe); proves nothing" s" tests/core/relaxed/unsafe-self.ndjson" said?
   s" relaxed (partial); proves nothing" s" tests/core/relaxed/partial-two.ndjson" said?
   -> true true }T
[then]
\ The reader without groups (cin) says why it stops, for a definition and an
\ opaque declaration (well-formed files, relaxed by the kernel's own reader).
: cin-refused? ( c-addr u -- flag )
  cin-read outcome-unsupported = cin-error s" a declaration of a relaxed group" search
  nip nip >r 2drop drop r> and ;
T{ s" tests/core/relaxed-bad/marked-def.ndjson" cin-refused?
   s" tests/core/relaxed-bad/marked-opaque.ndjson" cin-refused? -> true true }T
: first-class ( c-addr u -- outcome class ) opened 0 checked closed ;
T{ s" tests/core/relaxed-bad/marked-def.ndjson" first-class -> outcome-rejected lf-safety-unsafe }T
T{ s" tests/core/relaxed-bad/marked-opaque.ndjson" first-class
   -> outcome-rejected lf-safety-unsafe }T
\ The snapshot's writer refuses a file with one.
create snap /snap allot
: not-saved ( -- outcome )
  s" tests/core/relaxed/unsafe-self.ndjson" opened all-checked cs stage-seal drop
  snap snap-begin ok? must s" /nonexistent/never-written" fuel cs snap snap-save
  snap snap-free closed ;
T{ not-saved -> outcome-unsupported }T
\ Without check-mutual.fs a group is not supported, and not marked.
: no-group ( -- outcome class )
  ['] lf-check-no-group is lf-check-group
  s" tests/core/relaxed/unsafe-self.ndjson" opened 0 own checked closed
  ['] lf-mut-check is lf-check-group ;
T{ no-group -> outcome-unsupported 0 }T
\ A group begun while members of an inductive block are still to come.
variable left   \ members said to be left before the marked declaration
: marked-next? ( d -- flag )
  1+ dup cs stage-decls u< if cs staged-group@ 0<> else drop false then ;
: still-two ( d before after -- )
  2drop marked-next? if left @ cf feed-members ! then ;
: inside-block ( -- outcome )
  s" tests/core/relaxed/unsafe-self.ndjson" file! loaded ok? must
  cs cf 0 ['] still-two lf-feed-hooked unread ;
T{ 0 left ! inside-block 2 left ! inside-block -> outcome-ok outcome-invalid }T
\ Conversion finds a member by its own name while the values are checked,
\ never as a structure; a slot that is not usable has no value to unfold.
variable seen
: asks-own ( -- )
  lf-mut# lf-env-span! lf-mut# lf-env-shown!
  lf-env-limit lf-input-name dup lf-dq-named ok? swap lf-env-limit lf-input-decl = and
  swap lf-dq-structure ok? swap 0= and and seen ! outcome-rejected lf-env-finish ;
: asked ( xt k -- outcome class seen )   \ xt as the check of own declaration k
  false seen ! s" tests/core/relaxed/unsafe-chain.ndjson" opened
  own dup check-to by seen @ lf-env-spent? 0= and closed ;
T{ ' asks-own 0 asked -> outcome-rejected 0 true }T
: asks-refused ( -- )
  0 0 own lf-whnf-slot-delta nip ok? 0= seen ! outcome-rejected lf-env-finish ;
T{ ' asks-refused 3 asked -> outcome-rejected 0 true }T

T{ depth -> 0 }T
bye
