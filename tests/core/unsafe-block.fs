\ Tests of unsafe inductive blocks in the kernel (ADR 0023, Amendment 1). The verdicts beside
\ pinned Lean are tests/core/relaxed.py's (its cases ind-*) and tests/kernel-calls's; here are
\ what a file cannot show or say:
\ - the mark: on a block of another kind, a mark for a group's member, one that no reader knows,
\   and none; every recursor there, or the block is refused (I5);
\ - the publisher alone, over claims that no check makes: a marked block is never accepted,
\   never kept for its recursors' sake (I4), and never without one of them;
\ - no safe check finds a slot of a block, by any lookup, whatever is claimed (I7);
\ - a check stopped by fuel, memory or a refused allocation marks nothing;
\ - no snapshot holds one (I12).
\ Test-only.
include relaxed-support.fs

\ ---- The mark. K : Prop | mk : K, with its recursor, unsafe; then axiom s : K, safe (0 to 3).
: first-of ( c-addr u -- outcome class code ) opened 0 checked lf-diag-code@ closed ;
: shapeless ( c-addr u -- flag )   \ refused as no block, nothing marked
  first-of lf-diag-block-shape = swap 0= and swap outcome-invalid = and ;
T{ s" tests/core/relaxed-bad/block.ndjson" first-of -> outcome-rejected lf-safety-unsafe 0 }T
T{ s" tests/core/relaxed-bad/block-safe.ndjson" shapeless
   s" tests/core/relaxed-bad/block-safe-type.ndjson" shapeless
   s" tests/core/relaxed-bad/block-safe-ctor.ndjson" shapeless
   s" tests/core/relaxed-bad/block-safe-rec.ndjson" shapeless -> true true true true }T
\ Unmarked, it is skipped, as Lean's replay of a file of lean4export's does.
T{ s" tests/core/relaxed-bad/block-unmarked.ndjson" first-of
   -> outcome-rejected 0 lf-diag-skipped }T
: refused ( c-addr u -- outcome ) file! fed unread ;
T{ s" tests/core/relaxed-bad/block-more.ndjson" refused
   s" tests/core/relaxed-bad/block-last.ndjson" refused
   s" tests/core/relaxed-bad/block-word.ndjson" refused
   -> outcome-invalid outcome-invalid outcome-invalid }T
\ Without its recursor, and with one that Lean does not make: refused whole. The safe axiom of
\ its type is not accepted, though the names of a safe block of such a kind are kept.
: last-of ( c-addr u -- outcome class outcome )
  opened all-checked 0 slot lf-slot-outcome@ 0 class lf-input-count 1- slot lf-slot-outcome@ closed ;
T{ s" tests/core/relaxed-bad/block-no-rec.ndjson" first-of
   -> outcome-invalid 0 lf-diag-recursors-missing }T
T{ s" tests/core/relaxed-bad/block-no-rec.ndjson" last-of -> outcome-invalid 0 outcome-unknown }T
T{ s" tests/core/relaxed-bad/block-wrong-rec.ndjson" last-of -> outcome-rejected 0 outcome-rejected }T
\ (The same block, safe and unmarked: B3 refuses the recursor and keeps the names.)
: all-safe ( -- )
  0 lf-input-decl lf-idecl-header 0 swap lf-hdr-mark cells + !
  3 0 do lf-safety-safe i lf-input-decl lf-idecl-safety ! loop ;
: safe-twin ( -- outcome outcome )
  s" tests/core/relaxed-bad/block-wrong-rec.ndjson" opened all-safe all-checked
  0 slot lf-slot-outcome@ 3 slot lf-slot-outcome@ closed ;
T{ safe-twin -> outcome-rejected outcome-ok }T

\ ---- What the slots of a block keep: the class for every member, no axioms, no acceptance.
: block-open ( -- ) s" tests/core/relaxed-bad/block.ndjson" opened ;
block-open
T{ 0 lf-input-decl lf-decl-mode 1 lf-input-decl lf-decl-mode 2 lf-input-decl lf-decl-mode
   3 lf-input-decl lf-decl-mode -> lf-safety-unsafe lf-safety-unsafe lf-safety-unsafe 0 }T
all-checked
T{ 0 class 1 class 2 class 3 class -> lf-safety-unsafe lf-safety-unsafe lf-safety-unsafe 0 }T
: kept-out? ( d -- flag )   \ neither accepted nor usable nor with axioms
  slot dup lf-slot-accepted? over lf-slot-usable? or swap lf-slot-axioms @ or 0= ;
T{ 3 ' kept-out? all? -> true }T
\ Every lookup of each member's name, in each mode.
: in-mode ( mode name -- outcome )
  lf-env-view drop swap lf-env-cand lf-cand-mode ! lf-env-lookup-pass nip lf-env-view drop ;
: found-by ( mode -- type ctor rec )
  >r r@ 0 lf-input-name in-mode r@ 1 lf-input-name in-mode r> 2 lf-input-name in-mode ;
T{ lf-safety-safe found-by -> outcome-rejected outcome-rejected outcome-rejected }T
T{ lf-safety-partial found-by -> outcome-rejected outcome-rejected outcome-rejected }T
T{ lf-safety-unsafe found-by -> outcome-ok outcome-ok outcome-ok }T
\ The names are taken for everyone.
: taken ( mode k -- outcome )
  lf-env-view drop swap lf-env-cand lf-cand-mode ! lf-input-name lf-env-limit lf-env-fresh ;
T{ 0 0 taken 0 1 taken 0 2 taken 2 0 taken
   -> outcome-rejected outcome-rejected outcome-rejected outcome-rejected }T
closed

\ ---- The publisher by itself.
: claimed ( n -- ) lf-env-span! claim ;
: whole ( -- ) 3 claimed ;
: by-claim ( xt -- outcome class code part ) 0 by part ;
\ Claimed ok by whoever: relaxed, never accepted.
T{ block-open ' whole 0 by closed -> outcome-rejected lf-safety-unsafe }T
\ Not whole; a safe member; a member of another kind.
: in-part ( -- ) 2 claimed ;
T{ block-open ' in-part by-claim closed -> outcome-invalid 0 lf-diag-recheck 5 }T
: member-lied ( k -- outcome class code part )
  block-open lf-input-decl lf-idecl-safety lf-safety-safe swap ! ['] whole by-claim closed ;
T{ 0 member-lied -> outcome-invalid 0 lf-diag-recheck 5 }T
T{ 1 member-lied -> outcome-invalid 0 lf-diag-recheck 5 }T
T{ 2 member-lied -> outcome-invalid 0 lf-diag-recheck 5 }T
\ Said to be refused for its recursors alone (I4), with a wrong recursor or a right one.
: added ( -- ) 3 lf-env-span! true lf-env-added! outcome-rejected lf-env-finish ;
: as-added ( c-addr u -- outcome class code part ) opened ['] added by-claim closed ;
T{ s" tests/core/relaxed-bad/block.ndjson" as-added -> outcome-invalid 0 lf-diag-recheck 5 }T
T{ s" tests/core/relaxed-bad/block-wrong-rec.ndjson" as-added
   -> outcome-invalid 0 lf-diag-recheck 5 }T
\ Without its recursor, and with a recipe that names an auxiliary type more (I5).
: short ( -- ) 2 claimed ;
T{ s" tests/core/relaxed-bad/block-no-rec.ndjson" opened ' short by-claim closed
   -> outcome-invalid 0 lf-diag-recheck 5 }T
: one-more ( -- ) 1 lf-recipe-aux-shift lshift lf-env-recipe! whole ;
T{ block-open ' one-more by-claim closed -> outcome-invalid 0 lf-diag-recheck 5 }T
\ The mark taken off: an unsafe member is no safe block's.
: unmark ( -- ) 0 0 lf-input-decl lf-idecl-header lf-hdr-mark cells + ! ;
T{ block-open unmark ' whole by-claim closed -> outcome-invalid 0 lf-diag-recheck 5 }T
\ A safe theorem over the block (s3 of ind-negative, over S), its mode forced while it looks:
\ the publisher looks again.
: named? ( c-addr u d -- flag ) lf-input-name lf-name-text compare 0= ;
: first-named ( c-addr u -- d ) 0 begin >r 2dup r@ named? 0= while r> 1+ repeat 2drop r> ;
: s3-open ( -- d )
  s" tests/core/relaxed/ind-negative.ndjson" opened s" s3" first-named dup check-to ;
: type-S ( -- name ) s" S" first-named lf-input-name ;
: forced ( mode -- ) lf-env-cand lf-cand-mode ! ;
: aside ( -- )
  lf-safety-unsafe forced type-S lf-env-lookup-pass 2drop lf-safety-safe forced claim ;
: depends ( -- )
  lf-safety-unsafe forced s" S" first-named lf-env-depend drop lf-safety-safe forced claim ;
T{ s3-open ' aside swap by part closed -> outcome-invalid 0 lf-diag-recheck 6 }T
T{ s3-open ' depends swap by drop closed -> outcome-invalid }T
T{ s3-open checked lf-diag-code@ closed -> outcome-rejected 0 lf-diag-uses-unsafe }T

\ ---- A check stopped is never marked: by memory, by fuel, by a refused allocation. S of
\ ind-nested: (List S -> Nat) -> S, with rec_1.
: nested-open ( -- ) s" tests/core/relaxed/ind-nested.ndjson" opened ;
nested-open  s" S" first-named constant S0  closed
: S-open ( -- ) nested-open S0 check-to ;
variable passed  variable stopped  variable wrong
: members-marked ( -- n ) 0 4 0 do S0 i + class 0<> 1 and + loop ;
: tally ( outcome class expected -- )
  members-marked dup 0<> swap 4 <> and if 1 wrong +! then
  >r dup if 2drop 1 passed +! r> drop else drop r> = if 1 stopped +! else 1 wrong +! then then ;
: tally0 ( -- ) 0 passed ! 0 stopped ! 0 wrong ! ;
: by-memory ( -- )
  tally0 1 begin S-open dup lf-meter-limit! S0 checked 0 lf-meter-limit!
    outcome-full tally closed 2* passed @ until drop ;
T{ by-memory passed @ wrong @ stopped @ 5 > -> 1 0 true }T
: by-fuel ( -- )
  tally0 0 begin S-open dup lf-check-budget S0 checked outcome-exhausted tally closed
    7 + passed @ until drop ;
T{ by-fuel passed @ wrong @ stopped @ 10 > -> 1 0 true }T
: by-heap ( -- )
  tally0 1 begin S-open dup heap-refusals ! S0 checked heap-refusals @ >r 0 heap-refusals !
    outcome-full tally closed 1+ r> until drop ;
T{ by-heap passed @ 0> wrong @ -> true 0 }T

\ ---- No snapshot has a place for one.
T{ s" tests/core/relaxed-bad/block.ndjson" not-saved -> outcome-unsupported }T

\ ---- No room for a binder of a field, which the walk to the field's end opens (I3): said,
\ not passed over. The walk alone, over S.mk's type, in a scope that is full.
: mk-pi ( -- pi ) S0 1+ lf-input-decl lf-idecl-type @ ;
: walk-mk ( -- outcome ) mk-pi lf-blk-to-end 0 lf-minfer-unbind ;
: scope-filled ( -- )
  begin lf-minfer-context-depth @ lf-minfer-fvars slab-capacity < while
    mk-pi lf-blk-open ok? must repeat ;
: crowded ( xt -- outcome ) scope-filled 1 heap-refusals ! execute 0 heap-refusals ! ;
T{ S-open S0 checked  walk-mk  ' walk-mk crowded closed
   -> outcome-rejected lf-safety-unsafe outcome-ok outcome-full }T
." unsafe-block: done" cr bye
