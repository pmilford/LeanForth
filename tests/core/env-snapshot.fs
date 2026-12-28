\ Tests of the lookup lists and of the snapshot's round trip at the Forth
\ level (plan task 6.2.5, step SN3; kernel/environment.fs "Lookups",
\ kernel/env-snapshot.fs, cli/check-run.fs). Built with the I2 assertion
\ (lf-env-i2-checks, defined before loading): every pinned export and the
\ other fixture exports are checked, and
\ - no check reads a slot that none of its recorded queries answered
\   (lf-i2-misses 0);
\ - every dependency of every published slot is a slot its lookups
\   answered;
\ - every check recorded at least its own name's query (N2), and the lists
\   are ascending and distinct;
\ - the snapshot written after the run, loaded into a new run, publishes
\   every slot with the same outcome, fields and lists, provenance saved,
\   and gives back each declaration's fuel and diagnostic;
\ - a check whose lookup list cannot grow (the context's slab limited) is
\   published full with diagnostic lookups-full (100), whatever it found.
\ The command line's tests (tests/cli/test_leanforth.py, Snapshots) cover
\ the files, their determinism and the planted faults. Test-only.

create lf-env-i2-checks   \ compiles the I2 assertion into environment.fs
include ../support/heap-watch.fs   \ the refusals at the end
require ../../src/load/checker.fs
require ../../src/cli/check-run.fs
include ../support/tester.fs
include ../support/checks.fs
include ../support/scratch.fs
decimal

s" leanforth-env-snapshot-test.lfsnap" scratch-file 2constant snap-file
\ The exports: the pinned ones with their manifests, then the fixtures.
create checked-exports
  s" tests/reference/composition.ndjson" 2,  s" tests/reference/constant-fixture.ndjson"
  2,
  s" tests/reference/identity.ndjson" 2,  s" tests/reference/poly-identity.ndjson" 2,
  s" tests/reference/type-identity.ndjson" 2,  s" tests/cli/chain.ndjson" 2,
  s" tests/cli/inductive.ndjson" 2,  s" tests/cli/irrelevance.ndjson" 2,
  s" tests/cli/nested.ndjson" 2,  s" tests/cli/sharing.ndjson" 2,
  s" tests/cli/sharing-universe.ndjson" 2,  s" tests/cli/unfold.ndjson" 2,
here checked-exports - 2 cells / constant checked#
create plain-exports
  s" tests/core/check-declaration-cases/composition-literal.ndjson" 2,
  s" tests/core/check-declaration-cases/composition-loose.ndjson" 2,
  s" tests/core/check-declaration-cases/composition-postulate.ndjson" 2,
  s" tests/core/check-declaration-cases/composition-twice.ndjson" 2,
  s" tests/core/check-declaration-cases/composition-unsafe.ndjson" 2,
  s" tests/core/check-declaration-cases/composition-wrong-argument.ndjson" 2,
  s" tests/core/check-declaration-cases/lambda-let.ndjson" 2,
  s" tests/core/check-declaration-cases/let-lambda.ndjson" 2,
  s" tests/core/check-declaration-cases/let-nondep.ndjson" 2,
  s" tests/core/check-declaration-cases/swap-max-far.ndjson" 2,
  s" tests/core/check-declaration-cases/swap-max.ndjson" 2,
  s" tests/core/ndjson-block.ndjson" 2,  s" tests/cli/jobs/dupl80.ndjson" 2,
  s" tests/cli/jobs/wide60.ndjson" 2,
here plain-exports - 2 cells / constant plain#
: export@ ( k table -- c-addr u ) swap 2* cells + 2@ ;

variable failures  0 failures !
: fails ( c-addr u -- ) ." FAILED: " type cr 1 failures +! ;
: must ( flag c-addr u -- ) rot if 2drop else fails then ;

\ ---- A fresh run, the I2 assertion and the lists.
: slot@ ( d -- slot ) lf-env lf-env-slot ;
: answers? ( d slot -- flag )
  false swap dup lf-slot-looked @ 0 ?do
    i over lf-slot-look nip lf-look-slot+1 3 pick 1+ = rot or swap
  loop drop nip ;
: deps-answered? ( d -- flag )
  slot@ true over lf-slot-count @ 0 ?do i 2 pick lf-dep-at 2 pick answers? and loop nip ;
: ascending? ( slot -- flag )
  true over lf-slot-looked @ 1 max 1 ?do
    i 1- 2 pick lf-slot-look drop i 3 pick lf-slot-look drop u< and
  loop nip ;
: own-name? ( d -- flag )
  dup lf-input-name lf-look-kinds * lf-look-fresh + swap slot@ false swap
  dup lf-slot-looked @ 0 ?do i over lf-slot-look drop 3 pick = rot or swap loop drop nip ;
: lists-ok? ( -- flag )
  true lf-input-count 0 ?do
    i deps-answered? and i slot@ ascending? and
  loop ;
: fresh ( c-addr u checked? -- )
  20000000 ck-start ck-load ok? s" load" must 0 lf-i2-misses ! ck-check
  ck-outcome ok? s" run" must ck-verdicts? s" view" must ;
: i2-and-lists ( c-addr u checked? -- )
  >r 2dup r> fresh lf-i2-misses @ 0= lists-ok? and
  if 2drop else ." I2 or lists: " fails then ;

\ ---- The round trip: the same outcome, fields and lists, provenance
\ saved; the same fuel and diagnostic.
create kept-then 4096 cells allot
: kept-cells ( -- n ) lf-input-count 4 * ;
: keep-then ( -- )
  kept-cells 4096 > abort" env-snapshot: too many declarations"
  lf-input-count 0 ?do
    i lf-env-outcome i 4 * cells kept-then + !  i ck-fuel-of i 4 * 1+ cells kept-then + !
    i ck-kept kept-code @ i 4 * 2 + cells kept-then + !
    i lf-env-axioms drop i 4 * 3 + cells kept-then + !
  loop ;
: same-now? ( d -- flag )
  dup lf-env-outcome over 4 * cells kept-then + @ =
  over ck-fuel-of 2 pick 4 * 1+ cells kept-then + @ = and
  over ck-kept kept-code @ 2 pick 4 * 2 + cells kept-then + @ = and
  over lf-env-axioms drop 2 pick 4 * 3 + cells kept-then + @ = and
  swap lf-env-origin lf-origin-saved = and ;
: reloaded ( -- )
  snap-file s" {}" ck-snapshot-save ok? s" save" must ck-release
  20000000 ck-start snap-file -1 ck-snapshot-load ok? s" snapshot load" must ck-check
  ck-outcome ok? s" snapshot run" must ck-verdicts? s" snapshot view" must ;
\ Every section is loaded, the last (the information) included: its text
\ is the one saved (review reuse-out B1, snap-loads).
: info-kept? ( -- flag ) ck-snap snap-info s" {}" compare 0= ;
: round-trip ( c-addr u checked? -- )
  fresh keep-then reloaded info-kept?
  lf-input-count 0 ?do i same-now? and loop s" round trip" must ck-release ;

: each-export ( xt -- )
  checked# 0 ?do i checked-exports export@ true 3 pick execute loop
  plain# 0 ?do i plain-exports export@ false 3 pick execute loop drop ;
' i2-and-lists each-export
T{ failures @ -> 0 }T
' round-trip each-export
T{ failures @ -> 0 }T
: own-names? ( -- flag ) true lf-input-count 0 ?do i own-name? and loop ;
s" tests/reference/constant-fixture.ndjson" true fresh
T{ own-names? 1 lf-env-origin -> true lf-origin-checked }T
\ A rejected declaration keeps its lookups too (a later import replays
\ them): composition-wrong-argument fails at inference, after N2.
s" tests/core/check-declaration-cases/composition-wrong-argument.ndjson" false fresh
T{ 0 lf-env-outcome 0 own-name? -> outcome-rejected true }T

\ ---- A lookup list that cannot grow: full (diagnostic 100), here the
\ fixture's third declaration, which looks up two names, the context's
\ slab limited to one entry; then the slab is given back its limit.
: looks-limited ( n -- ) lf-cand-looks slab-free 2 cells swap lf-cand-looks slab-init drop
  ;
1 looks-limited
20000000 ck-start s" tests/reference/constant-fixture.ndjson" true ck-load drop ck-check
ck-verdicts? drop
T{ 0 lf-env-outcome 2 lf-env-outcome 2 ck-kept kept-code @
   -> outcome-ok outcome-full lf-diag-lookups-full }T
2 cells slab-limit-max looks-limited
ck-release

\ ---- The reach table (kernel/verdict-version.fs; plan step 6.2.5c1):
\ the reach after a version is the union of the steps after it up to this
\ build's, each step once; a step without an entry reaches everything; the
\ window holds this build's version and the two before it. The entries of
\ steps 6-9 as proposed (SNAPSHOT_COMPATIBILITY.md section 5).
: vb ( -- v ) lf-verdict-version ;
T{ vb lf-verdict-reach vb 1+ lf-verdict-reach vb 5 + lf-verdict-reach -> 0 0 0 }T
T{ vb 1- lf-verdict-reach -> vb lf-vstep-bits }T
T{ vb 2 - lf-verdict-reach -> vb lf-vstep-bits vb 1- lf-vstep-bits or }T
T{ 1 lf-vstep-of 1 lf-vstep-bits vb 1+ lf-vstep-bits -> 0 reach-all reach-all }T
T{ 9 lf-vstep-bits 8 lf-vstep-bits 7 lf-vstep-bits 6 lf-vstep-bits
   -> reach-all reach-block-nested reach-block-any reach-block-any }T
T{ 2 lf-vstep-bits 7 lf-verdict-reach 5 lf-verdict-reach
   -> reach-scratch-names reach-all reach-block-nested or
      reach-all reach-block-nested or reach-block-any or }T
: carried? ( k -- flag ) vb swap - lf-verdict-carried? ;
T{ 0 carried? 1 carried? 2 carried? 3 carried? -1 carried? vb carried? -> false true true false
   false false }T
T{ 1 lf-window-oldest 3 lf-window-oldest lf-snapshot-window -> 1 1 2 }T
T{ lf-vsteps-known? lf-window-covered? -> true true }T
T{ vb lf-vstep-of lf-vstep-names vb lf-vstep-of lf-vstep-version -> 0 vb }T

\ ---- A slot's own fields as the loader reads them (review FRK F5): each
\ forged in turn just past what the checker writes is refused.
create forged sl-fields# u32s allot
: forged-clear ( -- ) forged sl-fields# u32s erase ;
: forged? ( u k -- flag ) forged-clear forged fld! forged sl-sane? ;
T{ 0 sl-outcome forged? outcome-full sl-outcome forged? -> true true }T
T{ outcome-full 1+ sl-outcome forged? -> false }T
T{ 7 sl-marks forged? 8 sl-marks forged? -> true false }T
T{ lf-allowlist-bits sl-axioms forged? snap-axiom-bits invert sl-axioms forged? -> true false }T
T{ lf-warn-indices lf-warn-rec or lf-warn-reflexive or lf-warn-nested or lf-warn-no-recursor or
   lf-warn-quot-record or sl-warnings forged? -> true }T
T{ snap-warn-limit sl-warnings forged? -> false }T
T{ lf-recipe-raw sl-recipe forged? lf-recipe-raw lf-recipe-large or sl-recipe forged? -> true true }T
T{ lf-recipe-large sl-recipe forged? 4 sl-recipe forged? -> false false }T
T{ 3 lf-recipe-aux-shift lshift sl-recipe forged? -> true }T
T{ 3 lf-recipe-aux-shift lshift lf-recipe-raw or sl-recipe forged? -> false }T
T{ 5 true lf-shape sl-shape forged? 0 false lf-shape sl-shape forged? -> true true }T
T{ lf-shape-rec sl-shape forged? 4 sl-shape forged? -> false false }T
T{ forged ' sl-sane? rs-checked -> false }T
\ An answer: an outcome and a slot below the span's first, or the holder
\ bit with ok; never the holder bit with another outcome, nor 7.
create forged-snap /snap allot  forged-snap /snap erase  5 forged-snap snap-head !
: answer? ( d outcome -- flag ) lf-look-answer forged-snap answer-ok? ;
: holder? ( d outcome -- flag ) lf-look-answer lf-look-holder or forged-snap answer-ok? ;
T{ 4 outcome-ok answer? 4 outcome-rejected answer? -1 outcome-full answer? -> true true true }T
T{ 5 outcome-ok answer? -1 7 answer? -> false false }T
T{ 4 outcome-ok holder? 4 outcome-rejected holder? 4 outcome-full holder? -> true false false }T

\ ---- The lookup layout, named once (environment.fs; review FRK B): a
\ key's name and kind; an answer's slot + 1 and its outcome or holder
\ bits; a new name or slot + 1 above the same low bits; up to the largest
\ name (below 2^27) and the one key beyond the input; a list entry.
: big-name ( -- n ) 1 27 lshift 1- ;
T{ 5 lf-look-other lf-look-key dup lf-look-name swap lf-look-kind -> 5 lf-look-other }T
T{ big-name lf-look-quot lf-look-key dup lf-look-name swap lf-look-kind -> big-name 8 }T
T{ lf-look-outside dup lf-look-name swap lf-look-kind -> 1 28 lshift 1- 15 }T
T{ 9 outcome-rejected lf-look-answer dup lf-look-slot+1 swap lf-look-outcome -> 10 4 }T
T{ -1 outcome-full lf-look-answer dup lf-look-slot+1 swap lf-look-outcome -> 0 6 }T
T{ 9 outcome-ok lf-look-answer lf-look-holder or lf-look-outcome -> lf-look-holder }T
T{ 5 lf-look-other lf-look-key 77 lf-look-renumber -> 77 lf-look-other lf-look-key }T
T{ 5 lf-look-quot lf-look-key big-name lf-look-renumber -> big-name lf-look-quot lf-look-key }T
T{ 9 outcome-unknown lf-look-answer 4 lf-look-reslot -> 3 outcome-unknown lf-look-answer }T
T{ 2 lf-look-holder lf-look-answer big-name lf-look-reslot lf-look-slot+1 -> big-name }T
T{ 5 lf-look-any lf-look-key 6 ' lf-look-renumber rs-checked -> 6 lf-look-any lf-look-key }T
T{ /look-entry -> 2 cells }T

\ ---- A key beyond the input as written (review FRK F4): without the
\ environment's tier of names or the canon tier, or for a number the
\ environment's tier does not hold, refused (invalid) and never read past
\ them; a name beyond made canon's keeps its kind.
s" tests/reference/constant-fixture.ndjson" true fresh
T{ lf-env-outer canon -> 0 0 }T
T{ 3 lf-look-kinds * canon-key -> -1 outcome-invalid }T
T{ lf-look-outside canon-key -> -1 outcome-invalid }T
s" tests/cli/nested.ndjson" true fresh
: top-outer ( -- key ) lf-env-outer tier-names cons-numbers 1- lf-look-kinds * lf-look-fresh + ;
T{ lf-env-outer 0<> canon -> true 0 }T
T{ top-outer canon-key -> -1 outcome-invalid }T
T{ snap-outers /outers erase ck-stage canon-tier -> outcome-ok }T
T{ top-outer canon-key swap lf-look-kinds 1- and -> outcome-ok lf-look-fresh }T
T{ lf-look-outside canon-key -> -1 outcome-invalid }T
outers-free ck-release

\ ---- The heap refusing (coverage COV2; tests/support/heap-watch.fs):
\ each allocation of a snapshot's save refused in turn is full; each of
\ its load (the run's context made first, then the refusal armed) is
\ full, or ok where the load does without the room (allocations 42-56
\ of the first load of tests/cli/inductive.ndjson today), never another
\ outcome; a save and a load with nothing refused are ok after.
s" tests/cli/inductive.ndjson" true fresh
: save ( -- outcome ) snap-file s" {}" ck-snapshot-save ;
: save-at ( k -- outcome left ) heap-refusals ! save heap-refusals @ 0 heap-refusals ! ;
: load-at ( k -- outcome left )
  20000000 ck-start heap-refusals ! snap-file -1 ck-snapshot-load
  heap-refusals @ 0 heap-refusals ! ck-release ;
\ The allocations a first run of xt ( k -- outcome left ) makes, and
\ whether each refused in turn gives full (ok when a later run, its
\ arrays grown by the first, no longer makes that allocation).
: made ( xt -- n ) max-n swap execute nip max-n swap - ;
: full-at? ( k xt -- flag ) execute 0= if outcome-full = else outcome-ok = then ;
: all-full? ( xt -- flag ) true over made 1+ 1 ?do i 2 pick full-at? and loop nip ;
T{ ' save-at made 0> ' save-at all-full? save -> true true outcome-ok }T
ck-release
: kept? ( outcome -- flag ) dup outcome-full = swap outcome-ok = or ;
: load-kept? ( -- flag )
  true ['] load-at made 1+ 1 ?do i load-at drop kept? and loop ;
T{ ' load-at made 0> load-kept? 1 load-at 0 load-at
   -> true true outcome-full 0 outcome-ok 0 }T
\ The same save for a slot of more than 32 dependencies (review reuse-k1
\ H1): tests/cli/jobs/fan40.ndjson's last declaration depends on 40
\ others (gen.py fan 40), so the save sorts its list through heap scratch
\ (lib/sort.fs above its cut-over of 32); each refusal, that scratch's
\ too, is full, never an unsorted list reported ok.
s" tests/cli/jobs/fan40.ndjson" false fresh
T{ ' save-at made 0> ' save-at all-full? save -> true true outcome-ok }T
ck-release

\ ---- The header's checks in order (review FRK C3), on a record in
\ memory: each refusal with its outcome and reason, the first only; an
\ older verdict version loads only when allowed, marked stale; a base with
\ a layer field set is unsupported; a layer must name its base.
create hs /snap allot
create hs-sha 32 allot  hs-sha 32 erase  7 hs-sha c!
: head-fresh ( -- ) hs snap-init 1000 hs snap-head! -1 hs snap-asked ! ;
: layer-fresh ( -- )
  hs snap-init true hs snap-layered ! hs-sha hs snap-base-sha 32 move
  1000 hs snap-head! -1 hs snap-asked ! hs-sha hs snap-expect ! ;
: why? ( c-addr u -- flag ) hs snap-why @ ?dup if count compare 0= else 2drop false then ;
: hs-header ( -- outcome ) hs snap-header ;
head-fresh
T{ hs-header hs snap-why @ hs snap-stale @ -> outcome-ok 0 false }T
head-fresh 0 sh-mark hs head!  2 sh-version hs head!
T{ hs-header s" not a LeanForth snapshot" why? -> outcome-invalid true }T
head-fresh 2 sh-version hs head!  0 sh-allow-bits hs head!
T{ hs-header s" format version" why? -> outcome-unsupported true }T
head-fresh lf-verdict-version 1+ sh-verdict hs head!
T{ hs-header s" verdict version" why? -> outcome-unsupported true }T
head-fresh 1 sh-verdict hs head!
T{ hs-header s" verdict version" why? hs snap-stale @ -> outcome-unsupported true false }T
true snap-stale-allowed !  head-fresh 1 sh-verdict hs head!
T{ hs-header hs snap-stale @ -> outcome-ok true }T
false snap-stale-allowed !
head-fresh 5 hs snap-asked !
T{ hs-header s" fuel" why? -> outcome-invalid true }T
head-fresh 1000 hs snap-asked !
T{ hs-header -> outcome-ok }T
head-fresh lf-allowlist-version 1+ sh-allow-version hs head!
T{ hs-header s" axiom allowlist" why? -> outcome-invalid true }T
head-fresh lf-allowlist-bits 1+ sh-allow-bits hs head!
T{ hs-header s" axiom allowlist" why? -> outcome-invalid true }T
head-fresh 1 sh-layers hs head!
T{ hs-header s" layer" why? -> outcome-unsupported true }T
head-fresh 1 15 hs head!
T{ hs-header s" layer" why? -> outcome-unsupported true }T
layer-fresh
T{ hs-header hs snap-why @ -> outcome-ok 0 }T
layer-fresh 2 sh-layers hs head!
T{ hs-header s" base snapshot of the layer" why? -> outcome-invalid true }T
layer-fresh 3 sh-base 7 + hs head!
T{ hs-header s" base snapshot of the layer" why? -> outcome-invalid true }T
head-fresh hs-sha hs snap-expect !
T{ hs-header s" base snapshot of the layer" why? -> outcome-invalid true }T
head-fresh
T{ hs ' snap-header rs-checked -> outcome-ok }T
\ The same through snap-open on a saved file (snap-checks after the
\ header): the run's fuel or the file's (-1) opens it, another is refused;
\ a base opened as a layer is refused, as is a missing file.
create hs-firsts 8 cells allot  hs-firsts 8 cells erase
: hs-done ( -- ) hs snap-close hs snap-free ;
s" tests/reference/constant-fixture.ndjson" true fresh
T{ snap-file s" {}" ck-snapshot-save -> outcome-ok }T
ck-release
T{ snap-file -1 hs snap-open hs snap-why @ -> outcome-ok 0 }T  hs-done
T{ snap-file 20000000 hs snap-open -> outcome-ok }T  hs-done
T{ snap-file 5 hs snap-open s" fuel" why? -> outcome-invalid true }T  hs-done
\ A base whose first number of a tier section (identity 21-28) is not 0
\ claims a layer's place: unsupported, the first and the eighth alike
\ (review FRK L1; fault frk-firsts-zero-short).
: firsts-forged ( k -- outcome )
  snap-file -1 hs snap-open drop 1 si-firsts rot + hs id! hs firsts-placed ;
T{ 0 firsts-forged s" layer" why? -> outcome-unsupported true }T  hs-done
T{ 7 firsts-forged s" layer" why? -> outcome-unsupported true }T  hs-done
T{ snap-file -1 hs snap-open hs firsts-placed -> outcome-ok outcome-ok }T  hs-done
T{ snap-file -1 hs-sha hs-firsts hs snap-layer-open s" base snapshot of the layer" why?
   -> outcome-invalid true }T  hs-done
T{ s" /nonexistent/leanforth.lfsnap" -1 hs snap-open -> outcome-invalid }T  hs snap-free

\ ---- Snapshots made by hand of relaxed declarations (ADR 0023 R13). A file
\ has no place for a mark or a group, so an honest one of them holds
\ skipped slots; these are saved from a run whose input was changed after
\ it was read, so that the file says accepted of what its own declarations
\ say is unsafe or partial. Each load is refused, nothing is accepted.
: nth-last ( k -- d ) lf-input-count swap - ;
: slot-out ( d -- outcome ) lf-env-outcome ;
: file-read ( c-addr u -- ) 20000000 ck-start false ck-load ok? s" hostile load" must ;
\ The input's group records gone, and the stage's marks, which the reader
\ of a file refuses (below).
: unmarked ( d -- )
  ck-stage staged-at staged-head dup u32@ 3 group-shift lshift invert and swap u32! ;
: input-ungrouped ( -- )
  lf-input-count 0 ?do i lf-input-decl dup lf-idecl-group if 0 over lf-idecl-block ! then drop loop ;
: ungrouped ( -- ) ck-stage stage-decls 0 ?do i unmarked loop input-ungrouped ;
: made-safe ( d -- ) lf-safety-safe swap lf-input-decl lf-idecl-safety ! ;
: made-axiom ( d -- )
  dup made-safe lf-input-decl lf-kind-axiom over lf-idecl-kind ! -1 swap lf-idecl-value ! ;
: hostile-saved ( -- )
  ck-check snap-file s" {}" ck-snapshot-save ok? s" hostile save" must ck-release ;
\ Load it, its slots changed by xt, and publish them.
: hostile-run ( xt -- )
  20000000 ck-start snap-file -1 ck-snapshot-load ok? s" hostile snapshot load" must
  execute ck-check lf-env-view drop ;
: slot-says ( outcome marks d -- )
  ck-snap snap-slot tuck sl-marks swap fld! sl-outcome swap fld! ;
: as-saved ( -- ) ;
: none-accepted? ( n -- flag ) true swap 1+ 1 ?do i nth-last slot-out ok? 0= and loop ;
\ unsafe-chain's own five: u, v and w unsafe, two theorems that rest on them.
: chain-saved ( -- )
  s" tests/core/relaxed/unsafe-chain.ndjson" file-read ungrouped
  5 nth-last made-axiom 4 nth-last made-safe 3 nth-last made-safe hostile-saved ;
\ A file whose declarations still carry the group mark is not read.
: marks-kept ( -- outcome )
  s" tests/core/relaxed/unsafe-chain.ndjson" file-read input-ungrouped hostile-saved
  20000000 ck-start snap-file -1 ck-snapshot-load ck-release ;
T{ marks-kept -> outcome-invalid }T
chain-saved
' as-saved hostile-run
T{ ck-outcome ok? 5 none-accepted? ck-snap snap-at @ lf-input-count - -> false true -5 }T
T{ 5 nth-last lf-env-relaxed 5 nth-last lf-input-decl lf-idecl-safety @ -> 0 lf-safety-unsafe }T
ck-release
\ The unsafe ones skipped, as an honest file says; the theorems accepted.
: slot-bare ( d -- )   \ no dependency, no axiom, as a skipped slot keeps
  ck-snap snap-slot 0 sl-deps 2 pick fld! 0 sl-axioms rot fld! ;
: chain-skipped ( -- )
  6 3 do outcome-rejected mark-skipped i nth-last slot-says i nth-last slot-bare loop ;
\ The slot, counted from the last, the load was refused at.
: refused-at ( -- k ) lf-input-count ck-snap snap-at @ - ;
' chain-skipped hostile-run
T{ ck-outcome ok? 5 none-accepted? refused-at -> false true 2 }T
ck-release
\ partial-two's own: even and odd, a group. Honest first: all skipped.
s" tests/core/relaxed/partial-two.ndjson" file-read ungrouped hostile-saved
' as-saved hostile-run
T{ ck-outcome 4 none-accepted? 4 nth-last lf-env-skipped? -> outcome-ok true true }T
ck-release
: half-accepted ( -- ) outcome-ok 0 4 nth-last slot-says ;
: both-accepted ( -- ) half-accepted outcome-ok mark-with 3 nth-last slot-says ;
' half-accepted hostile-run
T{ ck-outcome ok? 4 none-accepted? refused-at -> false true 4 }T
ck-release
' both-accepted hostile-run
T{ ck-outcome ok? 4 none-accepted? refused-at -> false true 4 }T
ck-release
T{ depth -> 0 }T
snap-file delete-file drop
\ The writer's site texts (review of cleanup-families-2, M2): a site seen
\ before is found by its pair (site, number) and its text kept once, so
\ the bytes hold "abc" and "xy" with their counts, 7, not "abc" twice.
create st1 3 c, char a c, char b c, char c c,
create st2 2 c, char x c, char y c,
T{ sites-init -> outcome-ok }T
T{ st1 site-of st2 site-of st1 site-of site-bytes slab-count
   -> 1 outcome-ok 5 outcome-ok 1 outcome-ok 7 }T
sites-free
\ No memory for the first of its two tables: said so, and nothing else is taken.
[defined] replace-word [if]
: no-slab ( size slab -- outcome ) 2drop outcome-full ;
' no-slab ' slab-open replace-word
T{ 7 sites-init -> 7 outcome-full }T
[then]
failures @ 0= [if] ." The lookup lists, I2 and the snapshot round trip hold." cr [then]
bye
