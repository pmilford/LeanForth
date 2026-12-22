\ Tests of the kernel's session where something refuses (slice 6a1): every
\ word of core/input-session.fs, import/stage-session.fs,
\ import/feed-session.fs, the sessions of core/names.fs and core/terms.fs,
\ the visible sets of kernel/environment.fs and kernel/env-session.fs,
\ with no session, a wrong state, a malformed step, a THROW, and the heap
\ refusing each request in turn. A step refused before its checks leaves
\ every count the session has as it was (whole-shape), and the same step
\ added again then gives the verdict it gives in a fresh session. No
\ refusal is ever an acceptance.
\ Steps: tests/core/session/*.ndjson. Test-only.
include ../support/heap-watch.fs
require ../../src/load/checker.fs
include ../support/tester.fs
include ../support/session-steps.fs
decimal

variable failures  0 failures !
: must ( flag c-addr u -- ) rot if 2drop else ." failed: " type cr 1 failures +! then ;

\ ---- Everything a step may change, as counts.
: tview ( -- view ) lf-term-view ;
: shape-cells ( -- x1 .. xn )
  lf-input-count lf-input-fingerprint lf-input-intact? lf-input-stepping?
  lf-env lf-env-length lf-levels store-count @ lf-crefs store-count @ lf-terms store-count @
  lf-term-live lf-lscope-context-count @ lf-more-count
  lf-lit-limbs slab-count lf-str-bytes slab-count
  tview lf-tview-leaves slab-count tview lf-tview-nodes htab-count
  tview lf-tview-fields htab-count tview lf-tview-binders htab-count
  kss kss-feed feed-copies# @ kss kss-feed feed-exprs-done @
  kss kss-feed feed-levels-done @ kss kss-feed feed-decls-done @
  kss-session-stage stage-decls kss-session-stage stage-sealed?
  tier-families 0 do i kss-session-stage stage-tier tier-family cons-numbers loop ;
23 tier-families + constant shape#
create shape-before shape# cells allot
: whole-shape ( -- ) shape-cells shape# 0 ?do shape-before i cells + ! loop ;
: shape-same? ( -- flag )
  shape-cells true shape# 0 ?do swap shape-before i cells + @ = and loop ;
: env-now? ( -- flag ) lf-env-current dup if nip then ;
\ The bits of the expressions copied: none beyond the ones fed.
: no-stray-bits? ( -- flag )
  true kss kss-feed dup feed-dirty slab-capacity cell-bits * swap feed-exprs-done @ ?do
    i kss kss-feed feed-dirty slab-base bit@ 0= and loop ;
: unchanged? ( -- flag ) shape-same? no-stray-bits? and ;
: fresh ( -- ) lf-env ?dup if lf-env-free drop then kss-close base-read session outcome-and
  ok? 0= abort" session-refusals: no session" ;
: staged ( c-addr u -- outcome ) step! ['] step-produce kss kss-stage stage-step ;
: fed ( -- outcome ) kss kss-feed lf-feed-step ;
: unfed ( -- outcome ) kss kss-feed lf-feed-unstep ;

\ ---- Without a session, and with a plain input.
create plain-feed /feed allot  plain-feed /feed erase
create a-mark /lf-tview-mark allot  a-mark /lf-tview-mark erase
create other-stage /stage allot  other-stage /stage erase
T{ kss-close kss-base# kss-ready? ' noop kss-ready -> 0 false outcome-invalid }T
T{ base-read two-stage plain-feed lf-feed -> outcome-ok outcome-ok }T
T{ lf-input-open lf-input-step lf-input-unstep
   -> outcome-invalid outcome-invalid outcome-invalid }T
T{ plain-feed lf-feed-step plain-feed lf-feed-unstep plain-feed feed-unstaged
   -> outcome-invalid outcome-invalid outcome-invalid }T
T{ ' noop two-stage stage-step two-stage stage-unstep -> outcome-invalid outcome-invalid }T
T{ 0 lf-term-live! a-mark lf-term-view-back -> outcome-invalid outcome-invalid }T
\ A session tier must be open, and over the input's; a term session needs
\ room in 32-bit term numbers and an empty store.
create a-tier /tier allot
T{ two-stage stage-tier lf-name-session two-stage stage-tier 8 lf-term-session
   -> outcome-invalid outcome-invalid }T
T{ two-stage stage-tier a-tier tier-extend a-tier -1 lf-term-session
   a-tier u32-mask lf-term-session -> outcome-ok outcome-invalid outcome-invalid }T
T{ a-tier lf-name-session lf-name-sessioned? -> outcome-ok true }T
lf-name-detach
T{ a-tier lf-name-session lf-name-sessioned? -> outcome-invalid false }T
\ Names attach only over a sealed tier.
T{ a-tier lf-name-attach lf-name-viewed? -> outcome-invalid false }T
a-tier tier-free  plain-feed feed-free
\ A session stage: over a sealed stage that is no session's.
create unsealed /stage allot  unsealed /stage erase
T{ unsealed other-stage stage-session -> outcome-invalid }T
T{ two-stage other-stage stage-session other-stage unsealed stage-session
   -> outcome-ok outcome-invalid }T
\ The feed refuses a session stage over another stage, or one whose tier
\ is sealed.
T{ other-stage other-stage plain-feed lf-feed-session -> outcome-invalid }T
other-stage stage-tier tier-seal drop
T{ two-stage other-stage plain-feed lf-feed-session -> outcome-invalid }T
lf-name-detach other-stage stage-free

\ ---- Steps out of order.
fresh whole-shape
T{ unfed lf-input-step lf-input-unstep -> outcome-invalid outcome-invalid outcome-invalid }T
T{ lf-input-open lf-input-open lf-input-intact? lf-input-stepping?
   -> outcome-ok outcome-invalid false true }T
\ While a step is open nothing runs: no add, no set, no environment.
T{ s" c1" 0 add 0 0 kss-set env-now?
   -> -1 0 outcome-invalid 0 outcome-invalid false }T
T{ lf-input-unstep lf-input-unstep unchanged? -> outcome-ok outcome-invalid true }T

\ ---- A step staged, fed and given back, each layer in turn: rich has a
\ universe parameter, a let, binders and an unused bound variable; lits
\ literals; dep-eq an inductive block.
: step-and-back? ( c-addr u -- flag )
  whole-shape staged fed unfed outcome-and outcome-and ok? unchanged? and ;
s" rich" step-and-back? s" rich given back" must
s" lits" step-and-back? s" lits given back" must
s" dep-eq" step-and-back? s" dep-eq given back" must
\ Staged but not fed, its nodes are not in use: a bound variable of the
\ step is not found in the tier, nor are its nodes read.
: unlive ( -- node ) lf-term-live 1+ ;
T{ s" rich" staged -> outcome-ok }T
T{ unlive lf-tin-valid? unlive lf-term-input-binder@ unlive lf-tin-binder?
   unlive lf-tin-leaf-node? 0 0 0 unlive lf-term-input-leaf
   -> false false false false outcome-invalid }T
T{ 40 lf-term-bvar swap lf-term-input? -> true false }T
T{ lf-input-rollback kss-session-stage stage-unstep unchanged? -> outcome-ok outcome-ok true }T
\ The live end: within the session's records, never below its first node.
T{ lf-term-live 1- 2 - lf-term-live! lf-term-base 1+ lf-term-live! lf-term-live 2 + lf-term-live!
   -> outcome-invalid outcome-invalid outcome-invalid }T
T{ a-mark /lf-tview-mark erase a-mark lf-term-view-back unchanged? -> outcome-invalid true }T
\ A step past the session's room is full, and given back.
: roomless ( -- outcome )
  tview lf-tview-base @ >r lf-term-live tview lf-tview-base !
  s" rich" staged drop fed r> tview lf-tview-base ! ;
T{ roomless unchanged? -> outcome-full true }T
\ An unfinished inductive block at the end of a step is refused; a step of
\ no line at all is no step (an export has a declaration).
fresh whole-shape
T{ 1 kss kss-feed feed-members ! fed 0 kss kss-feed feed-members ! unchanged?
   -> outcome-invalid true }T
T{ ' outcome-ok kss kss-stage stage-step unchanged? -> outcome-invalid true }T
\ A step fed with no declaration ends and is given back.
T{ fed unfed unchanged? -> outcome-ok outcome-ok true }T

\ ---- THROWs: from the producer, and from a hook of the feed. The step is
\ given back and the THROW passes on.
: thrower ( i*x -- ) -77 throw ;
: half-step ( -- outcome )   \ the step's lines, then a THROW
  step-produce drop thrower ;
whole-shape
s" rich" step!
T{ ' half-step kss kss-stage ' stage-step catch nip nip unchanged? -> -77 true }T
: with-decl-hook ( xt -- outcome code )
  kss kss-feed feed-decl-hook !
  ['] fed catch dup if -1 swap then 0 kss kss-feed feed-decl-hook ! ;
T{ s" rich" staged ' thrower with-decl-hook nip unchanged? -> outcome-ok -77 true }T
\ kss-add passes a producer's THROW on, the session as before.
T{ ' half-step 0 ' kss-add catch nip nip unchanged? -> -77 true }T
T{ s" rich" 0 add -> 6 1 outcome-ok }T

\ ---- A heap that refuses each request in turn: each step in a fresh
\ session, the k-th allocation refused, until a run reaches no refusal.
\ A run that added no slot is full and changed nothing; the same step then
\ gives a fresh session's verdict.
variable sweep-verdict   \ the step's verdict with nothing refused
variable fulls   variable bads
: bad+ ( -- ) 1 bads +! ;
: refused-add ( c-addr u k -- n outcome fired? )
  heap-refusals ! 0 add rot drop heap-refusals @ 0= 0 heap-refusals ! ;
: judge-refused ( outcome -- )
  1 fulls +! outcome-full <> if bad+ then unchanged? 0= if bad+ then ;
: judge-checked ( outcome -- )   \ refused during or after the checks, or not at all
  dup sweep-verdict @ = swap outcome-full = or 0= if bad+ then ;
: again-ok? ( c-addr u -- flag ) 0 add nip nip sweep-verdict @ = ;
: sweep-one ( c-addr u k -- fired? )
  fresh whole-shape >r 2dup r> refused-add >r swap if judge-checked 2drop else
    judge-refused again-ok? 0= if bad+ then then r> ;
: sweep ( c-addr u -- )
  0 fulls ! 0 bads ! fresh 2dup 0 add nip nip sweep-verdict !
  2dup type ." : verdict " sweep-verdict @ .
  1 begin >r 2dup r@ sweep-one r> swap while 1+ repeat
  . ." runs, " fulls @ . ." refused before the checks" cr 2drop
  bads @ 0= fulls @ 0> and s" a refused step is full, changes nothing and can be added again" must ;
s" c1" sweep  s" rich" sweep  s" lits" sweep  s" dep-eq" sweep
