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
: ctoggle ( mask c-addr -- ) tuck c@ xor swap c! ;
: must ( flag c-addr u -- ) rot if 2drop else ." failed: " type cr 1 failures +! then ;

\ ---- Everything a step may change, as counts.
: tview ( -- view ) lf-term-view ;
\ The nodes that have a leaf entry, over all that the array of them reaches.
: nodes-placed ( -- n )
  0 tview lf-tview-nodes sparse-index-part nip 16 * 0 ?do
    i tview lf-tview-nodes sparse@ if 1+ then loop ;
: shape-cells ( -- x1 .. xn )
  lf-input-count lf-input-fingerprint lf-input-intact? lf-input-stepping?
  lf-env lf-env-length lf-levels store-count @ lf-crefs store-count @ lf-terms store-count @
  lf-term-live lf-lscope-context-count @ lf-more-count
  lf-lit-limbs slab-count lf-str-bytes slab-count
  tview lf-tview-leaves slab-count nodes-placed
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
   a-tier u32-mask lf-term-session a-tier max-n lf-term-session
   -> outcome-ok outcome-invalid outcome-invalid outcome-invalid }T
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
every value open-set
T{ lf-input-open lf-input-open lf-input-intact? lf-input-stepping?
   -> outcome-ok outcome-invalid false true }T
\ While a step is open nothing runs: no add, no set, no environment.
T{ s" c1" open-set add 0 0 0 kss-set env-now?
   -> -1 0 outcome-invalid 0 outcome-invalid false }T
T{ lf-input-unstep lf-input-unstep unchanged? -> outcome-ok outcome-invalid true }T

\ ---- A context with a session borrows no view, another's of the same tier either: a step taken
\ back would write into the lender's node array.
: lender ( -- ctx )   \ a context that the session's input is fed to
  context-new throw dup context-use two-stage plain-feed lf-feed ok? s" the lender is fed" must
  context-main context-use ;
lender value a-lender
whole-shape
T{ lf-term-session? a-lender lf-term-borrow unchanged? tview lf-tview-borrowed @
   -> true outcome-invalid true 0 }T
\ Nor does a context that borrowed take a session: the session's tier is over the one it
\ reads, and without the borrowing it is taken.
kss-session-stage stage-tier constant session-tier   \ (asked in this context)
: session-asked ( borrow? -- borrowed outcome )
  context-new throw dup context-use >r  two-stage stage-tier lf-term-attach throw
  if a-lender lf-term-borrow else outcome-ok then
  session-tier 8 lf-term-session  context-main context-use r> context-free throw ;
T{ true session-asked  false session-asked
   -> outcome-ok outcome-invalid outcome-ok outcome-ok }T
a-lender context-free throw  plain-feed feed-free

\ ---- A step staged, fed and given back, each layer in turn: rich has a
\ universe parameter, a let, binders and an unused bound variable; lits
\ literals; dep-eq an inductive block.
: step-and-back? ( c-addr u -- flag )
  whole-shape staged fed unfed outcome-and outcome-and ok? unchanged? and ;
s" rich" step-and-back? s" rich given back" must
s" lits" step-and-back? s" lits given back" must
s" dep-eq" step-and-back? s" dep-eq given back" must
\ The step's fingerprint reads what the step added: one bit changed in a
\ literal's limb or byte, in an expression, in a name's record, in the
\ last record of a store, in a reference's universe arguments or in the
\ inductive data gives another one.
fresh
T{ s" lits" staged fed -> outcome-ok outcome-ok }T
: told-apart? ( addr -- flag )
  lf-input-step-print >r 1 over ctoggle lf-input-step-print swap 1 swap ctoggle
  r@ <> lf-input-step-print r> = and ;
: last-name ( -- addr ) lf-name-numbers 1- lf-name-tier name-record quad-data ;
T{ lf-lit-limbs slab-top 1- told-apart? lf-str-bytes slab-top 1- told-apart? -> true true }T
T{ lf-term-live 2 - lf-tin-session-at told-apart? last-name told-apart? -> true true }T
T{ unfed -> outcome-ok }T
: last-record ( store -- addr ) dup store-count @ 1- swap store-slot ;
: last-pair ( -- addr ) lf-cref-input-pairs 1- 2* cells + ;
T{ s" dep-eq" staged fed lf-levels last-record told-apart? lf-crefs last-record told-apart?
   lf-inputs last-record told-apart? -> outcome-ok outcome-ok true true true }T
T{ last-pair told-apart? lf-more-count 1- lf-more-cell told-apart? unfed
   -> true true outcome-ok }T
T{ s" mdata-app" staged fed lf-terms last-record told-apart? unfed
   -> outcome-ok outcome-ok true outcome-ok }T
fresh whole-shape
\ The name index forgets a step of one declaration given back.
T{ s" c1" staged fed 6 lf-input-name dup lf-input-newest swap unfed swap lf-input-newest
   -> outcome-ok outcome-ok 6 outcome-ok -1 }T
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
lf-diag-clear
T{ roomless unchanged? -> outcome-full true }T
: room-told? ( -- flag )   \ the numbers: more expressions than there may be
  lf-diag@ lf-diag-session-room = nip >r 2dup > swap 0> and nip r> and ;
T{ room-told? -> true }T
\ The room is exact: a step that needs all of it is fed, and with one
\ expression less it is full; the step is then given back.
: fed-in ( less -- outcome )   \ rich fed in the room it needs, less that many
  s" rich" staged drop  tview lf-tview-base @ >r
  kss kss-feed feed-exprs# swap - 2* tview lf-tview-base !
  fed  r> tview lf-tview-base ! ;
T{ 1 fed-in unchanged? -> outcome-full true }T
T{ 0 fed-in unfed unchanged? -> outcome-ok outcome-ok true }T
\ A constant nobody declares is refused when the step is sealed: invalid,
\ no slot (one a step of another branch declared is the check's to miss:
\ rejected, tests/core/env-session.fs's u in {c'}).
T{ s" unknown" staged unchanged? -> outcome-invalid true }T
: seal-why ( -- c-addr u ) kss-session-stage stage-error 2>r 2drop drop 2r> ;
T{ seal-why s" unknown constant" search nip nip -> true }T
\ An unfinished inductive block at the end of a step is refused; a step of
\ no line at all is no step (an export has a declaration).
fresh whole-shape
T{ 1 kss kss-feed feed-members ! fed kss kss-feed feed-members @ unchanged?
   -> outcome-invalid 0 true }T
T{ ' outcome-ok kss kss-stage stage-step unchanged? -> outcome-invalid true }T
\ A step fed with no declaration ends and is given back.
T{ fed unfed unchanged? -> outcome-ok outcome-ok true }T
\ A fed step is given back only while it is the stage's last: not when
\ another was staged since, though it was refused and given back itself,
\ and though neither added an expression.
T{ s" c1" staged fed s" c1-name" staged fed -> outcome-ok outcome-ok outcome-ok outcome-ok }T
whole-shape
T{ s" unknown" staged unfed unchanged? -> outcome-invalid outcome-invalid true }T
fresh whole-shape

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
T{ ' half-step every ' kss-add catch nip nip unchanged? -> -77 true }T
T{ s" rich" every add -> 6 1 outcome-ok }T

\ ---- A heap that refuses each request in turn: each step in a fresh
\ session, the k-th allocation refused, until a run reaches no refusal.
\ A run that added no slot is full and changed nothing; the same step then
\ gives a fresh session's verdict.
variable sweep-verdict   \ the step's verdict with nothing refused
variable fulls   variable bads
: bad+ ( -- ) 1 bads +! ;
: refused-add ( c-addr u k -- n outcome fired? )
  every swap heap-refusals ! add rot drop heap-refusals @ 0= 0 heap-refusals ! ;
: judge-refused ( outcome -- )
  1 fulls +! outcome-full <> if bad+ then unchanged? 0= if bad+ then ;
: judge-checked ( outcome -- )   \ refused during or after the checks, or not at all
  dup sweep-verdict @ = swap outcome-full = or 0= if bad+ then ;
: again-ok? ( c-addr u -- flag ) every add nip nip sweep-verdict @ = ;
: sweep-one ( c-addr u k -- fired? )
  fresh every drop whole-shape >r 2dup r> refused-add >r swap if judge-checked 2drop else
    judge-refused again-ok? 0= if bad+ then then r> ;
: sweep ( c-addr u -- )
  0 fulls ! 0 bads ! fresh 2dup every add nip nip sweep-verdict !
  2dup type ." : verdict " sweep-verdict @ .
  1 begin >r 2dup r@ sweep-one r> swap while 1+ repeat
  . ." runs, " fulls @ . ." refused before the checks" cr 2drop
  bads @ 0= fulls @ 0> and s" a refused step is full, changes nothing and can be added again" must ;
s" c1" sweep  s" rich" sweep  s" lits" sweep  s" dep-eq" sweep
s" mdata-app" sweep  s" mdata-binder" sweep
\ A block refused half way, no room for its second declaration, leaves no
\ member to come: the same step then gives its verdict.
: cramped ( d before after -- ) 2drop drop lf-input-count lf-input-capacity! drop ;
: hooked ( xt -- ) kss kss-feed feed-decl-hook ! ;
fresh every drop whole-shape  ' cramped hooked
T{ s" dep-eq" every-last @ add 0 hooked kss kss-feed feed-members @ unchanged?
   -> 6 0 outcome-full 0 true }T
T{ s" dep-eq" every-last @ add -> 6 3 outcome-ok }T

\ ---- The input's marks: a step whose new mark finds no room for its
\ entry is full and stays open, to be given back; so may a step's opening
\ be, when the view's mark has none.
: marked-full? ( -- flag )   \ steps of one literal byte, until a mark's stack must grow
  false 40 0 do
    lf-input-open drop 1 lf-str-bytes slab-claim 2drop 1 heap-refusals ! lf-input-step 0 heap-refusals !
    outcome-full = if lf-input-stepping? lf-input-unstep ok? and lf-input-intact? and or leave then
  loop ;
fresh marked-full? s" a mark refused: full, the step still open, then given back" must
: feed-marked-full? ( -- flag )
  false 40 0 do
    s" c1" staged drop 1 tview lf-tview-leaves slab-claim 2drop 1 heap-refusals ! kss kss-feed feed-step-open 0 heap-refusals !
    dup outcome-full = if drop kss-session-stage stage-unstep ok? lf-input-intact? and or leave then
    drop kss-session-stage stage-unstep lf-input-unstep 2drop
  loop ;
fresh feed-marked-full? s" the view's mark refused: full, nothing open" must
\ A store broken while a step is open: the step cannot be given back, and
\ the input is never intact again (nothing can be checked or added).
fresh every to open-set
T{ lf-input-open 0 lf-input-old-mark mark-store off lf-input-unstep -> outcome-ok outcome-invalid }T
T{ lf-input-intact? lf-input-stepping? env-now? kss-ready? s" c1" open-set add
   -> false true false false -1 0 outcome-invalid }T
\ A session tier whose mark no longer holds: the input is not intact.
fresh
T{ lf-input-tier-mark /tier-mark erase lf-input-intact? kss-ready? -> false false }T
\ A check's literals go back with its scratch: limbs and bytes it kept.
fresh
lf-lit-limbs slab-count value limbs-before  lf-str-bytes slab-count value bytes-before
T{ 3 lf-lit-limbs slab-claim nip 5 lf-str-bytes slab-claim nip lf-input-rollback
   lf-lit-limbs slab-count limbs-before - lf-str-bytes slab-count bytes-before -
   -> outcome-ok outcome-ok outcome-ok 0 0 }T
\ The level session is renewed only over the terms and levels it began on.
T{ 1 lf-ssession lf-session-terms +! lf-ssession-renew -1 lf-ssession lf-session-terms +!
   lf-ssession-renew -> false true }T
\ A stage whose mark no longer holds: nothing given back.
fresh s" c1" staged drop
T{ kss-session-stage stage-start /tier-mark erase kss-session-stage stage-unstep fed unfed
   -> outcome-invalid outcome-ok outcome-invalid }T

\ ---- Opening a session with the heap refusing each request: full, no
\ session left open, never ready.
: open-refused ( k -- outcome fired? )
  heap-refusals ! two-stage kss-open heap-refusals @ 0= 0 heap-refusals ! ;
: open-judged ( outcome -- )
  dup ok? if drop exit then
  1 fulls +! outcome-full <> if bad+ then
  kss-open? kss-ready? or lf-name-viewed? or if bad+ then ;
: open-one ( k -- fired? )
  kss-close base-read drop open-refused swap open-judged ;
: open-sweep ( -- )
  0 fulls ! 0 bads ! lf-env lf-env-free drop
  1 begin dup open-one while 1+ repeat ." opening: " . ." runs, " fulls @ . ." refused" cr ;
open-sweep
bads @ 0= fulls @ 0> and s" an opening refused is full and leaves no session" must

\ ---- Not ready: a base not checked, or an environment of another input.
kss-close base-read drop two-stage kss-open drop
T{ ' noop kss-ready kss-ready? -> outcome-invalid false }T
T{ 64 lf-env-new swap lf-env-use -> outcome-ok outcome-ok }T
T{ ' noop kss-ready kss-ready? -> outcome-invalid false }T
\ Its slots are open: a check begins, but not with another environment's
\ set.
create forged /lf-vset allot  forged /lf-vset erase
: forge ( -- ) lf-env-id 1+ forged lf-vset-env ! ;
forge
T{ 0 0 lf-env-begin-in lf-env-clear 0 forged lf-env-begin-in lf-env-checking
   -> outcome-ok outcome-invalid false }T

\ ---- The environment's words with a set, and outside a check.
fresh forge
0 0 0 kss-set drop kss-admitted value base-set
variable checks  : counting ( -- ) 1 checks +! ;
T{ 0 forged lf-env-begin-in 99 0 lf-env-begin-in 0 forged lf-env-replaying
   99 0 lf-env-replaying -> outcome-invalid outcome-invalid outcome-invalid outcome-invalid }T
T{ ' counting 0 forged lf-env-step-in checks @ -> outcome-invalid true 0 }T
: in-job ( xt -- i*x ) 1 lf-owner ! catch 0 lf-owner ! throw ;
: step-in-job ( -- outcome fault? ) ['] counting 0 base-set lf-env-step-in ;
: replay-in-job ( -- outcome ) 0 base-set lf-env-replaying ;
: grow-in-job ( -- outcome ) lf-input-fingerprint lf-env-grow ;
T{ ' step-in-job in-job ' replay-in-job in-job ' grow-in-job in-job checks @
   -> outcome-invalid true outcome-invalid outcome-invalid 0 }T
\ Growing: the environment must be bound to the fingerprint given, and
\ the input intact, no step open.
T{ lf-input-fingerprint 1+ lf-env-grow lf-input-fingerprint lf-env-grow
   -> outcome-invalid outcome-ok }T
T{ lf-input-open lf-input-fingerprint lf-env-grow lf-input-unstep
   -> outcome-ok outcome-invalid outcome-ok }T
\ Its block moves only when it has no room for the step's slots, and then
\ has room to spare; every new slot starts open and invalid.
: fits? ( -- flag ) lf-env lf-env-length lf-env lf-envh-room @ upto? ;
: one-more ( -- moved? ok? )   \ a step with a declaration, grown but not checked
  s" c1" staged fed outcome-and lf-env lf-envh-input @ lf-env >r
  lf-env-grow outcome-and lf-env r> <> swap ok? ;
fresh
T{ lf-env lf-env-length lf-env lf-envh-room @ one-more fits? 6 lf-env-final?
   -> 6 6 true true true false }T
T{ lf-env lf-envh-room @ 6 lf-env lf-env-slot lf-slot-outcome @ -> 8 outcome-invalid }T
T{ s" t" staged fed lf-env lf-envh-input @ lf-env swap lf-env-grow swap lf-env = fits?
   -> outcome-ok outcome-ok outcome-ok true true }T
fresh forge
0 0 0 kss-set drop kss-admitted to base-set
\ A slot outside the set is not read, nor found by a scan or its chain.
T{ s" c1" every add -> 6 1 outcome-ok }T
T{ s" t" every add -> 7 1 outcome-ok }T
: all-seen ( -- vset ) every kss-admitted ;
: slot-name ( d -- name ) lf-input-name ;
: readable? ( d -- flag ) lf-env-readable dup if nip then ;
: scanned ( d -- d'|-1 ) slot-name ['] lf-slot-accepted? 7 lf-env-scan-first ;
T{ 7 base-set lf-env-replaying 6 readable? 5 readable? 6 scanned 5 scanned
   -> outcome-ok false true -1 5 }T
T{ 7 all-seen lf-env-replaying 6 readable? 6 scanned -> outcome-ok true 6 }T
lf-env-clear
T{ 5 lf-env-readable -> false }T
\ A slot past the set's length is in no set, whatever lies after its bits.
create ones 4 cells allot  ones 4 cells $ff fill
create short /lf-vset allot  short /lf-vset erase
6 short lf-vset-base !  70 short lf-vset-length !  ones short lf-vset-bits !
T{ 69 short lf-vset-has? 70 short lf-vset-has? 200 short lf-vset-has? -> true false false }T
\ With no environment at all: nothing replays, grows or steps.
lf-envs lf-envs-current @ lf-envs lf-envs-current off
T{ 0 base-set lf-env-replaying lf-input-fingerprint lf-env-grow kss-ready?
   -> outcome-invalid outcome-invalid false }T
lf-envs lf-envs-current !

\ ---- Rule (iv) refuses whatever its replay cannot ask or answer: a key
\ beyond the input with no tier of the environment's names, one no replay
\ knows, an answer or a number of answers other than recorded.
create slots 3 cells allot
: set-of ( d -- set outcome ) slots ! slots 1 0 kss-set ;
T{ 6 set-of nip -> outcome-ok }T
: outer-off ( -- tier ) lf-env lf-envh-outer dup @ swap off ;
outer-off
T{ lf-look-input# 5 + lf-look-any lf-look-key kss-key -> lf-look-outside outcome-ok }T
T{ lf-look-outside kss-key -> lf-look-outside outcome-ok }T
lf-env lf-envh-outer !
\ Slot 6's recorded lookup k, its key and answer cells in the pool; x put
\ in one of them while the set is asked for.
: slot-6 ( -- slot ) 6 lf-env lf-env-slot ;
: look-record ( i -- addr ) slot-6 lf-slot-looks @ + lf-env lf-env-looks store-slot ;
: key-cell ( k -- addr ) 2* look-record ;
: answer-cell ( k -- addr ) 2* 1+ look-record ;
: set-with ( x addr -- set outcome )
  dup @ >r dup >r ! 6 set-of r> r> swap ! ;
T{ slot-6 kss-looked 1 > -> true }T
T{ 0 key-cell @ lf-look-name lf-look-other lf-look-key 0 key-cell set-with -> 0 outcome-invalid }T
T{ lf-look-outside 0 key-cell set-with -> 0 outcome-invalid }T
T{ 0 key-cell @ 1 key-cell set-with -> 0 outcome-invalid }T
T{ 0 answer-cell @ 1+ 0 answer-cell set-with -> 0 outcome-invalid }T
\ One query recorded twice over, key and answer: only the number differs.
: twice-over ( -- set outcome )
  1 answer-cell @ >r 0 answer-cell @ 1 answer-cell !  0 key-cell @ 1 key-cell set-with
  r> 1 answer-cell ! ;
T{ twice-over -> 0 outcome-invalid }T
T{ 6 set-of nip -> outcome-ok }T
\ An answer no replay gave, and no replay inside a check.
T{ 6 all-seen lf-env-replaying slot-6 0 kss-answer nip -> outcome-ok outcome-invalid }T
lf-env-clear
: same-in-job ( -- outcome ) 6 base-set kss-same ;
T{ ' same-in-job in-job -> outcome-invalid }T
\ A replay holds the stamp of lf-env-steady only while it asks. replay-by puts
\ xt' ( name -- ) in place of the word that asks slot 6's first query again,
\ which the-asker still is.
require ../support/store-faults.fs
: held? ( -- flag ) lf-env-held@ 0<> ;
: replays-cell ( -- a-addr ) 0 key-cell @ lf-look-kinds 1- and cells lf-replays + ;
replays-cell @ constant the-asker
: replay-by ( i*x xt xt' -- j*x )
  replays-cell ! catch the-asker replays-cell ! throw ;
all-seen value the-set   \ asked for now: making it replays slot 6 too
: same-6 ( -- outcome ) 6 the-set kss-same ;
variable asked-held
: notes ( name -- ) held? asked-held !  the-asker execute ;
T{ ' same-6 ' notes replay-by asked-held @ held? -> outcome-ok true false }T
\ The input broken in the middle: every query still answers as recorded, the
\ rollback after the replay sees the break, and nothing is held.
: break-once ( -- ) lf-input-intact? if term-seal-flip then ;   \ slot 6 asks twice so
: breaks ( name -- ) break-once the-asker execute ;
T{ ' same-6 ' breaks replay-by held? term-seal-flip same-6
   -> outcome-invalid false outcome-ok }T
\ The environment broken in the middle (its pool, its identity's serial):
\ asked for once more after the replay, before the rollback.
: pool-flip ( -- ) lf-env lf-env-pool seal-flip ;
: serial-flip ( -- ) lf-env-serial dup @ invert swap ! ;
: breaks-env ( name xt -- ) lf-env-current? if execute else drop then the-asker execute ;
: breaks-pool ( name -- ) ['] pool-flip breaks-env ;
: breaks-serial ( name -- ) ['] serial-flip breaks-env ;
T{ ' same-6 ' breaks-pool replay-by pool-flip same-6 -> outcome-invalid outcome-ok }T
T{ ' same-6 ' breaks-serial replay-by serial-flip same-6 -> outcome-invalid outcome-ok }T
\ No snapshot is left: no slot can be read after a replay.
T{ same-6 5 lf-env-readable -> outcome-ok false }T
\ A THROW out of the replay leaves no stamp.
: throws ( name -- ) drop -79 throw ;
T{ ' same-6 ' throws ' replay-by catch nip nip held? -> -79 false }T
lf-env-clear

\ ---- A set with the heap refusing each request: full, never admitted
\ nor called invalid, nothing kept.
\ The set of One's block, whose replay makes a name (One.rec).
fresh s" one" every add 2drop drop  6 slots ! 7 slots cell+ !
: looks-empty ( -- )
  lf-cand-looks slab-free 2 cells dup slab-limit-max lf-cand-looks slab-init drop ;
: set-refused ( k -- set outcome fired? )   \ (the candidate's list of lookups empty)
  looks-empty heap-refusals ! slots 2 0 kss-set heap-refusals @ 0= 0 heap-refusals ! ;
: set-judged ( set outcome -- )
  unchanged? 0= if bad+ then
  dup ok? if drop kss-set-free exit then
  1 fulls +! outcome-full <> if bad+ then if bad+ then ;
: set-one ( k -- fired? ) set-refused >r set-judged r> ;
: set-sweep ( -- )
  0 fulls ! 0 bads ! whole-shape
  1 begin dup set-one while 1+ repeat ." a set: " . ." runs, " fulls @ . ." refused" cr ;
\ The session's names closed to new ones: One.rec cannot be made, so its
\ lookup is neither asked again nor compared.
6 lf-env lf-env-slot constant one-slot
: closed ( xt -- i*x )
  lf-name-tier tier-names cons-sealed dup @ swap 2>r true r@ ! execute 2r> ! ;
: rec-lookup ( -- k )   \ the lookup of a name the base has not
  one-slot kss-looked 0 ?do i one-slot lf-slot-look drop kss-key-named?
    if i unloop exit then loop true abort" no such lookup" ;
: ask-rec ( -- outcome ) one-slot rec-lookup kss-ask nip ;
: compare-rec ( -- outcome ) one-slot rec-lookup kss-answer nip ;
T{ 6 every kss-admitted lf-env-replaying ' ask-rec closed ok? ' compare-rec closed ok?
   ask-rec compare-rec -> outcome-ok false false outcome-ok outcome-ok }T
lf-env-clear
T{ lf-input-rollback -> outcome-ok }T
set-sweep
bads @ 0= fulls @ 1 > and s" a set refused for room is not admitted" must
T{ slots 2 0 kss-set nip -> outcome-ok }T

\ ---- A check that THROWs: its slot is final and not accepted, the
\ block's other members are not checked, and the session is broken.
kss-close base-read drop two-stage kss-open drop
20000000 64 lf-check-input 2drop 20000000 lf-check-budget
T{ ' thrower kss-ready kss-ready? -> outcome-ok true }T
T{ s" dep-eq" every add kss-ready? -> 6 3 outcome-invalid false }T
: accepted? ( d -- flag ) lf-env lf-env-slot dup lf-slot-done? swap lf-slot-accepted? and ;
T{ 6 accepted? 7 accepted? 8 accepted? -> false false false }T
T{ s" c1" every-last @ add 0 0 0 kss-set -> -1 0 outcome-invalid 0 outcome-invalid }T

\ ---- The copied bits' array may be shorter than a refused step's
\ expressions, when it was the array that could not grow: its bits are
\ cleared only as far as it goes, never in the cell after it.
create guard 2 cells allot  guard 2 cells $ff fill
create bits-feed /feed allot  bits-feed /feed erase
create many /stage allot  many /stage erase
T{ 12 many stage-init s" tests/cli/inductive.ndjson" many stage-load-unchecked
   -> outcome-ok outcome-ok }T
many bits-feed feed-stage !
lf-lib-private order+   \ the slab's fields
guard bits-feed feed-dirty slab-block !
: bits-room ( cells -- ) bits-feed feed-dirty slab-room-units ! ;
T{ bits-feed feed-exprs# 0 bits-room bits-feed feed-bits-back guard @ -> 46 -1 }T
T{ 1 bits-room bits-feed feed-bits-back guard @ 46 rshift guard cell+ @
   -> -1 46 rshift -1 }T
T{ guard @ 1 46 lshift 1- and -> 0 }T

failures @ 0= [if] .( session-refusals: all passed) cr
[else] .( session-refusals: FAILURES) cr 1 (bye) [then]
bye
