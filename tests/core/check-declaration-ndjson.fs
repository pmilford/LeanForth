\ The first checker end to end from lean4export NDJSON files (plan task
\ 2.2.3): the pinned exports of four fixtures (composition, type_identity,
\ poly_identity and the constant fixture, tests/reference/*.ndjson) are
\ read with the checker-input module src/import/checker-input.fs (each also checked
\ against its manifest) and
\ checked by check-declaration through the checked environment: every
\ declaration accepted, with a valid handle and no axioms. Four copies of
\ the composition export changed by hand (tests/core/check-declaration-cases)
\ reach the other outcomes: g applied to value instead of f value
\ (rejected; Lean's appTypeMismatch, row composition.wrong-argument of the
\ expected-results table), the statement assumed as an axiom
\ (unsupported, U1), a natural-number literal as the value (unsupported,
\ U2), a variable without a binder (invalid, V1), and the statement as an
\ unsafe definition (skipped, plan task 5.2.7). A further copy, with
\ a numeric name part of 2^64 (tests/cli/composition-huge-number.ndjson),
\ must stop reading as full.
\ Test-only; nothing here accepts a theorem outside the code under test.
include ../support/tester.fs
include ../support/checks.fs
include ../support/heap-watch.fs
require ../../src/import/checker-input.fs
require ../../src/kernel/check-declaration.fs

: must ( flag -- ) 0= abort" check-declaration-ndjson: refused" ;
100000 constant fuel
variable the-env

\ Read and check a file: the run's outcome; the environment stays current
\ for the queries below, and env-done frees it.
: checked ( c-addr u -- outcome )
  cin-read ok? must fuel 64 lf-check-input swap the-env ! lf-env-view ok? must ;
: env-done ( -- ) the-env @ lf-env-free ok? must ;
\ Declaration d accepted, with a handle valid in the view, and no axioms.
: accepted? ( d -- flag )
  dup lf-env-outcome ok? over lf-env-handle ok? >r lf-env-handle? ok? r> and and
  swap lf-env-axioms ok? swap 0= and and ;
: all-accepted? ( -- flag ) true lf-input-count 0 ?do i accepted? and loop ;
\ The number of declarations and whether all were accepted; then freed.
: verdicts ( -- n flag ) lf-input-count all-accepted? env-done ;
: last-outcome ( -- outcome code step )
  lf-input-count 1- lf-env-outcome lf-diag-code@ lf-check-step@ ;

T{ s" tests/reference/composition.ndjson" checked verdicts -> outcome-ok 1 true }T
T{ s" tests/reference/type-identity.ndjson" checked verdicts -> outcome-ok 1 true }T
T{ s" tests/reference/poly-identity.ndjson" checked verdicts -> outcome-ok 1 true }T
T{ s" tests/reference/constant-fixture.ndjson" checked verdicts -> outcome-ok 3 true }T

\ The changed copies: the run ends ok, the declaration does not.
: case-file ( c-addr u -- outcome code step )
  checked ok? must last-outcome env-done ;
T{ s" tests/core/check-declaration-cases/composition-wrong-argument.ndjson" case-file
  -> outcome-rejected lf-diag-argument-apart 7 }T
T{ s" tests/core/check-declaration-cases/composition-postulate.ndjson" case-file
  -> outcome-ok 0 lf-step-done }T
T{ s" tests/core/check-declaration-cases/composition-literal.ndjson" case-file
  -> outcome-unsupported lf-diag-unsupported-form 1 }T
T{ s" tests/core/check-declaration-cases/composition-loose.ndjson" case-file
  -> outcome-invalid lf-diag-out-of-scope 1 }T
\ The statement as an unsafe definition: skipped, as Lean's replay skips
\ it (plan task 5.2.7): rejected unchecked, its slot marked skipped.
: skipped-file ( c-addr u -- outcome code step flag )
  checked ok? must last-outcome lf-input-count 1- lf-env-skipped? env-done ;
T{ s" tests/core/check-declaration-cases/composition-unsafe.ndjson" skipped-file
  -> outcome-rejected lf-diag-skipped 1 true }T

\ The reader fails closed on a file that is not an export.
T{ s" tests/core/check-declaration-ndjson.fs" cin-read ok? -> false }T

\ With the manifest checked: the fixtures read as before; a changed copy
\ without a manifest is refused as invalid, with the manifest's reason,
\ and nothing is loaded; staged without the manifest, it reads.
: sealed? ( -- flag ) lf-input-sealed? ;
\ The reason cin-error gives is c-addr u.
: why? ( c-addr u -- flag ) cin-error 2>r 2drop drop 2r> compare 0= ;
T{ s" tests/reference/composition.ndjson" cin-read-checked sealed? -> outcome-ok true }T
T{ s" tests/reference/constant-fixture.ndjson" cin-read-checked lf-input-count
  -> outcome-ok 3 }T
: case-wrong ( -- c-addr u )
  s" tests/core/check-declaration-cases/composition-wrong-argument.ndjson" ;
T{ case-wrong cin-read-checked sealed? -> outcome-invalid false }T
T{ s" manifest missing, unreadable or too large" why? -> true }T
T{ case-wrong cin-read sealed? -> outcome-ok true }T

\ A handler's refusal carries its own reason, and the reader's line: an
\ inductive type (line 51 of the export of every record kind) is
\ unsupported. tests/cli/test_leanforth.py reaches full with a larger file.
: line@ ( -- line ) cin-error 2drop 2drop ;
T{ s" tests/core/reexport/kinds.ndjson" cin-read sealed? line@
  -> outcome-unsupported false 51 }T
T{ s" an inductive type (not supported yet)" why? -> true }T

\ A numeric name part is staged only when it fits a cell, never wrapped
\ into another number (another name): composition with the part 0 of
\ a._@._internal._hyg.0 changed to 2^64 is full, at its line, 12.
T{ s" 0" cin-digits s" 007" cin-digits -> 0 true 7 true }T
: max-text ( -- c-addr u ) max-n 0 <# #s #> ;
T{ max-text cin-digits -> max-n true }T
T{ s" 18446744073709551616" cin-digits s" 99999999999999999999999" cin-digits
  -> false false }T
T{ s" tests/cli/composition-huge-number.ndjson" cin-read
  sealed? line@ -> outcome-full false 12 }T
T{ s" a numeric name part larger than the check holds" why? -> true }T

\ ---------------------------------------------------------------------------
\ The same exports staged in the compact store (src/import/stage.fs) and
\ fed to the checker in file order (src/import/feed.fs, plan task 3.2.2):
\ the names stay in the shared input tier, the stores grow to the feed's
\ capacities, and every verdict is the same as above.
require ../../src/import/feed.fs
create stg /stage allot
create fdd /feed allot
: staged ( c-addr u -- ) 16 stg stage-init ok? must stg stage-load-unchecked ok? must ;
: fed ( c-addr u -- outcome ) staged stg fdd lf-feed ;
: unstage ( -- ) lf-name-detach stg stage-free ;
: fed-checked ( c-addr u -- outcome )
  fed ok? must fuel 64 lf-check-input swap the-env ! lf-env-view ok? must ;
T{ s" tests/reference/composition.ndjson" fed-checked verdicts unstage
   -> outcome-ok 1 true }T
T{ s" tests/reference/type-identity.ndjson" fed-checked verdicts unstage
   -> outcome-ok 1 true }T
T{ s" tests/reference/poly-identity.ndjson" fed-checked verdicts unstage
   -> outcome-ok 1 true }T
T{ s" tests/reference/constant-fixture.ndjson" fed-checked verdicts unstage
   -> outcome-ok 3 true }T
T{ s" tests/reference/identity.ndjson" fed-checked verdicts unstage -> outcome-ok 1 true }T
\ The room left for the checks (review rvKC M1): a let becomes 4 term nodes
\ and a projection 2, but each check still gets the whole feed-term-room
\ above the nodes the feed made. kinds.ndjson has 2 lets and 8 projections.
: term-room ( -- n ) lf-term-capacity lf-term-count @ - ;
T{ s" tests/core/reexport/kinds.ndjson" fed term-room unstage
   -> outcome-ok feed-term-room }T
\ A file without lets or projections never gets less (the expressions may
\ share nodes, so it may get more).
T{ s" tests/reference/composition.ndjson" fed term-room feed-term-room < unstage
   -> outcome-ok false }T
\ The room is a setting of the context (core/input.fs's lf-input-room!,
\ compact-store plan step S5): 0, the default, lets a check's scratch
\ grow up to feed-most; a limit set is the room each check gets.
T{ feed-term-room feed-most = feed-most 1 31 lshift u< -> true true }T
T{ 5000 lf-input-room! s" tests/core/reexport/kinds.ndjson" fed term-room unstage
   0 lf-input-room! -> outcome-ok 5000 }T
\ No room for a constant's universe arguments is full (review of
\ refactor-fri L1): the feed's pair buffer emptied after the feed (which
\ frees it), its growth refused; nothing is written.
: levelled ( -- t )   \ the level tuple of the first constant with any
  stg stage-tier tier-exprs cons-numbers 0 ?do
    i stg stage-tier expr-tag@ tag-const =
    if i stg stage-tier expr-b@ dup stg stage-tuples tuple-length if unloop exit then drop then
  loop -1 ;
: pairs-emptied ( -- ) fdd feed-pair-buf heap-release 0 fdd feed-pair-buf cell+ ! ;
s" tests/reference/constant-fixture.ndjson" fed ok? must
T{ levelled 0< -> false }T
T{ pairs-emptied 1 heap-refusals ! levelled fdd feed-args heap-refusals @
   -> 1 outcome-full 0 }T
unstage
: fed-case ( c-addr u -- outcome code step ) fed-checked ok? must last-outcome env-done unstage ;
T{ s" tests/core/check-declaration-cases/composition-wrong-argument.ndjson" fed-case
  -> outcome-rejected lf-diag-argument-apart 7 }T
T{ s" tests/core/check-declaration-cases/composition-postulate.ndjson" fed-case
  -> outcome-ok 0 lf-step-done }T
\ The proof "3", a string literal, typed String (plan task 5.2.3): the
\ file declares no String, so pinned Lean 4.35.0's kernel rejects it
\ (unknown constant 'String'), as here; the first importer (case-file
\ above) still stages the literal as an unsupported form.
T{ s" tests/core/check-declaration-cases/composition-literal.ndjson" fed-case drop
  -> outcome-rejected lf-diag-unknown-constant }T
T{ s" tests/core/check-declaration-cases/composition-loose.ndjson" fed-case
  -> outcome-invalid lf-diag-out-of-scope 1 }T
\ A let (plan task 4.2.3), def withLet : Sort 1 := let x : Sort 1 :=
\ Sort 0; x with its nonDep flag set: fed as a let term whose leaf keeps
\ the flag, and accepted.
: let-file ( -- c-addr u ) s" tests/core/check-declaration-cases/let-nondep.ndjson" ;
T{ let-file fed 0 lf-input-decl lf-idecl-value @ dup lf-let? swap lf-let-nondep unstage
  -> outcome-ok true true }T
T{ let-file fed-case -> outcome-ok 0 lf-step-done }T
\ Ordering two universe parameters by name (Lean's is_norm_lt, under
\ level normalisation) reads the names of the input tier under the view:
\ def T.{u,v} : Sort (max v u + 2) := Sort (max u v + 1), which pinned
\ Lean 4.35.0 accepts (row universe.sort-max-swapped of the universe-scope
\ table), is accepted by both paths; with 100 names before u and v their
\ IDs lie beyond the entry store's 64 entries, and the fed check is still
\ accepted (the independent review's finding H1, 2026-11-03).
: swap-max ( -- c-addr u ) s" tests/core/check-declaration-cases/swap-max.ndjson" ;
: swap-max-far ( -- c-addr u ) s" tests/core/check-declaration-cases/swap-max-far.ndjson" ;
T{ swap-max case-file -> outcome-ok 0 lf-step-done }T
T{ swap-max fed-case -> outcome-ok 0 lf-step-done }T
T{ swap-max-far fed-case -> outcome-ok 0 lf-step-done }T
\ The same comparison made directly under the view: max u v and max v u
\ are equivalent, as they are without a view.
: param ( c-addr u -- level ) 0 -rot lf-name-str must lf-level-param must ;
: both-maxes ( -- l1 l2 )
  s" u" param s" v" param 2dup lf-level-max must -rot swap lf-level-max must ;
T{ both-maxes 1000 lf-level-equivalent -> true outcome-ok }T
T{ swap-max-far fed ok? both-maxes 1000 lf-level-equivalent -> true true outcome-ok }T
\ An attach that fails (no heap for the scratch tier: the first
\ allocation refused) leaves no view, frees what it made and resets the
\ names, so the input fed before is no longer intact and nothing of it can
\ be checked as if it were (the review's finding L1).
T{ lf-input-intact? lf-name-viewed? -> true true }T
live-blocks @ constant blocks-viewed
1 heap-refusals !
T{ stg stage-tier lf-name-attach ok? lf-name-viewed? lf-input-intact? -> false false false }T
T{ heap-refusals @ live-blocks @ blocks-viewed < -> 0 true }T
unstage
\ The stores grew past their defaults, and the names are the stage's: a
\ name made under the view that the stage has gets the stage's ID (here
\ from the stage's own text, which is copied first), a new one the next
\ number.
T{ s" tests/reference/composition.ndjson" fed lf-term-capacity lf-term-default >
   lf-input-indexed? -> outcome-ok true true }T
0 lf-input-name constant comp-name
T{ comp-name lf-name-prefix@ comp-name lf-name-text lf-name-str -> comp-name true }T
lf-name-numbers constant fresh-id
T{ 0 s" not.in.the.stage" lf-name-str -> fresh-id true }T
T{ fresh-id lf-name-text s" not.in.the.stage" compare fresh-id 7 lf-name-num nip
   -> 0 true }T
T{ comp-name fresh-id lf-name-equal? comp-name comp-name lf-name-equal? -> false true }T
\ Every name under the view was checked when it was made: its component
\ is well formed in either mode's sense, and the entry store's own audit
\ refuses an ID that is not one of its entries.
T{ comp-name lf-name-part-ok? fresh-id lf-name-part-ok? comp-name lf-name-entry-ok?
   -> true true false }T
unstage
T{ lf-input-indexed? -> false }T
\ A record the checker's stores do not hold is invalid, not full (the
\ review's finding L3): an expression whose tag is changed to a free
\ variable's, and a declaration whose kind is changed to one no reader
\ gives; feed-at names the record where the feed stopped.
: retag ( tag addr -- ) dup u32@ head-tag-mask invert and rot or swap u32! ;
T{ s" tests/reference/composition.ndjson" staged tag-fvar 1 stg stage-tier expr-record
   quad-head retag stg fdd lf-feed fdd feed-at -> outcome-invalid 1 }T
unstage
T{ swap-max staged 31 0 stg staged-at staged-head retag stg fdd lf-feed fdd feed-at
   -> outcome-invalid 0 }T
unstage
\ Only a sealed stage is fed.
T{ 16 stg stage-init stg fdd lf-feed -> outcome-ok outcome-invalid }T
stg stage-free

\ ---------------------------------------------------------------------------
\ The input view (compact-store plan step S5; src/core/terms.fs). By default
\ the feed reads the stage in place: input expression e is term number
\ 2e + 1, read with the checker's tag and fields (binder names and
\ information ignored), its identity the negative number invert 2e + 1,
\ which no birth serial is; term 2e is the lambda of a let or the leaf of
\ a projection e (none here: no term); a Sort, constant or literal has
\ its fields in the view's leaf table; the store's own records (copies of
\ mdata expressions and the nodes above them, then each check's scratch)
\ follow from lf-term-base. composition.ndjson has 21 expressions and no
\ let or projection.
T{ s" tests/reference/composition.ndjson" fed lf-term-viewed? lf-term-base lf-term-count @
   -> outcome-ok true 42 0 }T
T{ 1 lf-term-read 27 lf-term-read 31 lf-term-read
   -> lf-tag-symbolic-sort 0 0 true lf-tag-app 3 25 true lf-tag-lam 7 29 true }T
T{ 1 lf-term-identity 41 lf-term-identity 42 lf-term-valid? 0 lf-input-mark-count
   -> -2 true -42 true false 42 }T
T{ 0 lf-term-valid? 26 lf-term-valid? 1 lf-term-input-unit 41 lf-term-input-unit 2 lf-term-input-unit
   -> false false 0 true 20 true false }T
\ The input's fingerprint covers the view (its count of input nodes).
: view-base ( -- addr ) lf-term-view lf-tview-base ;
T{ lf-input-print lf-input-fingerprint = -> true }T
1 view-base +!
T{ lf-input-print lf-input-fingerprint = -> false }T
-1 view-base +!
\ Making a node equal to an input node gives that node: an application
\ and a bound variable found in the tier's table, a binder in the view's
\ binder table, a Sort in its leaf table; a new node is the store's.
T{ 3 25 lf-term-app 7 29 lf-term-lam 2 lf-term-bvar 0 lf-term-symbolic-sort lf-term-count @
   -> 27 true 31 true 3 true 1 true 0 }T
T{ 27 27 lf-term-app over lf-term-identity nip lf-term-count @
   -> 42 true true 1 }T
T{ 42 lf-term-identity drop 0> lf-input-rollback lf-term-count @ -> true outcome-ok 0 }T
unstage
T{ lf-term-viewed? lf-term-base -> false 0 }T
\ A constant read in place: its reference is the one the feed made, and a
\ constant made over that reference is the input node.
T{ s" tests/reference/constant-fixture.ndjson" fed 15 lf-term-tag@ 15 lf-term-second@
   -> outcome-ok lf-tag-constant 0 }T
T{ 15 lf-cterm-ref lf-cterm-new -> 15 -16 true }T
\ Attached without the feed, a leaf has no fields until it is given them,
\ once; a node that is no input leaf is refused.
T{ stg stage-tier lf-term-attach 15 lf-term-valid? 27 lf-term-valid? -> outcome-ok false true }T
\ Refused by the heap where the array of the nodes grows, or by a frozen
\ field table (a borrowed view's), it has none, and nothing was entered.
: leaf-15 ( -- outcome ) 5 0 1 15 lf-term-input-leaf ;
: leaf-refused ( -- outcome ) 1 heap-refusals ! leaf-15 0 heap-refusals ! ;
: leaves# ( -- n ) lf-term-view lf-tview-leaves slab-count ;
T{ leaf-refused 15 lf-term-valid? leaves# -> outcome-full false 0 }T
lf-term-view lf-tview-fields htab-freeze
T{ leaf-15 15 lf-term-valid? leaves# -> outcome-invalid false 0 }T
T{ lf-term-detach stg stage-tier lf-term-attach -> outcome-ok outcome-ok }T
T{ 5 0 1 15 lf-term-input-leaf 15 lf-term-read -> outcome-ok lf-tag-constant 5 0 true }T
\ A number without a leaf's entry reads as the fields 0 0.
T{ 15 lf-tin-leaf@ -1 lf-tin-leaf@ -> 5 0 0 0 }T
T{ 5 0 1 15 lf-term-input-leaf 0 0 1 27 lf-term-input-leaf 0 0 1 9999 lf-term-input-leaf
   0 0 1 14 lf-term-input-leaf
   -> outcome-invalid outcome-invalid outcome-invalid outcome-invalid }T
T{ lf-term-detach lf-term-viewed? 15 lf-term-valid? -> outcome-ok false false }T
unstage
\ A let read in place (step S5, parts 4-5): withLet's value, expression
\ 3, is term 7, LET(Sort 0, its lambda 6) of the nonDep tag, the lambda
\ fun x : Sort 1 => x of the let's type and the body its second record
\ holds (whose own numbers 8 and 9 are no terms); its data word has the
\ lambda's range. Made again, the let, the lambda and an application of
\ input records are those input nodes.
T{ let-file fed 7 lf-term-read 6 lf-term-read 8 lf-term-valid? 9 lf-term-valid?
   -> outcome-ok lf-tag-let-nondep 3 6 true lf-tag-lam 1 5 true false false }T
T{ 6 lf-term-data@ drop lf-data-loose 7 lf-term-data@ drop lf-data-loose -> 0 0 }T
T{ 1 5 lf-term-lam 3 6 lf-tag-let-nondep lf-term-binary 3 6 lf-tag-let lf-term-binary
   lf-term-count @ -> 6 true 7 true 10 true 1 }T
unstage
\ A projection read in place: the record is PROJECTION(its leaf, its
\ structure term), the leaf the even number just below it, of field 0;
\ made again of that leaf and term it is the input node; a new leaf is a
\ store node, a projection of it too.
: proj-file ( -- c-addr u ) s" tests/core/check-block-cases/proj.data.ndjson" ;
: first-proj ( -- node )
  -1 lf-term-base 0 ?do i lf-term-valid? if i lf-term-tag@ lf-tag-projection =
    if drop i leave then then loop ;
: proj-parts ( node -- leaf e ) dup lf-proj-leaf swap lf-proj-struct ;
T{ proj-file fed first-proj 1 and first-proj lf-proj-leaf 1+ first-proj =
   -> outcome-ok 1 true }T
T{ first-proj proj-parts drop dup lf-term-tag@ swap lf-term-second@ -> lf-tag-proj 0 }T
T{ first-proj proj-parts lf-tag-projection lf-term-binary -> first-proj true }T
T{ first-proj lf-proj-struct 0 0 lf-proj-of ok? swap lf-term-base >= -> true true }T
unstage
\ A feed with a binder hook (the print command's) reads in place too
\ (step S5, parts 4-5): the hook is called for no input binder, whose
\ record keeps its name and kind: composition's term 31, its expression
\ 15, an explicit lambda named "value" (lf-term-input-binder@).
variable hooked   0 hooked !
:noname ( term name kind -- ) 2drop drop 1 hooked +! ; constant count-binders
T{ s" tests/reference/composition.ndjson" staged stg fdd count-binders 0 lf-feed-hooked
   lf-term-viewed? lf-term-count @ hooked @ -> outcome-ok true 0 0 }T
T{ 31 lf-term-input-binder@ rot lf-name-text s" value" compare 30 lf-term-input-binder@
   1 lf-term-input-binder@ -> 0 true 0 false false }T
\ A number past the input is no input binder, though it be a lambda the
\ store made, of either parity (an odd one would read as a record): a
\ store lambda, a lambda over it, the base itself and -1 all answer
\ false. (The tactic library's telescope no longer asks of a store pi,
\ so only this test reaches core/terms.fs's guard, 2026-11-18.)
: store-lams ( -- lam lam' )
  977 lf-term-bvar drop dup dup lf-term-lam drop tuck lf-term-lam drop ;
T{ store-lams lf-term-binder? swap lf-term-binder? -> true true }T
T{ store-lams 1 and swap 1 and  store-lams min lf-term-base u< -> 0 1 false }T
T{ store-lams lf-term-input-binder@ swap lf-term-input-binder@
   lf-term-base lf-term-input-binder@ -1 lf-term-input-binder@ -> false false false false }T
\ The same with a binder record just past the input, so that a read past
\ it would find one: the view's base lowered to 30 for this test, the
\ lambda record of 31 lies beyond the input, and 31 is no input binder.
\ (The view's live end, the input's end in a session, terms.fs's
\ lf-tview-live, is the base outside one: both lowered.)
: base-cell ( -- addr ) lf-context @ lf-tview-base-at + ;
: live-cell ( -- addr ) lf-term-view lf-tview-live ;
: lowered ( -- base live ) base-cell @ live-cell @ 30 base-cell ! 30 live-cell ! ;
: raised ( base live -- ) live-cell ! base-cell ! ;
: past-input ( -- flag ) lowered 31 lf-term-input-binder@ >r raised r> ;
T{ past-input -> false }T
T{ 31 lf-term-input-binder@ nip nip -> true }T
unstage
\ The fields the feed gives an input literal (core/literals.fs,
\ core/string-literals.fs): no node made, the limbs or bytes kept in the
\ context's slab; text that is no number, or no UTF-8, is refused.
: one-limb ( first n -- n limb ) swap lf-lit-limbs slab-at @ ;
T{ s" 12" lf-lit-decimal -rot one-limb -> true 1 12 }T
T{ s" 0" lf-lit-decimal s" 1x" lf-lit-decimal -> 0 0 true false }T
\ Each read's arena is freed, read or refused (reuse-out-2: one word
\ lf-lit-decimal-by for both readers).
T{ live-blocks @ s" 34" lf-lit-decimal 2drop drop s" 3x" lf-lit-decimal drop live-blocks @ = -> true }T
create bad-utf8 255 c,
T{ bad-utf8 1 lf-str-fields nip nip s" ab" lf-str-fields rot drop
   -> outcome-invalid 2 outcome-ok }T
\ A let's lambda and the input lambda of the same type and body that
\ comes later in the file: one node when every expression was copied (the
\ way before step S5's parts 4-5), two input nodes read in place (the
\ let's lambda is read from the let's records), equal under Lean's ==:
\ def withLet : Sort 1 := let x : Sort 1 := Sort 0; x, then def idSort :
\ Sort 1 -> Sort 1 := fun x : Sort 1 => x. A lambda made equal to both is
\ the first entered, the let's; and since agent PF (ADR 0014 Amendment 7)
\ the later lambda is that one too: the importer gives the uses of a
\ binder == to one entered before it the earlier one, so one node again.
: let-lam-file ( -- c-addr u ) s" tests/core/check-declaration-cases/let-lambda.ndjson" ;
: lams ( -- let-lam input-lam )
  0 lf-input-decl lf-idecl-value @ lf-let-binder 1 lf-input-decl lf-idecl-value @ ;
T{ let-lam-file fed lams 2dup = -rot 1000 lf-expr-equal ok? -> outcome-ok true true true }T
T{ lams drop dup lf-term-first@ swap lf-term-second@ lf-term-lam swap lams drop = -> true true }T
\ In a check, a node made before it is given for an equal record only once
\ the check has reached it, an audit of this epoch having kept it (agent
\ PF, ADR 0014 Amendment 7): with the audit memo on and new epochs, the
\ input lambda is not given (a store node is made) until an audit checked
\ it, and then it is.
: input-lam ( -- node ) lams drop ;
: lam-again ( -- node ) input-lam dup lf-term-first@ swap lf-term-second@ lf-term-lam drop ;
lf-memo-on lf-audit-memo! lf-audit-renew
T{ lam-again input-lam = -> false }T
T{ input-lam dup lf-term-identity drop 1000 lf-cterm-check -> outcome-ok }T
T{ lam-again input-lam = -> true }T
lf-memo-auto lf-audit-memo!
\ Levels likewise: the importer's level succ 0 is given back while the
\ memo is off; with it on and new epochs a new level is made until a
\ scope check of this check found the importer's in scope.
: level-one ( -- level ) 0 lf-level-succ drop ;
level-one constant fed-one
lf-memo-on lf-audit-memo! lf-audit-renew
T{ level-one fed-one = -> false }T
T{ fed-one 1000 lf-lscope-check -> outcome-ok }T
T{ level-one fed-one = -> true }T
lf-memo-auto lf-audit-memo!
\ An input let and an equal let the store builds (same value, the same
\ lambda) have the same data word, depth included, as Lean's letE gives
\ (review rvS5B M1: the store once counted the lambda's level too, so
\ == met the lets apart). The store's let is made with sharing off: since
\ the let's lambda and idSort's are one node, sharing would give back the
\ input let itself, whose data word the stage made.
: store-let ( -- let )
  lf-term-sharing? false lf-term-sharing! 0 lf-input-decl lf-idecl-value @ lf-let-value
  lams nip lf-tag-let-nondep lf-term-binary 0= abort" store-let" swap lf-term-sharing! ;
T{ store-let lf-term-base >= -> true }T
T{ 0 lf-input-decl lf-idecl-value @ lf-term-data@ drop lf-data-depth
   store-let lf-term-data@ drop lf-data-depth = -> true }T
T{ 0 lf-input-decl lf-idecl-value @ store-let 1000 lf-expr-equal -> true outcome-ok }T
unstage
\ The same two the other way round (a hand-made reordering of that
\ export, tests/core/check-declaration-cases/lambda-let.ndjson): the
\ let's lambda is the earlier input lambda, one node, as when copied;
\ both are accepted.
: lambda-let-file ( -- c-addr u ) s" tests/core/check-declaration-cases/lambda-let.ndjson" ;
: lams-reversed ( -- let-lam input-lam )
  1 lf-input-decl lf-idecl-value @ lf-let-binder 0 lf-input-decl lf-idecl-value @ ;
T{ lambda-let-file fed lams-reversed = unstage -> outcome-ok true }T
T{ lambda-let-file fed-checked verdicts unstage -> outcome-ok 2 true }T
T{ let-lam-file fed-checked verdicts unstage -> outcome-ok 2 true }T
\ An mdata expression and every node above it are copied, the rest read
\ in place: in stage-cases/marks.ndjson an mdata, an application and a
\ lambda over it, a let whose body it is and a projection of it (theorem
\ t's value): five expressions, seven store nodes (the let's lambda and
\ the projection's leaf besides). The copied let, the one let the store
\ made, is dependent.
: copied-let ( -- let )
  -1 lf-term-base lf-term-count @ + lf-term-base ?do i lf-let? if drop i leave then loop ;
T{ s" tests/core/stage-cases/marks.ndjson" fed lf-input-count 1- lf-input-decl lf-idecl-value @
   dup lf-term-base >= swap lf-term-tag@ lf-term-count @ copied-let lf-let-nondep
   -> outcome-ok true lf-tag-projection 7 false }T
unstage
\ The same with the let non-dependent (review of refactor-fri L2): its
\ body copied, it is copied too, as the dependent one is, and keeps its
\ nonDep flag, which Lean's == compares (the feed's copy of a letE; an
\ export without mdata has every let read in place, flag and all).
T{ s" tests/core/stage-cases/marks-nondep.ndjson" fed lf-term-count @ copied-let lf-let-nondep
   -> outcome-ok 7 true }T
unstage
\ A let and the nodes above it are read in place, nothing copied.
T{ let-file fed 0 lf-input-decl lf-idecl-value @ lf-term-base < lf-term-count @
   -> outcome-ok true 0 }T
unstage
\ The same rule for a copy the importer made in the term store, below the
\ input's term mark (checker-input.fs copies every expression), found
\ through the term table (terms.fs's lf-term-same asks lf-term-findable?
\ of the record equal to the key; review rvPF1 1): outside a check a
\ lambda equal to the copy of composition's value is the copy; with the
\ audit memo on and new epochs it is a new node until an audit of this
\ check reached the copy, and then it is the copy again.
: copied-value ( -- node ) lf-input-count 1- lf-input-decl lf-idecl-value @ ;
: value-again ( -- node )
  copied-value dup lf-term-first@ swap lf-term-second@ lf-term-lam must ;
T{ s" tests/reference/composition.ndjson" cin-read copied-value 0 lf-input-mark-count <
   value-again copied-value = -> outcome-ok true true }T
lf-memo-on lf-audit-memo! lf-audit-renew
T{ value-again copied-value = -> false }T
T{ copied-value dup lf-term-identity drop fuel lf-cterm-check -> outcome-ok }T
T{ value-again copied-value = -> true }T
lf-memo-auto lf-audit-memo!
\ References and levels likewise (review rvRS F1; review of pf1-fix L1),
\ for the constant fixture's first constant, whose reference and level
\ the importer made: outside a check an equal reference is that one and
\ no shadow is made; with the memo on and new epochs neither counts as
\ reached, and an equal reference is that one through a new shadow
\ record, until an audit of this check checked the constant; a unit kept
\ for another identity at the same number, or in an earlier epoch, does
\ not count.
\ The reference's level pairs are copied to PAD first: lf-cref-new must
\ never be given the pool's own (the pool may move).
: first-constant ( -- node )
  lf-term-count @ 0 ?do i lf-term-tag@ lf-tag-constant = if i unloop exit then loop -1 ;
: fixture-ref ( -- cref ) first-constant lf-term-first@ ;
: pairs-to-pad ( addr count -- addr' count ) tuck 2* cells pad swap move pad swap ;
: ref-pairs ( -- addr count )
  fixture-ref dup lf-cref-current lf-cref-levels must pairs-to-pad ;
: ref-fields ( -- name generation addr count )
  fixture-ref dup lf-cref-current lf-cref-read must drop ref-pairs ;
: ref-again ( -- cref made )
  lf-cref-count @ ref-fields lf-cref-new must drop swap lf-cref-count @ swap - ;
: ref-level ( -- level ) ref-pairs drop @ ;
: both-reached? ( -- flag flag )
  fixture-ref lf-cref-findable? ref-level lf-level-findable? ;
T{ s" tests/reference/constant-fixture.ndjson" cin-read -> outcome-ok }T
T{ both-reached? ref-again -> true true fixture-ref 0 }T
lf-memo-on lf-audit-memo! lf-audit-renew
T{ both-reached? ref-again -> false false fixture-ref 1 }T
T{ first-constant dup lf-term-identity drop fuel lf-cterm-check -> outcome-ok }T
T{ both-reached? -> true true }T
: unit-identities+! ( n -- )
  dup fixture-ref lf-cref-reach-unit +! ref-level lf-level-reach-unit +! ;
1 unit-identities+!
T{ both-reached? -> false false }T
-1 unit-identities+!
T{ both-reached? -> true true }T
lf-audit-renew
T{ both-reached? -> false false }T
lf-memo-auto lf-audit-memo!

\ ADR 0012 E5 against the name-to-declaration array (ADR 0016 C4): with
\ names interned in the input tier, the environment reads a name's chain;
\ for every name, every limit and each slot test the chain gives what the
\ scan of every earlier declaration gives.
variable e5-name  variable e5-test  variable e5-limit
: e5-args ( -- name test limit ) e5-name @ e5-test @ e5-limit @ ;
: e5-same? ( -- flag )
  e5-args lf-env-chain-first e5-args lf-env-scan-first =
  e5-args lf-env-chain-matches e5-args lf-env-scan-matches = and ;
create e5-tests
  ' lf-slot-accepted? , ' lf-slot-undecided? , ' lf-slot-unsupported? , ' lf-slot-open? ,
  ' lf-slot-final? ,
here e5-tests - 1 cells / constant e5-tests#
variable e5-checks
: e5-tested? ( -- flag )
  true e5-tests# 0 ?do i cells e5-tests + @ e5-test ! e5-same? and 1 e5-checks +! loop ;
: e5-named? ( -- flag )
  true lf-name-numbers 0 ?do i e5-name ! e5-tested? and loop ;
: e5-all? ( -- flag )
  true lf-input-count 1+ 0 ?do i e5-limit ! e5-named? and loop ;
: e5-file ( c-addr u -- flag ) fed-checked ok? must e5-all? env-done unstage ;
T{ s" tests/reference/constant-fixture.ndjson" e5-file -> true }T
T{ s" tests/reference/composition.ndjson" e5-file -> true }T
T{ s" tests/core/check-declaration-cases/composition-postulate.ndjson" e5-file -> true }T
\ The theorem declared twice (a copy of the export with its last line
\ repeated): the second is rejected as already declared (N2), as Lean's
\ kernel does, by both paths; its chain holds both.
: twice ( -- c-addr u ) s" tests/core/check-declaration-cases/composition-twice.ndjson" ;
T{ twice case-file -> outcome-rejected lf-diag-already-declared 2 }T
T{ twice fed-case -> outcome-rejected lf-diag-already-declared 2 }T
T{ twice e5-file -> true }T
T{ e5-checks @ 500 > -> true }T
." E5 chain against scan: " e5-checks @ . ." lookups agree" cr

\ The audit's marks of input nodes are pages that a check holds (shared
\ input, ADR 0016 S8; core/constant-term-boundary.fs): the fed check of
\ composition left some, and a check's start (lf-audit-afresh) gives every
\ one back, its directory empty.
: pages-held ( -- n ) lf-mark-made slab-count ;
: directory-empty? ( -- flag )
  true lf-mark-pages slab-capacity 0 ?do i lf-mark-page @ 0= and loop ;
: pages-kept ( -- held held' empty? )
  s" tests/reference/composition.ndjson" fed-checked ok? must pages-held
  lf-audit-afresh pages-held directory-empty? env-done unstage ;
T{ pages-kept rot 0> -> 0 true true }T
\ And every check gives them back when it begins: a mark planted, after
\ the feed, in the unit of an input projection no declaration uses (node
\ 7 of horizon.ndjson) is gone after the check of its one axiom.
: planted ( -- addr ) 7 lf-input-mark-at ;
: plant-run ( -- flag )
  s" tests/cli/jobs/horizon.ndjson" fed ok? must -12345 planted !
  fuel 64 lf-check-input swap the-env ! drop planted @ -12345 <> env-done unstage ;
T{ plant-run -> true }T
\ After the feed, every input unit lies in the directory: the leaves the
\ feed entered take units after the records' (terms.fs's
\ lf-term-input-unit), so the feed sizes the directory again once they
\ are entered (feed.fs's lf-term-view-grown); a leaf beyond it would get
\ the spare unit, never held, and be audited again at every visit (more
\ fuel in place). In a new context the directory's first size is the
\ records' pages, at least 16 (lib/slab.fs's slab-min-units), of 256
\ units each: rec-missing-ih.ndjson's records need 18 pages, with its
\ leaves 20, so only that second sizing covers them. (A context that fed
\ a larger export before keeps its larger directory, so the run is in a
\ context of its own.)
: record-pages ( -- n ) lf-term-input-records lf-mark-page-mask + lf-mark-page-bits rshift ;
: grows? ( -- flag ) record-pages 16 max lf-mark-pages# < ;
: paged? ( -- grows? covered? ) grows? lf-mark-pages# lf-mark-pages slab-capacity > 0= ;
: leaves-paged ( -- grows? covered? )
  context-new throw dup context-use s" tests/cli/bugs/rec-missing-ih.ndjson" fed ok? must
  paged? unstage context-main context-use rot context-free throw ;
T{ leaves-paged -> true true }T
\ Each leaf that is no record of its own (an even number: a projection's) has a unit of its
\ own there, after the records': entry i the unit records + i. Two leaves with one unit
\ would let the audit pass over the second unread.
: leaf-node ( i -- n ) lf-tleaf lf-tleaf-node @ ;
: own-unit? ( i -- flag )
  dup lf-term-input-records + swap leaf-node lf-term-input-unit if = else drop false then ;
: units-seen ( -- n own? )
  0 true leaves# 0 ?do i leaf-node 1 and 0= if i own-unit? and swap 1+ swap then loop ;
: units-of-leaves ( -- many? own? all? )
  s" tests/cli/bugs/rec-missing-ih.ndjson" fed ok? must  units-seen swap 1 > swap
  lf-term-input-records leaves# + lf-term-input-units =  unstage ;
T{ units-of-leaves -> true true true }T

\ ---------------------------------------------------------------------------
\ The fused reads (plan 9.4.8z3, docs/design/KERNEL_TERM_READS.md): every
\ term number from -2 to past the store's last record, input and store
\ nodes, and some far numbers, read by core/terms.fs's words and by the
\ chains they replaced, kept here as they were: the same validity,
\ identity, tag, fields, data word, record address and input code; the
\ same after the store grew (its block moved), and in a second context
\ with its own view and store while the first keeps its own.
: old-base ( -- n ) lf-term-view lf-tview-base @ ;
: old-input? ( index -- flag ) old-base u< ;
: old-slot ( index -- addr ) old-base - lf-terms store-slot ;
: old-tin-at ( index -- addr ) 1 rshift /quad * lf-term-view lf-tview-records @ + ;
: old-tin-code ( index -- x )
  dup 1 and swap old-tin-at quad-head u32@ head-tag swap lf-tin-entry @ ;
: old-tin-first@ ( index -- first )
  dup old-tin-code dup lf-tin-plain?
  if drop old-tin-at quad-a u32@ lf-tin-child else lf-tin-other@ drop then ;
: old-tin-second@ ( index -- second )
  dup old-tin-code dup lf-tin-plain?
  if drop old-tin-at quad-b u32@ lf-tin-child else lf-tin-other@ nip then ;
: old-valid? ( index -- flag )
  dup old-input? if lf-tin-valid? else old-base - lf-terms store-at? then ;
: old-id ( index -- identity | 0 )
  dup old-valid? 0= if drop 0 exit then
  dup old-input? if invert else old-base - lf-terms store-identity @ then ;
: old-tag@ ( index -- tag )
  dup old-input? if old-tin-code lf-tin-tag-mask and else old-slot u32@ then ;
: old-first@ ( index -- first )
  dup old-input? if old-tin-first@ else old-slot lf-term-first-at + u32@ then ;
: old-second@ ( index -- second )
  dup old-input? if old-tin-second@ else old-slot lf-term-second-at + u32@ then ;
: old-data ( index -- data )
  dup old-input? if lf-tin-data else old-slot lf-term-data-at + u32@ then ;
: old-fields ( index -- tag first second )
  dup old-input? if dup old-tag@ swap lf-tin-fields@ else old-slot lf-term-fields@ then ;
: new-id ( index -- identity | 0 ) lf-term-identity 0= if 0 then ;
variable rd   variable rd-count
\ Whether xt-new and xt-old ( n -- x ) give the same for term number rd.
: rd-same? ( xt-new xt-old -- flag ) rd @ swap execute >r rd @ swap execute r> = ;
: 3= ( a b c d e f -- flag ) 3 pick = >r 3 pick = >r 3 pick = r> and r> and nip nip nip ;
: checks-same? ( -- flag )
  ['] lf-term-valid? ['] old-valid? rd-same? ['] new-id ['] old-id rd-same? and
  ['] lf-term-input? ['] old-input? rd-same? and ;
: node-same? ( -- flag )
  ['] lf-term-tag@ ['] old-tag@ rd-same? ['] lf-term-first@ ['] old-first@ rd-same? and
  ['] lf-term-second@ ['] old-second@ rd-same? and
  ['] lf-term-data-word ['] old-data rd-same? and rd @ lf-term-fields rd @ old-fields 3= and ;
\ An input number's record, its code and both; a valid store node's slot.
: tin-both? ( -- flag ) rd @ lf-tin-record rd @ old-tin-code = swap rd @ old-tin-at = and ;
: place-same? ( -- flag )
  rd @ old-input? if ['] lf-tin-at ['] old-tin-at rd-same? tin-both? and
    ['] lf-tin-code ['] old-tin-code rd-same? and exit then
  rd @ old-valid? if ['] lf-term-slot ['] old-slot rd-same? else true then ;
: reads-same? ( n -- flag )
  rd ! 1 rd-count +! checks-same? place-same? and rd @ old-valid? if node-same? and then ;
: far-same? ( -- flag )
  max-n reads-same? max-n invert reads-same? and 1 31 lshift reads-same? and ;
: reads-agree? ( -- flag )
  far-same? lf-term-base lf-term-count @ + 3 + -2 do i reads-same? and loop ;
\ Some store nodes made with sharing off, until the store's block moved.
: term-block ( -- addr ) lf-terms store-block @ ;
: grown ( -- moved? )
  term-block false lf-term-sharing!
  begin term-block over = while 977 lf-term-bvar 2drop repeat
  true lf-term-sharing! term-block <> ;
\ The input numbers that are terms, and the store's records.
: node-kinds ( -- valid-inputs stores )
  0 lf-term-base 0 ?do i lf-term-valid? - loop lf-term-count @ ;
\ kinds.ndjson: over 1,000 input terms (lets and projections read in
\ place) and a few store nodes.
T{ s" tests/core/reexport/kinds.ndjson" fed node-kinds 0> swap 1000 > 0 rd-count ! reads-agree?
   -> outcome-ok true true true }T
lf-term-base constant kinds-base
T{ grown reads-agree? lf-term-count @ 0> lf-term-base kinds-base = -> true true true true }T
\ Invalid numbers are refused alike: past the store, an even number that
\ carries no node, far numbers.
T{ lf-term-base lf-term-count @ + dup lf-term-valid? swap new-id -1 new-id max-n lf-term-valid?
   -> false 0 0 false }T
\ A second context, fed marks.ndjson (copies in its store) from a stage
\ of its own, reads its own nodes; the first context's are unchanged.
create stg2 /stage allot
create fdd2 /feed allot
: fed2 ( c-addr u -- outcome )
  16 stg2 stage-init ok? must stg2 stage-load-unchecked ok? must stg2 fdd2 lf-feed ;
context-new throw constant ctx2
ctx2 context-use
T{ s" tests/core/stage-cases/marks.ndjson" fed2 lf-term-count @ 0> lf-term-base kinds-base =
   reads-agree? -> outcome-ok true false true }T
T{ grown reads-agree? -> true true }T
context-main context-use
T{ lf-term-base kinds-base = reads-agree? -> true true }T
unstage
ctx2 context-use  lf-name-detach stg2 stage-free  context-main context-use
ctx2 context-free throw
T{ rd-count @ 1000 > -> true }T
." Fused term reads against the old chains: " rd-count @ . ." numbers agree" cr

cases-done
bye
