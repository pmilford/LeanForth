\ The input's session (ADR 0012 E1 as amended 2026-12-19; plan 8.2.1g;
\ kernel/env-session.fs). An input whose names are made in a session tier
\ (names.fs's lf-name-session, the session of a term view too, terms.fs's
\ lf-term-session) grows a step at a time after it ended, as Lean's
\ environment does a declaration at a time: lf-input-open readies it for
\ one more step, the importer adds the step's records above the marks
\ (import/feed-session.fs's lf-feed-step), and lf-input-step ends it, every
\ store, slab and the session tier marked again at its count, so the
\ records below the old marks stay as they were and the new ones join
\ them. The fingerprint is chained: the old one mixed with the step's
\ records (each store's from its old mark to its new count, the names,
\ the references' universe arguments, the name bytes, the inductive data
\ and the term view's live end), so that two contexts that took the same
\ steps from the same start have the same one. lf-input-unstep gives the
\ step back, whether it ended or not, before the next lf-input-open:
\ every store, slab and the session tier rolled back to the old marks,
\ the name index as it was, the old fingerprint. While a step is open
\ the input is not intact, so no check runs and no environment is
\ current.
\ lf-input-open ( -- outcome ): ok; invalid, nothing changed, without a
\ session or for an input that is not intact or has a step open.
\ lf-input-step ( -- outcome ): ok; invalid with no step open or for a
\ name store out of range, full when a mark's stack cannot grow -- the
\ step then still open. lf-input-unstep ( -- outcome ): ok; invalid,
\ nothing changed, when there is no step to give back (none opened, or
\ given back already) or a rollback refuses (a store broken: the input
\ then stays open, never intact).
\ The session's marks and what a step found are fields of the input's
\ record (input.fs), which rolls a check's scratch back to them.
\ State: none of its own.

require ../lib/lib.fs
require ../lib/bytes.fs
require ../lib/slab.fs
require ../lib/store.fs
require ./compact-tier.fs
require ./constant-references.fs
require ./input.fs
require ./levels.fs
require ./names.fs
require ./terms.fs

: lf-input-stepping? ( -- flag ) lf-input-state lf-inrec-stepping @ ;
: lf-input-old ( -- addr ) lf-input-state lf-inrec-old-marks ;
: lf-input-old-mark ( k -- mark ) /store-mark * lf-input-old + ;
: lf-input-old-slab-mark ( k -- mark )
  /slab-mark * lf-input-state lf-inrec-old-slab-marks + ;
: lf-input-marks-size ( -- u ) 0 lf-inrec-session 0 lf-inrec-marks - ;
: lf-input-marks-saved ( st -- st )
  dup lf-inrec-marks over lf-inrec-old-marks lf-input-marks-size move
  lf-input-tier-mark over lf-inrec-old-tier-mark /tier-mark move ;
: lf-input-ends-saved ( st -- st )
  lf-input-fingerprint over lf-inrec-old-print !
  lf-input-bytes @ over lf-inrec-old-bytes ! lf-more-count over lf-inrec-old-more ! ;
\ The names under the view at the session mark: a step's own are staged
\ before the input opens (import/stage-session.fs), so not lf-name-numbers.
: lf-input-names# ( -- n )
  0 lf-input-tier-mark tier-mark-part lf-input-session tier-names cons-mark-numbers ;
: lf-input-counts-saved ( st -- st )
  lf-input-ends-saved lf-input-names# over lf-inrec-old-names !
  lf-cref-input-pairs nip over lf-inrec-old-pairs !
  lf-term-live over lf-inrec-old-live ! ;
: lf-input-saved ( -- )
  lf-input-state lf-input-marks-saved lf-input-counts-saved
  true swap lf-inrec-undoable ! ;
: lf-input-open-ok? ( -- flag )
  lf-input-session 0<> lf-input-intact? and lf-input-stepping? 0= and
  lf-input-borrowed? 0= and ;
: lf-input-open ( -- outcome )
  lf-input-open-ok? 0= if outcome-invalid exit then
  lf-input-saved lf-input-state true over lf-inrec-stepping ! lf-inrec-sealed off
  outcome-ok ;
\ The step's records in the fingerprint: each store's span from its old
\ mark, with its count and generation, as lf-fp-store mixes them from 0.
\ The records read in place are mixed too, which for the base its tier's
\ address stands for (lf-fp-terms): the names' hashes, the expressions and
\ the literals' limbs and bytes. Two steps that differ in no more than a
\ name's spelling differ in the names alone.
: lf-fp-span-records ( h from n store -- h' )
  >r r@ lf-fp-width * swap r> store-slot swap lf-fp-cells ;
: lf-fp-span-ids ( h from n store -- h' ) >r swap r> store-identity swap lf-fp-cells ;
: lf-fp-span ( h from to store -- h' )
  >r over - rot r@ lf-fp-state 2 pick 2 pick r@ lf-fp-span-records
  -rot r> lf-fp-span-ids ;
: lf-fp-store-step ( h k -- h' )
  dup lf-input-old-mark mark-count @ swap lf-input-store dup store-count @ swap
  lf-fp-span ;
: lf-fp-names-step ( h -- h' )
  lf-name-used @ tuck fnv-step swap lf-input-state lf-inrec-old-bytes @ tuck -
  swap lf-name-bytes + swap bytes-mix ;
: lf-fp-pool-step ( h -- h' )
  lf-cref-input-pairs lf-input-state lf-inrec-old-pairs @ tuck - >r 2* cells + r>
  2* lf-fp-cells ;
: lf-fp-view-step ( h -- h' )
  lf-name-numbers dup >r fnv-step lf-input-state lf-inrec-old-names @ r> swap
  ?do i lf-name-hash fnv-step loop ;
\ The step's nodes, two to a record of two cells.
: lf-fp-nodes-step ( h -- h' )
  lf-term-live tuck fnv-step swap lf-input-state lf-inrec-old-live @ tuck -
  ?dup if swap lf-tin-session-at swap lf-fp-cells else drop then ;
: lf-fp-slab-step ( h k -- h' )
  dup lf-input-old-slab-mark slab-mark-count @ swap lf-input-slab
  2dup slab-count swap - over slab-unit * >r slab-at r> bytes-mix ;
: lf-fp-more-step ( h -- h' )
  lf-more-count tuck fnv-step swap lf-input-state lf-inrec-old-more @ tuck -
  ?dup if swap lf-more-cell swap lf-fp-cells else drop then ;
: lf-input-step-print ( -- h )
  lf-input-fingerprint lf-input-stores# 0 ?do i lf-fp-store-step loop
  lf-input-slabs# 0 ?do i lf-fp-slab-step loop
  lf-fp-names-step lf-fp-pool-step lf-fp-view-step lf-fp-nodes-step lf-fp-more-step ;
\ The new marks: the slabs' and the session tier's, which can be full,
\ then the stores', which cannot fail for valid stores. The old ones are
\ kept apart (lf-input-saved), so a failure leaves the step to give back.
: lf-input-remarked? ( -- flag )
  ['] lf-slab-marked? lf-input-slabs-all?
  lf-input-tier-mark lf-input-session tier-mark ok? and
  ['] lf-mark-ok? lf-input-all? and ;
: lf-input-step-ok? ( -- flag ) lf-input-stepping? lf-name-state-valid? and ;
: lf-input-step ( -- outcome )
  lf-input-step-ok? 0= if outcome-invalid exit then
  lf-input-step-print lf-input-remarked? 0= if drop outcome-full exit then
  lf-input-state tuck lf-inrec-fingerprint ! lf-name-used @ lf-input-bytes !
  true over lf-inrec-sealed ! lf-inrec-stepping off outcome-ok ;
\ Giving the step back. The name index first, newest declaration first,
\ while the declarations are there; then the stores, slabs and tier to
\ the old marks, which become the marks again.
: lf-input-unlink ( i -- )
  dup lf-input-decl lf-idecl-prev @ swap lf-input-name lf-input-newest-cell ! ;
: lf-input-unlinked ( -- )
  4 lf-input-old-mark mark-count @ lf-input-count
  2dup < if 1- do i lf-input-unlink -1 +loop else 2drop then ;
: lf-old-store-back ( k -- flag ) dup lf-input-old-mark swap lf-input-store lf-mark-back ;
: lf-old-slab-back ( k -- flag )
  dup lf-input-old-slab-mark swap lf-input-slab lf-slab-back? ;
: lf-input-all-back? ( -- flag )
  true lf-input-stores# 0 ?do i lf-old-store-back and loop
  lf-input-slabs# 0 ?do i lf-old-slab-back and loop
  lf-input-state lf-inrec-old-tier-mark lf-input-session tier-rollback ok? and ;
: lf-input-marks-restored ( st -- st )
  dup lf-inrec-old-marks over lf-inrec-marks lf-input-marks-size move
  dup lf-inrec-old-tier-mark lf-input-tier-mark /tier-mark move ;
: lf-input-counts-restored ( st -- st )
  dup lf-inrec-old-print @ over lf-inrec-fingerprint !
  dup lf-inrec-old-bytes @ dup lf-input-bytes ! lf-name-used !
  dup lf-inrec-old-more @ lf-input-more slab-cut ;
: lf-input-restored ( -- )
  lf-input-state lf-input-marks-restored lf-input-counts-restored
  true over lf-inrec-sealed ! dup lf-inrec-stepping off lf-inrec-undoable off ;
: lf-input-unstep-ok? ( -- flag )
  lf-input-session 0<> lf-input-state lf-inrec-undoable @ and ;
: lf-input-broken ( -- outcome ) true lf-input-state lf-inrec-stepping ! outcome-invalid ;
: lf-input-unstep ( -- outcome )
  lf-input-unstep-ok? 0= if outcome-invalid exit then
  lf-input-unlinked false lf-input-state lf-inrec-sealed !
  lf-input-all-back? if lf-input-restored outcome-ok else lf-input-broken then ;
