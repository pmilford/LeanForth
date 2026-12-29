\ Untrusted same-session simultaneous universe substitution for mixed
\ syntax. The current session context must contain every source parameter
\ and every actual parameter. Every source parameter must also occur in the
\ formal list; actuals are not recursively substituted. This is not type or
\ proof checking. Exclude reset, raw mutation and callbacks during a call.
\ Caller arrays must be aligned, readable and disjoint from the stores,
\ contexts and module data. Handles are forgeable. On failure the stores
\ roll back to a scratch mark, but identities never rewind.
\ The method (ADR 0033): one walk (open-walk.fs), as Lean's
\ instantiate_lparams is one replace (instantiate.cpp 236-253). It checks
\ each node it visits and builds the new one on its way back. A node
\ without a universe parameter is its own image and is not visited below
\ (Lean's has_param_univ, instantiate.cpp 232-237); a node met again has its
\ image from the call's memo (replace-memo.fs), and a level its own
\ (lf-lsubst-next). So a call costs the nodes and edges with a parameter
\ and each level once, whatever the term's size or the number of its paths.
\ What was asked of the whole term before the walk is asked of the nodes
\ it visits; the parts without a parameter come back as they were.
\ State: one walk record, lf-mls-walker (the source audit, and the fuel
\ left between the passes), one job record, lf-mls-job (the substitution,
\ the mark to roll back to, the count of reached terms), the build's walker
\ and memo (lf-mls-builder, lf-mls-memo), the replacement levels, new level
\ pairs and reached terms (lf-mls-actual-cells, lf-mls-arg-pairs,
\ lf-mls-reached-cells), and the set of the terms an audit reached, a hash
\ table lf-mls-set (lib/htab.fs), all members of the checker context
\ (lib/context.fs). Single-threaded within one context.
\ mixed-signature-audit runs the source audit alone through
\ lf-mls-audit-formals.

require ../lib/lib.fs
require ../lib/bits.fs
require ../lib/slab.fs
require ../lib/hash32.fs
require ../lib/htab.fs
require ../core/constant-references.fs
require ../core/constant-term-boundary.fs
require ../core/derivation-log.fs
require ../core/diagnostics.fs
require ../core/generation-handles.fs
require ../core/levels.fs
require ../core/scratch-marks.fs
require ../core/tagged-sort-boundary.fs
require ../core/terms.fs
require ./level-substitute.fs
require ./open-walk.fs
require ./replace-memo.fs

begin-structure /lf-mlsrec
  field: lf-mlsrec-formals     \ address of the formal parameter IDs
  field: lf-mlsrec-count       \ number of formals
  /lf-scratch +field lf-mlsrec-mark  \ the stores to roll back to
  field: lf-mlsrec-reached     \ terms it reached (lf-mls-reached-cells)
end-structure
lf-walk-room context-walk: lf-mls-walker
/lf-mlsrec context-record: lf-mls-job
\ The replacement levels, a rebuilt reference's new level pairs, and the
\ terms the audit reached, each listed once: growable arrays with no fixed
\ limit (plan task 6.2.0); one the heap cannot grow is full.
1 cells context-slab: lf-mls-actual-cells
2 cells context-slab: lf-mls-arg-pairs
1 cells context-slab: lf-mls-reached-cells
/lf-walker context-record: lf-mls-builder
/lf-rmemo context-record: lf-mls-memo
\ The set of the terms an audit reached: entry n is the n-th listed term,
\ found by its index (a hash is only a hint, an entry is equal only when
\ its term is the one sought).
/htab context-record: lf-mls-set
macro: lf-mls-node ( i -- node ) lf-mls-reached-cells slab-at @ ;macro
: lf-mls-set-rehash ( n htab -- h ) drop lf-mls-node hash-fmix ;
: lf-mls-set-same ( n key htab -- flag ) drop swap lf-mls-node = ;
create lf-mls-set-hooks /htab-hooks allot
' lf-mls-set-rehash ' lf-mls-set-same lf-mls-set-hooks htab-hooks!
: lf-mls-set-make ( -- ) 4 lf-mls-set-hooks lf-mls-set htab-init drop ;
' lf-mls-set-make context-setup
:noname ( -- ) lf-mls-set htab-free ; context-teardown

\ Fuel left after a call; the signature probe continues with it, and tests
\ read it. Every helper this module calls reports only ok, invalid,
\ exhausted or full, and so does every word here.
: lf-mls-fuel ( -- addr ) lf-mls-walker walk-fuel ;
: lf-mls-formals ( -- addr ) lf-mls-job lf-mlsrec-formals ;
: lf-mls-count ( -- addr ) lf-mls-job lf-mlsrec-count ;
\ The arrays' first units, valid while they do not grow (never during a
\ pass, which reserves first).
: lf-mls-actuals ( -- addr ) 0 lf-mls-actual-cells slab-at ;
: lf-mls-args ( -- addr ) 0 lf-mls-arg-pairs slab-at ;

\ The rollback point: a scratch mark of the term, level and reference
\ stores (core/scratch-marks.fs), taken before the replacements are read
\ and given back after a failed build: ok, or invalid. LIFO: nothing this
\ module calls between the two takes a mark of its own, and nothing
\ called there begins another substitution. A refused rollback makes the
\ outcome invalid.
: lf-mls-scratch ( -- scratch ) lf-mls-job lf-mlsrec-mark ;
: lf-mls-snapshot ( -- outcome ) lf-mls-scratch lf-scratch-mark ;
: lf-mls-rollback ( status -- status )
  lf-mls-scratch lf-scratch-rollback lf-scratch-settled ;

\ The formals and replacements checked, once a call, on this module's fuel.
: lf-mls-substitution ( -- formals actuals count )
  lf-mls-formals @ lf-mls-actuals lf-mls-count @ ;
: lf-mls-inputs ( -- outcome )
  lf-mls-substitution lf-lsubst-use lf-mls-walker lf-lsubst-inputs ;

\ The audit marks every reachable term and checks every source level
\ against the formals, allocating nothing: a symbolic Sort's level
\ and each level of a constant's reference. The whole graph was validated
\ first, so children are earlier nodes. A term is marked as reached by
\ listing it and entering it in the set, the first time the audit
\ reaches it; then its levels are checked and its children pushed. Every
\ occurrence costs a unit of fuel, but a term reached again by another
\ path is skipped: its checks read only the term, never the path or the
\ binders around it, and were made at its first visit. So a shared term
\ costs its nodes and edges, not its paths, as in Lean's
\ instantiate_lparams (instantiate.cpp 236-253), whose replace caches a
\ shared node's result per binder offset (replace_fn.cpp 16-40); the
\ offset changes nothing here, so one visit per node is enough.
: lf-mls-site ( -- site ) c" mixed-level-substitute lf-mixed-level-substitute" ;
macro: lf-mls-reached ( -- addr ) lf-mls-job lf-mlsrec-reached ;macro
: lf-mls-find ( index -- n true | slot false ) dup hash-fmix lf-mls-set htab-find ;
: lf-mls-reached? ( index -- flag ) lf-mls-find nip ;
\ A list or set the heap cannot grow is full, recorded with its count and
\ room.
: lf-mls-crowded ( n -- n ) lf-mls-reached-cells lf-mls-site lf-diag-slab-full ;
: lf-mls-list ( index -- outcome )
  lf-mls-reached @ lf-mls-reached-cells lf-cells-add
  dup outcome-full = if swap lf-mls-crowded swap then swap lf-mls-reached ! ;
: lf-mls-set-full ( -- outcome )
  lf-mls-reached @ lf-mls-set htab-slots lf-mls-site lf-diag-work-stack-full
  lf-diag-note outcome-full ;
\ Marking a term not reached before: listed as entry n, entered at the
\ set's empty slot that the find gave (the list's growth leaves the set
\ alone).
: lf-mls-enter ( slot n outcome -- outcome )
  dup ok? if drop swap lf-mls-set htab-put outcome-ok else nip nip then ;
: lf-mls-mark ( index -- outcome )
  lf-mls-set htab-ready ok? 0= if drop lf-mls-set-full exit then
  dup lf-mls-find if 2drop outcome-ok exit then
  lf-mls-reached @ rot lf-mls-list lf-mls-enter ;
: lf-mls-sources ( addr count walk -- outcome )
  swap 0 ?do over i lf-cref-pair@ drop over lf-lsubst-walk-source dup ok? 0=
    if nip nip unloop exit then drop loop 2drop outcome-ok ;
: lf-mls-reference ( first second walk -- outcome )
  >r lf-cterm-pair lf-cref-levels if r> lf-mls-sources else r> drop outcome-invalid then ;
: lf-mls-refused ( first second walk tag outcome -- outcome ) >r 2drop 2drop r> ;
\ Lean's has_param_univ test (instantiate.cpp 232-237, the skip at line
\ 236; compact-store plan step S4): a term without universe parameters
\ is its own image, so the
\ audit neither visits nor lists it (it costs no unit as a child, one as
\ the root) and the build gives it back unchanged (lf-mls-look). Its
\ data word tells (core/terms.fs: the parameter bit, from its levels when
\ they were made); a term without a data word is walked. Its levels need
\ no check against the formals (none is a parameter). Their shape and the
\ rest of its graph were checked when the declaration was taken in (ADR
\ 0033), and before the audit of a signature by lf-cterm-check.
macro: lf-mls-closed? ( node -- flag ) lf-term-no-params? ;macro
: lf-mls-children ( first second walk -- outcome )
  ['] lf-mls-closed? walk-children-unless ;
\ The first visit of a term: mark it, check it, push its children.
: lf-mls-first ( first second walk tag -- outcome )
  over walk-node @ lf-mls-mark dup ok? 0= if lf-mls-refused exit then drop
  dup lf-term-binary-tag? if drop lf-mls-children exit then
  case lf-tag-symbolic-sort of nip lf-lsubst-walk-source endof
    lf-tag-constant of lf-mls-reference endof
    lf-tag-bvar of drop 2drop outcome-ok endof
    lf-tag-proj of drop 2drop outcome-ok endof
    lf-tag-lit of drop 2drop outcome-ok endof
    lf-tag-str of drop 2drop outcome-ok endof
    walk-bad-tag endcase ;
: lf-mls-skip? ( walk -- flag ) walk-node @ dup lf-mls-reached? swap lf-mls-closed? or ;
: lf-mls-dispatch ( first second walk tag -- outcome )
  over lf-mls-skip? if lf-walk-skip else lf-mls-first then ;
: lf-mls-visit ( walk -- outcome ) ['] lf-mls-dispatch lf-term-visit ;
\ A new audit starts with an empty set and lists nothing yet; it empties
\ the set when it ends, each entry taken out (Algorithm R) or, when the
\ set has few slots for its entries, the whole table cleared, so that an
\ audit costs the terms it reaches. A set an audit left with entries (a
\ THROW out of it) is cleared when the next one starts; a set without a
\ table (no heap at its making) is made again, or the audit is full.
: lf-mls-set-ready ( -- outcome )
  lf-mls-set htab-live? 0= if lf-mls-set-make then
  lf-mls-set htab-live? 0= if lf-mls-set-full exit then
  lf-mls-set htab-count if lf-mls-set htab-clear then outcome-ok ;
: lf-mls-unseen ( -- outcome ) 0 lf-mls-reached ! lf-mls-set-ready ;
: lf-mls-unlist ( i -- ) dup lf-mls-node hash-fmix lf-mls-set htab-remove drop ;
: lf-mls-forget ( -- )
  lf-mls-set htab-slots lf-mls-reached @ 4 * <
  if lf-mls-set htab-clear exit then
  lf-mls-reached @ 0 ?do i lf-mls-unlist loop ;
\ The formals and count are those last given to lf-lsubst-use.
: lf-mls-walk ( root -- status )
  ['] lf-mls-visit lf-mls-walker lf-mls-site lf-diag-run ;
: lf-mls-audit-from ( root -- status )
  lf-mls-unseen ok-then? if lf-mls-walk lf-mls-forget then ;

\ The source audit alone, as mixed-signature-audit runs it on a candidate
\ signature: every term reachable from root and every source level against
\ count formal IDs at formals, with the given fuel; gives the fuel left.
\ The caller has validated root's graph (lf-cterm-check). An audit reads
\ no actuals, so none are given. Nothing is allocated. Negative fuel or a
\ negative count is invalid and spends nothing.
: lf-mls-audit-input? ( count fuel -- flag ) 0< 0= swap 0< 0= and ;
: lf-mls-audit-formals ( root formals count fuel -- fuel' status )
  2dup lf-mls-audit-input? 0= if nip nip nip outcome-invalid exit then
  lf-mls-fuel ! 0 swap lf-lsubst-use lf-mls-audit-from lf-mls-fuel @ swap ;

\ ---- The build. The walk's fuel is lent to a level's walk and taken back.
: lf-mls-level ( root -- result outcome )
  lf-mls-builder frame-fuel @ lf-lsubst-fuel !  lf-lsubst-next
  lf-lsubst-fuel @ lf-mls-builder frame-fuel ! ;
: lf-mls-made ( index identity true | false -- index outcome )
  if drop outcome-ok else 0 outcome-full then ;
: lf-mls-bad ( x -- 0 outcome ) drop 0 outcome-invalid ;
\ A symbolic Sort over its substituted level: stamped, or invalid.
: lf-mls-new-sort ( level -- index outcome )
  dup lf-level-identity if lf-hterm-sort lf-mls-made else lf-mls-bad then ;
: lf-mls-sorted ( node level -- index outcome )
  dup lf-mls-level ok-then? 0= if nip nip 0 swap exit then
  tuck = if drop outcome-ok else nip lf-mls-new-sort then ;
: lf-mls-sort ( node -- index outcome )
  dup lf-term-first@ over lf-term-second@ 2 pick lf-cterm-sort?
  if dup lf-term-first@ lf-mls-sorted else lf-mls-bad then ;
\ A constant over a new reference whose levels are the substituted ones in
\ lf-mls-args; the levels are unchanged exactly when the pairs are equal,
\ since a live level's identity does not change during a call.
: lf-mls-pair ( level -- index identity outcome )
  lf-mls-level ok-then? 0= if 0 0 rot exit then
  dup lf-level-identity if outcome-ok else 0 outcome-invalid then ;
: lf-mls-arg! ( index identity position -- )
  >r swap lf-mls-args r> lf-cref-pair 2! ;
: lf-mls-arg ( addr position -- outcome )
  tuck lf-cref-pair@ drop lf-mls-pair ok-then?
  if rot lf-mls-arg! outcome-ok else nip nip then ;
: lf-mls-arg-at ( addr i -- addr outcome ) over swap lf-mls-arg ;
: lf-mls-args! ( addr count -- outcome ) ['] lf-mls-arg-at ok-each nip ;
: lf-mls-changed? ( addr count -- flag ) 2* lf-mls-args swap cells= 0= ;
: lf-mls-arg-room ( addr count -- addr count outcome )
  dup lf-mls-arg-pairs slab-hold ;
: lf-mls-substituted ( addr count -- changed outcome )
  lf-mls-arg-room ok-then? 0= if nip false swap exit then
  2dup lf-mls-args! dup ok?
  if drop lf-mls-changed? outcome-ok else nip nip false swap then ;
: lf-mls-new-constant ( slot -- index outcome )
  dup lf-cref-name@ rot lf-crec-arity @ >r lf-mls-args r> lf-cref-new
  if lf-cterm-new lf-mls-made else 0 outcome-full then ;
: lf-mls-rebuilt ( node -- index outcome )
  lf-term-first@ dup lf-cref-current lf-cref-record
  if lf-mls-new-constant else 0 outcome-invalid then ;
\ A constant node carries its own stamp, a zero and a live reference (the
\ same questions as constant-term-boundary.fs's lf-cterm-reference).
: lf-mls-node-pairs ( node -- addr count true | false )
  dup lf-term-stamped? over lf-term-second@ 0= and
  if lf-cterm-ref lf-cref-levels else drop false then ;
: lf-mls-constant ( node -- index outcome )
  dup lf-mls-node-pairs 0= if lf-mls-bad exit then
  lf-mls-substituted ok-then? 0= if nip 0 swap exit then
  if lf-mls-rebuilt else outcome-ok then ;
\ A bound variable too far out for a data word (core/terms.fs) is met here
\ and stays; any other leaf has no universe parameter and is never met.
: lf-mls-bvar ( node -- index outcome )
  dup lf-term-first@ over lf-term-second@ lf-repr-leaf?
  if outcome-ok else lf-mls-bad then ;
: lf-mls-leaf ( node -- index outcome )
  dup lf-term-tag@ case lf-tag-symbolic-sort of lf-mls-sort endof
    lf-tag-constant of lf-mls-constant endof
    lf-tag-bvar of lf-mls-bvar endof  >r lf-mls-bad r> endcase ;

\ The walk's look and join. An image belongs to the node, not to the
\ binders above it: it is kept under offset 0.
: lf-mls-keep ( image node -- ) 0 lf-mls-memo lf-rmemo! ;
: lf-mls-kept ( image outcome node -- image outcome )
  over ok? if 2 pick swap lf-mls-keep else drop then ;
: lf-mls-look ( node frames -- image outcome true | node false )
  drop dup lf-mls-closed? if outcome-ok true exit then
  dup 0 lf-mls-memo lf-rmemo@ if nip outcome-ok true exit then
  dup lf-term-binary? 0= if dup >r lf-mls-leaf r> lf-mls-kept true exit then
  dup lf-walk-children? if false else lf-mls-bad true then ;
: lf-mls-join ( image1 node image2 -- image outcome )
  over >r lf-replace-update r> lf-mls-kept ;
:noname ( -- )
  ['] lf-mls-look ['] lf-mls-join ['] lf-walk-enter lf-mls-builder lf-walker-init ;
context-setup
:noname ( -- ) lf-mls-builder frame-free lf-mls-memo lf-rmemo-release ; context-teardown
\ Recovery after a THROW out of the walk (which leaves the frames busy, so
\ that every later substitution refuses as invalid): the frames idle again,
\ the memo emptied; as lf-mixed-rebuild-reset (mixed-beta.fs) for the
\ other passes. The code that catches it discards what the walk made.
: lf-mls-reset ( -- ) lf-mls-builder frame-reset lf-mls-memo lf-rmemo-empty ;

\ The root's image, from the fuel in lf-mls-fuel, what is left kept there.
: lf-mls-explain ( outcome -- outcome ) lf-mls-builder lf-mls-site lf-diag-frames ;
: lf-mls-build ( index -- index' outcome )
  lf-mls-fuel @ lf-mls-builder frame-fuel !  0 lf-mls-memo lf-rmemo-begin
  0 lf-mls-builder frame-run lf-mls-explain dup lf-mls-memo lf-rmemo-end
  lf-mls-builder frame-fuel @ lf-mls-fuel ! ;

\ The passes in order: the root handle and stores, the replacements (live,
\ and in level scope), then the build. A failed build rolls the stores back
\ to the snapshot.
: lf-mls-serials? ( -- flag ) lf-term-serial @ 0< 0= lf-level-serial @ 0< 0= and ;
: lf-mls-ready? ( index id -- flag )
  lf-hterm-valid? lf-cref-state-valid? and lf-mls-serials? and ;
: lf-mls-actual ( pairs position -- flag )
  tuck lf-cref-pair@ 2dup lf-hlevel-valid?
  if drop swap cells lf-mls-actuals + ! true else 2drop drop false then ;
: lf-mls-actual-at ( pairs i -- pairs flag ) over swap lf-mls-actual ;
: lf-mls-actuals! ( pairs count -- flag ) ['] lf-mls-actual-at all? nip ;
\ Every source parameter must be a formal and in the context.
: lf-mls-checks ( -- outcome )
  lf-mls-inputs dup ok? if true lf-lsubst-scoped ! lf-lsubst-unseen then ;
: lf-mls-finish ( index -- index id 0 | status )
  dup lf-term-identity
  if outcome-ok else drop outcome-invalid lf-mls-rollback then ;
: lf-mls-apply ( index -- index id 0 | status )
  lf-mls-build ok-then? if lf-mls-finish else lf-mls-rollback then ;
: lf-mls-run ( index id -- index id 0 | status )
  drop lf-mls-checks dup ok? if drop lf-mls-apply else nip then ;
: lf-mls-use ( formals pairs count -- pairs count )
  dup lf-mls-count ! rot lf-mls-formals ! ;
: lf-mls-prepare ( index id pairs count -- index id outcome )
  2over lf-mls-ready? 0= if 2drop outcome-invalid exit then
  dup lf-mls-actual-cells slab-hold ok-then? 0= if nip exit then
  lf-mls-snapshot ok-then2? if lf-mls-actuals! flag>outcome then ;

\ Substitute count actual (index identity) level pairs for count formal IDs
\ in a live term. The replacements are checked before the walk, the term by
\ the walk; a refusal gives the stores back what the walk made, but not the
\ identities. Fuel: each visit of a term or level node costs a unit, one
\ reached before too; the replacements' levels cost theirs once a call.
\ Bounded list scans and identity checks are not charged. Status is invalid
\ for malformed, stale or out-of-scope input, exhausted when the fuel runs
\ out, and full for a full work stack or store or a spent identity serial.
: lf-mls-pass
  ( index id formals actual-pairs count fuel -- index id 0 | status )
  lf-mls-walker walk-budget 0= if 2drop 2drop drop outcome-invalid exit then
  dup 0< if 2drop 2drop drop outcome-invalid exit then
  lf-mls-use lf-mls-prepare dup ok? if drop lf-mls-run else nip nip then ;
\ The derivation log (ADR 0013): with it on, the substitution is one
\ instantiate-levels step of the type with count levels; both paths run
\ the same pass.
: lf-mls-logged ( index id formals actual-pairs count fuel -- index id 0 | status )
  5 pick 2 pick lf-rule-instantiate-levels lf-log-open lf-mls-pass lf-log-close-maybe ;
: lf-mixed-level-substitute
  ( index id formals actual-pairs count fuel -- index id 0 | status )
  lf-log? if lf-mls-logged else lf-mls-pass then ;
\ A successful substitution's result with the fuel it left (for the
\ callers that report it: env-signature.fs, mixed-signature-probe.fs).
: lf-mls-left ( root identity 0 | status -- root identity fuel' 0 | status )
  dup ok? if drop lf-mls-fuel @ outcome-ok then ;
