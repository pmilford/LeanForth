\ The kernel's session (ADR 0012 E1, E3-E5 and ADR 0016 C3 as amended
\ 2026-12-19; plan 8.2.1g): a checked base stays loaded -- Init's
\ snapshot, read as an input tier (import/snapshot-tier.fs) -- and the
\ kernel's input grows one declaration (or one inductive block) at a time
\ on top of it, each step checked and published as soon as it is added,
\ as Lean's elaborator hands its kernel one declaration at a time
\ (addDecl, Lean/AddDecl.lean). The shape is Lean's own (SMap.lean,
\ map1 imported, map2 local): the base is one sealed tier; the session
\ is one open tier over it, the session stage's (import/stage-session.fs's
\ stage-session), which the name and term views read beside the base
\ (core/names.fs's lf-name-session, core/terms.fs's lf-term-session); a
\ LIFO session mark on it (core/input.fs) moves up a step at a time, and a
\ check's scratch above it is rolled back after every check. Records
\ below the mark are never changed; a step only adds above it.
\
\ Visible sets. A check may carry a set of the slots it may see
\ (environment.fs's /lf-vset, lf-env-begin-in), chosen by the caller, as
\ Lean's elaborator chooses the environment each declaration is checked
\ in (every `example`, every failed branch, is checked and taken back).
\ The kernel admits a set (kss-set) only when (a block of inductive
\ types, added as one declaration, counting as one slot: all its slots
\ or none):
\   (i)   it holds at most one slot per name;
\   (ii)  it holds the whole base;
\   (iii) it holds no session slot with a base slot's name;
\   (iv)  it holds a session slot d only when every query of d's lookup
\         list, asked again in the set (the slots of the set below d),
\         gives the recorded answer.
\ Rule (iv) is ADR 0020's I1.3, the reviewed statement of what a verdict
\ depends on (env-import.fs reuses a snapshot's verdict by it): every
\ query a check made is recorded, deciding or aside, so a slot whose
\ queries all answer alike in the set was checked against what the set
\ means by every name it used. Dependencies are no substitute: aside
\ queries record none. Lean never meets these cases -- one constant per
\ name (SMap.lean:36-41), a declared name refused (containsOnBranch,
\ AddDecl.lean:135), branches meeting only by a re-check (replayKernel,
\ Environment.lean:2594-2615) -- so a set is refused, never repaired. A
\ set admits only accepted slots; rejected and abandoned slots stay in
\ the log, final, outside every later set. The default set, 0, is every
\ slot: the behaviour of a whole run, unchanged.
\
\ Interface (a session per context, its record a context member):
\   kss-open ( base -- outcome ) the session over the sealed base stage:
\     the session stage made and the base fed with it (import/feed-session.fs's
\     lf-feed-session); the caller then makes the environment and
\     publishes the base's verdicts (a snapshot's, cli/check-run.fs).
\     ok; invalid for a base that is not sealed or a session already
\     open; full; or the feed's outcome (the session then closed).
\   kss-ready ( xt -- outcome ) the base is checked: every slot of the
\     current environment final; xt ( -- ) checks one declaration, as
\     lf-env-step runs it (kernel/check-declaration.fs's
\     lf-check-declaration, or the command line's timed check). ok, or
\     invalid without an open session, a valid current environment, or
\     with a slot not final.
\   kss-set ( addr n -- set outcome ) the set of the base and the n
\     session slots at addr (cells), admitted under (i)-(iv): (set ok);
\     (0 invalid) for a slot that is no accepted session slot, one given
\     twice, or a rule broken; (0 full) for no heap. kss-set-free frees
\     one (0 too).
\   kss-add ( xt set -- first n outcome ) one step: xt ( -- outcome )
\     hands the step's export lines to the session stage (stage-line;
\     import/stage-session.fs's stage-step), the step is fed, the environment
\     grows by its declarations (n, from slot first: one, or an inductive
\     block's members, environment.cpp:225-269), and each is checked with
\     set (0: every slot) and published. The outcome is the first not
\     accepted of the step's slots, or ok. A step refused before its
\     checks -- staging, feeding or growing refused (invalid, full), a
\     set not of this environment (invalid) -- leaves the session exactly
\     as before, n 0; a check that threw breaks the session (invalid
\     from then on).
\   kss-close ( -- ) the names detached, the feed's maps and the session
\     stage freed; the caller frees the base stage afterwards.
\ Serial only: a session is never read by workers (the borrow words
\ refuse a session input, core/input-session.fs's lf-input-open-ok?).
\ State: one context cell, kss-at, the session's heap block, freed by
\ kss-close and with the context. The block is not a context member: the
\ name and term views, the input and the feed keep the addresses of the
\ session stage's tier and sets, and a declaration may move the main
\ context (lib/context.fs). After such a move the input's marks no longer
\ hold (core/input.fs), so the session is no longer ready and every add
\ is invalid; kss-close, then kss-open, start afresh.

require ../lib/lib.fs
require ../lib/bits.fs
require ../lib/blocks.fs
require ../lib/context.fs
require ../core/compact.fs
require ../core/names.fs
require ../core/input.fs
require ../core/input-session.fs
require ../import/stage-session.fs
require ../import/feed-session.fs
require ./environment.fs
require ./env-publish.fs

begin-structure /kss
  /stage +field kss-stage      \ the session stage over the base
  /feed +field kss-feed        \ its feed, whose maps the steps grow
  field: kss-base-count        \ the base's declarations; 0 until kss-ready
  field: kss-check             \ xt ( -- ) of one check
  field: kss-broken            \ true once a check threw
end-structure
1 cells context-record: kss-at
: kss ( -- kss|0 ) kss-at @ ;
: kss-open? ( -- flag ) kss 0<> ;
: kss-base# ( -- n ) kss ?dup 0= if 0 exit then kss-base-count @ ;
: kss-ready? ( -- flag )
  kss-base# 0= if false exit then
  kss kss-broken @ 0= lf-env-current dup if nip then and ;
\ The session stage, of an open session (for a caller's report: its
\ declarations' names).
: kss-session-stage ( -- stage ) kss kss-stage ;

\ ---- Opening and closing.
: kss-close ( -- )
  kss-open? 0= if exit then
  lf-name-detach kss kss-feed feed-free kss kss-stage stage-free
  kss-at heap-release ;
' kss-close context-teardown
: kss-made ( base -- outcome )
  dup kss kss-stage stage-session dup ok? 0= if nip exit then drop
  kss kss-stage kss kss-feed lf-feed-session ;
: kss-open ( base -- outcome )
  kss-open? if drop outcome-invalid exit then
  dup stage-sealed? 0= if drop outcome-invalid exit then
  /kss kss-at block-zeroed ok-then? 0= if exit then
  kss-made dup ok? 0= if kss-close then ;
: kss-ready ( xt -- outcome )
  kss-open? lf-env-current dup if nip then and 0= if drop outcome-invalid exit then
  lf-env-view ok? lf-env-all-final? and lf-env-clear 0= if drop outcome-invalid exit then
  kss kss-check ! lf-input-count kss kss-base-count ! outcome-ok ;

\ ---- Visible sets. A set's bits cover the slots from the base to the
\ environment's length when it was made.
: kss-set-free ( set -- ) ?dup if dup lf-vset-bits heap-release free drop then ;
: kss-session-slot? ( d -- flag ) kss-base# lf-input-count within ;
: kss-set-fields ( set -- set )
  lf-env-id over lf-vset-env ! kss-base# over lf-vset-base !
  lf-input-count over lf-vset-length ! ;
: kss-set-bits ( set -- set outcome )
  lf-input-count kss-base# - bits>cells cells over lf-vset-bits block-zeroed ;
: kss-set-new ( -- set outcome )
  /lf-vset allocate0 if drop 0 outcome-full exit then
  kss-set-fields kss-set-bits dup ok? 0= if swap free drop 0 swap then ;
: kss-bit ( d set -- i addr ) tuck lf-vset-base @ - swap lf-vset-bits @ ;
\ A slot may join a set once: a session slot, final and accepted.
: kss-slot-ok? ( d -- flag )
  dup kss-session-slot? 0= if drop false exit then
  lf-env lf-env-slot dup lf-slot-final? swap lf-slot-accepted? and ;
: kss-join ( d set -- flag )
  over kss-slot-ok? 0= if 2drop false exit then
  kss-bit 2dup bit@ if 2drop false exit then bit-on true ;
: kss-joined? ( addr n set -- flag )
  -rot cells bounds ?do i @ over kss-join 0= if drop false unloop exit then cell +loop
  drop true ;
\ Rules (i) and (iii): no other slot of d's name in the set, and no base
\ slot of it, along the name's chain (core/input.fs's name index).
: kss-chain-ok? ( e d set -- flag )
  >r over = if drop r> drop true exit then
  dup kss-base# u< if drop r> drop false exit then r> lf-vset-has? 0= ;
: kss-alone? ( d set -- flag )
  over lf-input-name lf-input-newest begin dup 0< 0= while
    dup 3 pick 3 pick kss-chain-ok? 0= if drop 2drop false exit then lf-input-before
  repeat drop 2drop true ;
\ Rule (iv): d's recorded lookups asked again in the set, below d (below
\ its block's first, for a member after it). A key
\ of a name beyond the base's names (the environment's own tier,
\ environment.fs's seal) names the same name in this context first
\ (lf-look-outside, whose name was not kept, stays: no replay knows it); a
\ name the session's tier does not hold is made above its mark, and
\ given back with the replay's scratch.
: kss-key-named? ( key -- flag )   \ a key of a name the base has not
  dup lf-look-outside <> swap lf-look-name lf-look-input# u< 0= and ;
: kss-key ( key -- key' outcome )
  dup kss-key-named? 0= if outcome-ok exit then dup lf-look-name
  lf-env-outer ?dup 0= if 2drop lf-look-outside outcome-ok exit then
  lf-name-tier name-copy ok-then? 0= if exit then lf-look-renumber outcome-ok ;
: kss-asked? ( k slot -- flag )
  lf-slot-look drop kss-key ok? if lf-env-replay else drop false then ;
: kss-answer? ( k slot -- flag )
  lf-slot-look >r kss-key ok? 0= if drop r> drop false exit then
  lf-look-place 2dup lf-look-has? 0= if 2drop r> drop false exit then
  nip lf-look-at cell+ @ r> = ;
: kss-looked ( slot -- n ) lf-slot-looked @ ;
: kss-all-asked? ( slot -- flag )
  dup kss-looked 0 ?do i over kss-asked? 0= if drop false unloop exit then loop
  drop lf-env-early? 0= ;
: kss-all-same? ( slot -- flag )
  dup kss-looked 0 ?do i over kss-answer? 0= if drop false unloop exit then loop
  drop true ;
: kss-replayed? ( slot -- flag )
  dup kss-all-asked? 0= if drop false exit then
  dup kss-looked lf-cand-looked@ = if kss-all-same? else drop false then ;
\ A block's members after its first were published with the first's
\ lookups, recorded at its check: they are asked again at the first.
: kss-same? ( d set -- flag )
  over lf-env-first-of swap lf-env-replaying ok? 0= if drop false exit then
  lf-env lf-env-slot kss-replayed? lf-env-clear lf-input-rollback ok? and ;
\ An inductive block was added as one declaration (Lean's addDecl,
\ environment.cpp:225-269): a set holds its slots all or none.
: kss-member? ( first e -- flag ) dup lf-input-count u< if lf-env-first-of = else 2drop
  false then ;
: kss-block-in? ( d set -- flag )
  swap lf-env-first-of dup begin 2dup kss-member? while
    dup 3 pick lf-vset-has? 0= if drop 2drop false exit then 1+
  repeat 2drop drop true ;
\ Every rule, for every slot of the set, in slot order.
: kss-slot-rules? ( d set -- flag )
  2dup kss-alone? >r 2dup kss-block-in? r> and if kss-same? else 2drop false then ;
: kss-rules? ( set -- flag )
  dup lf-vset-length @ kss-base# ?do
    i over kss-bit bit@ if i over kss-slot-rules? 0= if drop false unloop exit then then
  loop drop true ;
: kss-set ( addr n -- set outcome )
  kss-ready? 0= if 2drop 0 outcome-invalid exit then
  kss-set-new dup ok? 0= if 2swap 2drop exit then drop
  >r r@ kss-joined? if r@ kss-rules? else false then
  if r> outcome-ok else r> kss-set-free 0 outcome-invalid then ;

\ ---- Adding a step. A set is used only in the environment it was made
\ in and covers no slot it did not know.
: kss-set-ok? ( set -- flag )
  ?dup 0= if true exit then
  dup lf-vset-env @ lf-env-id = swap lf-vset-length @ lf-input-count upto? and ;
\ (The feed gives the stage's step back with its own, env-session.fs's
\ order: import/feed-session.fs's lf-feed-step and lf-feed-unstep.)
: kss-unfed ( outcome -- outcome ) kss kss-feed lf-feed-unstep drop ;
\ Stage, feed and grow: ok, or the session as before and the outcome.
: kss-staged ( xt -- outcome ) kss kss-stage stage-step ;
: kss-fed ( -- outcome ) kss kss-feed lf-feed-step ;
: kss-grown ( old -- outcome ) lf-env-grow dup ok? 0= if kss-unfed then ;
: kss-stepped ( xt -- outcome )
  lf-input-fingerprint >r kss-staged dup ok? 0= if r> drop exit then
  drop kss-fed dup ok? 0= if r> drop exit then drop r> kss-grown ;
\ Check slot d with set unless a block's check published it already; a
\ THROW in a check (lf-env-step-in's fault) breaks the session.
: kss-checked ( set d -- set )
  dup lf-env-published? if drop exit then
  kss kss-check @ swap 2 pick lf-env-step-in nip
  if true kss kss-broken ! then ;
: kss-outcome@ ( d -- outcome ) lf-env lf-env-slot lf-slot-outcome@ ;
: kss-nth-outcome ( first k -- first outcome ) over + kss-outcome@ ;
: kss-checks ( set first n -- )
  bounds ?do kss-ready? 0= if leave then i kss-checked loop drop ;
: kss-add-ok? ( set -- flag ) kss-set-ok? kss-ready? and ;
: kss-added# ( first -- n ) lf-input-count swap - ;
: kss-span ( set first -- first n ) dup >r dup kss-added# kss-checks r> dup kss-added# ;
: kss-span-outcome ( first n -- first n outcome )
  kss kss-broken @ if outcome-invalid else 2dup ['] kss-nth-outcome ok-each nip then ;
: kss-add ( xt set -- first n outcome )
  dup kss-add-ok? 0= if 2drop -1 0 outcome-invalid exit then
  lf-input-count >r swap kss-stepped dup ok? 0= if nip r> 0 rot exit then
  drop r> kss-span kss-span-outcome ;
