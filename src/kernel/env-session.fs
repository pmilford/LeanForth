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
\ Visible sets. Every check of a step carries a set of the slots it may
\ see (environment.fs's /lf-vset, lf-env-begin-in), chosen by the caller,
\ as Lean's elaborator chooses the environment each declaration is
\ checked in (every `example`, every failed branch, is checked and taken
\ back). There is no other way to check a step: no set stands for "every
\ slot", as accepted slots of two branches need not fit together (the
\ first version had one, 0, and accepted a proof of False with it, found
\ by the review of 2026-12-21: P c and not P c, each true of its own
\ branch's c, applied to each other; ADR 0012 Amendment 3, B1).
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
\ queries record none. So, slot by slot from the base up, a set is what
\ one run without branches would have accepted. Lean never meets the
\ refused cases -- one constant per name (SMap.lean:36-41), a declared
\ name refused (containsOnBranch, AddDecl.lean:135), branches meeting
\ only by a re-check (replayKernel, Environment.lean:2594-2615) -- so a
\ set is refused, never repaired. A set admits only accepted slots and
\ relaxed ones (below); rejected and abandoned slots stay in the log,
\ final, outside every later set.
\
\ Relaxed slots (ADR 0023): an unsafe or partial declaration that passed
\ Lean's relaxed check may be in a set, its group whole (rule (i)-(iii) as
\ for any slot, a group counting as one like a block; rule (iv) asked in
\ the group's own mode, lf-env-replaying). Its outcome stays rejected, and
\ a safe check that names it is refused by the environment's lookup.
\
\ Asking only what is new. kss-set is given an admitted set the new one
\ grew from (the last library set for the next, the last set of the
\ user's branch for the next), and asks the rules only of the slots from
\ the first one in which the two differ, taken back to its block's
\ first (kss-from). Below it the two sets are one: rule (iv) of a slot
\ there reads only slots below that slot, all final, so its answer is
\ the one it had; whole blocks lie there; and two of its slots of one
\ name, or one with a base name, the admitted set would hold too. A slot
\ from there on is asked all four rules against the whole set, so a
\ clash between it and an older slot is found from its side. The
\ argument in full: ADR 0012 Amendment 3. Which set is named changes
\ the time, never the answer.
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
\     lf-check-declaration, or the command line's timed check). Once a
\     session: ok, or invalid without an open session, a valid current
\     environment, with a slot not final, or when the session is ready
\     already (its steps would become base slots, which no rule asks).
\   kss-set ( addr n like -- set outcome ) the set of the base and the n
\     session slots at addr (cells, any order), admitted under (i)-(iv):
\     (set ok); (0 invalid) for a slot that is no accepted session slot,
\     one given twice, a rule broken or a session not ready; (0 full) for
\     no heap, never invalid for it. like is an admitted set, to save
\     time (above); 0, or one freed, saves none. A set is a number, never
\     given twice in a context, so a set freed is never taken for
\     another. kss-set-free frees one, and does nothing with any other
\     number; kss-close frees them all.
\   kss-set-grow ( set first n -- set' outcome ) the set with the n slots from
\     first added, for a caller whose set takes every step in turn: (set' ok),
\     set' a new number and set none any more; else (set invalid) or (set
\     full), the set as it was. Invalid unless first is at or above every
\     slot the set was made or grown over (lf-vset-length), n at least 1 and
\     all n in the environment: then the slots below first are the same
\     before and after, and by the argument above only the new ones are
\     asked the rules (i)-(iv). A slot added below another of the set could
\     change what that one's lookups find, so it is refused. The set then ends
\     with the last of the n: slots above it (kss-add-open's) are none of its.
\   kss-add ( xt set -- first n outcome ) one step: xt ( -- outcome )
\     hands the step's export lines to the session stage (stage-line;
\     import/stage-session.fs's stage-step) and does nothing else to the
\     session, the step is fed, the environment
\     grows by its declarations (n, from slot first: one, or an inductive
\     block's members, environment.cpp:225-269), and each is checked with
\     set and published. The outcome is the first not
\     accepted of the step's slots, or ok. A step refused before its
\     checks -- staging, feeding or growing refused (invalid, full), or
\     set not admitted: 0, freed (by xt too), or never one (invalid) --
\     leaves the session exactly
\     as before, n 0; a check that threw breaks the session at once: its
\     slot is invalid, and so is every later step and set.
\     A step that passed Lean's relaxed check ends rejected here, never ok:
\     a caller that asks no further reports a refusal, not an acceptance.
\     A name no step or base ever declared refuses the step (invalid, no
\     slot: stage.fs's unknown constant); one a step of another branch
\     declared is seen as missing by the check: rejected, a slot.
\   kss-add-open ( xt set -- first n outcome ) kss-add without its checks
\     (ADR 0031): the step's n slots stay open, so no check, no set and no
\     later step may use them, until kss-told (kernel/env-told.fs) or
\     kss-checks ( set first n -- ), which is what kss-add does then, has
\     published them, in slot order. The outcome is ok, or that of a step
\     refused before its checks.
\   kss-relaxed? ( first n -- flag ) whether the n slots of a step,
\     one at least, all passed the relaxed check. They prove nothing;
\     what later steps may name them is their set's and their mode's rule.
\ What a caller must know (ADR 0012 Amendment 3, Limits):
\   - Rejected is not always "wrong". A set holds accepted and relaxed slots
\     only, so a step that uses a declaration found unsupported or unknown misses
\     it and is rejected, where a run of the whole file answers
\     unsupported or unknown. The caller remembers which of its
\     declarations were not accepted, and reports a step that uses one
\     as not checked, never as refused by Lean.
\   - The name of a declaration that was not accepted, an unsafe one the
\     check skips among them, is free again: another may take it. The
\     caller refuses the second one, as Lean's elaborator does.
\   - xt hands over only records its declaration reaches: a constant
\     nobody declared refuses the step even in an expression that nothing
\     uses. A quotient record names Quot: hand the four over in Lean's
\     order, Quot first.
\   kss-close ( -- ) the sets and the feed's maps freed, the names
\     detached, the session stage freed; the caller frees the base stage
\     afterwards. Not from within kss-add's xt.
\ Serial only: a session is never read by workers (core/input.fs's
\ lf-input-pristine? refuses to lend a session's input).
\ State: two context cells: kss-at, the session's heap block, freed by
\ kss-close and with the context, and kss-set-last, the last set's
\ number. The block is not a context member: the name and term views, the
\ input and the feed keep the addresses of the session stage's tier and
\ sets, and a declaration may move the main context (lib/context.fs).
\ After such a move the input's marks no longer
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
  field: kss-env               \ the environment they are in, by identity
  field: kss-check             \ xt ( -- ) of one check
  field: kss-broken            \ true once a check could not begin or end
  field: kss-sets              \ the admitted sets, linked, the newest first
end-structure
1 cells context-record: kss-at
1 cells context-record: kss-set-last   \ the last set's number; never set back
: kss ( -- kss|0 ) kss-at @ ;
: kss-open? ( -- flag ) kss 0<> ;
: kss-base# ( -- n ) kss ?dup 0= if 0 exit then kss-base-count @ ;
\ No step is being staged: while one is, a check's rollback would take
\ its names away.
: kss-at-rest? ( -- flag ) kss kss-stage stage-sealed? ;
: kss-env? ( -- flag ) kss kss-env @ lf-env-is? lf-env-current? and ;
\ A check that threw spends the context (lf-env-spent?): no other runs in it.
: kss-sound? ( -- flag ) kss kss-broken @ lf-env-spent? or 0= ;
: kss-ready? ( -- flag )
  kss-base# 0= if false exit then kss-sound? kss-env? and kss-at-rest? and ;
\ The session stage, of an open session (for a caller's report: its
\ declarations' names).
: kss-session-stage ( -- stage ) kss kss-stage ;

\ ---- The admitted sets: a visible set (environment.fs) with its number.
begin-structure /kss-set
  /lf-vset +field kss-set-seen
  field: kss-set-number
  field: kss-set-room       \ the cells its bits have (kss-set-grow)
  field: kss-set-next
end-structure
\ The admitted set of that number, or 0.
: kss-admitted ( set -- vset|0 )
  kss kss-sets @ begin dup while
    2dup kss-set-number @ = if nip exit then kss-set-next @
  repeat nip ;
: kss-numbered ( vset -- ) 1 kss-set-last +! kss-set-last @ swap kss-set-number ! ;
: kss-admit ( vset -- set )
  dup kss-numbered
  kss kss-sets @ over kss-set-next ! dup kss kss-sets ! kss-set-number @ ;
\ Free a set; a candidate that still names it forgets its check.
: kss-set-dropped ( vset -- )
  dup lf-env-set = if lf-env-clear then dup lf-vset-bits heap-release free drop ;
: kss-set-unlinked ( vset -- )
  kss kss-sets begin 2dup @ <> while @ kss-set-next repeat
  swap kss-set-next @ swap ! ;
: kss-set-free ( set -- )
  kss-open? 0= if drop exit then
  kss-admitted ?dup if dup kss-set-unlinked kss-set-dropped then ;
: kss-sets-freed ( -- )
  begin kss kss-sets @ ?dup while kss-set-number @ kss-set-free repeat ;

\ ---- Opening and closing.
: kss-close ( -- )
  kss-open? 0= if exit then
  kss-sets-freed lf-name-detach kss kss-feed feed-free kss kss-stage stage-free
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
: kss-base-checked? ( -- flag )
  kss-open? lf-env-current? and kss-base# 0= and
  if lf-env-view ok? lf-env-all-final? and lf-env-clear else false then ;
: kss-ready ( xt -- outcome )
  kss-base-checked? 0= if drop outcome-invalid exit then
  kss kss-check ! lf-env-id kss kss-env ! lf-input-count kss kss-base-count !
  outcome-ok ;

\ ---- Making a set. Its bits cover the slots from the base to the
\ environment's length then.
: kss-session-slot? ( d -- flag ) kss-base# lf-input-count within ;
: kss-set-fields ( vset -- vset )
  lf-env-id over lf-vset-env ! kss-base# over lf-vset-base !
  lf-input-count over lf-vset-length ! ;
: kss-set-bits# ( vset -- n ) dup lf-vset-length @ swap lf-vset-base @ - ;
: kss-set-bits ( vset -- vset outcome )
  dup kss-set-bits# bits>cells 2dup swap kss-set-room !
  cells over lf-vset-bits block-zeroed ;
: kss-set-new ( -- vset outcome )
  /kss-set allocate0 if drop 0 outcome-full exit then
  kss-set-fields kss-set-bits dup ok? 0= if swap free drop 0 swap then ;
: kss-bit ( d vset -- i addr ) tuck lf-vset-base @ - swap lf-vset-bits @ ;
\ A slot may join a set once: a session slot, accepted or relaxed (ADR
\ 0023 R10: what a check of the set may use of it, its mode says).
: kss-slot-ok? ( d -- flag )
  dup kss-session-slot? 0= if drop false exit then
  lf-env lf-env-slot dup lf-slot-accepted? swap lf-slot-relaxed? or ;
: kss-join ( d vset -- flag )
  over kss-slot-ok? 0= if 2drop false exit then
  kss-bit 2dup bit@ if 2drop false exit then bit-on true ;
: kss-join-at ( addr vset k -- addr vset flag ) cells 2 pick + @ over kss-join ;
: kss-joined ( addr n vset -- outcome ) swap ['] kss-join-at all? nip nip flag>outcome ;

\ ---- The rules, of one slot of a set. (i) and (iii): no other slot of
\ d's name in the set, and no base slot of it, along the name's chain
\ (core/input.fs's name index), older slots and newer.
: kss-chain-ok? ( e d vset -- flag )
  >r over = if drop r> drop true exit then
  dup kss-base# u< if drop r> drop false exit then r> lf-vset-has? 0= ;
: kss-alone? ( d vset -- flag )
  over lf-input-name lf-input-newest begin dup 0< 0= while
    dup 3 pick 3 pick kss-chain-ok? 0= if drop 2drop false exit then lf-input-before
  repeat drop 2drop true ;
\ An inductive block was added as one declaration (Lean's addDecl,
\ environment.cpp:225-269): a set holds its slots all or none.
: kss-member? ( first e -- flag )
  dup lf-input-count u< if lf-env-first-of = else 2drop false then ;
: kss-block-in? ( d vset -- flag )
  swap lf-env-first-of dup begin 2dup kss-member? while
    dup 3 pick lf-vset-has? 0= if drop 2drop false exit then 1+
  repeat 2drop drop true ;
\ Rule (iv): d's recorded lookups asked again in the set, below d (below
\ its block's first, for a member after it: a block was published with
\ the lookups of its first's check). A key
\ of a name beyond the base's names (the environment's own tier,
\ environment.fs's seal) names the same name in this context first
\ (lf-look-outside, whose name was not kept, stays: no replay knows it); a
\ name the session's tier does not hold is made above its mark, and
\ given back with the replay's scratch. No slot a replay reads is open:
\ the base's are final (kss-ready), a set's accepted.
: kss-key-named? ( key -- flag )   \ a key of a name the base has not
  dup lf-look-outside <> swap lf-look-name lf-look-input# u< 0= and ;
: kss-key ( key -- key' outcome )
  dup kss-key-named? 0= if outcome-ok exit then dup lf-look-name
  lf-env-outer ?dup 0= if 2drop lf-look-outside outcome-ok exit then
  lf-name-tier name-copy ok-then? 0= if exit then lf-look-renumber outcome-ok ;
: kss-ask ( slot k -- slot outcome )
  over lf-slot-look drop kss-key ok-then? if lf-env-replay flag>outcome then ;
\ The new answer against the recorded one: another is invalid, or full
\ when the query had no room to answer.
: kss-alike ( new recorded -- outcome )
  over = if drop outcome-ok exit then
  lf-look-outcome outcome-full = if outcome-full else outcome-invalid then ;
: kss-found ( key -- answer true | false )
  lf-look-place tuck lf-look-has? if lf-look-at cell+ @ true else drop false then ;
: kss-answer ( slot k -- slot outcome )
  over lf-slot-look >r kss-key ok-then? 0= if r> drop exit then
  kss-found if r> kss-alike else r> drop outcome-invalid then ;
: kss-looked ( slot -- n ) lf-slot-looked @ ;
: kss-replayed ( slot -- outcome )
  dup kss-looked ['] kss-ask ok-each ok-then? if
    dup kss-looked ['] kss-answer lf-looks-same nip then ;
\ After the replay, whose stamp stood for the full check: the environment
\ is asked for once more here, the input by the rollback.
: kss-back ( outcome -- outcome' )
  lf-env lf-env-live? flag>outcome outcome-and
  lf-env-clear lf-input-rollback outcome-and ;
: kss-same ( d vset -- outcome )
  over lf-env-first-of swap lf-env-replaying ok-then? 0= if exit then
  lf-env lf-env-slot ['] kss-replayed lf-env-steady
  kss-back ;
\ Every rule, of slot d when the set holds it.
: kss-rules-of ( d vset -- outcome )
  2dup kss-bit bit@ 0= if 2drop outcome-ok exit then
  2dup kss-alone? 0= if 2drop outcome-invalid exit then
  2dup kss-block-in? if kss-same else 2drop outcome-invalid then ;

\ ---- Admitting. The rules are asked in slot order from the first slot
\ in which the set differs from an admitted one, back to its block's
\ first (a block may lose its last members alone); see the header.
: kss-differ ( vset vset' -- d )   \ vset' the older: no longer than vset
  over lf-vset-bits @ over lf-vset-bits @ rot kss-set-bits# bits-agree
  swap lf-vset-base @ + ;
: kss-from ( like vset -- d )
  swap kss-admitted ?dup 0= if drop kss-base# exit then
  kss-differ dup lf-input-count < if lf-env-first-of then ;
: kss-rule-at ( vset from k -- vset from outcome ) over + 2 pick kss-rules-of ;
: kss-rules ( vset from -- outcome )
  over lf-vset-length @ over - ['] kss-rule-at ok-each nip nip ;
: kss-judged ( addr n like vset -- vset outcome )
  >r -rot r@ kss-joined ok-then? if r@ kss-from r@ swap kss-rules then r> swap ;
: kss-set ( addr n like -- set outcome )
  kss-ready? 0= if drop 2drop 0 outcome-invalid exit then
  kss-set-new ok-then? 0= if >r drop 2drop 0 r> exit then
  kss-judged dup ok? if swap kss-admit swap else swap kss-set-dropped 0 swap then ;

\ ---- Growing a set. Its bits get a block twice as large when they need more;
\ a refused growth leaves the slots it had (the room may stay).
\ The bits' block has room for so many cells now: those from the old room on zeroed.
: kss-cleared ( vset cells -- )
  2dup over kss-set-room @ tuck - cells >r cells swap lf-vset-bits @ + r> erase
  swap kss-set-room ! ;
: kss-widened ( vset cells -- outcome )
  over kss-set-room @ 2dup u> 0= if drop 2drop outcome-ok exit then
  2* max 2dup cells swap lf-vset-bits block-resize
  dup ok? if >r kss-cleared r> else nip nip then ;
\ One slot at least, from first on, all of them there and none below the set's length.
: kss-above? ( vset first n -- flag )
  {: vset first n :}  n 0> 0= if false exit then
  first vset lf-vset-length @ lf-input-count within  first n + lf-input-count upto? and ;
: kss-lengthened ( vset end -- vset outcome )
  {: end :} dup end over lf-vset-base @ - bits>cells kss-widened
  dup ok? if end 2 pick lf-vset-length ! then ;
: kss-shortened ( vset length -- )   \ the slots from length on out again
  over lf-vset-length @ over ?do over i swap kss-bit bit-off loop swap lf-vset-length ! ;
: kss-joins ( vset first n -- flag )
  bounds ?do i over kss-join 0= if drop false unloop exit then loop drop true ;
: kss-joined-from ( vset first n -- outcome )
  >r 2dup r> kss-joins if kss-rules else 2drop outcome-invalid then ;
: kss-grown-by ( vset first n -- outcome )
  2dup + -rot 2>r kss-lengthened ok-then? if 2r> kss-joined-from else 2r> 2drop then ;
\ The new slots in, and a new number; or the outcome, and only the old slots in.
: kss-grows ( vset first n -- outcome )
  3dup kss-above? 0= if 3drop outcome-invalid exit then
  2>r dup lf-vset-length @ over 2r> kss-grown-by
  dup ok? if nip swap kss-numbered else >r kss-shortened r> then ;
: kss-set-grow ( set first n -- set' outcome )
  2>r dup kss-ready? if kss-admitted else drop 0 then
  ?dup 0= if 2r> 2drop outcome-invalid exit then
  dup 2r> kss-grows dup ok? if drop nip kss-set-number @ outcome-ok else nip then ;

\ ---- Adding a step.
\ (The feed gives the stage's step back with its own, env-session.fs's
\ order: import/feed-session.fs's lf-feed-step and lf-feed-unstep.)
\ Stage, feed and grow: ok, or the session as before and the outcome.
: kss-staged ( xt -- outcome ) kss kss-stage stage-step ;
\ The step's lines came from the caller's word, which may have freed the
\ set: the set is asked for after it.
: kss-held ( set -- outcome )
  kss-admitted if outcome-ok exit then
  kss-session-stage stage-unstep drop outcome-invalid ;
: kss-fed ( set -- outcome ) drop kss kss-feed lf-feed-step ;
: kss-grown ( old -- outcome )
  lf-env-grow dup ok? 0= if kss kss-feed lf-feed-unstep drop then ;
: kss-stepped ( set xt -- set outcome )
  lf-input-fingerprint >r kss-staged ['] kss-held ok-with ['] kss-fed ok-with
  r> swap ok-then? if kss-grown then ;
\ Check slot d with set unless a block's check published it already; a
\ check that cannot begin or end (lf-env-step-in's fault) breaks the
\ session; one that threw has spent the context (kss-sound?). (A set
\ freed by now would be 0, which a grown environment refuses.)
: kss-checked ( set d -- set )
  dup lf-env-published? if drop exit then
  kss kss-check @ swap 2 pick kss-admitted lf-env-step-in nip
  if true kss kss-broken ! then ;
: kss-outcome@ ( d -- outcome ) lf-env lf-env-slot lf-slot-outcome@ ;
: kss-nth-outcome ( first k -- first outcome ) over + kss-outcome@ ;
: kss-checks ( set first n -- )
  bounds ?do kss-ready? 0= if leave then i kss-checked loop drop ;
: kss-add-ok? ( set -- flag ) kss-ready? if kss-admitted 0<> else drop false then ;
: kss-added# ( first -- n ) lf-input-count swap - ;
: kss-span ( set first -- first n ) dup >r dup kss-added# kss-checks r> dup kss-added# ;
: kss-span-outcome ( first n -- first n outcome )
  kss-sound? 0= if outcome-invalid else 2dup ['] kss-nth-outcome ok-each nip then ;
\ The step written: true, or why not and false.
: kss-added ( xt set -- set first true | first n outcome false )
  dup kss-add-ok? 0= if 2drop -1 0 outcome-invalid false exit then
  lf-input-count >r swap kss-stepped ok-then? if r> true else r> 0 rot false then ;
: kss-add ( xt set -- first n outcome )
  kss-added if kss-span kss-span-outcome then ;
: kss-add-open ( xt set -- first n outcome )
  kss-added if nip dup kss-added# outcome-ok then ;
\ Whether every one of the n slots from first is relaxed.
: kss-nth-relaxed? ( first k -- first flag ) over + lf-env lf-env-slot lf-slot-relaxed? ;
: kss-relaxed? ( first n -- flag )
  dup 0= if nip exit then ['] kss-nth-relaxed? all? nip ;
