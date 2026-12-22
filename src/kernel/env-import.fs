\ Dependent exports checked against a snapshot (ADR 0020 D5; plan task
\ 6.2.5, step SN4). [kernel][import] code: not through the review gate
\ (AGENTS.md); LeanForth-specific.
\
\ check --snapshot S EXPORT (cli/check-run.fs ck-snapshot-import): S's
\ tier is loaded (import/snapshot-tier.fs) and the export staged on into
\ it (stage-continue), so that a record of the export equal to one of S
\ has S's number; S's declarations are kept aside here first (imp-keep)
\ and the export's become the checker's input. Then, before any check,
\ one pass over the input in order (imp-pass) takes from S every
\ declaration for which the import rule I1 holds, publishing its slot
\ with S's outcome and fields and provenance snapshot; the run then
\ checks the others as usual (serially or with --jobs), their lookups
\ seeing the taken slots as final.
\
\ The rule I1, for input declaration k and S's slot d of its name:
\ 1. same content: their staged records equal field for field but the
\    chain (name, kind and flags but the mdata mark, parameters, type,
\    value, hint, kind data), as numbers of the one tier; a block's
\    member only when the whole block is equal (its block record and every
\    member) and k and d hold the same place in it;
\ 2. a reproducible verdict: d's outcome is neither full nor invalid, nor
\    exhausted (kept from when fuel used depended on what else the tier
\    held; below);
\ 3. the same answers: every lookup S recorded for d, asked again in k's
\    snapshot by the environment's own code (environment.fs
\    lf-env-replay), gives the recorded answer, every slot it returns
\    taken from the slot S recorded; a lookup that meets a slot not taken
\    (not final: it is checked in this run) is no match (lf-env-early?);
\    and every dependency of d was taken, so it has a slot here.
\ Several S declarations of one name are tried newest first; two equal
\ ones are told apart by their own-name lookups. A slot S published with
\ the one before (a block's member after its first) is taken only with
\ that first, as its span; a member S checked alone, only when its
\ block's first member was taken here (so that a check here of the first
\ cannot span it). A taken slot is published by the publisher's own
\ serial step (env-publish.fs lf-env-step) with imp-fill as its check:
\ the lookups asked again (recorded with this run's answers), d's
\ dependencies as their slots here, its marks, warnings, recipe, axiom
\ bits, span and shapes, provenance snapshot (lf-env-saved!), so that the
\ publisher re-checks it as a check's. A publication with another outcome
\ than S's, or a fault, stops the pass (invalid).
\
\ Why a taken slot holds what a fresh check of the export would publish
\ (I2, ADR 0020 D5): a check's outcome, fuel and recorded fields depend
\ only on its declaration's content, the verdict settings and version
\ (the snapshot's header, compared when it was opened) and its lookups'
\ answers with the slots they return; by induction over the input's order
\ every slot those answers return was taken from the one S's check saw.
\ It vouches for nothing more than ADR 0020 D4 says a snapshot does. A
\ taken slot's diagnostic is S's (information only, never compared). Fuel
\ is one of those fields since agent PF's rules (ADR 0014 Amendment 7;
\ review rvSN4 B1, which found it depended on the other records of the
\ tier): each == class of input binders, and since review rvRS F2 of input
\ lets, is one node (import/feed.fs), and in a check a node or level made
\ before the check is given for an equal one only once the check reached
\ it (check-declaration.fs). So a taken slot's fuel, S's run's, is a fresh
\ check's (tests/cli/cross_snapshot.py: nine fixtures pairwise and the let
\ pair; Mathlib's first 1M lines against Init's
\ snapshot: all 13,023 declarations with the fresh check's fuel). An
\ exhausted slot is still never taken (I1.2), a rule kept.
\
\ The import path never checks that S's lookup lists are ascending and
\ distinct (only the loader of a snapshot alone does, snap-same? after
\ publishing; review rvSN4 m5): a list out of order or with an entry twice
\ can only fail to match, as answers-same? compares entry by entry with
\ the list this run records, which is ascending and distinct.
\
\ The carry pass (plan step 6.2.5c3; "The carry pass" below): with S of
\ an older verdict version inside the window (imp-carry!, after
\ imp-keep), a declaration is taken only outside the reach of every step
\ since (verdict-version.fs), and each one not taken keeps why
\ (imp-reason). A check of S's own declarations (a snapshot alone, no
\ export: cli/check-run.fs) runs the same pass over S's declarations.
\
\ Counts: imp-taken# (slots taken), imp-other# (declarations that share a
\ name with one of S and match none of S's of that name in content).
\ Outcomes (ADR 0008): ok; full for no heap; invalid for a stage or input
\ that does not match (a fault of the caller) or a taken slot published
\ otherwise. State: one /imp record per run, its heap blocks freed by
\ imp-free, used by the driving task; imp-current, the record imp-fill
\ reads (one pass at a time). S's slot fields are read from the snapshot
\ record env-snapshot.fs reads (snap-loading), which the caller sets.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/blocks.fs
require ../lib/u32.fs
require ../lib/bytes.fs
require ../import/stage.fs
require ./environment.fs
require ./env-publish.fs
require ./env-snapshot.fs

begin-structure /imp
  field: imp-stage       \ the stage: S's tier, the export read on into it
  field: imp-sdecls      \ S's staged declarations, copied, /staged each
  field: imp-sdecls#     \ how many
  field: imp-slot-of     \ per S declaration: its slot + 1; 0 for a block record
  field: imp-newest      \ per name of S's tier: its newest S declaration + 1, or 0
  field: imp-names#      \ the names of S's tier
  field: imp-sn          \ S's slots
  field: imp-staged-of   \ per input declaration: its staged number
  field: imp-n           \ the input's declarations
  field: imp-from        \ per input declaration: the S slot taken + 1, or 0
  field: imp-to          \ per S slot: the input declaration that took it + 1, or 0
  field: imp-taken       \ slots taken
  field: imp-other       \ declarations of S's names, none of the same content
  field: imp-seen        \ imp-unit: a declaration of the same content was met
  field: imp-k           \ imp-fill: the declaration taking
  field: imp-d           \ and the S slot taken
  8 cells +field imp-firsts   \ the first number of tier sections 1-8 after S's
  field: imp-renum       \ a layer: per input declaration, its number in S and the layer
  field: imp-lslots      \ per slot of the layer: its input declaration
  field: imp-ln          \ the layer's slots
  field: imp-ldecls      \ its declarations, /staged each
  field: imp-ldn         \ how many
  field: imp-llines      \ their lines
  field: imp-lnewest     \ per name: its newest layer declaration + 1, numbered after S's
  field: imp-blk         \ while writing: the block met is in the layer
  field: imp-older       \ the carry pass: S's verdict version, older; else 0
  field: imp-top         \ and the version its steps run to (this build's)
  field: imp-steps       \ and xt ( k -- bits ): step k's reach (lf-vstep-bits)
  field: imp-sd-of       \ per S slot: its S declaration
  field: imp-why         \ per input declaration not taken: why (0: none of S's content)
  field: imp-held        \ judging: the reach bits S's slot holds
  field: imp-cand        \ per input declaration: the S slot judged against + 1, or 0
  field: imp-same-from   \ I3: per input declaration checked here: the S slot + 1
  field: imp-same-to     \ and per S slot: that input declaration + 1
  field: imp-early       \ judging: the replay met a slot not final
end-structure
variable imp-current
: imp@ ( -- imp ) imp-current @ ;

\ ---- Arrays of 32-bit numbers in heap blocks the record owns.
: ua@ ( i addr -- u ) swap u32s + u32@ ;
: ua! ( u i addr -- ) swap u32s + u32! ;
\ A zeroed array of n numbers at the cell addr: ok, or full; one at the
\ record's field array-xt ( rec -- addr ) of as many numbers as its field
\ count-xt ( rec -- addr ) holds.
: ua-new ( n addr -- outcome ) swap u32s swap block-zeroed ;
: ua-sized ( rec count-xt array-xt -- outcome )
  >r over swap execute @ swap r> execute ua-new ;
\ Entry i of the array at a1, or, where that holds 0, of the array at a2.
: ua@-or ( i a1 a2 -- u ) >r over swap ua@ ?dup if nip r> drop exit then r> ua@ ;
\ The carry pass's blocks (plan step 6.2.5c3-c4).
: carry-free ( imp -- imp )
  dup imp-sd-of heap-release dup imp-why heap-release dup imp-cand heap-release
  dup imp-same-from heap-release dup imp-same-to heap-release ;
: imp-free ( imp -- )
  dup imp-sdecls heap-release dup imp-slot-of heap-release dup imp-newest heap-release
  dup imp-staged-of heap-release dup imp-from heap-release dup imp-to heap-release
  dup imp-renum heap-release dup imp-lslots heap-release dup imp-ldecls heap-release
  dup imp-llines heap-release dup imp-lnewest heap-release carry-free /imp erase ;

\ ---- S kept aside, from a stage tier-read filled, before the export is
\ read into it: its declarations, each one's slot, and each name's newest
\ declaration (its chain, staged-prev, leads to the others).
\ Record i of an array of staged records at addr.
: staged-in ( i addr -- addr' ) swap /staged * + ;
: s-decl ( sd imp -- addr ) imp-sdecls @ staged-in ;
: s-count ( imp -- n ) imp-sdecls# @ ;
: s-kind ( sd imp -- kind ) s-decl staged-head u32@ head-tag ;
: s-name ( sd imp -- name ) s-decl staged-name u32@ ;
: s-prev ( sd imp -- u ) s-decl staged-prev u32@ ;
: s-slot ( sd imp -- d ) imp-slot-of @ ua@ 1- ;
: block? ( kind -- flag ) kind-inductive = ;
\ A staged record that has a slot: any but a block record, and an empty
\ block's (no type, constructor or recursor), which the feed makes one
\ declaration (import/feed.fs feed-empty-block).
: block-empty? ( addr stage -- flag )
  swap staged-more u32@ swap stage-tuples 0 3 0 do i 3 pick 3 pick tuple-item + loop
  nip nip 0= ;
: slot-record? ( addr stage -- flag )
  over staged-head u32@ head-tag block? if block-empty? else 2drop true then ;
: s-bytes ( imp -- u ) s-count /staged * ;
: s-source ( imp -- addr ) 0 swap imp-stage @ staged-at ;
: keep-copy ( imp -- outcome )
  dup imp-stage @ stage-decls over imp-sdecls# !
  dup s-bytes 1 max allocate if 2drop outcome-full exit then
  over imp-sdecls ! dup s-source over imp-sdecls @ rot s-bytes move outcome-ok ;
\ Declaration sd gets slot n, unless it is a block record (no slot).
: keep-slot ( n sd imp -- n' )
  2dup s-decl over imp-stage @ slot-record? 0= if 2drop exit then
  >r over 1+ swap r> imp-slot-of @ ua! 1+ ;
: keep-slots ( imp -- outcome )
  dup s-count over imp-slot-of ua-new dup ok? 0= if nip exit then drop
  0 over s-count 0 ?do i 2 pick keep-slot loop swap imp-sn ! outcome-ok ;
: keep-name ( sd imp -- )
  2dup s-name ?dup if >r swap 1+ r> rot imp-newest @ ua! else 2drop then ;
: keep-names ( imp -- outcome )
  dup imp-stage @ stage-tier tier-names cons-numbers over imp-names# !
  dup imp-names# @ over imp-newest ua-new dup ok? 0= if nip exit then drop
  dup s-count 0 ?do i over keep-name loop drop outcome-ok ;
\ Keep S's declarations of stage aside (see above): ok, or full. S's slots
\ are then imp-sn, the count the snapshot's own sections must have.
\ The first number of each tier section 1-8 after S's (a layer's own
\ records are numbered on from them).
: keep-firsts ( imp -- )
  8 0 do
    i 1+ over imp-stage @ tier-slab slab-count over imp-firsts i cells + !
  loop drop ;
\ Each S slot's declaration (the carry pass judges a slot by its kind).
: sd-of! ( sd imp -- ) 2dup s-slot dup 0< if drop 2drop exit then swap imp-sd-of @ ua! ;
: keep-sds ( imp -- outcome )
  dup imp-sn @ over imp-sd-of ua-new dup ok? 0= if nip exit then drop
  dup s-count 0 ?do i over sd-of! loop drop outcome-ok ;
: imp-keep ( stage imp -- outcome )
  dup /imp erase tuck imp-stage ! dup keep-firsts
  outcome-ok ['] keep-copy ok-with ['] keep-slots ok-with ['] keep-sds ok-with
  ['] keep-names ok-with nip ;
: imp-sn@ ( imp -- n ) imp-sn @ ;

\ ---- The input, after the export was read, sealed and fed: each
\ declaration's staged number (a block record gives none), and the maps
\ of what is taken. Invalid unless the input is the stage's.
: e-staged ( k imp -- ie ) imp-staged-of @ ua@ ;
: e-kind ( ie imp -- kind ) imp-stage @ staged-kind@ ;
: input-slot ( n ie imp -- n' )
  2dup imp-stage @ staged-at over imp-stage @ slot-record? 0= if 2drop exit then
  >r over r> imp-staged-of @ ua! 1+ ;
: e-count ( imp -- n ) imp-stage @ stage-decls ;
: imp-staged-room ( imp -- outcome ) dup e-count swap imp-staged-of ua-new ;
\ Each input declaration's staged number: invalid unless one per slot.
: imp-input-slots ( imp -- outcome )
  0 over e-count 0 ?do i 2 pick input-slot loop
  dup lf-input-count <> if 2drop outcome-invalid exit then swap imp-n ! outcome-ok ;
\ What is taken, and why the rest is not: per input declaration, per S
\ slot; and I3's maps (below).
: imp-from-room ( imp -- outcome ) ['] imp-n ['] imp-from ua-sized ;
: imp-why-room ( imp -- outcome ) ['] imp-n ['] imp-why ua-sized ;
: imp-to-room ( imp -- outcome ) ['] imp-sn ['] imp-to ua-sized ;
: imp-cand-room ( imp -- outcome ) ['] imp-n ['] imp-cand ua-sized ;
: imp-same-from-room ( imp -- outcome ) ['] imp-n ['] imp-same-from ua-sized ;
: imp-same-to-room ( imp -- outcome ) ['] imp-sn ['] imp-same-to ua-sized ;
: same-maps ( imp -- outcome )
  outcome-ok ['] imp-cand-room ok-with ['] imp-same-from-room ok-with
  ['] imp-same-to-room ok-with nip ;
: imp-input ( imp -- outcome )
  outcome-ok ['] imp-staged-room ok-with ['] imp-input-slots ok-with
  ['] imp-from-room ok-with ['] imp-why-room ok-with ['] imp-to-room ok-with
  ['] same-maps ok-with nip ;

\ ---- I1.1, the same content.
: e-decl ( ie imp -- addr ) imp-stage @ staged-at ;
: head-of ( addr -- u ) staged-head u32@ staged-marked-bit invert and ;
\ Two staged records alike in every field but the chain and the mdata
\ mark (set when the stage is sealed).
: decl-same? ( a1 a2 -- flag )
  2dup head-of swap head-of = >r
  staged-name 6 u32s rot staged-name 6 u32s compare 0= r> and ;
: decls-alike? ( ie sd imp -- flag ) tuck s-decl >r e-decl r> decl-same? ;
\ Whether test ( a b imp -- flag ) holds for a+k and b+k, k < n: two spans
\ compared record by record (here n declarations from ie and from sd
\ alike; env-layers.fs's declarations and verdicts).
: span-at? ( a b imp test k -- a b imp test flag )
  >r 3 pick r@ + 3 pick r> + 3 pick 3 pick execute ;
: span-all? ( a b n imp test -- flag ) rot ['] span-at? all? >r 2drop 2drop r> ;
: span-same? ( ie sd n imp -- flag ) ['] decls-alike? span-all? ;
\ A member's block record: the nearest block record before it, whose kind
\ kind-xt ( k imp -- kind ) reads; -1 for none (S's declarations are
\ never fed, so the loader checked no block).
: block-before ( k imp kind-xt -- b|-1 )
  >r begin over 0< 0= while
    2dup r@ execute block? if drop r> drop exit then swap 1- swap
  repeat drop r> drop ;
: s-block ( sd imp -- sb|-1 ) ['] s-kind block-before ;
: e-block ( ie imp -- eb|-1 ) ['] e-kind block-before ;
: blocks-of ( ie sd imp -- eb sb ) tuck s-block >r e-block r> ;
\ The members of the input's block eb: its types, constructors, recursors.
: block-size ( eb imp -- m )
  imp-stage @ 0 3 0 do i 3 pick 3 pick staged-item + loop nip nip ;
: places-same? ( ie sd eb sb -- flag ) rot swap - -rot - = ;
: s-fits? ( sb n imp -- flag ) >r + r> s-count swap < 0= ;
: block-same? ( ie sd imp -- flag )
  >r 2dup r@ blocks-of dup 0< if 2drop 2drop r> drop false exit then
  2swap 2over places-same? 0= if 2drop r> drop false exit then
  over r@ block-size 1+ 2dup r@ s-fits? 0= if 2drop drop r> drop false exit then
  r> span-same? ;
: unit-same? ( ie sd imp -- flag )
  2 pick over e-kind member-kind? if block-same? else decls-alike? then ;
: content? ( k sd imp -- flag ) rot over e-staged -rot unit-same? ;

\ ---- I1.2 and I1.3, in k's snapshot. S's fields are read through
\ env-snapshot.fs (saved, start@, dep@, look-key, look-answer).
: d-outcome ( d -- outcome ) sl-outcome swap saved ;
\ Full and invalid depend on memory or a fault; exhausted on fuel, which
\ (measured on a Mathlib prefix against Init's snapshot) also depends on
\ the tier's numbering, not only on content and lookups.
: unrepeatable? ( outcome -- flag )
  outcome-full outcome-invalid outcome-exhausted one-of3? ;
: reproducible? ( d -- flag ) d-outcome unrepeatable? 0= ;
: d-trailing? ( d -- flag ) sl-marks swap saved mark-with and 0<> ;
\ Slots k .. k+n-1 in the input and not final.
: e-open? ( k n -- flag )
  over + dup lf-env lf-env-length > if 2drop false exit then
  true -rot swap ?do i lf-env-done? 0= and loop ;
\ A member after its block's first: only when the first was taken here.
: e-first ( k imp -- k' ) 2dup e-staged tuck swap e-block 1+ - - ;
: first-taken? ( k imp -- flag )
  2dup e-staged over e-kind member-kind? 0= if 2drop true exit then
  2dup e-first rot over = if 2drop true exit then swap imp-from @ ua@ 0<> ;
: saved-looks ( d -- j n ) dup start@ nip swap sl-looks swap saved ;
: saved-deps ( d -- j n ) dup start@ drop swap sl-deps swap saved ;
\ S's slot s has a slot here: taken from it, or (I3, plan step 6.2.5c4)
\ checked here with its answer fields.
: dep-taken ( s imp -- e+1|0 ) dup imp-to @ swap imp-same-to @ ua@-or ;
: deps-taken? ( d imp -- flag )
  swap saved-deps bounds ?do
    i snap@ dep@ over dep-taken 0= if drop false unloop exit then
  loop drop true ;
\ Every saved lookup of d asked again, recorded in the candidate; the
\ lookup words take the first one's index j and k.
: lookup-asked ( j k -- j flag ) over + snap@ look-key lf-env-replay ;
: replay-all ( d -- flag ) saved-looks ['] lookup-asked all? nip ;
\ An answer of this run in S's terms: the slot it gives, taken from S's
\ (or, I3, checked here with the answer fields of S's).
: s-of ( k imp -- d+1|0 ) dup imp-from @ swap imp-same-from @ ua@-or ;
: answer-taken ( answer imp -- answer' true | false )
  over lf-look-slot+1 ?dup 0= if drop true exit then
  1- swap s-of ?dup 0= if drop false exit then
  lf-look-reslot true ;
\ The candidate's entry i against S's entry j; all of d's (the rule
\ itself, for a visible set too: environment.fs's lf-looks-same).
: entry-same? ( i j imp -- flag )
  rot lf-look-at cell-pair@ rot answer-taken 0= if 2drop false exit then
  rot dup >r snap@ look-answer = swap r> snap@ look-key = and ;
: entry-same ( imp j k -- imp j outcome ) 2dup + 3 pick entry-same? flag>outcome ;
: answers-same? ( d imp -- flag )
  swap saved-looks ['] entry-same lf-looks-same ok? nip nip ;
\ A query met a slot not final (kept for the decision on readiness).
\ Any query of any candidate tried (review of snap-compat L5).
: early? ( imp -- flag ) lf-env-early? tuck over imp-early @ or swap imp-early ! ;
: asked? ( d imp -- flag )
  over replay-all if dup early? 0= if answers-same? exit then then 2drop false ;
\ The lookups asked in k's snapshot, which is then cleared, the scratch
\ the queries made rolled back.
: replayed? ( k d imp -- flag )
  rot lf-env-begin ok? 0= if 2drop false exit then
  asked? lf-env-clear lf-input-rollback drop ;

\ ---- The carry pass (plan step 6.2.5c3; SNAPSHOT_COMPATIBILITY.md R3,
\ R4): S of an older verdict version inside the window (imp-carry!), so a
\ declaration is taken (carried) only when, besides I1 (C1, C2, and C5 as
\ I1.3: an answer's slot must be taken, not checked here), it is outside
\ the reach of every step after S's version (C3; C4, the settings, is the
\ loader's: fuel and allowlist are the file's). The reach bits that hold
\ for S's slot d, decided from the snapshot alone (verdict-version.fs):
\ reach-all and reach-reading; every bit no evaluator decides yet
\ (reach-unjudged: none of the entries in the window uses one); its
\ kind's; a member of an
\ inductive block (or an empty block), with auxiliary types (its recipe),
\ the quotient's; not accepted; and for each saved lookup the quotient's
\ state asked, a generated recursor's holder, and what the slot it
\ answered holds as a block member or the quotient.
reach-block-mutual reach-literal-nat or reach-literal-string or reach-projection or
reach-let or reach-scratch-names or reach-names or reach-all or reach-reading or
constant reach-unjudged
: d-kind ( d imp -- kind ) tuck imp-sd-of @ ua@ swap s-kind ;
: nested? ( d -- flag ) sl-recipe swap saved lf-recipe-aux-shift rshift 0<> ;
: in-block? ( kind -- flag ) dup member-kind? swap block? or ;
\ A kind's own bit: the export's kinds axiom .. quotient, in that order.
kind-quot kind-axiom - 1+ constant reach-kinds#
: kind-reach ( kind -- bits )
  kind-axiom - dup reach-kinds# u< if reach-kind-axiom swap lshift else drop 0 then ;
: kind-holds ( kind -- bits )
  dup in-block? reach-block-any and swap kind-quot = reach-quotient and or ;
: slot-holds ( d imp -- bits )
  over swap d-kind kind-holds swap nested? reach-block-nested and or ;
: key-holds ( key -- bits ) lf-look-kind lf-look-quot = reach-quotient and ;
: holder-holds ( answer -- bits ) lf-look-holder and 0<> reach-block-any and ;
: answer-holds ( answer imp -- bits )
  over lf-look-slot+1 ?dup 0= if drop holder-holds exit then
  1- swap slot-holds swap holder-holds or ;
: look-holds ( j imp -- bits )
  over snap@ look-answer swap answer-holds swap snap@ look-key key-holds or ;
: held+ ( bits imp -- ) imp-held tuck @ or swap ! ;
: looks-hold ( d imp -- )
  swap saved-looks bounds ?do i over look-holds over held+ loop drop ;
: own-holds ( d imp -- d imp )
  2dup d-kind kind-reach over held+ 2dup slot-holds over held+ ;
: saved-holds ( d imp -- d imp ) over d-outcome ok? 0= reach-not-accepted and over held+ ;
: d-holds ( d imp -- bits )
  reach-unjudged over imp-held ! own-holds saved-holds tuck looks-hold imp-held @ ;
\ The first step after S's version whose reach holds (bits), or 0.
: step-holds? ( bits k imp -- flag ) imp-steps @ execute and 0<> ;
: first-step ( bits imp -- k|0 )
  dup imp-top @ 1+ over imp-older @ 1+ ?do
    2dup i swap step-holds? if 2drop i unloop exit then
  loop 2drop 0 ;
\ Why a declaration is checked here: inside the reach of step k (why-reach
\ plus k times why-steps); its saved outcome (C2); its lookups' answers, a
\ dependency or its block's first not taken (C5). 0: no S declaration had
\ its content (C1).
1 constant why-reach  2 constant why-outcome  3 constant why-answers  4 constant why-steps
: step-why ( k -- why ) why-steps * why-reach + ;
: reach-why ( d imp -- why )
  dup imp-older @ 0= if 2drop 0 exit then
  tuck d-holds swap first-step dup if step-why then ;
: why@ ( k imp -- why ) imp-why @ ua@ ;
\ Why kept for the declaration being judged (imp-k); why also gives false.
: why-to ( why imp -- ) dup imp-k @ swap imp-why @ ua! ;
: why ( k d imp why -- false ) swap why-to 2drop false ;
\ Whether input declaration k (imp-k) can take S's slot d: I1 and C3;
\ else why it cannot, kept. A member after its block's first goes with
\ the first: its why is the first's.
: cand-to ( d imp -- ) swap 1+ swap dup imp-k @ swap imp-cand @ ua! ;
: judged? ( k d imp -- flag )
  2dup cand-to over reproducible? 0= if why-outcome why exit then
  2dup reach-why ?dup if why exit then
  over d-trailing? if dup imp-k @ 1- over why@ why exit then
  2 pick over first-taken? 0= if why-answers why exit then
  2dup deps-taken? 0= if why-answers why exit then
  2 pick 2 pick fill-span e-open? 0= if why-answers why exit then
  why-answers over why-to replayed? ;

\ ---- Taking. imp-fill is the check word of the publication: a saved
\ lookup that cannot be asked again or a dependency not taken publishes
\ the slot invalid, which take refuses (review FRK F3: the replay's
\ result was dropped).
: depend-all ( d imp -- flag )
  swap saved-deps bounds ?do
    i snap@ dep@ over dep-taken 1- lf-env-depend ok? 0= if drop false unloop exit then
  loop drop true ;
: fill-refused ( d imp -- ) 2drop outcome-invalid lf-env-finish ;
: imp-fill ( -- )
  imp@ dup imp-d @ swap over replay-all 0= if fill-refused exit then
  2dup depend-all 0= if fill-refused exit then
  drop dup fill-marks dup fill-span dup lf-env-span! over swap fill-shapes lf-env-saved!
  sl-outcome swap saved lf-env-finish ;
: take-mark ( k d imp -- )
  >r 2dup 1+ swap r@ imp-from @ ua! dup r@ imp-to @ ua@ if 2drop r> drop exit then
  swap 1+ swap r> imp-to @ ua! ;
: take-marks ( k d n imp -- )
  swap 0 ?do 2 pick i + 2 pick i + 2 pick take-mark loop 2drop drop ;
: take ( k d imp -- outcome )
  dup imp-current ! >r 2dup r@ imp-d ! r@ imp-k !
  ['] imp-fill 2 pick lf-env-step if 2drop drop r> drop outcome-invalid exit then
  over d-outcome <> if 2drop r> drop outcome-invalid exit then
  dup fill-span dup r@ imp-taken +! r> take-marks outcome-ok ;

\ ---- The pass.
: e-name ( k imp -- name ) tuck e-staged swap imp-stage @ staged-name@ ;
: first-cand ( k imp -- sd+1|0 )
  tuck e-name 2dup swap imp-names# @ u< if swap imp-newest @ ua@ else 2drop 0 then ;
\ S's declaration sd tried for k: taken (an outcome), or not (-1).
: cand-try ( k sd imp -- outcome|-1 )
  2 pick 2 pick 2 pick content? 0= if 2drop drop -1 exit then
  true over imp-seen ! tuck s-slot swap
  2 pick 2 pick 2 pick judged? if take else 2drop drop -1 then ;
\ Declaration k: S's declarations of its name tried, newest first; one
\ that shares its name, none its content, counted.
: imp-unit ( k imp -- outcome )
  2dup imp-k ! false over imp-seen ! 2dup first-cand dup >r
  begin ?dup while
    1- 2 pick over 3 pick cand-try dup -1 <> if nip nip nip r> drop exit then drop
    over s-prev
  repeat
  r> if dup imp-seen @ 0= if 1 over imp-other +! then then 2drop outcome-ok ;
\ Take what can be taken (see the header), in a current environment over
\ the input imp-input read, before any check: ok, or the first failure.
: imp-pass-at ( imp k -- imp outcome )
  dup lf-env-done? if drop outcome-ok else over imp-unit then ;
: imp-pass ( imp -- outcome ) dup imp-n @ ['] imp-pass-at ok-each nip ;

\ ---- What the run reads afterwards.
: imp-taken# ( imp -- n ) imp-taken @ ;
: imp-other# ( imp -- n ) imp-other @ ;
\ The S slot input declaration k was taken from, or -1.
: imp-source ( k imp -- d|-1 ) imp-from @ ?dup if ua@ 1- else drop -1 then ;
: imp-firsts@ ( imp -- addr ) imp-firsts ;
\ The carry pass, after imp-keep: S is of the older verdict version v
\ (inside the window); its steps run to this build's, each step's reach
\ from the reach table (a test may set imp-top and imp-steps otherwise).
: imp-carry! ( v imp -- )
  tuck imp-older ! lf-verdict-version over imp-top ! ['] lf-vstep-bits swap imp-steps ! ;
: imp-older@ ( imp -- v|0 ) imp-older @ ;
\ Whether a step since S's version changed the importer (reach-reading):
\ S's records are then the older build's reading of the export.
: imp-rereads? ( imp -- flag ) reach-reading swap first-step 0<> ;
\ Why input declaration k was checked here (judged?), or 0: taken, or no
\ S declaration of its content; its code and, for why-reach, the step.
: imp-reason ( k imp -- why )
  dup imp-why @ 0= if 2drop 0 exit then 2dup imp-source 0< if why@ else 2drop 0 then ;
: why-code ( why -- code ) why-steps 1- and ;
: why-step ( why -- k ) why-steps / ;

\ ---- I3 and the decision on readiness (plan step 6.2.5c4; R4, C5): in
\ a carry pass, a declaration not taken before the run for its lookups'
\ answers is judged again on its turn, when every slot its lookups can
\ reach is final (serially when it is reached; with --jobs before it is
\ handed out: env-schedule.fs lf-sched-pre!), and a slot checked here
\ then answers as S's slot it was judged against when its answer fields
\ (outcome, marks, axiom set, warnings, recipe, shape: env-snapshot.fs
\ alike?) equal the saved ones -- no check reads another's fuel or
\ diagnostic, so (by I2) its users' checks run as they ran for S.
\ imp-same records that after a slot (with its block's members) was
\ published by a check here; imp-decide judges again.
: cand@ ( k imp -- d+1|0 ) imp-cand @ ua@ ;
: same-from! ( imp -- ) dup imp-d @ 1+ swap dup imp-k @ swap imp-same-from @ ua! ;
: same-to! ( imp -- ) dup imp-k @ 1+ swap dup imp-d @ swap imp-same-to @ ua! ;
: alike-here? ( imp -- flag ) dup imp-d @ swap imp-k @ lf-env lf-env-slot alike? ;
: same-one ( k imp -- )
  2dup imp-k ! tuck cand@ ?dup 0= if drop exit then 1- over imp-d !
  dup alike-here? if dup same-from! same-to! else drop then ;
\ Slot k is a member published with the slot before it.
: member-here? ( k -- flag )
  dup lf-input-count < 0= if drop false exit then
  lf-env lf-env-slot dup lf-slot-done? swap lf-slot-member @ 0<> and ;
: imp-same ( k imp -- )
  2dup imp-source 0< 0= if 2drop exit then
  begin 2dup same-one swap 1+ swap over member-here? 0= until 2drop ;
\ Whether input declaration k waits for its turn: not taken before the
\ run for its answers, in a carry pass.
: imp-deferred? ( k imp -- flag )
  dup imp-older @ if why@ why-answers = else 2drop false then ;
\ Judge k again: ok and 1 when taken now; ok and 2 when a query met a slot
\ not final (ask again when every slot below k is); ok and 0 to check it;
\ or a failure of taking (as imp-pass's) and 0.
: decided ( k imp -- n )
  2dup imp-source 0< 0= if 2drop 1 exit then nip imp-early @ 2 and ;
: imp-decide ( k imp -- outcome n )
  false over imp-early ! 2dup imp-unit dup ok? if drop decided outcome-ok swap
  else nip nip 0 then ;

\ ---- A layer of this run (ADR 0020 amendment 1, F5; plan step SN4),
\ after a run whose every slot is final: the input declarations not
\ taken from S, its slots numbered on from S's (imp-renumber gives every
\ input declaration's number in S and the layer, imp-which a layer slot's
\ input declaration), and their staged declarations, each block with its
\ block record, in input order, their chains numbered on from S's
\ declarations, with their lines. A block whose first member was taken
\ but not every member (S checked them apart) cannot be written: invalid.
: lslot! ( k imp -- ) dup >r imp-ln @ r@ imp-lslots @ ua! 1 r> imp-ln +! ;
: layer-number ( imp -- n ) dup imp-sn @ swap imp-ln @ + ;
: renum! ( s k imp -- ) imp-renum @ ua! ;
: lkept? ( k imp -- flag ) imp-source 0< ;
: renum-one ( k imp -- )
  2dup imp-source dup 0< 0= if -rot renum! exit then drop
  2dup dup layer-number -rot renum! lslot! ;
: imp-which ( j -- k ) imp@ imp-lslots @ ua@ ;
: imp-renumber ( k -- s ) imp@ imp-renum @ ua@ ;
: ldecl ( ld imp -- addr ) imp-ldecls @ staged-in ;
: base-newest ( name imp -- u )
  2dup imp-names# @ u< if imp-newest @ ua@ else 2drop 0 then ;
: lchain ( name imp -- u ) 2dup imp-lnewest @ ua@ ?dup if nip nip exit then base-newest ;
: lname! ( ld name imp -- ) >r swap r@ imp-sdecls# @ + 1+ swap r> imp-lnewest @ ua! ;
: ldecl-add ( ie imp -- )
  >r dup r@ e-decl r@ imp-ldn @ r@ ldecl /staged move
  r@ imp-stage @ staged-line@ r@ imp-ldn @ r@ imp-llines @ ua!
  r@ imp-ldn @ r@ ldecl dup staged-name u32@ dup if dup r@ lchain else 0 then
  rot staged-prev u32! ?dup if r@ imp-ldn @ swap r@ lname! then 1 r> imp-ldn +! ;
\ Input declaration ie of the stage, slot k next.
: lblock ( k ie imp -- k outcome )
  2 pick over lkept? dup >r over imp-blk ! r> if ldecl-add else 2drop then outcome-ok ;
: lmember ( k ie imp -- k' outcome )
  2 pick over lkept? over imp-blk @ <> if 2drop 1+ outcome-invalid exit then
  2 pick over lkept? if ldecl-add else 2drop then 1+ outcome-ok ;
: llone ( k ie imp -- k' outcome )
  2 pick over lkept? if ldecl-add else 2drop then 1+ outcome-ok ;
: lstep ( k ie imp -- k' outcome )
  2dup e-decl over imp-stage @ slot-record? 0= if lblock exit then 2dup e-kind
  member-kind? if lmember else llone then ;
: layer-decls ( imp -- outcome )
  0 over e-count 0 ?do i 2 pick lstep dup ok? 0= if nip nip unloop exit then drop loop
  2drop outcome-ok ;
: imp-renum-room ( imp -- outcome ) ['] imp-n ['] imp-renum ua-sized ;
: imp-lslots-room ( imp -- outcome ) ['] imp-n ['] imp-lslots ua-sized ;
: imp-ldecls-room ( imp -- outcome ) dup e-count /staged * swap imp-ldecls block-zeroed ;
: imp-llines-room ( imp -- outcome ) dup e-count swap imp-llines ua-new ;
: imp-lnewest-room ( imp -- outcome )
  dup imp-stage @ stage-tier tier-names cons-numbers swap imp-lnewest ua-new ;
: layer-room ( imp -- outcome )
  outcome-ok ['] imp-renum-room ok-with ['] imp-lslots-room ok-with
  ['] imp-ldecls-room ok-with ['] imp-llines-room ok-with ['] imp-lnewest-room ok-with
  nip ;
: imp-layer ( imp -- outcome )
  dup imp-current ! dup layer-room dup ok? 0= if nip exit then drop
  0 over imp-ln ! 0 over imp-ldn ! dup imp-n @ 0 ?do i over renum-one loop layer-decls ;
\ The layer's slots and declarations, as env-snapshot.fs's snap-layer-slots!
\ and snap-layer-decls! take them.
: imp-layer-slots ( imp -- n which renum ) imp-ln @ ['] imp-which ['] imp-renumber ;
: imp-layer-decls ( imp -- decls n lines )
  imp-ldecls cell-triple@ ;

base !   \ the BASE this file was loaded with
