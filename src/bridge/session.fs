\ The session of the kernel bridge's add path (docs/development/BRIDGE.md, "Adding
\ declarations"): the ConstantInfos LeanForth's kernel accepted in this process, the
\ imported ones a declaration needs checked when it needs them, the visible-set rule, one
\ step of the kernel's session (kernel/env-session.fs) for each, and the insert. On the
\ trust boundary: a declaration is ok only when the kernel accepted it, in this run, over
\ a set of slots the kernel admitted, and only that very object is inserted.
\
\ The slots. The first call opens the kernel's session over a small checked base: Eq and
\ the quotient's four constants, written from the Environment's own objects, or, for an
\ Environment without them (a `prelude` file), one definition whose name is a number:
\ then the four are steps like any other, once `init_quot` or a module brings them.
\ Every later slot has an owner: a constant of the
\ Environment checked because a declaration needs it (a library slot: ks-library?), or a
\ ConstantInfo the session inserted (a user's slot); a slot neither accepted nor
\ relaxed has none.
\
\ The visible-set rules:
\   - a library constant is checked against the library slots alone, never a user's;
\   - a declaration is checked against the library slots and the user slots visible to it:
\     an inserted ConstantInfo is visible to a call on a Kernel.Environment kenv only when
\     Lean's own map finds that very object in kenv under its name. So one Lean
\     backtracked over, or one that a later declaration of the same name replaced, is not.
\ An environment that Lean code makes for itself (importModules) has other objects for the
\ constants imported before: one equal to the library slot's constant of its name (as
\ settled.fs compares) counts as checked, once all that it uses does; another is not
\ supported.
\ Every set is one kss-set admitted (one slot a name; each slot's recorded lookups answer
\ alike in the set): two branches of one Environment may define one name twice. The last
\ admitted set of each kind is kept, so that the next asks only the slots added since.
\
\ Words (lf-bridge):
\   ks-enter ( kenv -- outcome )  the calls that follow are on kenv (borrowed until
\       ks-leave); the session opened when it is not yet
\   ks-leave ( -- )
\   ks-own-names! ( names -- )  the names of the block being added, a List (borrowed until
\       ks-leave): ks-need passes them by
\   ks-need ( e -- )  every constant the expression e uses, and what each needs, checked
\       as library slots, one step a constant or inductive block (bridge/closure.fs's
\       cl-deps, whose cl-outcome, cl-culprit and cl-reason then say what refused; the
\       caller goes on with cl-again, which remembers it: no constant is checked twice)
\       ks-need-for ( e marked? -- )  the same, for a user that is unsafe or partial when
\       marked? is true: it may use imports that are so (ADR 0027), which are then checked
\       in Lean's relaxed mode and get a library slot that is relaxed, never accepted
\       ks-need-eq ( -- )  the same for Eq, which the quotient's constants rest on and do
\       not all name
\   ks-need-names ( names -- )  the same for a Lean Array of the names used, by a user of
\       which only the kernel will say whether it is safe
\   ks-dump ( name -- )  the constant itself and what it needs, checked so
\   ks-dump-for ( name marked? -- )  the same; marked?: it is itself unsafe or partial
\       (bridge/library-session.fs's whole library)
\   ks-run ( cinfos fuel -- outcome )  one declaration written as one step and checked
\       with fuel: a Lean Array (borrowed until ks-keep) of its one ConstantInfo, or of
\       an inductive block's, the types, the constructors, then the recursors. Ok only
\       when the step is ok and wrote one line, and it has a slot for each ConstantInfo,
\       all accepted, each of its name. ks-run-mutual ( cinfos fuel -- outcome ) is the
\       same for a mutual declaration's definitions, a line each; ks-run-quot for the
\       quotient's four constants (bridge/quot-decl.fs), a step each: ok only when all
\       four are accepted and without a warning.
\       ks-run-apart ( cinfos fuel -- outcome ) is ks-run over the library's slots alone,
\       for a declaration of a simple kind that no later set has (second-proofs.fs).
\       ks-run-lines ( cinfos fuel mutual? lines records -- outcome ) is the same for one
\       that another writer wrote (bridge/units-check.fs): lines ( -- outcome ) gives its
\       lines to step-line, of which records are declarations, and cinfos stand for them
\       by their names; the kernel reads only the lines. ks-lines-to
\       ( cinfos mutual? sink -- outcome ) gives sink the lines ks-run would check. An
\       unsafe or partial declaration that passed Lean's relaxed check (ADR 0023) ends
\       rejected, with
\       ks-relaxed? ( -- flag ) true (until the next run or ks-unjudged ( -- )): Lean's
\       map takes it, but it proves nothing, and a caller that asks no further reports a
\       refusal. Any other ends with the set's, the stage's, the feed's or the check's
\       outcome, never ok. ks-code ( -- code ) and ks-numbers ( -- n1 n2 ) are
\       then the check's diagnostic (core/diagnostics.fs), 0 when none ran;
\       lean-name ( id -- name ) is a name in it as a new Lean Name;
\       ks-roomless ( -- s | 0 ) is the reason (consumed by the caller) when the step
\       passed the session's room for expressions, else 0. ks-slot ( -- d ) the first
\       slot, -1 for none. After an ok run ks-warned? ( -- flag ) tells whether the
\       kernel set a warning on one of the slots, and ks-large? ( -- flag )
\       whether the last block's recursors eliminate into every universe
\       (kernel/inductive-block.fs). A step that ks-keep does not follow is a branch
\       no later set names.
\   ks-insert ( kenv -- kenv' )  the very ConstantInfos of the last run, ok or relaxed,
\       added to kenv (consumed) in their order by Lean's own lean_environment_add, each
\       kept as its slot's owner
\   ks-puts ( kenv i n -- kenv' )  n of them alone, from the i-th (from 0) on, when Lean's
\       map gets them in another order than the step's: ks-keep first, then each once
\   ks-inserted? ( cinfo -- flag )  the session inserted this very object
\   ks-finds? ( kenv cinfo -- flag )  kenv finds that object under its name
\   ks-broken? ( -- flag )  the session is open and takes no more (a check threw)
\   ks-library-of ( name -- cinfo | 0 )  the constant of a name that has a library slot,
\       the first object of it met (borrowed); ks-slot-of ( name -- d | -1 )  the first
\       slot of its unit, in the process that made it
\   ks-clash ( -- name | 0 )  after ks-run, before ks-leave: a name of a library slot that
\       the declaration has too, or a user slot visible to it. The kernel then judged
\       nothing: the file declares a name that another environment of its code imports
\   ks-owner ( d -- cinfo | 0 )  a slot's ConstantInfo: 0 for a member of a block, a base
\       slot or one neither accepted nor relaxed;
\       ks-library? ( d -- flag ) a base or library slot
\   ks-slots# ( -- n )  the session's slots so far, 0 without one
\   ks-accepted# ( -- n )  the constants the kernel accepted in this session, counted from
\       its own verdicts: the base and library slots whose outcome is ok (not own-base's)
\   ks-deps ( i*x d xt -- j*x )  xt ( i*x d2 -- j*x ) on each slot d2 that slot d uses
\   ks-looked ( i*x d xt -- j*x )  the same for each slot that the kernel looked up by
\       name while it checked d, whether or not d names it
\   ks-steps# ( -- n )  the steps tried since the session was opened
\   ks-each ( xt -- )  xt ( d cinfo -- ) on each user slot, in the order added
\   ks-close ( -- )  the session closed, everything it holds let go
\   ks-over! ( find visible mine -- )  the sessions opened from now on take an import's
\       constant from find ( name -- cinfo | 0 ), borrowed, not from the call's
\       Environment, check a declaration over the slots visible ( d -- flag ) is true of,
\       and ask mine ( name -- flag ) of each name it uses itself (closure.fs's cl-mine!);
\       a 0 for the rule above again (bridge/recheck.fs's check of a finished file). No
\       import is assumed until ks-assumes! says so again
\   ks-text! ( flag -- )  true: from now on names, levels and expressions reach the kernel
\       as the lines of an export; false, as at first: without text (ADR 0030)
\   ks-assumes! ( flag -- )  true: from now on every import is assumed, as Lean's kernel
\       takes it (ADR 0024, the amendment "the first check takes imports as Lean does").
\       It gets a slot that later checks use after the kernel's structural audit alone: no
\       verdict, so nothing may be reported over such a session. A name that the call's
\       Environment lacks stays a name, which the kernel does not know. ks-assumes?
\       ( -- flag ) says it back
\   ks-stated! ( xt -- )  from now on, until ks-over!: an import's theorem that xt ( cinfo
\       -- flag ) is true of is given to the kernel by its statement, as an axiom, and its
\       proof is not looked at: the caller knows that it was checked before (kept.fs). It
\       has a library slot like any other but for ks-stated? ( d -- flag ); its owner is
\       the theorem
\   ks-asked-names ( -- names more? )  such theorems whose proof the kernel asked for in a
\       step of this file that did not end ok (borrowed): with the proof the outcome
\       could be another. more?: there are more, or a check threw: any can be meant
\   ks-assumed# ( -- n )  the imports assumed in this session, a block as one
\   ks-assumed? ( d -- flag )  slot d was assumed (of a block, asked of its first slot)
\   ks-ended ( outcome -- outcome' )  how the last declaration or question of the file
\       ended, as the file's code may be told. Noted: once one has run out of more than
\       late-fuel steps over assumed imports, each later one has at most that many. And
\       unsupported when the kernel looked up an import that the call's Environment lacks,
\       or has another of its name for: another Environment of the file's code brought it,
\       and Lean's kernel would not find it. ks-strayed ( -- name | 0 ) is the first such
\       name (a new one)
\   ks-keep ( -- )  ks-insert without an Environment: the ConstantInfos are inserted
\   ks-ask ( cinfo fuel xt -- )  one step that always ends rejected (ADR 0012,
\       Amendment 4):
\       cinfo (borrowed) written over the slots of ks-enter's Environment, and xt ( -- )
\       run in the place of its check; what it finds it leaves in a cell of its own
\   ks-apart ( i*x kenv|0 xt -- j*x )  xt, a question, run so that a later declaration
\       finds the session as without it: no name is noted for ks-over!'s mine, and a
\       constant that the session does not know is refused (cl-refuse) before it is
\       written, unless kenv, the Environment that the file imported, has that very
\       object. With 0 every constant is refused
\   ks-left ( -- )  the constants that the session holds stay held for good, also when
\       it closes: for a copy of the process that ends soon, as counting each down would
\       first copy the memory it is in
\   ks-others-met# ( -- n )  how often this context refused something because the session
\       has a constant of another Environment than the one that is asked about;
\       ks-other-met ( -- ) once more
\   ks-after! ( xt | 0 -- )  xt ( -- ) run in the open session after each library step,
\       when a copy of the process may be made
\   ks-ahead! ( xt | 0 -- )  from now on xt ( -- outcome ) has each unit of the closure
\       in the place of its step (bridge/ahead.fs); ok, it will have its slots
\   In a copy of a process that has a session (ADR 0025, stage B):
\   ks-go-on ( -- )  the session goes on for one file: none of its library slots may be
\       used but the base and those of ks-take; no constant is known; slots made from now
\       on are this process's own
\   ks-closure ( write? had -- )  the closure begun anew, with closure.fs's hook had
\       ( cinfo -- flag ): true, each unit is a step of the kernel; false, nothing is
\       written, and only had is told what is needed
\   ks-step-before ( name -- cinfo first true | false )  the constant (borrowed) that the
\       library slot of a name was made from before ks-go-on, and its unit's first slot
\       (0: the base)
\   ks-take ( d -- )  that library slot may be used here: a unit whole, in slot order
\   ks-taken! ( cinfo -- )  the constant of this file's that a slot taken stands for
\   ks-set-ready ( -- outcome )  the kernel admits the set of the slots taken
\   ks-before? ( d -- flag )  the slot was made before ks-go-on
\   ks-before# ( -- n )  how many such slots may be used here; 0 without ks-go-on
\   ks-slots-each ( i*x xt -- j*x )  xt ( i*x d -- j*x ) on each slot of this file:
\       the base, those taken, those made here; a unit after what it uses
\   ks-busy? ( -- flag )  a call has the session, or a check runs: no question now
\   ks-own-base? ( -- flag )  the session is open over an Environment without the quotient
\
\ Example (the seeds of Lean loaded and bound):
\   kenv ks-enter  decl decl-val val-type ks-need  cl-ok?
\   if cinfos default-fuel ks-run ok? if kenv ks-insert then then ks-leave
\
\ State: one context record, ks, and the kernel's session, both per context and freed with
\ it; one call at a time in a context, never one inside another's step.

base @ decimal
require ../lib/find.fs
require ../lib/xt-table.fs   \ ?execute
require ../lib/memo.fs
require ../lib/slab.fs
require ../kernel/env-session.fs
require ../kernel/check-mutual.fs   \ a group assumed
require ../kernel/check-declaration.fs
require ./closure.fs
require ./compare.fs
require ./times.fs

bridge-open
import: environment-find Lean.Kernel.Environment.find?
import: environment-add _private.Lean.Environment.0.Lean.Kernel.Environment.add
lf-bridge-private set-current
\ The steps of one check that has no limit of its own: a library constant's and those of
\ add-decl.fs, recheck.fs, units-check.fs and ask.fs. Mathlib's dearest theorem needs 226
\ million (ADR 0014, Amendment 9). bin/leanforth check has its own default, but for check
\ --olean MODULE --session, which checks through this module and takes no --fuel.
1000000000 constant default-fuel
\ An assumed import's body can reduce without end. The file's own declaration that first
\ meets such a one runs out of all its steps; the later ones have this many (about 80
\ seconds). Not from the start: Mathlib has honest ones above it.
100000000 constant late-fuel
10 constant base-log2             \ the base stage's first table: 2^10 expressions
begin-structure /ks
  /stage +field ks-base     \ the base's stage, under the session's
  field: ks-kenv            \ the call's Kernel.Environment (borrowed), or 0
  /memo +field ks-set       \ the ConstantInfos inserted, by address
  field: ks-held            \ the ConstantInfos known by address, a Lean Array: none is
                            \ freed, so that no address comes to mean another
  /memo +field ks-known     \ the library slots' constants, by name
  /slab +field ks-owners    \ per session slot: its owner; bit 0 set for a library slot
  /slab +field ks-picked    \ the slots of the set being made
  field: ks-library-set     \ the last set of library slots alone, 0 before
  field: ks-user-set        \ the last set a declaration was checked over, 0 before
  field: ks-xt  field: ks-n  cl-args-most cells +field ks-args   \ the unit being written
  field: ks-cinfos          \ the ConstantInfos of the declaration being added (borrowed)
  field: ks-last            \ the last step's first slot, or -1
  field: ks-steps           \ the steps tried
  field: ks-mutual          \ true: they are a mutual declaration's
  field: ks-lines           \ who writes their lines, xt ( -- outcome ); 0: the one here
  field: ks-records         \ how many declaration lines that one has
  field: ks-relaxed         \ true: the last run passed the relaxed check
  field: ks-no-quot         \ 0, or the outcome the Environment's own base had
  field: ks-question        \ the xt of the question the next check is, or 0
  field: ks-asked           \ its ConstantInfo (borrowed)
  field: ks-unit            \ the first slot of the last unit accepted
  field: ks-assuming        \ true: the step being checked is an import to be assumed
  field: ks-assumed         \ the imports assumed
  /memo +field ks-bare      \ the names that stay names, each with its stand-in
  field: ks-late            \ true: one of the file's own ran out of more than late-fuel
  /memo +field ks-steps-of  \ a library slot's constant's address -> 1 + its unit's first
                            \ slot (the base's: slot 0)
  \ In a process that goes on in another's session (ks-go-on):
  /memo +field ks-before    \ that one's ks-known
  /slab +field ks-taken     \ those of its slots that may be used here, in slot order
  field: ks-first           \ the first slot made here
  field: ks-after           \ ( -- ) run after each library step, or 0
  field: ks-ahead           \ ( -- outcome ) in the place of a unit's step, or 0
  field: ks-quot-slot       \ the slot that the quotient's step must have, or -1
  field: ks-stray           \ 1 + a slot that strays-noted found, or 0
  field: ks-asked-for       \ ks-asked-names' names, an Array, or 0
  field: ks-asked-more      \ and its flag
end-structure
/ks context-record: ks
begin-structure /over
  field: over-find   field: over-visible   field: over-mine   \ ks-over!'s hooks, or 0
  field: over-assumes       \ the flag of ks-assumes!
  field: over-stated        \ ks-stated!'s hook, or 0
  field: over-text          \ true: constants reach the kernel as text (ks-text!)
end-structure
/over context-record: ks-over
begin-structure /apart
  field: apart-on           \ true: a question is being asked (ks-apart)
  field: apart-file         \ the file's Kernel.Environment (borrowed), or 0
end-structure
/apart context-record: apart
: hold-cinfo ( cinfo -- ) counted ks ks-held held+ ;

\ ---- The slots that this process may use: the base, those taken from the process whose
\ session it goes on in, and those made here. Uses go before what uses them.
: later-each ( i*x xt -- j*x )   \ xt ( i*x d -- j*x ), without the base
  {: xt :}  ks ks-taken slab-count 0 ?do i ks ks-taken slab-at @ xt execute loop
  lf-input-count ks ks-first @ kss-base# max ?do i xt execute loop ;
lf-bridge set-current
: ks-slots-each ( i*x xt -- j*x )
  {: xt :}  kss-base# 0 ?do i xt execute loop  xt later-each ;
lf-bridge-private set-current

\ ---- The slots' owners.
1 constant library-bit   2 constant assumed-bit   4 constant stated-bit
library-bit assumed-bit or stated-bit or invert constant owner-mask
\ (A slot past the last one with an owner has none. A base of one slot is own-base,
\ no constant of the Environment's.)
: owner@ ( d -- x )
  kss-base# - dup 0< if drop kss-base# 1 > library-bit and exit then
  dup ks ks-owners slab-count < if ks ks-owners slab-at @ else drop 0 then ;
: owner-put ( x d -- ) kss-base# - 0 ks ks-owners slab-cell-put-with ?room ;
\ (A slot that was assumed stays marked so, whoever owns it.)
: owner! ( x d -- ) tuck owner@ assumed-bit and or swap owner-put ;
: assumed! ( d -- ) dup owner@ assumed-bit or swap owner-put ;
lf-bridge set-current
: ks-library? ( d -- flag ) owner@ library-bit and 0<> ;
: ks-owner ( d -- cinfo | 0 ) owner@ owner-mask and ;
: ks-stated? ( d -- flag ) owner@ stated-bit and 0<> ;
: ks-assumed? ( d -- flag ) owner@ assumed-bit and 0<> ;
: ks-accepted? ( d -- flag )
  dup ks-library? if lf-env lf-env-slot lf-slot-accepted? else drop false then ;
: ks-slots# ( -- n ) kss-open? if lf-input-count else 0 then ;
: ks-accepted# ( -- n )
  0 kss-open? if lf-input-count ['] ks-accepted? count-index then ;
: ks-inserted? ( cinfo -- flag ) 0 ks ks-set memo-at 0<> ;
: ks-finds? ( kenv cinfo -- flag )
  tuck info-name swap counted swap counted environment-find option-held = ;
: ks-steps# ( -- n ) ks ks-steps @ ;
: ks-broken? ( -- flag ) kss-open? kss-ready? 0= and ;

\ ---- A step: the set picked, admitted and kept as the last of its kind, the step added.
: ks-assumes! ( flag -- ) ks-over over-assumes ! ;
: ks-assumes? ( -- flag ) ks-over over-assumes @ ;
: ks-text! ( flag -- ) ks-over over-text ! ;
: ks-assumed# ( -- n ) ks ks-assumed @ ;
: ks-over! ( find visible mine -- )
  false ks-assumes!  0 ks-over over-stated !
  ks-over over-mine !  ks-over over-visible !  ks-over over-find ! ;
: ks-stated! ( xt -- ) ks-over over-stated ! ;
: ks-asked-names ( -- names more? )
  ks ks-asked-for @ ?dup 0= if 0 box then  ks ks-asked-more @ ks-broken? or ;
: ks-code ( -- code ) lf-diag-code@ ;
: ks-numbers ( -- n1 n2 ) lf-diagnostic dup lf-diag-first @ swap lf-diag-second @ ;
: lean-name ( id -- name ) lf-name-tier tier-name ;
\ A step refused because the session's expression numbers are used up says so: it is no
\ lack of memory.
: ks-roomless ( -- s | 0 )
  ks-code lf-diag-session-room <> if 0 exit then
  ks-numbers swap s" with it this run would hold " msg-new swap msg-u+
  s"  expressions, and LeanForth's kernel numbers at most " msg+ swap msg-u+ ;
lf-bridge-private set-current
: visible? ( d -- flag )
  ks-over over-visible @ ?dup if execute exit then
  dup ks-library? if drop true exit then
  ks-owner dup if ks ks-kenv @ swap ks-finds? then ;
: pick-one ( xt d -- xt )
  tuck over execute if swap ks ks-picked slab-push ?room else nip then ;
: pick-each ( xt -- )   \ xt ( d -- flag ): the slots it is true of, in slot order
  ks ks-picked slab-clear  ['] pick-one later-each drop ;
: picked-set ( pick last -- set outcome )
  {: last :} pick-each  ks ks-picked slab-data
  last @ ?dup 0= if ks ks-library-set @ then kss-set
  dup ok? if last @ kss-set-free over last ! then ;
\ (The first set over the library's own is judged from where the two differ.)
\ The step whose lines xt ( -- outcome ) writes, checked over a set:
\ made ( -- set outcome ) makes that set.
: step-given ( xt set add -- first n outcome )   \ no taker stays after a THROW
  catch bx-let-go throw ;
: step-added ( xt set -- first n outcome ) ['] kss-add step-given ;
: (stepped) ( xt made -- first n outcome )
  step-set step-in ok-then? if step-added else nip -1 0 rot then ;
\ The statements whose proof the kernel asked for, noted when the step did not end ok.
: asked-note ( name -- )
  ks ks-asked-for held-array  2dup @ named-in?
  if 2drop else swap counted swap held+ then ;
: asked-one ( id -- )
  lean-name dup ks ks-known nmap-of dup if cl-stated? then  if dup asked-note then dec ;
: asked-noted ( -- )
  lf-whnf-asked-over? if true ks ks-asked-more ! then
  lf-whnf-asked# lf-whnf-asked-most min 0 ?do i lf-whnf-asked@ asked-one loop ;
: stepped ( xt made -- first n outcome )
  1 ks ks-steps +!  lf-whnf-asked-none  ['] (stepped) step-write step-in
  dup ok? 0= if asked-noted then ;
: step-line ( c-addr u -- outcome ) kss-session-stage stage-line ;
: step-start ( -- )
  true kss-session-stage stage-any-version! ['] step-line bx-start
  ks-over over-text @ 0= if kss-session-stage bx-direct then ;
\ The kernel set no warning on the n accepted slots from first.
: unwarned? ( first n -- flag )
  {: first n :} true n 0 ?do first i + lf-env lf-env-slot lf-slot-warnings @ 0= and loop ;

\ ---- A library step: a unit of the closure (closure.fs's emit hook).
: args! ( i*x n -- ) dup ks ks-n ! 0 ?do ks ks-args i cells + ! loop ;
: unit! ( i*x n xt -- ) ks ks-xt ! args! ;
: unit-arg@ ( k -- x ) cells ks ks-args + @ ;
: args@ ( -- i*x ) ks ks-n @ dup 0 ?do dup 1- i - unit-arg@ swap loop drop ;
: quot-unit? ( -- flag ) ks ks-xt @ ['] bx-quot = ;
\ xt ( i*x val -- j*x ) on the Val of each constant of the unit.
: unit-each ( i*x xt -- j*x ) {: xt :}
  ks ks-xt @ ['] bx-cinfo = if 0 unit-arg@ cinfo-val xt execute exit then
  quot-unit? if 0 unit-arg@ xt execute exit then
  ks ks-n @ 0 ?do i unit-arg@ xt array-each loop ;
\ The group mark of one given alone; of the library's, an unsafe or partial definition is
\ a group of itself (ADR 0027 U2). Only cinfos of the simple kinds are asked about.
: simple-mark ( cinfo -- mark ) dup cinfo-val swap cinfo-kind alone-mark ;
: import-mark ( cinfo -- mark )
  dup loose-defn? if drop true member-mark else simple-mark then ;
\ A theorem that goes out by its statement alone.
: stated-unit? ( -- flag )
  ks ks-xt @ ['] bx-cinfo = if 0 unit-arg@ cl-stated? else false then ;
: stated-line ( -- outcome ) 0 unit-arg@ as-axiom dup bx-cinfo bx-end swap dec ;
: unit-lines ( -- outcome )
  step-start  ['] import-mark bx-marks!
  stated-unit? if stated-line else args@ ks ks-xt @ execute bx-end then ;
: owned ( first n x -- ) {: x :} bounds ?do x i owner! loop ;
\ The owner of a unit's slots: its ConstantInfo, or none for a block.
: unit-owner ( -- x )
  ks ks-xt @ ['] bx-cinfo = if 0 unit-arg@ else 0 then library-bit or
  stated-unit? if stated-bit or then ;
\ Rejected, and every slot relaxed: the step passed Lean's relaxed check. Said here only.
: relaxed-run? ( first n outcome -- flag )
  outcome-rejected = if kss-relaxed? else 2drop false then ;
\ An unsafe or partial constant counts as taken when it passed the relaxed check, and only
\ then; never any other (ADR 0027 U3).
: group-unit? ( -- flag ) ks ks-xt @ ['] bx-group = ;
: unsafe-unit? ( -- flag )   \ an inductive block (its types are argument 2), all alike
  ks ks-xt @ ['] bx-block = if 2 unit-arg@ ['] ind-unsafe? array-first else false then ;
: unit-marked? ( -- flag )
  ks ks-xt @ ['] bx-cinfo = if 0 unit-arg@ left-out? else
    group-unit? unsafe-unit? or then ;
: relaxed-only ( first n outcome -- first n outcome' )
  3dup relaxed-run? if drop outcome-ok else outcome-invalid outcome-and then ;
: taken-as ( first n outcome -- first n outcome' ) unit-marked? if relaxed-only then ;
\ One slot or block for one declaration line, or a mutual group for its lines, all
\ accepted (or as taken-as has it): ok.
: unit-records ( -- n ) group-unit? if 0 unit-arg@ array-size else 1 then ;
: one-line ( first n outcome -- first n outcome' )
  over 0= bx-records unit-records <> or if outcome-invalid outcome-and then ;
: warned ( -- outcome )
  s" the kernel accepts it with a warning only" msg-new outcome-rejected tuck cl-refuse ;
\ A unit the kernel accepts with a warning is not the one Lean's Environment has: refused,
\ as in the base (slot-accepted?). Else its slots get their owner.
: unit-verdict ( first n -- outcome )
  2dup unwarned? 0= if 2drop warned exit then unit-owner owned outcome-ok ;
: with-reason ( outcome -- outcome ) ks-roomless ?dup if over cl-refuse then ;
\ The library's set holds every library slot: made once, then grown by each step whose
\ slots got an owner. One that cannot grow is let go, and the next step makes it anew.
: library-set ( -- set outcome )
  ks ks-library-set @ ?dup if outcome-ok exit then
  ['] ks-library? ks ks-library-set picked-set ;
\ The set kept at last, grown by the n slots from first, or let go.
: set-grown ( first n last -- outcome )
  {: first n last :}  last @ first n kss-set-grow
  dup ok? 0= if swap kss-set-free 0 swap then  swap last ! ;
: (library-set+) ( first n -- ) ks ks-library-set set-grown drop ;
: library-set+ ( first n -- ) ['] (library-set+) step-set step-in ;
: unit-kept ( first n -- outcome )
  over ks ks-unit !  2dup unit-verdict
  dup ok? if drop library-set+ outcome-ok else nip nip then ;
: unit-stepped ( -- first n outcome )
  lf-diag-clear  ['] unit-lines ['] library-set stepped taken-as one-line ;
\ An import taken as Lean takes every import: the step, which judge-slot then ends after
\ the audit alone.
: assumed-step ( -- first n outcome )
  true ks ks-assuming !  ['] unit-stepped catch  false ks ks-assuming !  throw
  dup ok? if 1 ks ks-assumed +! then ;
\ The quotient's constants are never assumed, nor is Eq, which they rest on (ADR 0037 Q8):
\ the audit alone sees nothing of a quotient record but its form.
: eq-unit? ( -- flag )
  false [: ( flag val -- flag' ) val-name cl cl-eq @ name= or ;] unit-each ;
: assumed-unit? ( -- flag )
  ks-assumes? if quot-unit? eq-unit? or 0= else false then ;
: step-now ( -- outcome )
  default-fuel lf-check-budget  assumed-unit? if assumed-step else unit-stepped then
  dup ok? if drop unit-kept else nip nip with-reason then ;
\ (The quotient of an Environment whose own base was refused gets that base's outcome.)
: new-unit ( -- outcome )
  quot-unit? if ks ks-no-quot @ ?dup if exit then then
  ks ks-ahead @ ?dup if execute else step-now then ;

\ ---- The closure's other hooks, over the Environment of the call.
: found-in ( name kenv -- cinfo | 0 )
  counted swap counted environment-find option-held ;
: kenv-finds ( name -- cinfo | 0 ) ks ks-kenv @ found-in ;
: kenv-has ( name -- cinfo true | false )
  ks-over over-find @ ?dup if execute else kenv-finds then
  dup 0= if exit then dup cl-new? if dup hold-cinfo then true ;
: sound ( cinfo name -- cinfo true | false )
  over cinfo-shaped? if over swap named? dup 0= if nip then else 2drop false then ;
\ A question's Environment has under that name what the session may not take: all of it
\ when its imports are not the file's own; else a constant that neither the session knows
\ nor the file imported. Refused before it is written, so that a later declaration finds
\ the session as if nobody had asked.
: strange? ( name -- flag )
  apart apart-on @ 0= if drop false exit then
  apart apart-file @ {: n file :}  file 0= if true exit then
  n kenv-finds dup 0= if exit then
  dup cl-known? if drop false else n file found-in <> then ;
: strange ( name -- )
  blame s" the environment asked about does not have it from the file's imports, or from"
  msg-new s"  a declaration that the kernel accepted" msg+ outcome-unsupported cl-refuse ;
: kenv-find ( name -- cinfo true | false )
  dup strange? if strange false exit then
  dup kenv-has if swap sound else drop false then ;

\ ---- The library slots' constants by name, and a unit met again in another environment.
lf-bridge set-current
: ks-library-of ( name -- cinfo | 0 ) ks ks-known nmap-of ;
: ks-slot-of ( name -- d | -1 )
  ks-library-of dup if 0 ks ks-steps-of memo-or-0 then 1- ;
lf-bridge-private set-current
: known! ( cinfo -- ) dup counted swap info-name ks ks-known nmap! ;
: step-noted ( cinfo -- )
  1 1 ks ks-steps-of memo-once ?room  ks ks-unit @ 1+ swap 0 ks ks-steps-of memo! ?room ;
\ A constant of the last unit accepted. (Its slot is noted for the copies; in one, the
\ notes stay the library's, though the file check the same object again.)
: made-known! ( cinfo -- ) dup known!  ks ks-first @ if drop else step-noted then ;
: unit-known! ( -- ) [: ( val -- ) val-name kenv-find if made-known! then ;] unit-each ;
: any-known? ( -- flag )
  false [: ( flag val -- flag' ) val-name ks-library-of 0<> or ;] unit-each ;
: known-same? ( val -- flag )
  val-name dup ks-library-of dup 0= if nip exit then
  swap kenv-find if one-constant? else drop false then ;
: all-same? ( -- flag )
  true [: ( flag val -- flag' ) known-same? and ;] unit-each ;
1 cells context-record: others-met
lf-bridge set-current
: ks-others-met# ( -- n ) others-met @ ;
: ks-other-met ( -- ) 1 others-met +! ;
lf-bridge-private set-current
: other-known ( -- outcome )
  ks-other-met
  s" LeanForth has checked another constant of that name, of another environment that "
  msg-new s" the file's code used" msg+ outcome-unsupported tuck cl-refuse ;
\ The emit hook of a pass that only asks what is needed: nothing is written.
: unit-passed ( i*x n xt -- outcome ) unit! outcome-ok ;
\ (All that the unit uses was met before it, and is what the library slots have.)
: unit-step ( -- outcome )
  any-known? if all-same? if outcome-ok else other-known then exit then
  new-unit dup ok? if unit-known! then ;
: library-step ( i*x n xt -- outcome )
  unit! unit-step  ks ks-after @ ?execute ;
\ The base's constants: of those held, the ones written (base-body can have met a Quot
\ that it does not use).
: written-known! ( cinfo -- ) dup cl-written? if made-known! else drop then ;
: base-known! ( -- )
  0 ks ks-unit !
  ks ks-held @ ['] written-known! array-each ;

\ The recursors of an inductive block (IndPredBelow.lean:227): T.rec for each of its
\ types, First.rec_1 to rec_n for its n nested ones.
: block-rec+ ( list name -- list' ) s" rec" name-dot swap list-cons ;
: nested-recs+ ( list first n -- list' )
  0 ?do tuck s" rec_" msg-new i 1+ msg-u+ name-child swap list-cons swap
  loop drop ;
: nested ( val -- first n )
  dup ind-all hd swap ind-nested# dup scalar? if unbox else drop 0 then ;
\ (No block is without a type: `nested` takes the first.)
: block-types ( val -- list | 0 )
  ind-all listed dup scalar? if drop s" list of a block's types" bad-shape 0 then ;
: block-recs ( name -- list | 0 )
  kenv-find 0= if 0 exit then dup cinfo-kind info-induct <> if drop 0 exit then
  cinfo-val dup block-types ?dup 0= if drop 0 exit then
  0 box swap ['] block-rec+ list-each swap nested nested-recs+ ;

\ ---- The base, and the session over it.
: base-line ( c-addr u -- outcome ) ks ks-base stage-line ;
\ def 0 : Type := Prop, for an Environment without the quotient: its name is a number,
\ which no Lean file can write.
texts-begin
texts+ {"in":1,"num":{"i":0,"pre":0}}
texts+ {"ie":0,"sort":0} {"il":1,"succ":0} {"ie":1,"sort":1}
texts+ {"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":1,"value":0}}
texts-end constant own-base
: own-lines ( -- outcome )
  outcome-ok 5 0 do i own-base texts-at base-line outcome-and loop ;
\ The quotient's constants and Eq, or that definition.
: base-body ( name -- outcome )
  dup kenv-find dup if nip ks ks-no-quot @ 0= and then
  if cl-dump cl-outcome else drop own-lines then ;
: base-lines ( -- outcome )
  ['] base-line bx-start s" Quot" dotted dup base-body swap dec bx-end outcome-and ;
: base-staged ( -- outcome )
  base-log2 ks ks-base stage-init dup ok? 0= if exit then drop
  true ks ks-base stage-any-version!  ['] base-lines ks ks-base stage-produce
  dup ok? if drop ks ks-base stage-seal then ;
\ Every slot of the base accepted, as the Environment has it: the run is ok with a
\ rejected one in it, and the kernel takes a quotient record of another type with a
\ warning only (it then goes by Lean's own type).
: slot-accepted? ( d -- flag ) lf-env-warnings ok? swap 0= and ;
: slots-accepted? ( -- flag ) lf-input-count ['] slot-accepted? all? ;
: base-accepted ( -- outcome )
  lf-env-view ok? slots-accepted? and lf-env-clear
  if outcome-ok else outcome-rejected then ;
\ An import that is assumed: the kernel's steps that ask nothing of another constant. For
\ one constant also an axiom's mark, without which the publisher takes none; for a block
\ each type's shape, as its own record has it. The slot is marked first, by the one word
\ that takes it unjudged. (lf-check-over changes nothing here today: these steps make no
\ term or number that a memory limit counts. It stays, as every check ends so, and a step
\ added later could make one.)
: marked-if-axiom ( -- outcome )
  lf-check-decl lf-idecl-kind @ lf-kind-axiom =
  if ['] lf-check-own-axiom lf-check-matched else outcome-ok then ;
: one-audited ( -- outcome )
  lf-check-audit ['] lf-env-own-name ok-and ['] lf-env-own-params ok-and
  ['] marked-if-axiom ok-and ;
: recorded-shape ( k -- outcome )
  dup lf-ind-type-at lf-idecl-data
  dup lf-ity-indices lf-more-field swap lf-ity-rec-bit lf-blk-flag lf-shape
  swap lf-env-shape! ;
: block-audited ( -- outcome )
  lf-check-left @ lf-blk-begin ['] lf-ind-audit ok-and
  dup ok? if lf-ind-in-types@ 0 ?do i recorded-shape outcome-and loop then ;
\ A group of unsafe or partial definitions is one step of all its members, as it is when
\ it is checked (kernel/check-mutual.fs): each audited, and all of them marked with it.
: member-audited ( k -- outcome ) lf-mut-member one-audited ;
: group-audited ( -- outcome )
  lf-mut-sound? 0= if lf-mut-unsound exit then
  lf-mut# lf-env-span!
  outcome-ok lf-mut# 0 do i member-audited outcome-and loop ;
: slot-audited ( -- outcome )
  lf-check-decl lf-ind-member? if block-audited exit then
  lf-check-decl lf-idecl-group if group-audited else one-audited then ;
: judge-assumed ( -- )
  lf-env-limit assumed!  lf-check-begin ['] slot-audited ok-and
  lf-check-over lf-env-finish lf-meter-stop ;
\ Whether the library's constant of that name is another one than cinfo.
: another's? ( cinfo name -- flag )
  ks-library-of dup if one-constant? 0= else 2drop false then ;
\ An import of another Environment, one that the file's code made: the kernel finds every
\ library slot; Lean's finds none that the call's Environment lacks, and of a name both
\ have the call's own. So of each check and question over assumed imports what the kernel
\ looked up is gone through. (Without an Environment, ks-enter's 0, there is none that
\ could lack it.)
: stray? ( d -- flag )
  dup ks-library? 0= if drop false exit then
  lf-input-name lean-name {: n :}
  n kenv-finds dup if n another's? else drop true then  n dec ;
: look-slot+1 ( k -- n ) lf-look-at cell+ @ lf-look-slot+1 ;   \ (0: no slot has the name)
: stray-look? ( k -- flag ) look-slot+1 dup if 1- stray? then ;
: strays-noted ( -- )
  ks-assumes? ks ks-kenv @ 0<> and 0= if exit then
  0 lf-cand-looked@ ['] stray-look? find-index if look-slot+1 ks ks-stray ! then ;
\ The word that judges every slot of the session: an import's that is assumed; a
\ question's own, once, and the slot is then rejected whatever that found; else the
\ kernel's check. The one place that says so.
: judge-slot ( -- )
  ks ks-assuming @ if judge-assumed exit then
  ks ks-question @ ?dup 0= if lf-check-declaration strays-noted exit then
  0 ks ks-question !  execute strays-noted lf-meter-stop outcome-rejected lf-env-finish ;
: session-check ( -- ) ['] judge-slot step-check step-in ;
: base-checked ( -- outcome )
  default-fuel 64 lf-check-input nip  dup ok? if drop base-accepted then
  dup ok? if drop base-known! ['] session-check kss-ready then ;
\ A name that the Environment lacks, for a session that takes its imports as Lean does: a
\ line may name only what has a slot, so it gets one, `axiom name : Prop`, that is refused
\ unread, as a question's own is. No set has it, and the kernel does not know the name.
\ (One that the session has as an import of another Environment has a slot: strays-noted.)
: stand-in ( name -- cinfo )
  counted 0 box prop-type cval-new axiom-new dup kind-axiom cinfo-new swap dec ;
: with-question ( i*x xt q -- j*x )   \ xt run with q as the next slot's question
  ks ks-question !  catch  0 ks ks-question !  throw ;
: bare-line ( -- outcome ) ['] unit-lines ['] library-set stepped nip nip ;
: bare-stepped ( cinfo -- outcome )
  1 ['] bx-cinfo unit!  lf-diag-clear  ['] bare-line ['] noop with-question ;
: bare-new ( name -- )
  dup stand-in dup bare-stepped {: n c outcome :}
  outcome outcome-rejected = if c n ks ks-bare nmap! exit then
  c dec  outcome with-reason refused ;
: has-slot? ( name -- flag ) dup ks-library-of 0<>  swap ks ks-bare nmap-has?  or ;
: unseen? ( name -- flag )
  ks-assumes? 0= if drop false exit then
  dup kenv-finds if drop false exit then
  dup has-slot? if drop else bare-new then true ;
: mine-hook ( -- a-addr ) ks-over over-mine ;
: closure-begun ( emit -- )
  {: emit :}  ['] kenv-find ['] block-recs emit cl-start  ['] unseen? cl-bare!
  mine-hook @ ?dup if cl-mine! then  ks-over over-stated @ ?dup if cl-stated! then ;
: opened-once ( -- outcome )
  ['] cl-at-once closure-begun
  base-staged dup ok? if drop ks ks-base kss-open then
  dup ok? if drop base-checked then  ['] library-step cl-emit! ;
\ The names met, with their constants, and those that stay names.
: names-none ( -- )
  mk-empty-array ks ks-held !
  1 1 ks ks-known memo-init ?room  1 1 ks ks-bare memo-init ?room ;
: names-left ( -- ) ks ks-known /memo erase  ks ks-bare /memo erase  0 ks ks-held ! ;
: names-freed ( -- ) ks ks-known nmap-free  ks ks-bare nmap-free  ks ks-held held-go ;
lf-bridge set-current
: ks-close ( -- )
  kss-open? if lf-env-current if lf-env-free drop then then  kss-close cl-free
  names-freed  ks ks-asked-for held-go  ks ks-before nmap-free  ks ks-base stage-free
  ks ks-set memo-free  ks ks-owners slab-free  ks ks-picked slab-free
  ks ks-steps-of memo-free  ks ks-taken slab-free  ks /ks erase ;
' ks-close context-teardown
: ks-left ( -- ) names-left  ks ks-before /memo erase ;
lf-bridge-private set-current
: ks-made ( -- )
  names-none  0 ks ks-owners cells-zeroed  0 ks ks-picked cells-zeroed ;
lf-bridge set-current
: ks-own-names! ( names -- ) cl-own-names! ;
: ks-relaxed? ( -- flag ) ks ks-relaxed @ ;
: ks-unjudged ( -- ) false ks ks-relaxed ! ;
: ks-leave ( -- ) 0 ks ks-kenv ! 0 box ks-own-names! ;
lf-bridge-private set-current
\ The session opened on kenv, with ks-no-quot as given.
: opened-on ( kenv outcome -- outcome' )
  lf-diag-clear ks-close ks-made ks ks-no-quot ! ks ks-kenv ! opened-once ;
\ A base the kernel does not accept (an import's false Eq or quotient) is not used: the
\ small one is, and a declaration that reaches such a constant is refused by its name.
: wrong-base? ( outcome -- flag )
  dup ok? over outcome-exhausted = or swap outcome-full = or 0= ;
: opened ( kenv -- outcome )
  dup 0 opened-on dup wrong-base? if opened-on else nip then ;
lf-bridge set-current
\ (A constant of the base that find refused is no refusal of the declaration's.)
: ks-enter ( kenv -- outcome )
  kss-open? if ks ks-kenv ! ks-broken? 0= flag>outcome exit then
  ['] opened during-imported dup ok? 0= if ks-close exit then cl-again ;

\ ---- A session that goes on in a copy of the process that made it (ADR 0025, B-e).
\ What belongs to that one's closure is left behind, not let go: the copy ends soon.
: closure-left ( -- )
  ks ks-known ks ks-before /memo move  names-left  names-none ;
: ks-go-on ( -- )
  closure-left  0 ks ks-asked-for !  false ks ks-asked-more !
  0 ks ks-taken cells-zeroed
  0 ks ks-library-set !  0 ks ks-user-set !  0 ks ks-after !  0 ks ks-ahead !
  lf-input-count ks ks-first ! ;
: ks-after! ( xt | 0 -- ) ks ks-after ! ;
: ks-ahead! ( xt | 0 -- ) ks ks-ahead ! ;
: ks-closure ( write? had -- )
  swap if ['] library-step else ['] unit-passed then closure-begun cl-had! ;
: ks-step-before ( name -- cinfo first true | false )
  ks ks-before nmap@ 0= if false exit then
  dup 0 ks ks-steps-of memo@ if 1- true else drop false then ;
: ks-before# ( -- n )   \ of those that may be used here
  ks ks-first @ ?dup if drop kss-base# ks ks-taken slab-count + else 0 then ;
: ks-before? ( d -- flag ) ks ks-first @ < ;
: ks-take ( d -- ) ks ks-taken slab-push ?room ;
: ks-taken! ( cinfo -- ) known! ;
: ks-set-ready ( -- outcome ) ['] library-set step-set step-in nip ;
\ (The checks of what the file imports are no work of Lean's: they leave its heartbeats as
\ they were, whether a constant was checked for this declaration or before.)
lf-bridge-private set-current
: unmetered ( i*x xt -- j*x )
  heartbeats@ [: drop during-imported ;] ['] heartbeats! finally ;
lf-bridge set-current
: ks-need-for ( e marked? -- ) cl-asking! ['] cl-deps unmetered ;
: ks-need ( e -- ) false ks-need-for ;
: ks-need-eq ( -- ) cl cl-eq @ counted 0 box expr-mk-const dup ks-need dec ;
: ks-need-names ( names -- ) true cl-asking! ['] cl-names unmetered ;
: ks-dump-for ( name marked? -- ) cl-asking! ['] cl-dump during-imported ;
: ks-dump ( name -- ) false ks-dump-for ;

\ ---- A user's declaration.
lf-bridge-private set-current
\ A Lean Name and a name of the session's tier equal, part by part: Lean's tags (anonymous
\ 0, str 1, num 2) are the tier's.
: step-tier ( -- tier ) kss-session-stage stage-tier ;
: part= ( n id -- flag )
  2dup step-tier name-tag@ swap obj-tag <> if 2drop false exit then
  swap name-last swap over scalar? if step-tier name-number@ swap unbox = exit then
  step-tier name-text@ rot string-text compare 0= ;
: same-name? ( n id -- flag )
  over scalar? if nip 0= exit then dup 0= if 2drop false exit then
  2dup part= 0= if 2drop false exit then
  swap name-pre swap step-tier name-prefix@ recurse ;
\ The k-th of the declaration's n names, the last of the session's stage, is its k-th
\ ConstantInfo's.
: cinfos# ( -- n ) ks ks-cinfos @ array-size ;
: own@ ( k -- cinfo ) ks ks-cinfos @ swap array-uget-borrowed ;
\ The name the session's stage has for its k-th.
: own-staged ( k -- id )
  kss-session-stage stage-decls cinfos# - + kss-session-stage staged-name@ ;
: own-name? ( k -- flag ) dup own@ info-name swap own-staged same-name? ;
\ The group mark of one of them of a simple kind (export.fs asks for no other), and the
\ lines they are written as.
: ks-mark ( cinfo -- mark )
  ks ks-mutual @ if cinfos# 1- own@ = member-mark exit then
  simple-mark ;
: lines# ( -- n ) ks ks-mutual @ if cinfos# else 1 then ;
: cinfo-lines ( -- outcome )
  ['] ks-mark bx-marks! ks ks-cinfos @ bx-cinfos bx-end ;
: step-lines ( -- outcome )
  ks ks-lines @ ?dup if true kss-session-stage stage-any-version! execute exit then
  step-start cinfo-lines ;
: records ( -- n ) ks ks-lines @ if ks ks-records @ else bx-records then ;
: own-slots? ( n -- flag ) cinfos# = dup if drop cinfos# ['] own-name? all? then ;
\ The slots all accepted, or all relaxed: only then may the step's outcome say so, and
\ only when it wrote the declaration's lines and has its slots, by their names.
: passed? ( first n outcome -- flag )
  dup ok? if drop 2drop true exit then
  relaxed-run? dup ks ks-relaxed ! ;
: as-written? ( n -- flag ) own-slots? records lines# = and ;
: own-budget ( fuel -- ) ks ks-late @ if late-fuel min then lf-check-budget ;
: budget@ ( -- n ) lf-check-state lf-chk-budget @ ;
lf-bridge set-current
: ks-strayed ( -- name | 0 )
  ks ks-stray @ ?dup if 1- lf-input-name lean-name else 0 then ;
lf-bridge-private set-current
: late-noted ( outcome -- )
  outcome-exhausted =  budget@ late-fuel > and  ks-assumed# 0<> and
  if true ks ks-late ! then ;
lf-bridge set-current
: ks-ended ( outcome -- outcome' )
  dup late-noted  ks ks-stray @ if drop outcome-unsupported then ;
lf-bridge-private set-current
: own-verdict ( first n outcome -- outcome' )
  {: first n outcome :} n if first else -1 then ks ks-last !
  first n outcome passed? 0= if outcome exit then
  n as-written? if outcome exit then ks-unjudged outcome-invalid ;
: user-set ( -- set outcome ) ['] visible? ks ks-user-set picked-set ;
: run-in ( cinfos fuel mutual? set-xt -- outcome )
  {: made :}  ks ks-mutual ! own-budget ks ks-cinfos ! -1 ks ks-last ! ks-unjudged
  0 ks ks-stray !  lf-diag-clear
  ['] step-lines made stepped ks-ended own-verdict ;
: run-over ( cinfos fuel mutual? -- outcome ) ['] user-set run-in ;
: run ( cinfos fuel mutual? -- outcome ) 0 ks ks-lines ! run-over ;
lf-bridge set-current
: ks-run ( cinfos fuel -- outcome ) false run ;
: ks-lines-to ( cinfos mutual? sink -- outcome )
  bx-start ks ks-mutual ! ks ks-cinfos ! cinfo-lines ;
: ks-run-lines ( cinfos fuel mutual? lines records -- outcome )
  ks ks-records ! ks ks-lines ! run-over ;
: ks-run-mutual ( cinfos fuel -- outcome ) true run ;
: ks-slot ( -- d ) ks ks-last @ ;
: ks-large? ( -- flag ) lf-ind-state lf-ind-large @ 0<> ;
: ks-warned? ( -- flag ) ks-slot cinfos# unwarned? 0= ;
: ks-run-apart ( cinfos fuel -- outcome )
  0 ks ks-lines !  false ['] library-set run-in ;
lf-bridge-private set-current
\ The quotient's constants, a step each (ADR 0037 Q1, Q2): the first over the visible
\ slots, each later one over that set and the ones before it. One that the kernel accepts
\ with a warning is not Lean's, and none may end relaxed, though the kernel checks a
\ quotient's constant in the safe mode alone. Each slot follows the one before it.
: grown-set ( -- set outcome ) ks ks-user-set @ outcome-ok ;
: quot-set ( -- set outcome ) ks ks-quot-slot @ 0< if user-set else grown-set then ;
: not-quot ( -- outcome ) ks-unjudged outcome-invalid ;
: quot-stood ( outcome -- outcome' ) ks-relaxed? if drop not-quot then ;
: quot-taken ( outcome next -- outcome' )   \ next: the slot it must have, -1 any
  over ok? 0= if drop quot-stood exit then nip
  dup 0< swap ks-slot = or  ks-warned? 0= and 0= if not-quot exit then
  ks-slot 1 ks ks-user-set set-grown ;
: quot-begun ( k -- )
  if ks-slot 1+ else -1 then ks ks-quot-slot !  0 ks ks-lines ! ;
: quot-run-in ( fuel one -- outcome )
  swap false ['] quot-set run-in  ks ks-quot-slot @ quot-taken ;
: quot-step ( fuel cinfos k -- outcome )
  dup quot-begun  array-uget-borrowed counted array-of-one
  ['] quot-run-in ['] dec finally ;
lf-bridge set-current
: quot-steps ( fuel cinfos -- outcome )   \ up to the first that is refused
  4 0 do 2dup i quot-step dup ok? 0= if nip nip unloop exit then drop loop
  2drop outcome-ok ;
: ks-run-quot ( cinfos fuel -- outcome )
  over quot-steps swap ks ks-cinfos !
  dup ok? if ks-slot 3 - ks ks-last ! then ;
lf-bridge-private set-current
: clash-of ( cinfo -- name | 0 ) info-name dup ks-library-of 0= if drop 0 then ;
: slot-clash ( d -- name | 0 )
  dup ks-library? if drop 0 exit then
  dup visible? if ks-owner clash-of else drop 0 then ;
lf-bridge set-current
: ks-clash ( -- name | 0 )
  ks ks-kenv @ 0= if 0 exit then
  ks ks-cinfos @ ['] clash-of array-first ?dup if exit then
  0 [: ( name|0 d -- name|0 ) over if drop else nip slot-clash then ;] later-each ;

\ ---- A question (bridge/ask.fs).
lf-bridge-private set-current
: question-lines ( -- outcome ) step-start ks ks-asked @ bx-cinfo bx-end ;
: question-step ( -- )
  ['] question-lines ['] user-set stepped drop 2drop ;
: mine! ( xt | 0 -- ) dup mine-hook ! ?dup 0= if ['] listed-own? then cl-mine! ;
\ (Another word than closure.fs's none-pass.)
: nobody's ( name -- false ) none-pass ;
lf-bridge set-current
: ks-busy? ( -- flag ) ks ks-kenv @ 0<> context-in-job? or ;
: ks-own-base? ( -- flag ) kss-open? if kss-base# 1 = else false then ;
: ks-ask ( cinfo fuel xt -- )
  {: q :}  own-budget  ks ks-asked !  0 ks ks-stray !  lf-diag-clear
  ['] question-step q with-question ;
: ks-apart ( i*x kenv|0 xt -- j*x )
  mine-hook @ {: before :}  swap apart apart-file !  true apart apart-on !
  ['] nobody's mine!  catch  before mine!  apart /apart erase  throw ;

\ ---- The insert: Lean's own map holds the ConstantInfos checked.
lf-bridge-private set-current
: inserted! ( cinfo d -- )
  over hold-cinfo over cl-hold over swap owner!
  1 0 ks ks-set memo-once ?room 0 ks ks-set memo-claim ?room drop ;
lf-bridge set-current
: ks-keep ( -- )
  cinfos# 0 ?do i own@ ks-slot i + inserted! loop ;
: ks-puts ( kenv i n -- kenv' ) bounds ?do i own@ counted environment-add loop ;
: ks-insert ( kenv -- kenv' ) ks-keep  0 cinfos# ks-puts ;
: ks-deps ( i*x d xt -- j*x )
  swap lf-env lf-env-slot {: xt s :}
  s lf-slot-count @ 0 ?do i s lf-dep-at xt execute loop ;
\ xt ( i*x d -- j*x ) on each slot of the declaration or block whose first slot is first.
: ks-block-each ( i*x first xt -- j*x )
  {: first xt :} lf-input-count first ?do
    i lf-env-first-of first <> if leave then i xt execute loop ;
\ (A string literal's Char.ofNat is looked up, and named by nothing.)
: ks-looked ( i*x d xt -- j*x )
  swap lf-env lf-env-slot {: xt s :}
  s lf-slot-looked @ 0 ?do
    i s lf-slot-look nip lf-look-slot+1 ?dup if 1- xt execute then loop ;
: user-given ( i*x xt d -- j*x xt )
  {: xt d :}  d ks-library? 0= if d ks-owner ?dup if d swap xt execute then then  xt ;
: ks-each ( xt -- ) ['] user-given later-each drop ;
bridge-close
base !
