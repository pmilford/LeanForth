\ The session of the kernel bridge's add path (docs/development/BRIDGE.md,
\ "Adding declarations"): the ConstantInfos LeanForth's kernel accepted in
\ this process and inserted into Lean's maps, the visible-set rule, one
\ kernel run over the visible ones and a declaration, its verdict, and the
\ insert. On the trust boundary: only what the kernel accepted, read from
\ every slot of the run, is inserted, and only the very objects written.
\ LeanForth-specific: it drives cli/check-run.fs's run.
\
\ The visible-set rule. An earlier ConstantInfo is visible to a call on a
\ Kernel.Environment kenv only when Lean's own map finds that very object
\ in kenv under its name (lean_environment_find gives the pointer the
\ session inserted): so a declaration Lean backtracked over, or one a
\ later declaration of the same name replaced, is not; and a constant of
\ kenv the session never inserted (one Lean loaded from an .olean, or
\ added without the kernel) is not checked by LeanForth and refuses the
\ call (add-decl.fs).
\
\ Words (lf-bridge):
\   ks-inserted? ( cinfo -- flag )  the session inserted this very object
\   ks-finds? ( kenv cinfo -- flag )  kenv finds that object under its name
\   ks-visible ( kenv -- array )    the visible ConstantInfos, a new Lean
\       Array in insertion order, each counted once more (kenv borrowed)
\   ks-run ( array n fuel -- outcome )  the kernel's run over the
\       ConstantInfos of array (borrowed), the last n of them the new
\       declaration's own, each check given fuel: the export written
\       (bridge/export.fs), staged, sealed, fed and checked
\       (cli/check-run.fs's ck-produce and ck-check). Ok only when the run
\       is ok, it checked one declaration for each ConstantInfo, every slot
\       is accepted and names its ConstantInfo (the staged name is the Lean
\       name's); else the first failure: the stage's, the feed's or the
\       run's outcome, or the outcome of the first slot not accepted
\       (invalid when that reads ok), never ok. ks-slot ( -- d ), ks-code
\       ( -- code ) and ks-numbers ( -- n1 n2 ) then give that slot and its
\       diagnostic (core/diagnostics.fs), -1 and 0 for none, and ks-own?
\       ( -- flag ) whether it is one of the declaration's own. After an ok
\       run ks-warned? ( -- flag ) tells whether the kernel set a warning on
\       one of its own slots, and ks-large? ( -- flag ) whether the last
\       inductive block's recursors eliminate into every universe
\       (kernel/inductive-block.fs, lf-ind-large). The run is released
\       before ks-run returns, also after a THROW, which passes on.
\   ks-insert ( kenv cinfo -- kenv' )  cinfo added to kenv (consumed) by
\       Lean's own lean_environment_add, and kept: called only after ks-run
\       ok on an array holding this very object.
\
\ Example (the seeds of Lean loaded and bound):
\   kenv ks-visible  cinfo counted array-push  dup 1 100000000 ks-run swap dec
\   ok? if kenv cinfo ks-insert then
\
\ State: one context record, ks (the inserted ConstantInfos, a Lean Array,
\ and a pointer memo of them, freed with the context; the run's inputs and
\ its first failure), so that each context keeps its own session. The
\ kernel's run is not per context: ks-run drives check-run.fs's module-level
\ records (ck-state, ck-stage, ck-feeding-record, ck-worker-feed, ck-snap,
\ ck-out, ck-import and ck-line), which every add writes. So adds run one at
\ a time in the process: Lean's elaborator calls the kernel from the task
\ that runs the command, and no Lean code that could run a task is called
\ while an add runs. Those records move into a context record before tasks
\ or workers add declarations (a plan row).

base @ decimal
require ../lib/memo.fs
require ./replace.fs
require ../cli/check-run.fs
require ./export.fs

bridge-open
import: environment-find Lean.Kernel.Environment.find?
import: environment-add _private.Lean.Environment.0.Lean.Kernel.Environment.add
lf-bridge-private set-current
begin-structure /ks
  field: ks-array           \ the ConstantInfos inserted, a Lean Array (0 before any)
  /memo +field ks-set       \ their addresses
  field: ks-cinfos          \ the run's ConstantInfos (borrowed while it runs)
  field: ks-own#            \ how many of them, the last, are the declaration's own
  field: ks-bad-slot        \ the last run's first slot not accepted, or -1
  field: ks-bad-code        \ its diagnostic code
  2 cells +field ks-bad-numbers  \ and that diagnostic's two numbers
  field: ks-bad-own         \ true: that slot is the declaration's own
  field: ks-warnings        \ the own slots' warning bits
  field: ks-large           \ the last block's lf-ind-large
end-structure
/ks context-record: ks
: ks-free ( -- ) ks ks-array held-go ks ks-set memo-free ;
' ks-free context-teardown
: inserted ( -- array ) ks ks-array @ ?dup 0= if mk-empty-array dup ks ks-array ! then ;
\ A ConstantInfo's name, by its Val (every kind's first field).
: cinfo-name ( cinfo -- n ) 0 ctor-get val-name ;
lf-bridge set-current
: ks-inserted? ( cinfo -- flag ) 0 ks ks-set memo-at 0<> ;
: ks-finds? ( kenv cinfo -- flag )
  tuck cinfo-name swap dup inc swap dup inc environment-find option-held = ;
lf-bridge-private set-current
: visible+ ( kenv array cinfo -- kenv array' ) {: cinfo :}
  over cinfo ks-finds? if cinfo dup inc array-push then ;
lf-bridge set-current
: ks-visible ( kenv -- array ) mk-empty-array inserted ['] visible+ array-each nip ;

\ ---- The run: written, staged, sealed and fed, then checked.
lf-bridge-private set-current
: ks-produce ( -- outcome ) ks ks-cinfos @ ['] ck-stage-line bx-export ;
\ The first of the declaration's own slots.
: own-slot ( -- d ) lf-input-count ks ks-own# @ - ;
\ Slot d, not accepted, as the run's failure: its outcome, invalid when that reads ok.
: ks-bad! ( d -- outcome )
  dup ks ks-bad-slot ! dup ck-kept dup kept-code @ ks ks-bad-code !
  dup kept-first @ swap kept-second @ ks ks-bad-numbers 2!
  dup own-slot < 0= ks ks-bad-own ! lf-env-outcome outcome-invalid outcome-and ;
\ Every slot accepted: ok, or the first one's failure.
: slots-accepted ( -- outcome )
  lf-input-count 0 ?do i lf-env-accepted nip ok? 0= if i ks-bad! unloop exit then loop
  outcome-ok ;
\ A Lean Name and a name of the stage's tier (sealed: read, not sought) equal,
\ part by part: Lean's tags (anonymous 0, str 1, num 2) are the tier's.
: part= ( n id -- flag )
  2dup ck-tier name-tag@ swap obj-tag <> if 2drop false exit then
  swap name-last swap over scalar? if ck-tier name-number@ swap unbox = exit then
  ck-tier name-text@ rot string-text compare 0= ;
: same-name? ( n id -- flag )
  over scalar? if nip 0= exit then dup 0= if 2drop false exit then
  2dup part= 0= if 2drop false exit then swap name-pre swap ck-tier name-prefix@ recurse ;
\ Each slot holds its ConstantInfo's name.
: slot-named ( flag d cinfo -- flag' d' )
  {: flag d cinfo :} cinfo cinfo-name d lf-input-name same-name? flag and  d 1+ ;
: named? ( -- flag ) true 0 ks ks-cinfos @ ['] slot-named array-each drop ;
\ The run checked what was written: as many slots as ConstantInfos.
: slots? ( -- flag ) lf-input-count ks ks-cinfos @ array-size = ;
\ What the kernel's check left beside its verdict: the own slots' warnings, and the last
\ block's elimination flag.
: facts! ( -- )
  0 lf-input-count own-slot ?do i lf-env-warnings drop or loop ks ks-warnings !
  lf-ind-state lf-ind-large @ ks ks-large ! ;
: verdict ( -- outcome )
  ck-outcome dup ok? 0= if exit then drop
  ck-verdicts? slots? and 0= if outcome-invalid exit then
  slots-accepted dup ok? 0= if exit then drop facts! named? flag>outcome ;
: run ( fuel -- outcome )
  -1 ks ks-bad-slot ! 0 ks ks-bad-code ! 0 0 ks ks-bad-numbers 2! false ks ks-bad-own !
  ck-start true ck-any-version! ['] ks-produce ck-produce
  dup ok? if drop ck-check verdict then ;
lf-bridge set-current
: ks-run ( array n fuel -- outcome )
  >r ks ks-own# ! ks ks-cinfos ! r> ['] run catch ck-release throw ;
: ks-slot ( -- d ) ks ks-bad-slot @ ;
: ks-code ( -- code ) ks ks-bad-code @ ;
: ks-numbers ( -- n1 n2 ) ks ks-bad-numbers 2@ ;
: ks-own? ( -- flag ) ks ks-bad-own @ ;
: ks-warned? ( -- flag ) ks ks-warnings @ 0<> ;
: ks-large? ( -- flag ) ks ks-large @ 0<> ;

\ ---- The insert: Lean's own map holds the very ConstantInfo checked.
lf-bridge-private set-current
: kept! ( cinfo -- )
  1 0 ks ks-set memo-once ?room dup 0 ks ks-set memo-claim ?room drop
  inserted swap array-push ks ks-array ! ;
lf-bridge set-current
: ks-insert ( kenv cinfo -- kenv' ) counted dup inc dup kept! environment-add ;
bridge-close
base !
