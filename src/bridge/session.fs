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
\   ks-run ( array decl fuel -- outcome )  the kernel's run over the
\       ConstantInfos of array, then decl (both borrowed), each check given
\       fuel: the export written (bridge/export.fs), staged, sealed, fed and
\       checked (cli/check-run.fs's ck-produce and ck-check). Ok only when
\       the run is ok, it checked exactly the declarations written, every
\       slot is accepted and decl's slot names decl's declaration (its
\       staged name is the Lean name's); else the first failure: the
\       stage's, the feed's or the run's outcome, or the outcome of the
\       first slot not accepted (invalid when that reads ok), never ok.
\       ks-slot ( -- d ) and ks-code ( -- code ) then give that slot and its
\       diagnostic code (core/diagnostics.fs), -1 and 0 for none, and
\       ks-own? ( -- flag ) whether it is decl's own (the last). The run is
\       released before ks-run returns, also after a THROW, which passes on.
\   ks-insert ( kenv val kind -- kenv' )  the ConstantInfo of val (decl.fs's
\       cinfo-new: the Val itself inside it) added to kenv (consumed) by
\       Lean's own lean_environment_add, and kept: called only after ks-run
\       ok on a declaration holding val.
\
\ Example (the seeds of Lean loaded and bound):
\   kenv ks-visible  dup decl 100000000 ks-run swap dec
\   ok? if kenv val kind ks-insert then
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
  field: ks-decl            \ the run's declaration (borrowed while it runs)
  field: ks-bad-slot        \ the last run's first slot not accepted, or -1
  field: ks-bad-code        \ its diagnostic code
  field: ks-bad-own         \ true: that slot is the declaration's own
end-structure
/ks context-record: ks
: ks-free ( -- ) ks ks-array @ ?dup if dec then 0 ks ks-array ! ks ks-set memo-free ;
' ks-free context-teardown
: inserted ( -- array ) ks ks-array @ ?dup 0= if mk-empty-array dup ks ks-array ! then ;
\ The object an Option holds, or 0 (the Option let go).
\ A ConstantInfo's name, by its Val (every kind's first field).
: cinfo-name ( cinfo -- n ) 0 ctor-get val-name ;
lf-bridge set-current
: ks-inserted? ( cinfo -- flag ) 0 ks ks-set memo-at 0<> ;
: ks-finds? ( kenv cinfo -- flag )
  tuck cinfo-name swap dup inc swap dup inc environment-find option-held = ;
lf-bridge-private set-current
: visible+ ( array cinfo kenv -- array' )
  over ks-finds? if dup inc array-push else drop then ;
lf-bridge set-current
: ks-visible ( kenv -- array ) {: kenv :}
  mk-empty-array inserted {: all :}
  all array-size 0 ?do all i array-uget-borrowed kenv visible+ loop ;

\ ---- The run: written, staged, sealed and fed, then checked.
lf-bridge-private set-current
: ks-produce ( -- outcome ) ks ks-cinfos @ ks ks-decl @ ['] ck-stage-line bx-export ;
\ Slot d, not accepted, as the run's failure: its outcome, invalid when that reads ok.
: ks-bad! ( d -- outcome )
  dup ks ks-bad-slot ! dup ck-kept kept-code @ ks ks-bad-code !
  dup lf-input-count 1- = ks ks-bad-own ! lf-env-outcome outcome-invalid outcome-and ;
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
\ The declaration's own slot, the last, holds its name (a simple kind's).
: own-name? ( -- flag )
  ks ks-decl @ decl-val val-name lf-input-count 1- ck-stage staged-name@ same-name? ;
\ The run checked what was written: as many slots as declaration lines.
: counted? ( -- flag )
  lf-input-count bx-records = ck-stage stage-decls bx-records = and ;
: verdict ( -- outcome )
  ck-outcome dup ok? 0= if exit then drop
  ck-verdicts? counted? and 0= if outcome-invalid exit then
  slots-accepted dup ok? 0= if exit then drop own-name? flag>outcome ;
: run ( fuel -- outcome )
  -1 ks ks-bad-slot ! 0 ks ks-bad-code ! false ks ks-bad-own !
  ck-start true ck-any-version! ['] ks-produce ck-produce
  dup ok? if drop ck-check verdict then ;
lf-bridge set-current
: ks-run ( array decl fuel -- outcome )
  >r ks ks-decl ! ks ks-cinfos ! r> ['] run catch ck-release throw ;
: ks-slot ( -- d ) ks ks-bad-slot @ ;
: ks-code ( -- code ) ks ks-bad-code @ ;
: ks-own? ( -- flag ) ks ks-bad-own @ ;

\ ---- The insert: Lean's own map holds the ConstantInfo of the Val checked.
lf-bridge-private set-current
: kept! ( cinfo -- )
  1 0 ks ks-set memo-once ?room dup 0 ks ks-set memo-claim ?room drop
  inserted swap array-push ks ks-array ! ;
lf-bridge set-current
: ks-insert ( kenv val kind -- kenv' ) cinfo-new dup inc dup kept! environment-add ;
bridge-close
base !
