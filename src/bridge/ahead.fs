\ The imports' checks on several processors (ADR 0031): while the closure of what a file
\ needs is walked (session.fs), this process writes each constant ahead, its slots left
\ open, and copies of it (lib/copies.fs) check them, a chunk of steps each, and send what
\ they found; this process publishes that, in slot order (kernel/env-told.fs). On the
\ trust boundary: a copy's word counts as this process's own check.
\
\ What makes it the same as the walk without copies:
\   - A slot written ahead is open until it is published here, and no check, set or later
\     step can use an open slot. They are published in slot order, so each check, wherever
\     it was made, saw below it what the walk without copies has there.
\   - Only a plain "accepted" is taken from a copy, for the very slot and candidate, and
\     from a message that is whole, in every part, before any of it is used. Everything
\     else is checked here: a step whose copy died, was over a limit or sent anything
\     else, and one whose look-ups have names of the copy's own.
\   - A step that a copy or this process did not accept, or by which the set of the
\     library's slots cannot grow, ends the writing ahead. What was written after
\     it is closed unread and forgotten, and the walk is made once more, from its
\     beginning, without copies. So every refusal is found, and told, as if there were
\     none.
\   - An unsafe or partial constant (ADR 0027) is not written ahead, nor one of the
\     quotient's: all before it is published, then it is checked here.
\
\ Only for a process that runs no code of a file, with one thread, in which no other copy
\ runs that must not hold a pipe of these: each copy begun meanwhile has to be one of the
\ same /copies.
\
\ Words (lf-bridge):
\   ahead-for ( n steps xt -- )  at most n copies at once from now on, none for n below 2;
\       a copy for every so many steps (ahead-steps is the usual number); xt ( -- ) runs
\       first in each: it closes what is this process's alone
\   ahead-over ( xt -- )  xt ( -- ) walks the closure (cl-dump and the like), and may be
\       run twice; when it is over every slot that it gave the session is final
\   ahead-told# ( -- n )  how many steps were published from what copies found, since
\       ahead-for; ahead-again# ( -- n ) how many walks were made once more
\
\ Example (bridge/recheck.fs):  4 ahead-steps ' noop ahead-for  ' library-needs ahead-over
\
\ State: one context record, ah. When ahead-over ends, also by a THROW of xt, which it
\ passes on, no copy runs, its tables are free, and what was written ahead but not
\ published is closed and forgotten; so it needs no teardown of its own.

base @ decimal
require ../lib/copies.fs
require ../lib/slab.fs
require ../lib/hash64.fs
require ../kernel/env-told.fs
require ./session.fs

bridge-open
lf-bridge-private set-current
16 constant look-steps       \ how often what copies sent is looked for, in steps
: helper-seconds ( -- n ) 600 ;   \ by the clock; a copy that takes longer is given up,
1 32 lshift constant helper-bytes  \ as is one that takes more memory of its own
begin-structure /ahead-step
  field: ahs-slots   field: ahs-first   \ (in this order: step-slots)
  field: ahs-owner           \ whose slots they are (session.fs's unit-owner)
end-structure
0 constant chunk-out   1 constant chunk-back
begin-structure /ahead-chunk
  field: ac-from   field: ac-to    \ its steps, by number
  field: ac-seed            \ of its candidates' prints: this process's word, never sent
  field: ac-state
  /slab +field ac-text      \ what its copy sent; empty when that was nothing whole
end-structure
begin-structure /ah
  field: ah-jobs
  field: ah-chunk           \ how many steps a copy has
  field: ah-shut
  field: ah-refused         \ true: a step was not accepted; nothing more is written
  field: ah-cut             \ the steps that are in chunks
  field: ah-published       \ the steps published, from the first on
  field: ah-read            \ the chunks published
  field: ah-told
  field: ah-again
  /slab +field ah-steps
  /slab +field ah-chunks
  /memo +field ah-known     \ the names known before a walk is made once more
  /copies +field ah-copies
end-structure
/ah context-record: ah
: ahead-step ( k -- step ) ah ah-steps slab-at ;
: ahead-chunk ( k -- chunk ) ah ah-chunks slab-at ;
: written# ( -- n ) ah ah-steps slab-count ;
: refused! ( -- ) true ah ah-refused ! ;
: ahead-refused? ( -- flag ) ah ah-refused @ ;
: step-slots ( step -- first n ) ahs-slots 2@ ;
: slot-taken? ( first k -- first flag ) over + lf-env lf-env-slot lf-slot-accepted? ;
: step-accepted? ( step -- flag )   \ every slot of it, without a warning
  step-slots 2dup ['] slot-taken? all? nip -rot unwarned? and ;
: library-set? ( -- set | 0 ) library-set ok? 0= if drop 0 then ;
\ The set of the library's slots with those of a step: only when the kernel admits it.
: set-grown? ( step -- flag )
  ks ks-library-set @ swap step-slots kss-set-grow swap ks ks-library-set ! ok? ;
: step-begins ( -- ) default-fuel lf-check-budget lf-whnf-asked-none ;
: step-checked ( step -- )
  step-begins library-set? swap step-slots kss-checks ;
: chunk-seed ( k -- seed ) lf-input-fingerprint lf-env-id mix-hash swap mix-hash ;

\ ---- In a copy: what is open below its chunk taken unread, as the check that takes every
\ import does, then its steps checked one by one. A step's part of the message: its first
\ slot, then what is said of it, and the candidate after step-told. After a step that is
\ not accepted all are step-refused. (A THROW is no message.)
0 constant step-yours     \ accepted, but its look-ups have names of the copy's own
1 constant step-told
2 constant step-refused
: cell-told ( x slab -- ) 1 cells over slab-claim ?room swap slab-at ! ;
: step-unread ( step -- )
  dup step-checked set-grown? flag>outcome ?room ;
: taken-unread ( from -- )
  true ks ks-assuming !
  ah ah-published @ ?do i ahead-step step-unread loop
  false ks ks-assuming ! ;
: candidate-told ( slab seed told? -- slab seed )
  if over step-told swap cell-told 2dup swap candidate-tell ?room
  else over step-yours swap cell-told then ;
\ What was said of the step just told, when nothing follows it: that it is refused.
: refused-told ( slab code-at -- )
  swap slab-at dup @ step-yours = if step-refused swap ! else drop then ;
: step-judged ( slab seed step -- accepted? )
  {: slab seed step :}  step-begins  step ahs-first @ slab cell-told
  slab slab-count  slab seed ['] candidate-told step ahs-first @ library-set? kss-telling
  nip nip  step step-accepted? and
  if drop step set-grown? else slab swap refused-told false then ;
: step-passed ( slab step -- ) ahs-first @ over cell-told step-refused swap cell-told ;
: chunk-judged ( slab seed chunk -- )
  true swap dup ac-to @ swap ac-from @ ?do   \ ( slab seed good? )
    if 2dup i ahead-step step-judged else over i ahead-step step-passed false then
  loop drop 2drop ;
: chunk-work ( k slab -- )
  0 ks-ahead! 0 ks-after!  over chunk-seed rot ahead-chunk
  dup ac-from @ taken-unread chunk-judged ;

\ ---- In this process: a message read whole, then its steps published.
\ How long the part for the step whose first slot is d is, 0 when none begins there.
: part-begins? ( c-addr u d -- flag )
  swap 2 cells < if 2drop false else swap @ = then ;
: told-part ( c-addr u -- u' | 0 ) 2 cells /string told-size dup if 2 cells + then ;
: part-size ( c-addr u d -- u' | 0 )
  >r 2dup r> part-begins? 0= if 2drop 0 exit then
  over cell+ @ dup step-told = if drop told-part exit then
  nip nip dup step-yours = swap step-refused = or 2 cells and ;
: text-whole? ( chunk -- flag )
  {: c :}  c ac-text slab-data  c ac-to @ c ac-from @ ?do
    2dup i ahead-step ahs-first @ part-size dup 0= if drop 2drop false unloop exit then
    /string loop nip 0= ;
: slot-open? ( d -- flag ) lf-env lf-env-slot lf-slot-open? ;
: from-copy? ( seed c-addr step -- flag )
  over cell+ @ step-told <> if drop 2drop false exit then
  ahs-first @ library-set? 2swap 2 cells + 2swap kss-told dup if 1 ah ah-told +! then ;
: checked-here? ( step -- flag )
  dup ahs-first @ slot-open? 0= if drop false exit then  dup step-checked step-accepted? ;
: step-settled ( accepted? step -- )
  tuck step-accepted? and if dup set-grown? else false then
  if dup step-slots rot ahs-owner @ owned  1 ah ah-published +! else drop refused! then ;
: told-refused? ( c-addr u -- flag )
  if cell+ @ step-refused = else drop false then ;
: step-published ( seed c-addr u step -- )   \ u 0: nothing came of it
  {: step :}  2dup told-refused? if 2drop drop refused! exit then
  if step from-copy? else 2drop false then
  dup 0= if drop step checked-here? then  step step-settled ;
: part-after ( c-addr u step -- c-addr' u' )
  over 0= if drop exit then ahs-first @ >r 2dup r> part-size /string ;
: ?whole ( chunk -- chunk ) dup text-whole? 0= if dup ac-text slab-clear then ;
: steps-published ( chunk -- )
  dup ac-text slab-data {: c a u :}
  c ac-to @ c ac-from @ ?do ahead-refused? ?leave
    c ac-seed @ a u i ahead-step step-published
    a u i ahead-step part-after to u to a loop ;
: chunk-published ( chunk -- )
  ?whole dup steps-published  ac-text slab-free  1 ah ah-read +! ;
: chunk-ready? ( -- flag )
  ah ah-read @ dup ah ah-chunks slab-count <
  if ahead-chunk ac-state @ chunk-back = ahead-refused? 0= and else drop false then ;
: ready-published ( -- )
  begin chunk-ready? while ah ah-read @ ahead-chunk chunk-published repeat ;
: copy-back ( copy -- )
  dup copy-item ahead-chunk {: c :}  chunk-back c ac-state !
  dup copy-message if c ac-text slab-append ?room then  copy-done ;
: back-looked ( -- )
  begin ah ah-copies copies-now ?dup while copy-back repeat ready-published ;
: one-waited ( -- ) ah ah-copies copies-next ?dup if copy-back then ready-published ;
: room-waited ( -- ) begin ah ah-copies copies-room? 0= while one-waited repeat ;
: chunk-spanned ( chunk -- )   \ of the steps in none
  ah ah-cut @ over ac-from !  written# tuck swap ac-to !  ah ah-cut ! ;
: chunk-new ( -- k )
  ah ah-chunks slab-claim-zeroed ?room  1 over ac-text slab-open ?room  dup chunk-spanned
  ah ah-chunks slab-count 1-  tuck chunk-seed swap ac-seed ! ;
\ (No copy: the steps are checked here when it is their turn.)
: chunk-begun ( -- )
  ah ah-cut @ written# = if exit then  room-waited  ahead-refused? if exit then
  chunk-new dup ['] chunk-work ah ah-copies copy-start ok? if drop exit then
  chunk-back swap ahead-chunk ac-state ! ;
: all-published ( -- )
  chunk-begun  begin ahead-refused? 0= ah ah-read @ ah ah-chunks slab-count < and
  while one-waited repeat ;

\ ---- The walk's units.
: step-opened ( -- first n outcome )
  lf-diag-clear ['] unit-lines library-set ok-then?
  if ['] kss-add-open step-given else nip -1 0 rot then one-line ;
: step-noted-ahead ( first n -- )
  ah ah-steps slab-claim-one ?room {: s :}  s ahs-slots !  dup ks ks-unit !  s ahs-first !
  unit-owner s ahs-owner !  1 ks ks-steps +! ;
: ?chunk ( -- )
  written# ah ah-cut @ - ah ah-chunk @ < 0= if chunk-begun exit then
  written# look-steps mod 0= if back-looked then ;
: written-ahead ( -- outcome )
  step-opened ok? if step-noted-ahead ?chunk outcome-ok
  else 2drop refused! outcome-unsupported then ;
: marked-now ( -- outcome )
  all-published ahead-refused? if outcome-unsupported else step-now then ;
: ahead-unit ( -- outcome )
  ahead-refused? if outcome-unsupported exit then
  unit-marked? quot-unit? or if marked-now else written-ahead then ;

\ ---- After a refusal: as if nothing had been written after the last step accepted.
: ahead-slot-closed ( d -- ) step-begins library-set? swap 1 kss-checks ;
: ?ahead-slot-closed ( d -- )   \ rejected unread, as a question's own slot is
  dup slot-open? if ['] ahead-slot-closed ['] noop with-question else drop then ;
: ahead-closed ( step -- ) step-slots bounds ?do i ?ahead-slot-closed loop ;
: known-one ( d -- )
  dup ks-library? 0= if drop exit then
  lf-input-name lean-name dup ah ah-known nmap-of ?dup if known! then dec ;
: known-again ( -- )
  ks ks-known ah ah-known /memo move  1 1 ks ks-known memo-init ?room
  ['] known-one ks-slots-each  ah ah-known nmap-free ;
: walk-forgotten ( -- )
  written# ah ah-published @ ?do i ahead-step ahead-closed loop
  ah ah-published @ written# - ks ks-steps +!
  known-again  true ['] none-pass ks-closure ;

\ ---- A walk.
: unfinished? ( -- flag )   \ something is written that is not published
  written# ah ah-published @ <> ahead-refused? or ;
\ (Also after a THROW: a name whose slot stays open must not count as known.)
: walk-ended ( xt -- )
  drop 0 ks-ahead!  ah ah-copies copies-stop  ah ah-copies copies-free
  unfinished? if walk-forgotten then
  [: ac-text slab-free ;] ah ah-chunks slab-free-each  ah ah-steps slab-free ;
: helpers-limited ( -- )
  helper-bytes 0 helper-seconds ah ah-copies copies-limits!
  ah ah-shut @ ah ah-copies copies-setup! ;
: walk-begun? ( -- flag )
  ah ah-jobs @ utime drop ah ah-copies copies-init ok? 0= if false exit then
  helpers-limited  /ahead-step ah ah-steps slab-open ?room
  /ahead-chunk ah ah-chunks slab-open ?room
  false ah ah-refused !  0 ah ah-cut !  0 ah ah-published !  0 ah ah-read !  true ;
: walked-ahead ( xt -- )
  ['] ahead-unit ks-ahead!  execute all-published ;
lf-bridge set-current
400 constant ahead-steps
: ahead-for ( n steps xt -- )
  ah ah-shut ! ah ah-chunk ! ah ah-jobs !  0 ah ah-told !  0 ah ah-again ! ;
: ahead-told# ( -- n ) ah ah-told @ ;
: ahead-again# ( -- n ) ah ah-again @ ;
: ahead-over ( xt -- )
  ah ah-jobs @ 2 < if execute exit then  walk-begun? 0= if execute exit then
  dup ['] walked-ahead ['] walk-ended finally
  ahead-refused? if 1 ah ah-again +! execute else drop then ;
bridge-close
base !
