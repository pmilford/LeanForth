\ Tests of verdicts found in a copy of the process and published here (ADR 0031;
\ kernel/env-told.fs), over the session of env-session.fs's fixtures: three right steps,
\ each on the one before, and a wrong one, all written before any is checked. A copy checks
\ them and tells one; here it is published, or refused with the slot still open: out of
\ turn, for another slot, by another seed, cut, longer, with a dependency or a look-up left
\ out or changed. What a slot has afterwards is what a check here gives it.
\ Test-only.
include ../support/heap-watch.fs
require ../../src/load/checker.fs
require ../../src/lib/copies.fs
require ../../src/kernel/env-told.fs
include ../support/tester.fs
include ../support/session-steps.fs
include ../support/copy-coverage.fs
lf-lib order+
decimal

T{ base-read session -> outcome-ok outcome-ok }T
: slot ( d -- slot ) lf-env lf-env-slot ;
variable seen   \ the set of what is published
T{ 0 0 0 kss-set swap seen ! -> outcome-ok }T
T{ 0 0 0 kss-set swap constant spare -> outcome-ok }T
\ (A set grows by slots above all that was written when it was made.)
: grown? ( d -- flag ) seen @ swap 1 kss-set-grow swap seen ! ok? ;
: open-step ( c-addr u -- first n outcome ) step! ['] step-produce seen @ kss-add-open ;
process-copies? [if]

\ ---- Written ahead: the slots are open, and nothing can use them.
T{ s" c1" open-step s" t" open-step s" u" open-step s" wrong" open-step
   -> 6 1 outcome-ok 7 1 outcome-ok 8 1 outcome-ok 9 1 outcome-ok }T
: open? ( d -- flag ) slot lf-slot-open? ;
T{ 6 open? 7 open? 8 open? 9 open? -> true true true true }T
T{ 6 slot-accepted?  spare 6 1 kss-set-grow nip ok? -> false false }T
T{ s" bad" open-step lf-input-count -> 10 0 outcome-invalid 10 }T

\ ---- In a copy: the slots below d checked, then d told. The message: whether it can be
\ told, whether it was accepted, the candidate.
create cs /copies allot   T{ 1 5 cs copies-init -> outcome-ok }T
77 constant told-seed
: cell+! ( x slab -- ) >r pad ! pad 1 cells r> slab-append throw ;
: say-told ( slab flag -- slab ) 2dup swap cell+! if told-seed over candidate-tell throw then ;
: checked ( d -- ) 20000000 lf-check-budget seen @ swap 1 kss-checks ;
: below-checked ( d -- )
  6 ?do i open? if i checked i grown? 0= if ." slot " i . -1 throw then then loop ;
: facts ( d -- outcome axioms deps looks )
  slot dup lf-slot-outcome@ over lf-slot-axioms @ 2 pick lf-slot-count @ 3 roll lf-slot-looked @ ;
: fact-cells ( d slab -- ) {: slab :} facts 4 0 do slab cell+! loop ;
: facts-of ( d slab -- ) over 1+ below-checked fact-cells ;
: tells ( d slab -- )
  over below-checked  swap >r ['] say-told r> seen @ kss-telling swap cell+! ;
create text 16 0 [do] 4096 allot [loop]   variable text#
: asked ( d -- )   \ its message in text
  ['] tells cs copy-start throw  cs copies-next dup copy-message 0= if dup copy-printed type -1 abort" no message" then
  dup text# ! text swap move copy-done ;
: last-cell ( -- x ) text text# @ + 1 cells - @ ;
: told ( -- c-addr u ) text text# @ 1 cells /string 1 cells - ;
T{ 9 asked  text @ last-cell told nip -> false false 0 }T   \ the wrong step: nothing to tell
T{ 7 asked  text @ last-cell -> true true }T
T{ told told-size told nip = -> true }T
T{ 6 open? 7 open? -> true true }T                          \ nothing of it happened here

create there 4 cells allot
: facts-asked ( d -- )
  ['] facts-of cs copy-start throw cs copies-next dup copy-message 0= abort" no facts" there swap move copy-done ;
T{ 7 facts-asked -> }T

\ What the check accepts with a warning is not told, and here it is not published.
: with-warning ( -- ) lf-check-declaration 1 lf-env-warnings! ;
: tells-warned ( d slab -- ) ['] with-warning kss kss-check !  tells ;
: warned-asked ( d -- ) ['] tells-warned cs copy-start throw  cs copies-next
  dup copy-message 0= abort" no message"  dup text# ! text swap move copy-done ;
T{ 6 warned-asked  text @ last-cell text# @ 2 cells = -> false true true }T
T{ 7 asked -> }T

\ ---- A message that is none.
: size-of ( c-addr u -- n ) told-size ;
T{ told 1- size-of  told 1 cells - size-of  told drop 0 size-of  told drop /told 1- size-of -> 0 0 0 0 }T
T{ told 1+ size-of told nip = -> true }T                    \ (what follows is the caller's)
: count-is ( x offset -- n ) told drop + {: x a :} a @ x a ! told size-of swap a ! ;
0 told-count constant deps@   0 told-looked constant looks@   0 told-shaped constant shapes@
T{ -1 deps@ count-is -1 looks@ count-is -1 shapes@ count-is -> 0 0 0 }T
T{ 1 62 lshift deps@ count-is  1 61 lshift looks@ count-is  told nip 1+ deps@ count-is -> 0 0 0 }T

\ ---- Refused, the slot still open: before the slot that it rests on is accepted.
: publish ( told-seed d -- flag ) told drop swap seen @ kss-told ;
T{ told-seed 7 publish 7 open? -> false true }T
T{ 6 asked told-seed 1+ 6 publish 6 open? -> false true }T       \ another seed
T{ told-seed 6 publish 6 slot-accepted? 6 grown? -> true true true }T
T{ told-seed 6 publish -> false }T                               \ once is enough
T{ 7 asked told-seed 8 publish 8 open? -> false true }T          \ for another slot
\ With one cell of it changed (by 2: a span of 0 is one of 1), whichever it is, but the
\ ones that its size is made of.
: changed ( k -- flag )   \ published with cell k another?
  cells told drop + {: a :}  a @ {: x :}  x 2 xor a !  told-seed 7 publish  x a ! ;
: size-cell? ( k -- flag ) cells dup deps@ = over looks@ = or swap shapes@ = or ;
: none-changed? ( -- flag )
  told nip 1 cells / 0 ?do i size-cell? 0= if i changed if false unloop exit then then loop true ;
T{ none-changed? 7 open? -> true true }T
\ With one dependency, or one look-up, left out and the count right.
: cut-cells ( n offset field -- flag )   \ n cells at an offset gone, and one in the field
  told drop + {: n off f :}  pad 1024 + {: keep :}  told keep swap move
  told off /string {: a u :}  a n cells + a u n cells - move  -1 f +!
  told-seed 7 publish  keep told move ;
: deps-at ( -- offset ) /told told drop shapes@ + @ cells + ;
: looks-at ( -- offset ) deps-at told drop deps@ + @ cells + ;
T{ told drop deps@ + @ 0> told drop looks@ + @ 0> -> true true }T
T{ 1 deps-at deps@ cut-cells 7 open? -> false true }T
T{ 2 looks-at looks@ cut-cells 7 open? -> false true }T
T{ lf-input-intact? kss kss-broken @ -> true 0 }T

\ ---- Published: the slot has what a check in place gives it.
: same-facts? ( d -- flag ) facts true 4 0 do swap i cells there + @ = and loop ;
T{ told-seed 7 publish 7 grown? 7 slot-accepted? -> true true true }T
T{ 8 asked told-seed 8 publish 8 grown? 8 slot-accepted? -> true true true }T
\ (A copy made when both were open checked them itself, and says what they have then.)
T{ 7 same-facts? there 3 cells + @ -> true outcome-ok }T
\ What was not told is checked here.
T{ 9 checked 9 slot-accepted? 9 open? -> false false }T
cs copies-free
[then]
\ ---- What the session refuses, or has no room for.
process-copies? [if]
\ (A slot that has its verdict is told nothing, and nothing runs.)
T{ ' throw 6 seen @ kss-telling -> false }T
[defined] replace-word [if]
create told-slab /slab allot
T{ 1 told-slab slab-open  1 heap-refusals !  told-seed told-slab candidate-tell ok?
   0 heap-refusals ! -> outcome-ok false }T
\ An input that cannot be put back ends the session: the finding counts for nothing.
T{ s" sa-p" open-step -> 10 1 outcome-ok }T
1 5 cs copies-init drop  10 asked  cs copies-free
T{ text @ last-cell 10 open? -> true true true }T   \ (it is a finding)
: not-back ( -- outcome ) outcome-invalid ;
' not-back ' lf-input-rollback replace-word
T{ told-seed 10 publish  kss kss-broken @ 0<> -> false true }T
T{ told-seed 10 publish  kss kss-broken @ 0<> -> false true }T
[then]
[then]
T{ kss-close -> }T
.( env-told: passed) cr
bye
