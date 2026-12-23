\ Tests of the visible sets of the kernel's session (kernel/env-session.fs;
\ ADR 0012 Amendment 3, the fix round of slice 6a1): the attack that made
\ the first version accept a proof of False, its variants, and the rules
\ asked only from the first slot in which a set differs from another.
\ - Attacks (tests/core/session_steps.py writes the steps): declarations
\   that are right on their own branch and prove False together, through
\   two branches, three, a name below a base name, a definition that hides
\   the name, and inductive blocks. For every subset of the accepted slots
\   the set is asked for, and wherever one is admitted the false step is
\   added in it: never accepted.
\ - Truth: every admitted subset, its steps added one by one to a new
\   session without branches, is accepted whole.
\ - Incremental: every subset is judged alike whichever admitted set it is
\   compared with, and with none.
\ - Outcomes unknown and unsupported on an add, the session usable after.
\ - kss-ready once; a set freed, by the step's own word too; a set of an
\   environment no longer current; a session's input not lent.
\ Test-only.
include ../support/heap-watch.fs
require ../../src/load/checker.fs
include ../support/tester.fs
include ../support/session-steps.fs
decimal
variable failures  0 failures !
: must ( flag c-addr u -- ) rot if 2drop else ." failed: " type cr 1 failures +! then ;
: fresh ( -- )
  lf-env ?dup if lf-env-free drop then kss-close base-read session outcome-and
  abort" session-sets: no session" ;

\ ---- An attack: up to 16 steps, each a file and the steps its branch
\ holds before it, as a mask (bit k: step k), then the false step.
16 constant most
create step-names most 2* cells allot   create step-befores most cells allot
create step-slots most cells allot   variable steps#
2variable false-step
: attack ( -- ) 0 steps# ! ;
: step, ( mask c-addr u -- )
  steps# @ 2* cells step-names + 2!  steps# @ cells step-befores + !  1 steps# +! ;
: step-name@ ( k -- c-addr u ) 2* cells step-names + 2@ ;
: step-slot ( k -- d ) cells step-slots + @ ;
\ The slots of the steps in mask, each block whole.
: in-mask? ( mask k -- flag ) rshift 1 and 0<> ;
: slots+ ( d addr -- addr' )   \ the slots of the step whose first is d
  over lf-input-count swap ?do i lf-env-first-of 2 pick =
    if i over ! cell+ else leave then loop nip ;
: mask-slots ( mask -- addr n )
  slot-list steps# @ 0 ?do over i in-mask? if i step-slot swap slots+ then loop
  nip slot-list tuck - 1 cells / ;
: mask-set ( mask like -- set outcome ) >r mask-slots r> kss-set ;
: masks ( -- n ) 1 steps# @ lshift ;
: branch-add ( k -- first n outcome )
  dup cells step-befores + @ 0 mask-set 0= s" a step's branch is a set" must
  >r step-name@ r@ add r> kss-set-free ;
\ For each mask a set grown (kss-set-grow) by each of its steps as it is added, from the
\ base's set; 0 once a step was refused.
create grown 1 most lshift cells allot
: grown-made ( -- ) masks 0 ?do 0 0 0 kss-set drop i cells grown + ! loop ;
: grown-by ( first n mask -- )
  cells grown + dup @ 0= if drop 2drop exit then
  dup >r @ -rot kss-set-grow 0= if else kss-set-free 0 then r> ! ;
: grown-step ( first n k -- )
  masks 0 ?do i over in-mask? if 2 pick 2 pick i grown-by then loop drop 2drop ;
: steps-added ( -- )
  grown-made
  steps# @ 0 ?do i branch-add 0= s" a step is right on its branch" must
    2dup i grown-step drop i cells step-slots + ! loop ;

\ The admitted sets, by mask: a set number, or 0.
create admitted 1 most lshift cells allot
: admitted@ ( mask -- set|0 ) cells admitted + @ ;
variable falses   \ false steps accepted: none
: false-tried ( set -- ) false-step 2@ rot add 0= if 1 falses +! then 2drop ;
: mask-judged ( mask -- )
  dup 0 mask-set 0= if dup false-tried then swap cells admitted + ! ;
\ The same verdict with every admitted set as the one compared with.
variable unlikes
: judged-alike? ( mask like -- flag )
  over admitted@ 0<> >r mask-set 0= swap kss-set-free r> = ;
: mask-compared ( mask -- )
  masks 0 ?do i admitted@ if dup i admitted@ judged-alike? 0= if 1 unlikes +! then then loop drop ;
\ A grown set is admitted just when the same set, made at once, is.
variable ungrown
: grown-alike ( -- )
  0 ungrown ! masks 0 ?do
    i cells grown + @ 0<> i admitted@ 0<> <> if 1 ungrown +! then loop
  ungrown @ 0= s" a set grown a step at a time is judged as one made at once" must ;
\ A new session, the mask's steps alone, each in the set of all before it.
: truth? ( mask -- flag )
  fresh true steps# @ 0 ?do
    over i in-mask? if i step-name@ every add nip nip ok? and then loop nip ;
variable untrue   variable sets#
: truths ( -- )
  masks 0 ?do i admitted@ if 1 sets# +! i truth? 0= if 1 untrue +! then then loop ;
: judged ( c-addr u -- )
  false-step 2! 0 falses ! 0 unlikes ! 0 untrue ! 0 sets# ! fresh steps-added
  masks 0 ?do i mask-judged loop  grown-alike
  masks 0 ?do i mask-compared loop truths
  steps# @ . ." steps: " sets# @ . ." sets of " masks . ." admitted" cr
  falses @ 0= s" no set makes the false step accepted" must
  unlikes @ 0= s" a set is judged alike from any admitted one" must
  untrue @ 0= s" an admitted set is a run without branches" must ;

\ Two branches: c is Two.first for d1 : P c, Two.second for d2 : P c -> False.
: two-c ( -- )
  attack 0 s" P" step,  1 s" c1" step,  3 s" c-true" step,
  1 s" c2" step,  9 s" c-false" step, ;
two-c s" false" judged
\ The full set, and the false step without the c's it needs: refused.
fresh steps-added
T{ 31 0 mask-set 21 0 mask-set -> 0 outcome-invalid 0 outcome-invalid }T
\ The right twin: P c from its own branch's d1; the false step there is
\ rejected (d2 is not visible), and no set at all is refused.
T{ 7 0 mask-set drop value own-branch s" only-true" own-branch add nip nip
   s" false" own-branch add nip nip -> outcome-ok outcome-rejected }T
T{ s" false" 0 add -> -1 0 outcome-invalid }T
\ Three branches: d3 : P c -> P c of a third c joins them.
two-c 1 s" c1" step, 33 s" c-same" step, s" false3" judged
\ The c a name below a base name.
attack 0 s" P" step, 1 s" k1" step, 3 s" k-true" step, 1 s" k2" step, 9 s" k-false" step,
s" false" judged
\ The c behind a definition: d1 and d2 name only Q.
attack 0 s" P" step, 1 s" c1" step, 3 s" Q" step, 7 s" q-true" step,
1 s" c2" step, 17 s" Q" step, 49 s" q-false" step,
s" false" judged
\ Inductive blocks: E without a constructor, and E with one.
attack 0 s" E0" step, 1 s" e-none" step, 0 s" E1" step, 4 s" e-some" step,
0 s" e-def" step, 0 s" e-rec" step,
s" false" judged

\ ---- A block's last member, and a block set beside its parts: a set
\ that keeps a block but for its last slot is refused also when compared
\ with the set of the whole block.
fresh
T{ s" dep-eq" every add -> 6 3 outcome-ok }T
create part 6 , 7 , 8 ,
T{ part 2 every kss-set part 1 every kss-set part 1 cells + 2 every kss-set
   -> 0 outcome-invalid 0 outcome-invalid 0 outcome-invalid }T
T{ part 3 every kss-set nip part 0 every kss-set nip -> outcome-ok outcome-ok }T

\ ---- Outcomes of an add no other test reaches.
fresh
: last-slot ( -- addr n ) lf-input-count 1- slot-list ! slot-list 1 ;
\ unknown: W's type is found only by whnf, so its generated recursor
\ cannot be built again.
T{ s" S" every add nip nip s" W" every add nip nip -> outcome-ok outcome-ok }T
T{ s" use-W" every add nip nip s" false-W" every add nip nip
   -> outcome-unknown outcome-unknown }T
T{ last-slot 0 kss-set lf-input-intact? kss-ready? -> 0 outcome-invalid true true }T
\ unsupported: a safe type with an unsafe constructor.
T{ s" mixed" every add rot drop last-slot 0 kss-set lf-input-intact? kss-ready?
   -> 2 outcome-unsupported 0 outcome-invalid true true }T
\ mdata terms are unsupported in a session as in a whole run: a step with
\ a new universe parameter below one is fed, its application or binder
\ copied above it.
T{ s" mdata-app" every add rot drop s" mdata-binder" every add rot drop
   s" mdata-wrong" every add rot drop
   -> 1 outcome-unsupported 1 outcome-unsupported 1 outcome-unsupported }T
T{ s" c1" every add nip nip s" t" every add nip nip -> outcome-ok outcome-ok }T

\ ---- A base type whose recursor the export leaves out (Lean's kernel
\ generated it): a step uses it as a declaration of a whole run would; a
\ name that is no recursor's stays unknown.
s" tests/core/session/one.ndjson" base-path 2!
fresh
T{ s" use-One-rec" every add s" no-One-rec" every add
   -> 2 1 outcome-ok 3 0 outcome-invalid }T
s" tests/cli/inductive.ndjson" base-path 2!

\ ---- The session is ready once: again would make its steps base slots,
\ which no rule asks.
fresh
T{ s" c1" every add 0 0 0 kss-set drop s" c2" 2 pick add
   -> 6 1 outcome-ok kss-set-last @ 7 1 outcome-ok }T
T{ ' lf-check-declaration kss-ready kss-base# kss-ready? -> outcome-invalid 6 true }T

\ ---- Sets given back. A number is never a set again, and the candidate
\ of the last check does not keep a freed one.
fresh
0 0 0 kss-set drop value one-set
T{ s" c1" one-set add lf-env-set one-set kss-admitted = -> 6 1 outcome-ok true }T
one-set kss-set-free
T{ lf-env-set one-set kss-admitted lf-env-snapshot -> 0 0 false }T
0 0 0 kss-set drop value next-set
T{ next-set one-set = s" c1" one-set add -> false -1 0 outcome-invalid }T
\ Free ones, 0 and strangers: nothing happens; one between two others goes.
0 0 0 kss-set drop value third-set
one-set kss-set-free 0 kss-set-free kss-set-last @ 1+ kss-set-free
next-set kss-set-free
T{ next-set kss-admitted third-set kss-admitted 0<> -> 0 true }T
\ A step's own word frees its set, or asks for one, or adds: the step is
\ refused and given back, or the asking is.
variable freed-by-xt   variable asked-by-xt   variable added-by-xt   variable count-before
: freeing ( -- outcome ) step-produce freed-by-xt @ kss-set-free ;
create slot-six 6 ,
: asking ( -- outcome )   \ the step's lines, then a set, and another step
  step-produce slot-six 1 0 kss-set nip asked-by-xt ! drop
  s" c1" third-set add nip nip added-by-xt ! outcome-ok ;
: as-before? ( -- flag ) lf-input-count count-before @ = lf-input-intact? and kss-ready? and ;
lf-input-count count-before !
third-set freed-by-xt !  s" t" step!
T{ ' freeing third-set kss-add as-before? -> 7 0 outcome-invalid true }T
0 0 0 kss-set drop to third-set
\ Asked for while the step is staged (a check's rollback would take the
\ step's names, and it be accepted under another): refused, and the step
\ keeps its name.
s" rich" step!
T{ ' asking third-set kss-add asked-by-xt @ added-by-xt @
   -> 7 1 outcome-ok outcome-invalid outcome-invalid }T
T{ 7 lf-input-name lf-name-text s" rich" compare -> 0 }T

\ ---- An environment that has grown refuses a check with no set, by
\ whatever word: only a set says which slots fit together.
lf-input-fingerprint value print-before
T{ s" c1" step! ' step-produce kss kss-stage stage-step kss kss-feed lf-feed-step
   -> outcome-ok outcome-ok }T
T{ print-before lf-env-grow 8 lf-env-begin 8 0 lf-env-begin-in 8 0 lf-env-replaying
   -> outcome-ok outcome-invalid outcome-invalid outcome-invalid }T
T{ ' noop 8 lf-env-step -> outcome-invalid true }T
T{ 8 third-set kss-admitted lf-env-begin-in -> outcome-ok }T  lf-env-clear

\ ---- Another environment made current, over the same input: the
\ session's sets and base count are of the first, and it is not ready.
fresh
0 0 0 kss-set drop to third-set
lf-env 64 lf-env-new drop dup lf-env-use drop
T{ kss-ready? s" c1" third-set add -> false -1 0 outcome-invalid }T
swap lf-env-use drop lf-env-free drop
T{ s" c1" third-set add -> 6 1 outcome-ok }T

\ ---- A session's input is not lent to another context.
create loan-feed /feed allot  loan-feed /feed erase
: ctx-of-its-own ( xt -- i*x )   \ xt run in a context of its own, then freed
  context-new throw dup context-use >r execute
  context-main context-use r> context-free throw ;
: borrowed ( -- outcome n )
  two-stage loan-feed context-main lf-feed-shared lf-input-count ;
T{ ' borrowed ctx-of-its-own -> outcome-invalid 0 }T
\ A context freed with its session open: the session's memory goes too.
lf-env lf-env-free drop kss-close two-stage stage-free
live-blocks @ value blocks-before
: opened ( -- outcome ) base-read session outcome-and lf-env lf-env-free drop ;
T{ ' opened ctx-of-its-own two-stage stage-free live-blocks @ blocks-before -
   -> outcome-ok 0 }T

\ A check that throws breaks the session at once, a step of one declaration
\ as well as a block: its slot is invalid, no set is admitted, and the
\ next step is refused with no slot of its own.
: thrower ( -- ) -77 throw ;
: one-thrown ( -- first n outcome ready? set outcome first n outcome )
  base-read drop two-stage kss-open drop 20000000 64 lf-check-input 2drop
  20000000 lf-check-budget ['] thrower kss-ready drop 0 0 0 kss-set drop >r
  s" c1" r@ add kss-ready? 0 0 0 kss-set s" c1" r> add lf-env lf-env-free drop ;
T{ ' one-thrown ctx-of-its-own two-stage stage-free
   -> 6 1 outcome-invalid false 0 outcome-invalid -1 0 outcome-invalid }T
\ A check whose own word frees its set cannot end: the session is broken,
\ though the context is not spent.
variable own-set
: freeing-check ( -- ) lf-check-declaration own-set @ kss-set-free ;
: one-freed ( -- first n outcome spent? ready? )
  base-read drop two-stage kss-open drop 20000000 64 lf-check-input 2drop
  20000000 lf-check-budget ['] freeing-check kss-ready drop 0 0 0 kss-set drop own-set !
  s" c1" own-set @ add lf-env-spent? kss-ready? lf-env lf-env-free drop ;
T{ ' one-freed ctx-of-its-own two-stage stage-free -> 6 1 outcome-invalid false false }T
\ No session: freeing a set does nothing; a whole read's stage has no base
\ whose types would bring recursors.
T{ 1 kss-set-free base-read 0 two-stage base-type? two-stage stage-free
   -> outcome-ok false }T
\ A replayed answer against the recorded one: the same, another, and none
\ for want of room, which is full, never invalid.
T{ 6 outcome-ok lf-look-answer dup kss-alike
   6 outcome-ok lf-look-answer 7 outcome-ok lf-look-answer kss-alike
   -1 outcome-full lf-look-answer 7 outcome-ok lf-look-answer kss-alike
   -> outcome-ok outcome-invalid outcome-full }T

failures @ 0= [if] .( session-sets: all passed) cr
[else] .( session-sets: FAILURES) cr 1 (bye) [then]
bye
