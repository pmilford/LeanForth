\ Unit tests of the imports' checks in copies of the process (src/bridge/ahead.fs, ADR 0031),
\ over an Environment made here: a chain of theorems, an inductive block in its middle, an
\ unsafe constant at its end. The walk with copies must leave what the walk without them
\ does: for a right chain; for one wrong constant first, in the middle and last; and when
\ a copy throws, is ended, stopped, or over its time, or says something that is not its
\ finding. No copy is left behind.
include support.fs
include env-double.fs
require ../../src/bridge/add-decl.fs
require ../../src/bridge/ahead.fs
include ../support/copy-coverage.fs
include ../support/open-files.fs

lf-bridge-private order+  lf-lib order+  lf-lib-private order+
wordlist dup order+ set-current   \ the test's own names first
include base-double.fs

\ ---- The imports: axiom A : Prop, axiom a : A, theorem t0 := a, t1 := t0, .. each of type
\ A; tK's value is a proof of A -> A, not of A, when K is the wrong one. In the middle,
\ inductive U, which the later ones look at.
26 constant links   13 constant middle
variable wrong   \ which theorem is wrong; -1: none
: link$ ( k -- c-addr u )   \ in memory of its own
  here swap [char] t c,  u>decimal here over allot swap dup >r move r> 1+ ;
: link ( k -- e ) link$ cst ;
: unit ( -- e ) s" U" cst ;
: unit.mk ( -- n ) s" U" nm s" mk" nm. ;
: mk ( -- e ) unit.mk none expr-mk-const ;
: unit-ind ( -- cinfo ) s" U" nm none prop 0 0 unit.mk 0 box list-cons induct ;
: unit-mk ( -- cinfo ) unit.mk none unit s" U" nm 0 0 ctor ;
: unit-motive ( -- e ) unit u sort all ;
: minor ( -- e ) 0 bv mk app ;
: unit-rec ( -- cinfo )
  s" U" nm s" rec" nm. s" u" one unit-motive minor unit 2 bv 0 bv app all all all
  s" U" nm 0 0 unit.mk 0 unit-motive minor 0 bv lam lam rule 1 recursor ;
: proof-of ( k -- e )   \ of A by the one before; from the middle on by way of U
  dup 0= if drop s" a" cst exit then
  dup 1- link swap middle < if exit then  unit swap lam mk app ;
: value-of ( k -- e ) dup proof-of swap wrong @ = if A swap lam then ;
: linked ( kenv k -- kenv' ) dup link$ A 3 roll value-of thm ci with ;
: rec-flagged ( cinfo -- cinfo ) dup 0 ctor-get 6 cells 1 ctor-set-uint8 ;
variable flagged   \ true: U says that it is recursive, which it is not
: chain ( k -- kenv )   \ with the k-th wrong
  wrong !  none quotient ax-A ci with  s" a" A 0 ax ci with
  unit-ind flagged @ if rec-flagged then with unit-mk with unit-rec with
  links 0 ?do i linked loop
  s" lo" A links 1- link 0 def ci with ;
-1 chain constant right   0 chain constant first-wrong
true flagged ! -1 chain constant warned-block  false flagged !
links 1- chain constant last-wrong   middle chain constant middle-wrong

\ ---- A walk: what the last link needs, then the unsafe definition over it; from a new
\ session each time.
variable kenv
: walk ( -- )
  links 1- link ks-need cl-again  s" lo" cst true ks-need-for cl-again ;
\ What is left: a number of every slot's outcome, axioms, dependencies and look-ups, of whose
\ it is, and of the names known; the constants accepted.
: +hash ( h x -- h' ) mix-hash ;
: slot-hash ( h d -- h' )
  dup owner@ rot swap +hash swap  lf-env lf-env-slot
  tuck lf-slot-outcome@ +hash  over lf-slot-axioms @ +hash
  over lf-slot-count @ +hash  swap lf-slot-looked @ +hash ;
: session-hash ( -- h ) 0 lf-input-count 0 ?do i slot-hash loop ;
: known? ( name -- flag ) dup ks-library-of 0<> swap dec ;
: links-known ( -- n ) 0 links 0 ?do i link$ nm known? 1 and + loop ;
\ A right walk leaves the same slots; after a refusal there are more, the closed ones.
: after-walk ( -- lo-known? links accepted )
  s" lo" nm known?  links-known  ks-accepted# ;
: walked ( kenv xt -- lo? links accepted )
  ks-close  swap ks-enter ok? 0= abort" no session"  execute after-walk ks-leave ;
: alone ( kenv -- lo? links accepted ) ['] walk walked ;
: by-copies ( kenv n steps -- lo? links accepted )
  ['] noop ahead-for  [: ['] walk ahead-over ;] walked ;

\ (The base, A, a, U's three and the links.)
T{ right alone -> true links kss-base# 5 + links + }T
kss-base# 5 + links + constant right-accepted
session-hash constant right-hash   ks-steps# constant right-steps
T{ first-wrong alone -> false 0 kss-base# 5 + }T
T{ middle-wrong alone -> false middle kss-base# 5 + middle + }T
T{ last-wrong alone -> false links 1- kss-base# 5 + links 1- + }T

process-copies? [if]
\ ---- The same with copies: 1 to 4 at once, chunks of 1, 5 and more steps than there are.
: same-right? ( n steps -- flag )
  right -rot by-copies 2drop  session-hash right-hash = and  ks-steps# right-steps = and
  ahead-told# links 2 + >  and  ahead-again# 0= and ;
T{ 2 1 same-right? 4 5 same-right? 3 7 same-right? 2 100 same-right? -> true true true true }T
T{ right 1 5 by-copies 2drop  ahead-told# -> true 0 }T   \ (one processor: no copy)

\ The walk ends only when all that it wrote is published, also when nothing after it asks
\ for that, as the unsafe constant does.
: links-walk ( -- ) links 1- link ks-need cl-again ;
: slots-open ( -- n ) 0 lf-input-count 0 ?do i slot-open? 1 and + loop ;
: links-ahead ( -- ) ['] links-walk ahead-over ;
T{ right 2 100 ' noop ahead-for  ' links-ahead walked  slots-open
   -> false links kss-base# 5 + links + 0 }T

\ A walk that throws, with copies at work: the THROW goes on; no copy is left, no slot open
\ and no constant known that nobody checked, and a caller that catches it can walk again.
variable thrown   variable left
: throwing ( -- ) links-walk -77 throw ;
: left-now ( -- n ) ah ah-copies copies-running slots-open + ks ks-ahead @ 0<> 1 and + ;
: caught-walk ( -- )
  ['] throwing ['] ahead-over catch thrown ! drop  left-now left !  walk ;
T{ right 2 9 ' noop ahead-for  ' caught-walk walked  thrown @ left @ slots-open ahead-again#
   -> true links right-accepted -77 0 0 0 }T

\ A step written ahead that throws leaves no taker for the next writer's pieces (ADR 0030).
: line-throws ( -- outcome ) -78 throw ;
: thrown-ahead ( -- ior after stage )
  right ks-enter drop  0 ['] line-throws unit!  ['] step-opened catch
  bx bx-taker @  bx bx-stage @  ks-leave ;
T{ thrown-ahead -> -78 line-taker 0 }T

\ ---- A wrong constant: closed unread is what was written after it, and the second walk,
\ without copies, finds what the walk alone does, in its words.
: as-one ( lo links accepted -- h ) 0 swap +hash swap +hash swap +hash ;
: why ( -- c-addr u ) cl-ok? if s" none" else need drop string-text then ;
: refused-walk ( -- ) ['] walk ahead-over ;
: reason-of ( kenv xt -- c-addr u )   \ of the last link's refusal
  ks-close  swap ks-enter drop  execute  links 1- link ks-need  why pad swap 2dup 2>r move 2r> ks-leave ;
: same-refusal? ( kenv n steps -- flag )
  {: env n steps :}  env ['] walk reason-of {: a u :}  here u allot dup {: to :} a swap u move
  n steps ['] noop ahead-for  env ['] refused-walk reason-of to u compare 0=
  env alone as-one  env n steps by-copies as-one = and  ahead-again# 1 = and  slots-open 0= and ;
T{ first-wrong 2 1 same-refusal?  first-wrong 4 5 same-refusal? -> true true }T
T{ middle-wrong 2 1 same-refusal?  middle-wrong 4 5 same-refusal? -> true true }T
T{ last-wrong 2 1 same-refusal?  last-wrong 4 5 same-refusal? -> true true }T
T{ last-wrong 2 100 same-refusal? -> true }T
\ A block that the kernel accepts with a warning only is refused: a copy says so.
T{ warned-block 2 1 same-refusal?  warned-block 2 5 same-refusal? -> true true }T
T{ middle-wrong ' refused-walk reason-of
   s" it uses the imported 't13', which LeanForth's kernel rejected" compare -> 0 }T

\ ---- One copy of several goes wrong, the second. The first process checks its steps, and
\ the walk is as right, or the wrong constant found, as without copies.
[defined] replace-word [if]
defer goes-wrong ( k slab -- )   \ instead of, or after, its work
: work ( k slab -- )             \ (chunk-work, which is replaced)
  0 ks-ahead! 0 ks-after!  over chunk-seed rot ahead-chunk
  dup ac-from @ taken-unread chunk-judged ;
: second? ( k -- flag ) 1 = ;
: spoiled-work ( k slab -- ) over second? if goes-wrong else work then ;
' spoiled-work ' chunk-work replace-word
:noname ( -- n ) 1 ; ' helper-seconds replace-word
: spoils ( xt -- right? again# told# )   \ what comes of the right chain
  is goes-wrong  right 2 5 by-copies 2drop  session-hash right-hash = and
  ahead-again# ahead-told# ;
: still-refused? ( xt -- flag ) is goes-wrong  middle-wrong 2 5 same-refusal? ;
\ How many a run tells when nothing goes wrong, and when one chunk is lost.
' work spoils constant all-told 0= swap and constant good-run
T{ good-run all-told right-steps 2 - > -> true true }T
: one-lost? ( xt -- flag ) spoils all-told 5 - = swap 0= and and ;
: throws ( k slab -- ) work -1 throw ;
: signalled ( n -- ) 0 39 call-1 swap 62 call-2 drop ;
: killed ( k slab -- ) 2drop 9 signalled ;
: stopped ( k slab -- ) 2drop 19 signalled ;     \ (it gets no alarm: the time is kept here)
: loops ( k slab -- ) 2drop begin false until ;
: takes-memory ( k slab -- ) 2drop begin 1 28 lshift dup allocate throw swap 1 fill false until ;
T{ ' throws one-lost?  ' throws still-refused? -> true true }T
T{ ' killed one-lost?  ' killed still-refused? -> true true }T
\ (The block is the second step: its copy is lost, and the warning is found here.)
' killed is goes-wrong
T{ warned-block 2 1 same-refusal? -> true }T
T{ ' stopped one-lost?  ' loops one-lost?  ' takes-memory one-lost? -> true true true }T
\ A message that is not its finding. x-th cell of the message: its slot, what is said, then
\ the candidate.
: message-cell ( slab n -- a-addr ) cells swap slab-at ;
: +cell ( n slab k -- ) message-cell +! ;
: cut ( k slab -- ) tuck work  1 cells negate swap slab-used +! ;
: cut-half ( k slab -- ) tuck work  dup slab-count 2/ -8 and swap slab-used ! ;
: empty ( k slab -- ) 2drop ;
: doubled ( k slab -- ) tuck work  dup slab-count {: s n :}  n s slab-claim throw drop
  0 s slab-at n s slab-at n move ;
: one-more ( k slab -- ) tuck work  8 swap slab-claim throw drop ;
: other-slot ( k slab -- ) tuck work  1 -rot 0 +cell ;
: other-word ( k slab -- ) tuck work  5 swap 1 message-cell ! ;
T{ ' cut one-lost?  ' cut-half one-lost?  ' empty one-lost? -> true true true }T
T{ ' doubled one-lost?  ' one-more one-lost? -> true true }T
T{ ' other-slot one-lost?  ' other-word one-lost? -> true true }T
T{ ' cut still-refused? ' other-slot still-refused? -> true true }T
\ One step's candidate without a dependency, or another's: that step alone is checked here.
: candidate-of ( slab -- told ) 2 message-cell ;
: one-less? ( xt -- flag ) spoils all-told 1- = swap 0= and and ;
: without-print ( k slab -- ) tuck work  1 swap candidate-of told-print +! ;
T{ ' without-print one-less?  ' without-print still-refused? -> true true }T
: yours ( k slab -- )   \ all of them for the first process to check
  0 rot ahead-chunk dup ac-to @ swap ac-from @ ?do drop
    i ahead-step ahs-first @ over cell-told  step-yours over cell-told 0 loop 2drop ;
T{ ' yours one-lost? -> true }T
\ Called refused though it is right: a second walk, and the right answer.
: calls-refused ( k slab -- ) swap ahead-chunk dup ac-to @ swap ac-from @ ?do
    i ahead-step over swap step-passed loop drop ;
' calls-refused is goes-wrong
T{ right 2 5 by-copies ahead-again# -> true links kss-base# 5 + links + 1 }T

\ ---- A look-up's answer changed in the candidate itself, in the last step of all: it is
\ published, but the set cannot grow by it, and that is a refusal, there and then. The slot
\ belongs to nobody then, and the second walk checks the constant again.
: look-changed ( -- ) lf-cand-looked@ if 1 0 lf-look-at cell+ +! then ;
: last-step? ( -- flag ) lf-env-limit lf-input-count 1- = ;
:noname ( slab seed told? -- slab seed )
  last-step? if look-changed then
  if over step-told swap cell-told 2dup swap candidate-tell ?room
  else over step-yours swap cell-told then ; ' candidate-told replace-word
' work is goes-wrong
T{ right 2 100 by-copies ahead-again# -> true links kss-base# 5 + links + 1 }T

\ ---- What was said to be told stays so, though the step is then not accepted here.
create said /slab allot   1 said slab-open throw
: said-of ( x -- x' ) said slab-clear  said cell-told  said 0 refused-told  0 said slab-at @ ;
T{ step-told said-of  step-yours said-of -> step-told step-refused }T
\ A step whose slot has its verdict is not checked again.
create decided /ahead-step allot   0 decided ahs-first !  1 decided ahs-slots !
variable checked-twice
: twice ( -- ) walk  decided checked-here? checked-twice ! ;
T{ right ' twice walked  checked-twice @ -> true links kss-base# 5 + links + false }T

\ ---- The system refuses a copy, and then all copies: the first process checks all.
: no-copy ( n xt copies -- outcome ) 2drop drop outcome-full ;
' no-copy ' copy-start replace-word
T{ right 2 5 by-copies  session-hash right-hash =  ahead-told# ahead-again#
   -> true links kss-base# 5 + links + true 0 0 }T
T{ middle-wrong 2 5 same-refusal? -> true }T
: no-copies ( jobs run copies -- outcome ) 2drop drop outcome-unsupported ;
' no-copies ' copies-init replace-word
T{ right 2 5 by-copies  session-hash right-hash =  ahead-told#
   -> true links kss-base# 5 + links + true 0 }T
\ No room for a set of the library's slots: the step is refused.
: no-set ( -- 0 outcome ) 0 outcome-full ;
' no-set ' library-set replace-word
T{ library-set?  false ah ah-refused !  written-ahead  ahead-refused?
   -> 0 outcome-unsupported true }T
[then]
T{ ahead-refused?  ah ah-copies copies-running -> true 0 }T
[then]
ks-close
cr .( tests/bridge/ahead.fs: all tests passed) cr bye
