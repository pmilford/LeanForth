\ What an attempt of bin/leanforth warm needed and its waiting process did not have,
\ made ready there for the next attempts (docs/user/WARM.md;
\ docs/design/SPEED_AFTER_LOADING.md, step 4): Lean's functions, which are compiled at
\ their first use, and the constants of the imports that the kernel's session here was
\ given. Else each attempt does it again. Untrusted, and only on the side that runs
\ code: no verdict rests on this session.
\
\ An attempt runs the code of its text, so what it says is not believed. It hands over
\ names alone. Of a function of the seeds its body is compiled, which no text can tell
\ but by the time. A constant is taken into the session when the Environment that the
\ start file imported has one of that name, as a question of Lean's code would
\ (ks-apart), which leaves nothing else behind; another name does nothing. One thing a
\ text can tell: it makes an Environment of its own, with another constant under such a
\ name, and the session refuses that. Then misled? is true, and cli/warm.fs has it run
\ again by a process that learned nothing, and has none learn a constant from then on
\ (never-taught): so that happens once in a run at most.
\
\ The names are the last part of the attempt's message, which is the text for the
\ checking process else: a line feed, a line each, "f NAME" a function and "c NAME" a
\ constant, and then "learned BYTES". learned-cut takes them off.
\
\ Words (lf-bridge-private, for cli/warm-attempt.fs):
\   learning-begun ( -- )  in an attempt's copy, before its text: from now on is noted
\       what is made for the first time
\   learned-told ( slab -- )  after it: the names at the end of a slab of bytes, or, when
\       misled? ( -- flag ), misled-text ( -- c-addr u ) in the place of all that it has
\   learned-none ( -- )  in the waiting process, before each question: nothing to learn,
\       and nothing met yet that would make misled? true
\   never-taught ( -- ), never-taught? ( -- flag )  in the process that makes the waiting
\       one, before it does: that one learns functions alone; was it so?
\   learned-cut ( c-addr u -- c-addr u' )  a message without the names, which are kept
\   learn ( -- )  what they name made ready: this process answers nobody meanwhile. It
\       stops after a second, asked before each function and after each constant that the
\       kernel takes. A THROW leaves it unfit to go on
\ A constant whose name its dotted text does not give again (a number in it, a dot in a
\ part) is not told: it only stays slow.
\ State: one context record, wl.

base @ decimal
require ../lib/slab.fs
require ../lib/decimal.fs
require ../lib/fields.fs
require ./elab-all.fs

bridge-open
lf-bridge-private set-current
5000 constant learn-most        \ functions, and constants, of one attempt
1000000 constant learn-us
50000 constant slots-most       \ no constant is learned when the session has so many
-4138 constant learned-enough   \ THROW code, from the middle of a constant's closure
begin-structure /wl
  field: wl-noting              \ true: this process is an attempt's
  field: wl-from                \ the slots of the kernel's session before it
  /slab +field wl-bodies        \ the functions compiled since: their records
  /slab +field wl-text          \ the lines cut off
  field: wl-until               \ when to stop, by steady-us
  field: wl-others              \ ks-others-met# before the question
  field: wl-taught              \ true: this process, or one before it, learned a constant
  field: wl-never               \ true: no constant is learned
end-structure
/wl context-record: wl
:noname ( -- ) wl wl-bodies slab-free  wl wl-text slab-free ; context-teardown

\ ---- In the attempt.
: body-noted ( info -- )
  wl wl-noting @ wl wl-bodies slab-count learn-most < and
  if wl wl-bodies slab-push then drop ;
lf-il order+
' body-noted is body-met
order-
: learning-begun ( -- )
  1 cells wl wl-bodies units-anew  ks-slots# wl wl-from !  true wl wl-noting ! ;
: learned+ ( slab c-addr u -- slab ) 2 pick slab-append ?room ;
: body-kind ( -- c-addr u ) s" f " ;
: constant-kind ( -- c-addr u ) s" c " ;
: told-line+ ( slab c-addr u kind-addr kind-u -- slab )
  2swap 2>r learned+ 2r> learned+ s\" \n" learned+ ;
lf-il order+
: learned-body+ ( slab info -- slab ) info-name@ body-kind told-line+ ;
order-
: constant+ ( slab name -- slab )
  s" " msg-new over msg-name+ {: name s :}
  name s string-text name-is? if s string-text constant-kind told-line+ then  s dec ;
\ (The slots of an inductive block have no owner: what uses it brings it.)
: slot+ ( slab d -- slab )
  dup ks-library? if ks-owner ?dup if info-name constant+ then else drop then ;
: slots+ ( slab -- slab )
  ks-slots# wl wl-from @ learn-most + min wl wl-from @ ?do i slot+ loop ;
: learned-word ( -- c-addr u ) s" learned " ;
: bodies+ ( slab -- slab )
  wl wl-bodies slab-data cells bounds ?do i @ learned-body+ 1 cells +loop ;
: names-told ( slab -- )
  dup slab-count {: from :}  s\" \n" learned+  bodies+ slots+
  dup slab-count from - u>decimal 2>r learned-word learned+ 2r> learned+ drop ;
: misled? ( -- flag ) wl wl-taught @ ks-others-met# wl wl-others @ <> and ;
: misled-text ( -- c-addr u ) s" what earlier attempts needed stands in its way" ;
: learned-told ( slab -- )
  false wl wl-noting !
  misled? if dup slab-clear misled-text learned+ drop else names-told then ;

\ ---- In the waiting process.
: bytes-said ( c-addr u -- n | -1 )   \ in the last line
  2dup learned-word string-prefix? 0= if 2drop -1 exit then
  learned-word nip /string field-number 0= if -1 then ;
: never-taught ( -- ) true wl wl-never ! ;
: never-taught? ( -- flag ) wl wl-never @ ;
: learned-none ( -- ) 1 wl wl-text units-anew  ks-others-met# wl wl-others ! ;
\ The last line says how long those before it are: what is left without them, and that.
: lines-said ( c-addr u -- rest# n )   \ one of them negative: it says no such thing
  2dup 10 after-last-char tuck bytes-said >r  - nip r@ -  r> ;
: learned-cut ( c-addr u -- c-addr u' )
  learned-none  2dup lines-said 2dup min 0< if 2drop exit then
  {: a u rest# n :}  a rest# + n wl wl-text slab-append drop  a rest# ;
: late? ( -- flag ) steady-us wl wl-until @ - 0> ;
lf-il order+
: learn-body ( c-addr u -- ) info-find ?dup if made drop then ;
order-
\ (Run after each step of the kernel's session, where a THROW leaves it whole.)
: ?enough ( -- ) late? if learned-enough throw then ;
: asked-for ( names -- code ) ['] ks-need-names catch dup if nip then ;
: ?forgotten ( code -- )   \ no answer is left that the next question would find
  if true else cl-ok? 0= then if cl-forget then ;
: brought ( name -- )   \ taken; the constant and what it needs, or a part of that
  mk-empty-array swap array-push  dup asked-for  swap dec  dup ?forgotten
  true wl wl-taught !  dup learned-enough <> and throw ;
: more-slots? ( -- flag ) ks-slots# slots-most < ;
: learn-constant ( c-addr u -- )
  dotted dup kenv-finds 0<> more-slots? and if brought else dec then ;
\ xt ( c-addr u -- ) on the name of each line that begins with kind.
: learned-line ( kind kind# xt c-addr u -- kind kind# xt )
  late? if 2drop exit then  {: kind kind# xt a u :}  kind kind# xt
  a u kind kind# string-prefix? if a u kind# /string xt execute then ;
: kind-each ( kind kind# xt -- ) wl wl-text slab-data ['] learned-line lines-each 3drop ;
: names-asked ( -- ) constant-kind ['] learn-constant kind-each ;
: session-taught ( kenv -- )   \ it is entered
  ['] ?enough ks-after!  ['] names-asked ks-apart  0 ks-after!  ks-leave ;
: constants-learned ( -- )
  never-taught? if exit then  file-kenv ?dup 0= if exit then
  dup ks-enter ok? if session-taught else drop then ;
: ?session-whole ( -- ) ks-broken? if exit-fault process-end then ;
: lines-learned ( -- )
  steady-us learn-us + wl wl-until !
  body-kind ['] learn-body kind-each  constants-learned  wl wl-text slab-clear
  ?session-whole ;
: learn ( -- ) wl wl-text slab-count if lines-learned then ;
bridge-close
base !
