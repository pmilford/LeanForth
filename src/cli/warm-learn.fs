\ What an attempt of bin/leanforth warm needed and its waiting process did not have, made
\ ready there for the next attempts (docs/user/WARM.md; docs/design/SPEED_AFTER_LOADING.md,
\ step 4): Lean's functions, which are compiled at their first use, and the constants of
\ the imports that the kernel's session here was given. Else each attempt does it again.
\ Untrusted, and only on the side that runs code: no verdict rests on this session.
\
\ An attempt runs the code of its text, so what it says is not believed: it hands over
\ names, and all that a name can do here is what a text that uses it does, to compile a
\ function of the seeds or to take in a constant of the imports. An unknown name does
\ nothing. The names are the last part of the attempt's message, which is the text for
\ the checking process else: a line feed, a line each, "f NAME" a function and "c NAME" a
\ constant, and then "learned BYTES". learned-cut takes them off.
\
\ Words (lf-bridge-private, for cli/warm-attempt.fs):
\   learning-begun ( -- )  in an attempt's copy, before its text: from now on is noted
\       what is made for the first time
\   learned-told ( slab -- )  after it: the names at the end of a slab of bytes
\   learned-cut ( c-addr u -- c-addr u' )  in the waiting process: a message without them;
\       they are kept for learn, until the next message
\   learn ( -- )  what they name made ready, for a second at most: this process answers
\       nobody meanwhile. A THROW leaves it unfit to go on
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
begin-structure /wl
  field: wl-noting              \ true: this process is an attempt's
  field: wl-from                \ the slots of the kernel's session before it
  /slab +field wl-bodies        \ the functions compiled since: their records
  /slab +field wl-text          \ the lines cut off
  field: wl-until               \ when to stop, by steady-us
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
: told-line+ ( slab c-addr u kind-addr kind-u -- slab )
  2swap 2>r learned+ 2r> learned+ s\" \n" learned+ ;
lf-il order+
: learned-body+ ( slab info -- slab ) info-name@ s" f " told-line+ ;
order-
: constant+ ( slab name -- slab )
  s" " msg-new over msg-name+ {: name s :}
  name s string-text name-is? if s string-text s" c " told-line+ then  s dec ;
\ (The slots of an inductive block have no owner: what uses it brings it.)
: slot+ ( slab d -- slab )
  dup ks-library? if ks-owner ?dup if info-name constant+ then else drop then ;
: slots+ ( slab -- slab )
  ks-slots# wl wl-from @ learn-most + min wl wl-from @ ?do i slot+ loop ;
: learned-told ( slab -- )
  false wl wl-noting !  dup slab-count {: from :}  s\" \n" learned+
  wl wl-bodies slab-data cells bounds ?do i @ learned-body+ 1 cells +loop  slots+
  dup slab-count from - u>decimal 2>r s" learned " learned+ 2r> learned+ drop ;

\ ---- In the waiting process.
: bytes-said ( c-addr u -- n | -1 )   \ in the last line
  2dup s" learned " string-prefix? 0= if 2drop -1 exit then
  8 /string field-number 0= if -1 then ;
: learned-cut ( c-addr u -- c-addr u' )
  1 wl wl-text units-anew  2dup 10 after-last-char {: a u last last# :}
  last last# bytes-said {: n :}  u last# - n - {: rest# :}
  a u  n 0< rest# 0< or if exit then
  drop rest#  a rest# + n wl wl-text slab-append drop ;
: late? ( -- flag ) steady-us wl wl-until @ - 0> ;
lf-il order+
: learn-body ( c-addr u -- ) info-find ?dup if made drop then ;
order-
: learn-constant ( c-addr u -- )
  mk-empty-array -rot dotted array-push  dup ks-need-names dec  cl-again ;
\ xt on the name of each line of that kind.
: kind-each ( kind xt -- )
  {: kind xt :}  wl wl-text slab-data begin dup late? 0= and while
    2dup 10 before-char {: line line# :}
    line# 2 > if line c@ kind = if line line# 2 /string xt execute then then
    10 after-char repeat 2drop ;
: constants-learned ( -- )
  file-kenv ?dup 0= if exit then  ks-enter ok? 0= if exit then
  [char] c ['] learn-constant kind-each  ks-leave ;
: learn ( -- )
  wl wl-text slab-count 0= if exit then  steady-us learn-us + wl wl-until !
  [char] f ['] learn-body kind-each  constants-learned
  wl wl-text slab-clear  ks-broken? if exit-fault process-end then ;
bridge-close
base !
