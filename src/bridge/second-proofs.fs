\ The second proofs of a library's theorems. Lean lets two modules hold one theorem (equal
\ type, universe parameters and "all" list, module-parts.fs's same-theorem?), and a
\ session of the kernel has one slot for a name: the first one's. A module may be called
\ accepted only when its own proof was checked too, so the later one's proof is a step of
\ its own here, under a name that no file can write, over the library's slots alone. No
\ later step finds that slot; the name goes on to mean the first. On the trust boundary:
\ what is not looked at here is told as checked.
\
\ A later theorem whose proof is the first's, too, is that same constant (compare.fs's
\ one-constant?), and nothing is left to check.
\
\ A proof may use other constants of its own module, and those were checked over the first
\ theorem's slot. So `tw := helper` beside `helper := tw`, in a module that imports or
\ follows another `tw`, passes the kernel, though in the module the two hold each other
\ up. Lean's module files have no such pair; a forged one can. The kernel's own record of
\ what each step used says it: from the proof's slot over those made for this module, a
\ later theorem standing for its first one, no way may lead back to the name.
\
\ Words (lf-bridge):
\   seconds-begin ( -- )  before a module's constants are checked: the slots made from now
\       on are its own
\   second-met ( k number -- )  constant k of that module (module-parts.fs), whose name
\       has its place in an earlier one, is a theorem met again
\   seconds-judged ( each -- )  after all the module's other constants: the proof of each
\       one met since seconds-begin, unless it is the first's. each ( name flag -- ) runs
\       for each such proof: true, accepted; false: closure.fs's cl-outcome, cl-reason and
\       cl-culprit say why not, until cl-again, which each must call to go on
\   seconds-met# ( -- n )  the proofs met that are not the first's; seconds-judged#
\       ( -- n ) those of them that were told to each; seconds-refused# ( -- n )
\   seconds-each ( i*x xt -- j*x )  xt ( i*x name number d -- j*x ) for each proof
\       accepted, of that module, its slot d
\   seconds-free ( -- )
\
\ Example (bridge/library-session.fs):
\   seconds-begin  0 number second-met  ' told seconds-judged
\
\ State: one context record, sp, over session.fs's session and module-parts.fs's index.

base @ decimal
require ../lib/memo.fs
require ../lib/slab.fs
require ./session.fs
require ./compare.fs

bridge-open
lf-bridge-private set-current
begin-structure /second
  field: sd-at   field: sd-module   \ which constant of which module
  field: sd-first                   \ the slot of its name, -1: refused
  field: sd-own                     \ the slot of its own step, -1: none, or not accepted
end-structure
begin-structure /sp
  /slab +field sp-all       \ every second proof of the run that is not the first's
  field: sp-new             \ the first of them of this module
  field: sp-from            \ the session's first slot of this module's own
  field: sp-judged   field: sp-refused
  /memo +field sp-stands    \ a first one's slot -> 1 + the slot of the second's step
  /memo +field sp-seen      \ 1 + a slot -> 1: the way back went through it
  field: sp-goal    field: sp-back   \ the slot looked for, and whether it was met
end-structure
/sp context-record: sp
lf-bridge set-current
: seconds-free ( -- )
  sp sp-all slab-free  sp sp-stands memo-free  sp sp-seen memo-free  sp /sp erase ;
' seconds-free context-teardown
: seconds-met# ( -- n ) sp sp-all slab-count ;
: seconds-judged# ( -- n ) sp sp-judged @ ;
: seconds-refused# ( -- n ) sp sp-refused @ ;
lf-bridge-private set-current
: second@ ( n -- a-addr ) sp sp-all slab-at ;
: second-cinfo ( second -- cinfo )
  dup sd-at @ swap sd-module @ md@ md-constants swap array-uget-borrowed ;
: second-name ( second -- name ) second-cinfo info-name ;
: new-each ( i*x xt -- j*x )   \ xt ( i*x second -- j*x ) on this module's
  {: xt :}  seconds-met# sp sp-new @ ?do i second@ xt execute loop ;

\ The one that has the name's slot; of a name without one, the one that the index has.
: first-one ( name -- cinfo ) dup ks-library-of ?dup if nip else mp-found then ;
lf-bridge set-current
: seconds-begin ( -- )
  sp sp-all slab-live? 0= if /second sp sp-all slab-open ?room then
  seconds-met# sp sp-new ! ks-slots# sp sp-from !
  sp sp-stands memo-free  1 1 sp sp-stands memo-init ?room ;
: second-met ( k number -- )
  sp sp-all slab-claim-one ?room {: s :}
  s sd-module !  s sd-at !  -1 s sd-first !  -1 s sd-own !
  s second-cinfo dup info-name first-one one-constant?
  if sp sp-all slab-drop then ;

lf-bridge-private set-current
\ ---- Its step: the theorem under another name, a number (0 and 1 are session.fs's and
\ ask.fs's).
: apart-name ( -- name ) 0 box 2 box name-mk-num ;
: apart-thm ( cinfo -- cinfo' )   \ a new one; cinfo is borrowed
  cinfo-val {: val :}  apart-name {: n :}
  n counted val val-params counted val val-type counted cval-new
  val kind-thm val-value counted  n 0 box list-cons  thm-new
  dup kind-thm cinfo-new swap dec ;
: why-text ( second c-addr u -- s )
  2>r s" its proof in the module " msg-new swap sd-module @ mp-name@ msg-name+ 2r> msg+ ;
: kernel-text ( second outcome -- s )
  >r s"  is not accepted: " why-text r> outcome-text msg+
  ks-code ?dup if swap s"  (" msg+ swap lf-diag-name msg+ s" )" msg+ then ;
: needs-met ( cinfo -- )   \ (once refused, the second asks nothing)
  cinfo-val dup val-type ks-need  kind-thm val-value ks-need ;
: stepped-apart ( second -- outcome )
  second-cinfo apart-thm mk-empty-array swap array-push
  dup default-fuel ks-run-apart swap dec ;
: own-step ( second -- )
  {: s :}  s second-name ks-slot-of s sd-first !
  s second-cinfo needs-met  cl-ok? 0= if exit then
  s stepped-apart dup ok? if drop ks-slot s sd-own ! exit then
  s over kernel-text swap cl-refuse ;

\ ---- The way back.
: standing ( d -- d' )   \ what the name of slot d means in this module
  dup 0 sp sp-stands memo-or-0 ?dup if nip 1- then ;
: stands! ( second -- )
  dup sd-first @ 0< if drop exit then
  dup sd-own @ 1+  swap sd-first @ 0 sp sp-stands memo! ?room ;
: passed-by? ( d -- flag )   \ true from the second time on
  1+ dup 0 sp sp-seen memo-or-0 if drop true exit then
  1 swap 0 sp sp-seen memo! ?room  false ;
defer way-on ( d -- )
: way-to ( d -- )
  sp sp-back @ if drop exit then
  dup sp sp-goal @ = if drop true sp sp-back ! exit then
  standing dup sp sp-from @ < if drop exit then
  dup passed-by? if drop else way-on then ;
:noname ( d -- ) dup ['] way-to ks-deps  ['] way-to ks-looked ; is way-on
: comes-back? ( second -- flag )
  dup sd-first @ sp sp-goal !  false sp sp-back !
  sp sp-seen memo-free  1 1 sp sp-seen memo-init ?room
  sd-own @ way-on  sp sp-back @ ;
: ?comes-back ( second -- )
  dup sd-first @ 0< if drop exit then
  dup comes-back? if s"  comes back to it" why-text outcome-rejected cl-refuse
  else drop then ;

\ ---- Each in its turn: first every step, then the ways, which go over all of them.
: told ( each second -- each )
  {: each s :}  1 sp sp-judged +!
  cl-ok? 0= if 1 sp sp-refused +!  -1 s sd-own ! then
  s second-name cl-ok? each execute  each ;
: one-stepped ( each second -- each )
  kss-ready? 0= if drop exit then
  dup own-step  cl-ok? if stands! else told then ;
: one-way ( each second -- each )
  dup sd-own @ 0< cl-ok? 0= or if drop exit then  dup ?comes-back told ;
lf-bridge set-current
: seconds-judged ( each -- )
  cl-ok? if ['] one-stepped new-each ['] one-way new-each then drop ;
: seconds-each ( i*x xt -- j*x )
  {: xt :}  seconds-met# 0 ?do
    i second@ dup sd-own @ 0< if drop else
      dup second-name swap dup sd-module @ swap sd-own @ xt execute then loop ;
bridge-close
base !
