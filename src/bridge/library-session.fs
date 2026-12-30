\ A library checked in one session of the kernel (ADR 0025, slice 1): the constants of
\ Lean 4.35.0's module files, module by module in import order, each checked once by the
\ add path's session (bridge/session.fs) as an imported constant is, over the library
\ slots before it. A module is read when its turn comes, after every module it imports. On
\ the trust boundary as session.fs is: a constant is accepted only by the kernel. No
\ code of a module is run.
\
\ A constant is found by its name among the modules read so far. Of two equal theorems of
\ one name (module-parts.fs's same-theorem?) the first stands for both, and the second's
\ proof is checked too, by itself (second-proofs.fs); any other two constants of one name
\ end the run as not supported, as check --olean does, so that no constant is checked
\ over another one than its module means. (So a wrong proof of the first refuses the
\ name, though the second be right.) Unsafe and partial constants are left out, counted.
\
\ What is counted as accepted is what the kernel says (ks-accepted#). The others are
\ counted one by one as the run comes to them: left out, refused, or not checked; so the
\ counts can be compared with the number of constants met (lib-balanced?), and a caller
\ must do so before it reports them. The sum finds one error of the closure's marks, not
\ two that cancel out (an accepted constant told as refused, another never told); what is
\ counted as accepted is right even then, being the kernel's own count.
\
\ The session opens at the first constant, over Eq and the quotient if the modules read by
\ then have them. The order counts: a right type is refused when a block that wrongly
\ names it as its own comes before it, and is accepted when that block comes later. In a
\ library whose first module has none of them (a prelude module that imports nothing, read
\ before Init) the quotient is refused later, with what rests on it.
\
\ Words (lf-bridge):
\   lib-run ( c-addr u path-addr path-u each -- outcome )  the module c-addr u (a dotted
\       name) and all it imports, from the folders of the path (mp-in-path's; the texts
\       borrowed during the run). each ( name flag -- ) runs after each constant that is
\       not left out, once a name: true, accepted (now or with an earlier one), or false:
\       cl-outcome, cl-culprit and cl-reason say why not, and the run goes on; and once
\       more for each second proof that was refused, with false. Ok when
\       every module was gone through or lib-stop was called; else why it ended (lib-why).
\   lib-stop ( -- )  from each: no further constant is checked, no further module read;
\       each still runs for those of this module that were checked for an earlier one
\   lib-stopped? ( -- flag )  lib-stop was called in this run
\   lib-unread? ( -- flag )  the run ended before it had met every constant
\   lib-refused# ( -- n )  the constants told as refused; lib-left ( -- left ) those left
\       out (module-parts.fs's /left); lib-unchecked# ( -- n ) those of the modules read
\       that were not checked. Until lib-free.
\   lib-balanced? ( -- flag )  accepted, refused, left out and not checked add up to
\       lib-met# ( -- n ), the constants met, each name once
\   lib-why ( -- s | 0 )  why the run ended early, a String (borrowed until lib-free)
\   lib-broken? ( -- flag )  a check threw: the session took no more, and that ended it
\   lib-free ( -- )  the session closed, the modules let go
\ mp-modules and mp-twins (module-parts.fs) count the modules read and the theorems met
\ again.
\
\ Example:  s" Init" s" /path/lib/lean" ' 2drop lib-run .  ks-accepted# .  lib-free
\
\ State: one context record, lib, and the session's; one run at a time in a context.

base @ decimal
require ./module-parts.fs
require ./session.fs
require ./compare.fs
require ./second-proofs.fs

bridge-open
lf-bridge-private set-current
begin-structure /lib
  2 cells +field lib-path   \ the folders of the module files (the caller's text)
  field: lib-each           \ the caller's hook
  field: lib-stopped        \ true: lib-stop was called
  field: lib-unread         \ true: not every constant was met
  field: lib-met            \ the constants met, each name once
  field: lib-refused        \ those told as refused
  field: lib-skipped        \ those come to and not checked
  /left +field lib-out      \ those left out
end-structure
/lib context-record: lib

lf-bridge set-current
: lib-stop ( -- ) true lib lib-stopped ! ;
: lib-stopped? ( -- flag ) lib lib-stopped @ ;
: lib-unread? ( -- flag ) lib lib-unread @ ;
: lib-refused# ( -- n ) lib lib-refused @ ;
: lib-left ( -- left ) lib lib-out ;
: lib-unchecked# ( -- n ) lib lib-skipped @ ;
: lib-met# ( -- n ) lib lib-met @ ;
: lib-balanced? ( -- flag )
  ks-accepted# lib-refused# + lib-left left# + lib-unchecked# + lib-met# = ;
: lib-why ( -- s | 0 ) cl-reason ;
: lib-broken? ( -- flag ) ks-broken? ;
\ (The session counts down the constants it holds: closed before their memory goes.)
: lib-free ( -- ) seconds-free ks-close 0 0 0 ks-over! mp-free lib /lib erase ;
' lib-free context-teardown

lf-bridge-private set-current
: in-library ( mod -- s ) lib lib-path 2@ mp-in-path ;
: met-twice ( name number -- )
  clash-text outcome-unsupported cl-refuse ;
: met-new ( cinfo name -- ) drop 1 lib lib-met +! lib-left left+ ;
: tell ( name flag -- ) lib lib-each @ execute ;
\ A constant refused is told and the closure goes on, unless the session takes no more.
: refused-one ( name -- ) 1 lib lib-refused +!  false tell  kss-ready? if cl-again then ;
\ (Opened at the first constant, over Eq and the quotient when the modules have them. One
\ that does not open refuses no constant: it ends the run.)
: session-begun ( -- ) kss-open? 0= if 0 ks-enter refused then ;
: asked ( name cinfo -- )
  over ks-dump must-be-written cl-ok? if true tell else refused-one then ;
: skipped+ ( n -- ) lib lib-skipped +! ;
\ Whether the run still asks for this one: not after it ended; once stopped, only when it
\ was met before.
: to-ask? ( cinfo -- flag )
  cl-ok? if cl-known? lib-stopped? 0= or else drop false then ;
: askable? ( cinfo -- flag ) dup to-ask? if session-begun then to-ask? ;
: not-asked ( cinfo -- ) cl-written? 0= if 1 skipped+ then ;
: checked-one ( name -- )
  dup mp-found dup left-out? if 2drop exit then
  dup askable? if asked else nip not-asked then ;
\ The k-th constant of a module, when it is the one its name stands for.
: checked-at ( k number -- )
  2dup md@ md-names swap array-uget-borrowed dup 2over placed-at?
  if checked-one 2drop else drop second-met then ;
\ (After the run ended too: each is counted.)
: checked-all ( number -- )
  seconds-begin  dup md@ md-names array-size 0 ?do i over checked-at loop drop ;
: stopped-here ( -- ) lib-stopped? if s" stopped" msg-new outcome-unknown cl-refuse then ;
\ After each module read (its data are shaped): its constants in the index, then checked.
\ When the index is refused, or a part of the module that an importer reads does not agree
\ with the constants (ADR 0024 R9), those of the module met until then are not checked.
: to-check# ( -- n ) lib-met# lib-left left# - ;
: indexed# ( -- n ) to-check# mp-index to-check# swap - ;
: second-told ( name flag -- )
  if drop exit then false tell  kss-ready? if cl-again then ;
: seconds-checked ( -- ) lib-stopped? 0= if ['] second-told seconds-judged then ;
: module-checked ( -- )
  indexed#  cl-ok? if mp-modules 1- module-agrees then
  cl-ok? if drop mp-modules 1- checked-all  seconds-checked else skipped+ then
  stopped-here ;
: reader-set ( -- )
  ['] in-library ['] met-new ['] met-twice mp-start
  ['] module-checked mp-each-read! mp-first-kept ;
: begun ( path-addr path-u each -- )
  lib-free lib lib-each ! lib lib-path 2!
  ['] mp-found ['] ks-library? 0 ks-over!
  reader-set  mp-closure ;
\ (stopped-here's refusal is no failure; any other keeps its outcome.)
: run-outcome ( -- outcome )
  cl-outcome lib-stopped? over outcome-unknown = and if drop outcome-ok then ;
lf-bridge set-current
: lib-run ( c-addr u path-addr path-u each -- outcome )
  begun 2dup mp-read-named mp-last? run-outcome tuck ok? and 0= lib lib-unread ! ;
bridge-close
base !
