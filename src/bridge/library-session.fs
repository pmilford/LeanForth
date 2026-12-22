\ A library checked in one session of the kernel (ADR 0025, slice 1): the constants of
\ Lean 4.35.0's module files, module by module in import order, each checked once by the add
\ path's session (bridge/session.fs) as an imported constant is, over the library slots
\ before it. A module is read when its turn comes, after every module it imports. On the
\ trust boundary as session.fs is: a constant is accepted only by the kernel. No code of a
\ module is run.
\
\ A constant is found by its name among the modules read so far. Of two equal theorems of
\ one name (module-parts.fs's same-theorem?) the first is checked and stands for both; any
\ other two constants of one name end the run as not supported, as check --olean does, so
\ that no constant is checked over another one than its module means. Unsafe and partial
\ constants are left out.
\
\ Words (lf-bridge):
\   lib-run ( c-addr u path-addr path-u each -- outcome )  the module c-addr u (a dotted
\       name) and all it imports, from the folders of the path (mp-in-path's; the texts
\       borrowed during the run). each ( name flag -- ) runs after each constant that is
\       not left out: true, accepted (now or with an earlier one), or false: cl-outcome,
\       cl-culprit and cl-reason say why not, and the run goes on. Ok when every module was
\       gone through or lib-stop was called; else why it ended (lib-why).
\   lib-stop ( -- )  from each: no further constant
\   lib-why ( -- s | 0 )  why the run ended early, a String (borrowed until lib-free)
\   lib-broken? ( -- flag )  a check threw: the session took no more, and that ended it
\   lib-free ( -- )  the session closed, the modules let go
\ mp-modules, mp-twins (module-parts.fs) and cl-done (closure.fs) count the modules read,
\ the theorems met again and the constants checked.
\
\ Example:  s" Init" s" /path/lib/lean" ' 2drop lib-run .  cl-done .  lib-free
\
\ State: one context record, lib, and the session's; one run at a time in a context.

base @ decimal
require ./module-parts.fs
require ./session.fs

bridge-open
lf-bridge-private set-current
begin-structure /lib
  2 cells +field lib-path   \ the folders of the module files (the caller's text)
  field: lib-each           \ the caller's hook
  field: lib-stopped        \ true: lib-stop was called
end-structure
/lib context-record: lib

lf-bridge set-current
: lib-stop ( -- )
  true lib lib-stopped !  s" stopped" msg-new outcome-unknown cl-refuse ;
: lib-why ( -- s | 0 ) cl-reason ;
: lib-broken? ( -- flag ) ks-broken? ;
\ (The session counts down the constants it holds: closed before their memory goes.)
: lib-free ( -- ) ks-close 0 0 0 ks-over! mp-free lib /lib erase ;
' lib-free context-teardown

lf-bridge-private set-current
: in-library ( mod -- s ) lib lib-path 2@ mp-in-path ;
: met-twice ( name number -- )
  clash-text outcome-unsupported cl-refuse ;
: library-finds ( name -- cinfo | 0 ) mp-find 0= if 0 then ;
: tell ( name flag -- ) lib lib-each @ execute ;
\ A constant refused is told and the closure goes on, unless the session takes no more.
: refused-one ( name -- )
  false tell  lib lib-stopped @ ks-broken? or 0= if cl-again then ;
\ (Opened at the first constant, over Eq and the quotient when the modules read have them.)
: session-begun ( -- ) kss-open? 0= if 0 ks-enter refused then ;
: checked-one ( name -- )
  dup library-finds left-out? if drop exit then
  session-begun dup ks-dump cl-ok? if true tell else refused-one then ;
\ After each module read: its constants in the index, then checked.
: module-checked ( -- )
  mp-index cl-ok? 0= if exit then
  mp-modules 1- md@ dup md-shaped? if md-names ['] checked-one ok-each else drop then ;
: none-mine ( name -- flag ) drop false ;
: begun ( path-addr path-u each -- )
  lib-free lib lib-each ! lib lib-path 2!
  ['] library-finds ['] ks-library? ['] none-mine ks-over!
  ['] in-library ['] 2drop ['] met-twice mp-start
  ['] module-checked mp-each-read! mp-first-kept
  ['] mp-find ['] none-pass ['] cl-at-once cl-start ;
: read-all ( c-addr u -- )
  2dup dotted-gap? if 2drop s" ill-formed import" msg-new invalid exit then
  dotted dup mp-read dec ;
lf-bridge set-current
: lib-run ( c-addr u path-addr path-u each -- outcome )
  begun read-all lib lib-stopped @ if outcome-ok else cl-outcome then ;
bridge-close
base !
