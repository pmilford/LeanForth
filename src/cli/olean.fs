\ check --olean MODULE --lean-path DIR (translation route slice 6d;
\ docs/user/COMMAND_LINE.md, "Lean's module files"; docs/development/MODULE_FILES.md,
\ "Constants written for the kernel"): cli/leanforth.fs's cli-olean-run. The constants of
\ MODULE's module files and of every module it imports, read from DIR by the runtime's
\ module file reader and written by the kernel bridge (bridge/module-export.fs's mx-run)
\ as an export's records into the checker's stage (check-run.fs's ck-produce), then
\ checked as an export is, reported as an export's check is, and saved with
\ --save-snapshot. The writer is untrusted: it gives the kernel records and never a
\ verdict; the constants it leaves out (unsafe and partial ones) are counted on the last
\ line, never reported as checked.
\
\ Lines of its own: before the check, "module files: N modules from DIR: C constants,
\ W written for the kernel, T theorems in two modules (the later kept, as Lean's
\ import)"; after the report, "left out: ..." the unsafe and partial constants by
\ kind. With --json both go to stderr, so that stdout is the JSON report alone. When
\ the writer refuses, "error: module files: " and its reason, then the report of a
\ run whose records could not be read.
\
\ The snapshot's identity (ck-identity!) is the text "leanforth module files 1", the
\ build's Lean githash, then one line per module, in import order: its name, its main
\ part's size in bytes and SHA-256 ("module Init.Prelude 1234 ab12..."); that text is
\ its manifest too.
\
\ State: none of its own (the writer's context record, check-run's ck-state); the
\ identity, a Lean String, lives on the return stack of cli-olean-run's word.
base @ decimal
require ../bridge/module-export.fs
require ./leanforth.fs

lf-rt order+ lf-rt-hooks order+
\ IO.userError (IO.Error's constructor 18, of its String): the text of the module file
\ reader's refusals (rt/region.fs), which mx-run's reason gives on.
: olean-user-error ( s -- e ) 18 ctor-1 ;
' olean-user-error is mk-io-user-error
order- order-

bridge-open forth-wordlist set-current
: olean-produce ( -- outcome ) cli-olean cli-lean-path ['] ck-stage-line mx-run ;
: olean-why ( -- ) mx-reason ?dup if ." error: module files: " string-text type cr then ;
\ The identity: a line per module, its main part's size and SHA-256.
: olean-nl ( s -- s' ) s\" \n" msg+ ;
: olean-sha+ ( s -- s' ) ck-digest cli-hex sha256-hex cli-hex 64 msg+ ;
: olean-sized ( s -- s' ) ck-file ckf-bytes 2@ d>s msg-u+ s"  " msg+ olean-sha+ ;
: olean-module ( s name -- s' )
  >r s" module " msg+ r@ msg-name+ s"  " msg+ r> mx-main-file dup string-text ck-sha-file
  swap dec ok? if olean-sized else s" unread" msg+ then olean-nl ;
: olean-identity ( -- s )
  s" leanforth module files 1" msg-new olean-nl s" githash " msg+ 0 box get-githash
  tuck string-append swap dec olean-nl
  ['] olean-module mx-each-module ;
\ The lines of its own, on stdout, or on stderr with --json.
: olean-err ( xt -- ) cli-json? if stderr outfile-execute else execute then ;
: (olean-read.) ( -- )
  ." module files: " mx-modules .decimal ."  modules from " cli-lean-path type ." : "
  mx-constants .decimal ."  constants, " mx-written .decimal ."  written for the kernel, "
  mx-duplicates .decimal
  ."  theorems in two modules (the later kept, as Lean's import)" cr ;
: olean-unsafe ( -- n ) 0 8 0 do i mx-unsafe + loop ;
: olean-left ( -- n ) olean-unsafe mx-partial + ;
: olean-others ( -- n ) olean-unsafe 1 mx-unsafe - 3 mx-unsafe - 0 mx-unsafe - ;
: olean-n. ( n c-addr u -- ) rot .decimal type ;
: (olean-safety.) ( -- )
  mx-partial s"  partial definitions, " olean-n.
  1 mx-unsafe s"  unsafe definitions, " olean-n. ;
: (olean-unsafe.) ( -- )
  3 mx-unsafe s"  unsafe opaque constants, " olean-n.
  0 mx-unsafe s"  unsafe axioms, " olean-n.
  olean-others s"  unsafe of the other kinds" olean-n. cr ;
: (olean-left.) ( -- )
  ." left out: " olean-left s"  unsafe or partial constants, not checked: " olean-n.
  (olean-safety.) (olean-unsafe.) ;
: olean-read. ( -- ) ['] (olean-read.) olean-err ;
: olean-left. ( -- ) ['] (olean-left.) olean-err ;
\ The records made, the regions let go, the check as cli-library-run's.
: olean-made ( -- outcome s|0 )
  ['] olean-produce ck-produce dup ok?
  if olean-read. olean-identity else ['] olean-why olean-err 0 then mx-free ;
\ The records checked and reported; refused, only the code (and the JSON report).
: olean-checked ( outcome -- ) drop cli-streaming ck-check cli-snapshot-save
  cli-fed-tally cli-fed-report olean-left. ;
: olean-refused ( outcome -- ) drop cli-fed-tally cli-json? if cli-fed-report then ;
: olean-run ( -- )
  olean-made >r r@ ?dup if string-text ck-identity! then
  dup ok? if olean-checked else olean-refused then r> ?dup if dec then ;
:noname ( -- code ) cli-no-manifest ['] olean-run cli-fed-run ; is cli-olean-run
bridge-close
base !
