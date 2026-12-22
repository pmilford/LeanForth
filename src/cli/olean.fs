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
\ W written for the kernel, T theorems in two modules (the later checked, the earlier's
\ proof not)"; after the report, "left out: ..." the unsafe and partial constants by
\ kind. With --json both go to stderr, so that stdout is the JSON report alone. A refused
\ run always says why (stderr with --json): "error: module files: " and the writer's
\ reason, which names the constant; and the reader's own error, as an export's, when the
\ stage refused a record or the writer has no reason; then the report of a run whose
\ records could not be read.
\
\ The snapshot's identity (ck-identity!) is the text "leanforth module files 2", the
\ build's Lean githash, then one line per file read (a module's .olean, .olean.server and
\ .olean.private: the constants come from the last), in the order read: its path in DIR,
\ its size in bytes and SHA-256 ("file Init/Prelude.olean 1234 ab12..."); that text is
\ its manifest too. A file that cannot be hashed refuses the run. The files are read a
\ second time for it: one changed between the two readings is not noticed.
\
\ State: none of its own (the writer's context record, check-run's ck-state); the
\ identity, a Lean String, lives on the return stack of olean-checked.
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
: olean-error ( c-addr u -- ) ." error: module files: " type ;
\ Whether the reader refused, with an error of its own: a record, the sealing or the feed.
: olean-stage-error? ( -- flag ) ck-stage stage-error 2>r 2drop drop 2r> nip 0<> ;
: olean-reader-error? ( -- flag ) olean-stage-error? ck-phase-failed ck-staging <> or ;
: olean-writer-why ( -- )
  mx-reason ?dup if string-text olean-error cr exit then
  olean-reader-error? 0= if s" the records could not be made: " olean-error
    ck-read-outcome outcome-text type cr then ;
: olean-why ( -- )
  olean-writer-why olean-reader-error? if ck-read-outcome cli-fed-unread then ;
\ A file's path in the folder of --lean-path that it was read from.
: olean-under? ( c-addr u dir dir-u -- flag ) {: a u dir n :}
  u n > if a n dir n compare 0=  a n + 1 s" /" compare 0= and else false then ;
: olean-in-folder ( c-addr u -- c-addr' u' )
  {: a u :} cli-lean-path begin
    2dup [char] : before-char a u 2over olean-under?
    if nip nip nip a u rot 1+ /string exit then
  2drop [char] : after-char dup 0= until 2drop a u ;
\ The identity: a line per file read, its path in DIR, size and SHA-256.
: olean-nl ( s -- s' ) s\" \n" msg+ ;
: olean-sha+ ( s -- s' ) ck-digest cli-hex sha256-hex cli-hex 64 msg+ ;
: olean-sized ( s -- s' ) ck-file ckf-bytes 2@ d>s msg-u+ s"  " msg+ olean-sha+ ;
: olean-hashed ( s c-addr u -- s' )
  olean-in-folder 2>r s" file " msg+ 2r> msg+ s"  " msg+
  olean-sized olean-nl ;
\ The lines of its own, on stdout, or on stderr with --json.
: olean-err ( xt -- ) cli-json? if stderr outfile-execute else execute then ;
: (olean-unhashed) ( c-addr u -- )
  olean-error ."  could not be read again for its SHA-256" cr ;
\ A file's line added; 0, said once, when a file cannot be hashed.
: olean-file ( s|0 file -- s'|0 )
  over 0= if drop exit then string-text 2dup ck-sha-file ok? if olean-hashed exit then
  ['] (olean-unhashed) olean-err dec 0 ;
: olean-identity ( -- s | 0 )
  s" leanforth module files 2" msg-new olean-nl s" githash " msg+ 0 box get-githash
  tuck string-append swap dec olean-nl
  ['] olean-file mx-each-file ;
: (olean-read.) ( -- )
  ." module files: " mx-modules .decimal ."  modules from " cli-lean-path type ." : "
  mx-constants .decimal ."  constants, " mx-written .decimal ."  written for the kernel, "
  mx-duplicates .decimal
  ."  theorems in two modules (the later checked, the earlier's proof not)" cr ;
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
\ The records read, of the identity s: the regions let go, then checked and reported as
\ cli-library-run's.
: olean-checked ( s -- )
  mx-free >r r@ string-text ck-identity! cli-streaming ck-check cli-snapshot-save
  cli-fed-tally cli-fed-report olean-left. r> dec ;
\ Refused, the reason said: the code, the JSON report, a snapshot asked for not written.
: olean-refused ( -- )
  mx-free cli-fed-tally cli-json? if cli-fed-report else cli-saved. then ;
\ The run on the records the producer xt ( -- outcome ) gives the stage.
: olean-run-on ( xt -- )
  ck-produce ok? 0= if ['] olean-why olean-err olean-refused exit then
  olean-read. olean-identity ?dup if olean-checked else ck-unopened olean-refused then ;
: olean-run ( -- ) ['] olean-produce olean-run-on ;
: olean-command ( -- code ) cli-no-manifest ['] olean-run cli-fed-run ;
' olean-command is cli-olean-run
bridge-close
base !
