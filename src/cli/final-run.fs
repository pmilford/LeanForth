\ bin/leanforth elab --final [--rested-on LIST] [the options of elab] FILE.lean: the final
\ run of one file (ADR 0029 K17; docs/user/ELAB.md, "The final run"), for when its author
\ thinks that it is proved. It is the run of a list of one file (cli/elab-all.fs):
\   - this process, started for the file alone, reads the seeds (by their index, which
\     LeanForth knows), the file and every module that it imports, and runs no code of the
\     file; beside the next one it makes the index of the modules, of what it has read;
\   - a copy of it runs Lean's code on the file and hands over what that declares;
\   - another copy, which ran none of it, checks all of that and every constant of the
\     imports that it uses, taking no check from elsewhere, and gives the report.
\ Nothing is taken on trust, a proof with `sorry` or an axiom of its own gives status 6
\ (--strict-axioms), and no result of an earlier run is used. The report ends with what
\ the run rested on (cli/rested-on.fs), written to LIST when that is asked for.
\ A list of files with --final starts this command once for each.
\ With -o the copy that runs the file's code leaves the parts of the module file, and this
\ process puts them into place, last of all: when the check has accepted the file and LIST
\ is written. Or the list's does, by this file's status, when a list started it.
\
\ Where the system makes no copies of a process there is no final run: status 2.
\
\ Entry: elab.fs's elab-final. State: elab-all.fs's and rested-on.fs's.

base @ decimal
require ./elab-all.fs
require ./rested-on.fs

bridge-open
lf-bridge-private set-current
\ ---- The command line.
: list-options? ( -- flag )   \ one that belongs to a list of files
  al al-spare @ al al-separate @ or al al-compare @ or
  al al-megabytes @ or al al-seconds @ or
  al al-results 2@ nip or 0<> ;
: without-list ( flag -- )   \ true: such an option, or --jobs, where it has no use
  s" --jobs goes with --final, --kept or a list, and a list's options with --all"
  ?malformed ;
\ (The process that ran the file's code checks its imports there: it makes no copies.)
: (?plain-options) ( -- ) al al-jobs @ 0<> list-options? or without-list ;
' (?plain-options) is ?plain-options
: unwritable-list ( -- ) s" --rested-on: cannot write '" el el-rested cannot-use ;
: list-emptied ( -- )
  el el-rested 2@ 2dup stream? if 2drop exit then
  w/o create-file if unwritable-list then  close-file drop ;
\ (Emptied before the run: what an earlier one wrote is not taken for this one's. Whether
\ it is a part of the module file is asked then, when the system knows it. Written whole
\ at the end, over nothing but an empty file or such a list.)
: rested-met ( -- )
  s" --rested-on: the run itself reads or writes the file '" el el-rested cannot-use ;
: ?rested-apart ( made? -- )
  el el-rested 2@ over-part ?dup if el el-rested 2@ rot made-gone rested-met then drop ;
: earlier-list? ( c-addr u -- flag ) list-start starts-with? ;
: ?earlier-list ( c-addr u -- )
  ['] earlier-list? -rot may-write? 0= if
    s" --rested-on: there is another file '" el el-rested cannot-use then ;
: ?rested-file ( -- )
  el el-rested 2@ dup 0= if 2drop exit then  2dup absent? {: made? :}
  2dup el el-file 2@ same-file? if rested-met then  ?earlier-list
  list-emptied  made? ?rested-apart ;
: ?final-options ( -- )
  list-options? if usage then  ?final  false al al-separate !
  times? if s" --times is not given with --final" exit-malformed fail then
  output-numbered ?output ?rested-file ?olean ;

\ ---- The run.
: one-listed ( -- )
  /item al al-items slab-open ?room
  el el-file 2@ item+  compare? if el el-olean 2@ msg-new 0 item it-built ! then
  output? packed? 0= and if output-file msg-new 0 item it-output held! then ;
: ?copies-there ( c-addr u -- )   \ else why there is no such run
  copies? if 2drop else exit-undecided fail then ;
: one-at-a-time ( -- )   \ the file's own two copies; --jobs' number is the helpers'
  al al-jobs @ al al-helpers !  1 al al-jobs ! ;
: ?copies-made ( c-addr u -- ) one-at-a-time ?copies-there ;
: ?final-copies ( -- )
  s" this system makes no copies of a process, so there is no final run here"
  ?copies-made ;

\ ---- Its report: what the file printed, the check's report, what it rested on.
: list-written ( c-addr u -- )
  el el-rested 2@ nip 0= if 2drop exit then
  ['] earlier-list? el el-rested 2@ text-written if unwritable-list then ;
: j-gforth ( -- )
  version-string s" gforth" j-text
  true gforth-file s" gforthProgramSha256" j-text
  false gforth-file s" gforthImageSha256" j-text ;
: j-rested ( hash-addr hash-u -- )
  j-open s" leanforth-elab-rested-on" s" format" j-text s" 0.1" s" version" j-text
  rested# s" files" j-n  rested-opened# s" filesOpened" j-n  s" listSha256" j-text
  j-gforth j-close ;
: t-gforth ( -- )
  ." Gforth " version-string type ." : program " true gforth-file type
  ." , image " false gforth-file type cr ;
: t-meaning ( -- )
  ." (The number says something only when a final run on another machine gives the same "
  ." one over as many files. Which files were opened while the file's code ran is the "
  ." word of the process that ran it, and they were read after it. What is said of "
  ." Gforth is of this machine and not in it.)" cr ;
: t-opened# ( -- )
  rested-opened# ?dup if
    ." , and " .decimal ."  more that were opened while the file's code ran" then ;
: t-rested ( hash-addr hash-u -- )
  ." rested on " rested# .decimal ."  files" t-opened#
  ." ; SHA-256 of their list: " type
  el el-rested 2@ dup if ."  (" .text ." )" else 2drop then cr  t-gforth t-meaning ;
\ (A run that stopped has no verdict on the file, and its reason can name a path: it has
\ no list.)
: stopped-short? ( c-addr u -- flag ) stopped-mark string-prefix? ;
: t-no-list ( -- )
  ." the run stopped early: there is no list of what it rested on" cr ;
\ All that the list names is known when the file's process has ended, which is before its
\ check begins: the files are read beside the check, by this process, which would wait; or
\ at the end, when there was no check.
: no-more ( item -- ) rested-end  it-units slab-data rested-opened ;
: ?no-more ( item -- ) rested-whole? if drop else no-more then ;
: rested-told ( item -- )
  dup ?no-more  dup it-record @ string-of rot it-status @ rested-list
  2dup list-written  digest$ ['] j-rested ['] t-rested reported ;
: rested-reported ( item -- )
  dup it-short @ string-text stopped-short?
  if drop json? 0= if t-no-list then else rested-told then ;
: one-begun ( item -- )
  it-printed @ string-of type  true el el-elaborating !  .begin
  json? 0= final-run? and if .final-run then ;
: one-ended ( item -- )   \ with the file's own status
  it-status @ cli-code!  true el el-ended !  cli-worst @ ?dup if elab-stop then ;
\ What became of the module file: known only when all else is reported.
: one-placed ( item -- )
  dup it-output @ 0= if drop exit then
  json? if it-written else it-told then @ string-of type ;
\ (Of a final run nothing is known of it yet: one-settled.)
: one-told ( item -- )
  dup one-begun  dup it-record @ string-of type  dup one-placed
  it-short @ counted el el-short ! ;
: one-settled ( item -- )
  dup it-status @ over output-settled over it-status !  one-placed ;
: one-judged ( item -- ) dup one-told rested-reported ;   \ all but the module file
\ Run; after a THROW no part of the module file is there, nor a partial. (The report of
\ that stop says so: elab.fs's stop-unwritten.)
: or-none-left ( i*x xt -- j*x )
  catch ?dup if output-here? if output-adopt output-drop then throw then ;
: one-reported ( item -- )
  dup ['] one-judged or-none-left  dup one-settled one-ended ;
: (elab-final) ( -- )
  ?final-options  run-numbered json-tools-made  one-listed ?final-copies
  rested-begin rested-own  ['] ?no-more al al-beside !  ['] in-this-run or-none-left
  0 item one-reported ;
' (elab-final) is elab-final
bridge-close
base !
