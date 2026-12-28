\ bin/leanforth elab --kept [the options of elab] FILE.lean: one file, with the proofs of
\ its imports kept between runs (ADR 0029; docs/user/ELAB.md, "Kept proofs"), for the
\ time in which a proof is being written. It is the run of a list of one file
\ (cli/elab-all.fs), as final-run.fs's is, and so no process that ran code of the file
\ gives the verdict. An imported theorem whose proof this LeanForth has accepted in an
\ earlier run, over the very same module files, is given to the kernel by its statement;
\ everything else is checked. The report says how many proofs were believed, and from
\ which days.
\
\ Whatever is wrong with the file of kept proofs (cli/kept-run.fs says where it is), the
\ run goes on without it and says so in a line; nothing is accepted or refused for that.
\
\ Entry: elab.fs's elab-kept. State: elab-all.fs's and kept-run.fs's.

base @ decimal
require ./final-run.fs
require ./kept-run.fs

bridge-open
lf-bridge-private set-current
: refused-with-kept ( c-addr u -- )
  {: a u :}  s" --kept is not given with " msg-new a u msg+ string-text
  exit-malformed fail ;
: ?with ( flag c-addr u -- ) rot if refused-with-kept else 2drop then ;
: ?list-options ( -- )
  list-options? el el-all @ 0= and s" the options of a list of files" ?with
  al al-separate @ s" --separate" ?with ;
: ?kept-options ( -- )
  ?list-options  final-run? s" --final, which believes nothing of an earlier run" ?with
  el el-trust @ s" --trust-imports" ?with  times? s" --times" ?with
  packed? if usage then  ?olean ;
: ?kept-copies ( -- )
  s" this system makes no copies of a process: --kept cannot be used here"
  ?copies-there ;
\ (A check of the library that threw leaves no process to go on from.)
: ?one-done ( item -- )
  dup it-state @ it-done = if drop exit then
  s" the check of the imports ended in a fault; try without --kept" msg-new
  swap exit-fault swap lost ;

\ ---- After the report: whether there is something for the next run.
: none-why ( -- c-addr u )   \ why nothing is kept, or an empty text
  unwritten-why dup kept-any? or 0= if
    2drop s" no proof of an imported theorem was checked" then ;
: j-keeping ( -- )
  j-open s" leanforth-elab-kept" s" format" j-text s" 0.1" s" version" j-text
  kept-path s" file" j-text
  none-why dup if s" notKept" j-text else 2drop then  j-close ;
: t-keeping ( -- )
  none-why dup if ." no checked proof is kept: " type cr exit then  2drop
  ." the checked proofs are kept for the next run in " kept-path .text cr ;
: kept-told ( -- ) keeping-ended  ['] j-keeping ['] t-keeping reported ;
: one-kept ( -- )
  output-numbered ?output  run-numbered json-tools-made  one-listed
  1 al al-jobs !  ?kept-copies
  in-this-run  0 item ?one-done  0 item one-told  kept-told  0 item one-ended ;
: all-kept ( -- )
  ?options list-begun ?kept-copies built-found ?outputs
  in-this-run ?rest-alone  all-told  kept-told  all-ended ;
: (elab-kept) ( -- ) ?kept-options  el el-all @ if all-kept else one-kept then ;
' (elab-kept) is elab-kept
bridge-close
base !
