\ bin/leanforth elab --kept [the options of elab] FILE.lean: one file, with the proofs
\ of its imports kept between runs (ADR 0029; docs/user/ELAB.md, "Kept proofs"), for the
\ time in which a proof is being written. It is the run of a list of one file
\ (cli/elab-all.fs), as final-run.fs's is, and so no process that ran code of the file
\ gives the verdict. An imported theorem whose proof this LeanForth has accepted in an
\ earlier run, over the very same module files, is given to the kernel by its statement;
\ everything else is checked. The report says how many proofs were believed, and from
\ which days.
\
\ Whatever is wrong with the file of kept proofs (cli/kept-run.fs says where it is), the
\ run goes on without it and says so in a line; nothing is accepted or refused for that.
\ (Something else in its place ends a run with --kept by name, status 4: elab-all.fs.)
\
\ Whether this is the way of a run without a switch too, kept-unasked? says, and nothing
\ else does. If so, then not where the run asks for something that does not go with it or
\ the system makes no copies: there, and with --no-kept, the file is checked as elab.fs's
\ elab-one does, and a list as elab-all.fs does.
\
\ What this way cannot answer for one file (two proofs of one theorem over different
\ axioms, a check of the imports that ended in a fault) the run with --no-kept answers, in
\ a process of its own, whose report and status are this run's. The file's code runs twice
\ then, and the process that ran it gives the verdict: a line after the report says so.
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
: both-ways? ( -- flag ) keeps? el el-no-kept @ and ;
: ?kept-options ( -- )
  both-ways? s" --no-kept" ?with
  ?list-options  final-run? s" --final, which believes nothing of an earlier run" ?with
  el el-trust @ s" --trust-imports" ?with  times? s" --times" ?with
  packed? if usage then  ?olean ;
: ?kept-copies ( -- )
  s" this system makes no copies of a process: --kept cannot be used here"
  ?copies-there ;
\ THE DEFAULT. True: a run without a switch is one with --kept; false: with --no-kept.
\ (docs/user/ELAB.md says which in one sentence, held to this by tests/cli/elab-kept.fs.)
: kept-unasked? ( -- flag ) false ;
\ Whether a run without a switch can be one with --kept: nothing asked for forbids it.
\ (What is refused then is refused in words that name no switch that was not given.)
: kept-goes? ( -- flag )
  final-run? el el-trust @ or times? or packed? or el el-convert @ or
  al al-separate @ or  to-lf? el el-all @ 0= and or  0= process-copies? and ;
: (kept-default) ( -- )
  keeps? el el-no-kept @ or if both-ways? s" --no-kept" ?with exit then
  kept-goes? kept-unasked? and dup el el-kept !
  list-options? and el el-all @ 0= and without-list ;
' (kept-default) is kept-default

\ ---- The run that answers where this one cannot.
: plain-command ( -- c-addr u )
  bytes-new al al-launcher 2@ word+ s"  elab --no-kept " byte+  options+
  0 item dup its-own+ it-file @ string-text word+ bytes$ ;
\ (One that a signal ended, or that has no status of elab's, answered nothing.)
: answer-status ( wait-status -- n )
  status-code 0= if exit-fault exit then  dup exit-not-leans > if drop exit-fault then ;
\ (Set apart: two proofs. Not done: the check of the library threw.)
: unanswered? ( item -- flag )
  dup it-alone @ swap it-state @ it-done <> or ;
: why-again ( item -- c-addr u )
  it-alone @ if s" two of its modules may prove one theorem over different axioms"
  else s" the check of the imports ended in a fault" then ;
: again-said ( item -- )   \ (not in the report, which is the other run's)
  s" leanforth elab: " stderr write-file drop  why-again stderr write-file drop
  s" ; checking again without kept proofs" stderr write-line drop ;
: j-kept-begun ( -- )
  j-open s" leanforth-elab-kept" s" format" j-text s" 0.1" s" version" j-text
  kept-path s" file" j-text ;
: j-again ( -- ) j-kept-begun  0 item why-again s" checkedAgain" j-text  j-close ;
: t-again ( -- )
  ." checked twice, and the file's code ran twice: " 0 item why-again type
  ." ; the report above is of the second run, without kept proofs, by the process that"
  ."  ran the code" cr ;
: plain-instead ( -- )   \ its report is printed by itself
  0 item read-out? if read-out-why exit-undecided fail then
  ?launcher  0 item again-said  stdout flush-file drop
  plain-command system  $? answer-status  ['] j-again ['] t-again reported
  dup cli-code!  true el el-ended !  ?dup if elab-stop then ;

\ ---- After the report: whether there is something for the next run.
: none-why ( -- c-addr u )   \ why nothing is kept, or an empty text
  unwritten-why dup kept-any? or parts-good good# or 0= if
    2drop s" no proof of an imported theorem was checked" then ;
: j-keeping ( -- )
  j-kept-begun  none-why dup if s" notKept" j-text else 2drop then  j-close ;
: t-keeping ( -- )
  none-why dup if ." no checked proof is kept: " type cr exit then  2drop
  kept-any? if ." the checked proofs are" else ." the list of good module files is" then
  ."  kept for the next run in " kept-path .text cr ;
: kept-told ( -- ) keeping-ended  ['] j-keeping ['] t-keeping reported ;
: one-kept ( -- )
  output-numbered ?output  run-numbered json-tools-made  one-listed
  one-at-a-time ?kept-copies
  in-this-run  0 item unanswered? if plain-instead exit then
  0 item one-told  kept-told  0 item one-ended ;
: all-kept ( -- )
  ?options list-begun ?kept-copies built-found ?outputs ?folder-held
  in-this-run ?rest-alone  all-told  kept-told  all-ended ;
: (elab-kept) ( -- ) ?kept-options  el el-all @ if all-kept else one-kept then ;
' (elab-kept) is elab-kept
bridge-close
base !
