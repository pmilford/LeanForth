\ bin/leanforth elab with every step of the kernel's session staged in both ways (ADR 0030):
\ first without text, then, the step given back, as the lines of an export; the outcome, the
\ reason and every byte that the stage then holds must be equal. The first difference ends
\ the process with status 1 and names it. Both runs of a step begin with the same stage, so
\ nothing depends on timing, under --all and with several processes too. The file that
\ LF_TWO_WAYS names gets one byte for each step compared: a run that compared nothing shows
\ so. What this cannot show: a fault in the walk through Lean's objects, which both ways
\ share. tests/elab/two_ways.py runs it:
\   gforth-fast ... tests/bridge/two-ways-run.fs -e "elab-run (bye)" FILE.lean --seeds DIR
require ../../src/import/stage-session.fs
require ../support/stage-bytes.fs
base @ decimal
defer by-text! ( flag -- )
create step-shots 2 /slab * allot  step-shots 2 /slab * erase
: step-shot ( way -- slab ) /slab * step-shots + ;
0 step-shot shot-new  1 step-shot shot-new
: step-counted ( -- )
  s" LF_TWO_WAYS" getenv dup 0= if 2drop exit then
  2dup r/w open-file if drop r/w create-file throw else nip nip then
  >r r@ file-size throw r@ reposition-file throw
  s" ." r@ write-file throw r> close-file throw ;
: steps-differ ( direct-outcome text-outcome -- )
  stderr to outfile-id  cr ." TWO WAYS DIFFER: without text " swap outcome-text type
  ." , as text " outcome-text type cr  1 (bye) ;
\ One way: the step staged, and all that the stage then holds.
: step-by ( xt stage text? -- outcome )
  {: xt stage text? :}
  text? by-text!  xt stage stage-step  stage text? 1 and step-shot shot! ;
\ In place of the stage's own word, for the session (kernel/env-session.fs) loaded next.
: stage-step ( xt stage -- outcome )
  {: xt stage :}
  stage shot-from  xt stage false step-by
  dup ok? if stage stage-unstep abort" the step was not given back" then
  xt stage true step-by  step-counted
  2dup = 0 step-shot 1 step-shot same-shots? and if nip else steps-differ then ;
base !
require ../../src/load/elab.fs
' ks-text! is by-text!
