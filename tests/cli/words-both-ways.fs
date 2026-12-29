\ Each word of the checker as machine code against its Forth original (ADR 0034, slice 3):
\ random calls of the kernel's words on random terms, with little fuel and full stores;
\ a stack that overflows within them; and exports, those with wrong proofs too, which must
\ be refused. Every call of every word has the same inputs and results both ways, in the
\ same order (tests/support/both-ways.fs), and the reports are the same text.
\ With arguments (evidence, by hand): only these exports, or --trials N, or --never, the
\ words not called:
\   scripts/with-scratch.sh gforth-fast -m 1G -r 1M tests/cli/words-both-ways.fs FILE ...
\ What it cannot show: the log's calls stand in the words, so the machine code compared
\ is not to the byte the product's (tests of whole reports run that); a word that no run
\ calls; and a write to memory that no word reads again.
include ../support/tester.fs
include ../support/scratch.fs
require ../../src/lib/native/noted.fs
\ The clocks stand still, as no two runs read the same time.
: utime ( -- d ) 0 0 ;
: cputime ( -- d d ) 0 0 0 0 ;
include ../support/word-log.fs
require ../../src/load/cli-checker.fs
false to log-on?
include ../support/plain-terms.fs
include ../support/plain-cases.fs
require ../../src/lib/task.fs
include ../support/checker-trial.fs
require ../../src/lib/native/translate.fs
require ../../src/lib/process.fs
native-host? native-engine? and 0= [if]
  .( cli/words-both-ways.fs: no machine code on this Gforth) cr bye
[then]
include ../support/both-ways.fs
T{ all-both-ways 10000 > -> true }T

\ ---- An export checked, as bin/leanforth check does; its exit code is printed.
2variable export
: export-checked ( -- )
  cli-options cli-no-manifest 1 cli-jobs!  export 2@ cli-check ." code " . cr ;
variable tried   variable wrong   variable refused
: accepted-all? ( -- flag ) machine-text s" code 0" search nip nip ;
: tried+ ( c-addr u -- )
  export 2!  1 tried +!
  ['] export-checked both-ways? 0= if 1 wrong +!  export 2@ type ."  differs" cr then
  accepted-all? 0= if 1 refused +! then ;

\ ---- Random calls of the kernel's words (checker-trial.fs): trial number seed.
variable seed
: trial-digest ( -- ) seed @ 300 0 trial-start trial-run ." digest " digest . cr ;
: trials ( n -- wrong )
  0 swap 0 ?do i seed !  ['] trial-digest both-ways? 0= if 1+ then loop ;

: argument ( c-addr u -- )
  2dup s" --trials" compare 0= if 2drop next-arg s>number drop trials wrong +! exit then
  2dup s" --never" compare 0= if 2drop [: type cr ;] never-called exit then
  tried+ ;
: arguments ( -- ) begin next-arg dup while argument repeat 2drop ;
: .result ( -- )
  tried @ . ." exports, " refused @ . ." of them refused; "
  wrong @ . ." differ; " .both-ways ;
argc @ 1 > [if] arguments .result bye [then]

T{ 4 trials -> 0 }T

\ ---- Exports, most of them with a wrong proof, a wrong type or a wrong declaration.
256 constant name-most   create file-name name-most allot
: ndjson? ( c-addr u -- flag ) s" .ndjson" search nip nip ;
2variable folder-name   2variable prefix
: ours? ( u -- flag )
  file-name swap 2dup ndjson? -rot prefix 2@ string-prefix? and ;
: file-tried ( u -- )
  folder-name 2@ pad place  s" /" pad +place  file-name swap pad +place
  pad count save-mem 2dup tried+ drop free throw ;
: folder-tried ( c-addr1 u1 c-addr2 u2 -- )   \ the files of folder 1 that begin with 2
  prefix 2!  2dup folder-name 2!  open-dir throw {: dir :}
  begin file-name name-most dir read-dir throw while
    dup ours? if file-tried else drop then repeat drop  dir close-dir throw ;
s" tests/core/relaxed-bad" s" " folder-tried
s" tests/core/check-declaration-cases" s" " folder-tried
s" tests/core/check-block-cases" s" forged" folder-tried
s" tests/core/check-block-cases" s" lie" folder-tried
s" tests/core/check-block-cases" s" iota" folder-tried
s" tests/cli/nested.ndjson" tried+
T{ tried @ 50 >  refused @ 25 >  wrong @ -> true true 0 }T

\ ---- A stack that ends within the checker: at every depth of what is left of it the
\ right answer or a refusal, never an acceptance of a wrong proof; and afterwards the
\ right answer again. (On machine code alone: the frames of the two ways are not the same.)
s" /dev/null" w/o open-file throw constant nowhere
variable its-code   variable room   variable stack-was
: code-now ( -- )
  cli-options cli-no-manifest 1 cli-jobs!  export 2@ cli-check its-code ! ;
: quietly ( -- ) -1 its-code !  ['] code-now nowhere outfile-execute ;
: last-page ( addr -- addr' )   \ the lowest page that can be read, from this one down
  begin dup pagesize - dup ['] c@ catch if 2drop exit then drop nip again ;
rp@ last-page pagesize negate and constant return-end
sp@ last-page pagesize negate and constant data-end
: with-return-room ( -- )   \ ROOM cells of the return stack are left
  rp@ stack-was !  room @ cells return-end + rp!
  ['] quietly catch its-code @ or its-code !
  stack-was @ rp! ;
: with-data-room ( -- )
  sp@ stack-was !  room @ cells data-end + sp!  ['] quietly catch its-code @ or its-code !
  stack-was @ sp! ;
: codes ( xt -- accepted others )   \ over rooms of 16 cells to 4,000
  0 0 {: xt yes no :}  4000 16 do
    i room !  xt execute  its-code @ if no 1+ to no else yes 1+ to yes then
  23 +loop yes no ;
: some-of-both? ( accepted others -- flag ) 0> swap 0> and ;
s" tests/cli/chain.ndjson" export 2!
T{ quietly its-code @  ' with-return-room codes some-of-both?
   ' with-data-room codes some-of-both?  quietly its-code @ -> 0 true true 0 }T
s" tests/core/check-block-cases/forged.pow-field.ndjson" export 2!
T{ quietly its-code @ 0=  ' with-return-room codes drop  ' with-data-room codes drop
   quietly its-code @ 0= -> false 0 0 false }T
.result .( cli/words-both-ways.fs: all tests passed) cr bye
