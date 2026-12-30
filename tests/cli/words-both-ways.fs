\ Each word of the checker as machine code against its Forth original (ADR 0034, slice 3):
\ random calls of the kernel's words on random terms, with little fuel and full stores;
\ a stack that overflows within them; and exports, those with wrong proofs too, which must
\ be refused. Every call of every word has the same inputs and results both ways, in the
\ same order (tests/support/both-ways.fs), and the reports are the same text.
\ With arguments (evidence, by hand): only these exports, or --trials N, or --never, the
\ words not called:
\   scripts/with-scratch.sh gforth-fast -m 1G -r 1M tests/cli/words-both-ways.fs FILE ...
\ Then a fault is planted in the machine code, which the comparison must see.
\ What it cannot show: the log's calls stand in the words, so the machine code compared
\ is not to the byte the product's (tests of whole reports run that); a word that no run
\ calls; several workers, as an export is checked with one here; and a write to memory
\ that no word reads again (test_memory_both_ways.py sees those).
include ../support/tester.fs
include ../support/scratch.fs
require ../../src/lib/native/noted.fs
native-host? 0= [if]
  .( cli/words-both-ways.fs: no assembler on this Gforth) cr bye
[then]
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
native-engine? 0= [if]
  .( cli/words-both-ways.fs: no machine code on this Gforth) cr bye
[then]
include ../support/both-ways.fs
T{ words-both-ways 10000 > -> true }T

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
\ ---- That a wrong translation is seen: the machine code of the checker's answer on two
\ types is always yes, in the copy that runs machine code. The calls must differ, and
\ the wrong proof is accepted there.
: always-yes ( left right flag outcome -- outcome ) 2drop 2drop outcome-ok ;
lf-native order+
: planted ( -- )   \ a jump over the first bytes, to a call of always-yes
  as-code  ['] lf-mconvert-answer word-found word-code @
  ['] always-yes ['] engine-call, with-codes  over 5 + -  over 1+ l!  $E9 swap c! ;
previous
: fault-seen? ( -- flag )
  ['] planted is code-copy  ['] export-checked both-ways? 0=  differ @ 0> and
  ['] as-code is code-copy ;
: wrong-proof ( -- c-addr u ) s" tests/core/check-block-cases/lie.indexed-then-unit-like.ndjson" ;
: fault-is-seen ( -- )
  wrong-proof export 2!  T{ fault-seen? accepted-all? -> true true }T
  0 calls-ever !  ever log-most erase ;

argc @ 1 > [if] fault-is-seen arguments .result bye [then]

T{ 4 trials -> 0 }T

\ ---- Names, on which the choice of a constant rests: all pairs of 56.
: part-of ( name k -- name' )   \ parts 0..6: a string; 7: the number 7
  dup 7 = if lf-name-num must exit then [char] a + pad c!  pad 1 lf-name-str must ;
: name-of ( i -- name )   \ i below 8: one part, else two
  0 over 8 / ?dup if 1- part-of then swap 7 and part-of ;
: wrong-pairs ( -- n )
  0 56 0 do 56 0 do
    i name-of j name-of lf-name-equal?  i j = <> if 1+ then loop loop ;
: pairs-asked ( -- ) fresh-session wrong-pairs . ;
T{ ' pairs-asked both-ways?  machine-text s" 0 " compare -> true 0 }T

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
.result  fault-is-seen

\ ---- A stack that ends within the checker: whatever is left of it, the right answer or a
\ fault, never an acceptance of a wrong proof. On machine code alone, as the frames of the
\ two ways are not the same; each time in a copy of the process, as a fault ends a run.
s" /dev/null" w/o open-file throw constant nowhere
variable room
: code-now ( -- code )
  cli-options cli-no-manifest 1 cli-jobs!  export 2@ cli-check ;
: last-page ( addr -- addr' )   \ the lowest page that can be read, from this one down
  begin dup pagesize - dup ['] c@ catch if 2drop exit then drop nip again ;
rp@ last-page pagesize negate and constant return-end
sp@ last-page pagesize negate and constant data-end
: short-return ( -- code )   \ ROOM cells of the return stack are left
  room @ cells return-end + rp!  code-now process-end ;
: short-data ( -- code )
  room @ cells data-end + sp!  code-now process-end ;
: copy-code ( xt -- ) ['] catch nowhere outfile-execute drop 5 process-end ;
: its-code ( xt -- code )   \ of a copy that runs xt, which ends it, or 5 for a THROW
  process-fork ?dup if nip process-ended 256 /mod swap throw else copy-code then ;
: codes ( xt -- accepted others )   \ with room for 2 cells to 200
  0 0 {: xt yes no :}  200 2 do
    i room !  xt its-code if no 1+ to no else yes 1+ to yes then  loop yes no ;
: some-of-both? ( accepted others -- flag ) 0> swap 0> and ;
: all-room ( -- code ) code-now process-end ;
s" tests/cli/chain.ndjson" export 2!
T{ ' all-room its-code  ' short-return codes some-of-both?
   ' short-data codes some-of-both? -> 0 true true }T
s" tests/core/check-block-cases/forged.pow-field.ndjson" export 2!
T{ ' all-room its-code 1 =  ' short-return codes drop  ' short-data codes drop -> true 0 0 }T
.( cli/words-both-ways.fs: all tests passed) cr bye
