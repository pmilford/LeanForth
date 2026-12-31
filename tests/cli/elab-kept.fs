\ Unit tests of cli/kept-run.fs and cli/elab-kept.fs without the seeds: which options go with
\ --kept, whose rows are read, where the file is, and the report's words over kept proofs.
\ Whole runs are tests/elab/elab_kept.py's.
include ../support/tester.fs
include ../support/scratch.fs
require ../../src/load/elab.fs
decimal
lf-rt order+ lf-lib order+ lf-bridge order+ lf-bridge-private order+
wordlist dup order+ set-current
: holds ( c-addr u c-addr2 u2 -- flag ) search nip nip ;
: is-text ( c-addr u c-addr2 u2 -- flag ) compare 0= ;
: fresh ( -- )
  al-free kr-free  el /el erase  cli-start  true el el-kept !  s" a/f.lean" el el-file 2! ;
: refused-with ( xt -- n c-addr u )   \ the status (0: taken) and what is said
  catch dup if status-of-throw then  el el-why @ dup if string-text else 0 then ;
: says ( xt c-addr u -- n flag ) 2>r refused-with 2r> holds ;

\ ---- The command line.
T{ fresh ' ?kept-options refused-with keeps? one-file? final-run? -> 0 0 0 true true false }T
: with-final ( -- ) fresh true el el-final-run ! ?kept-options ;
: with-trust ( -- ) fresh true el el-trust ! ?kept-options ;
: with-times ( -- ) fresh times-on ?kept-options ;
: with-list ( -- ) fresh true el el-all ! ?kept-options ;
T{ ' with-list refused-with one-file? -> 0 0 0 false }T
: with-jobs ( -- ) fresh 2 al al-jobs ! ?kept-options ;
: with-free ( -- ) fresh 2 al al-spare ! ?kept-options ;
T{ ' with-jobs refused-with al al-jobs @ -> 0 0 0 2 }T
T{ ' with-final s" --kept is not given with --final" says ' with-trust s" with --trust-imports" says
   ' with-times s" with --times" says -> 4 true 4 true 4 true }T
false tm tm-on !
: with-apart ( -- ) fresh true el el-all ! true al al-separate ! ?kept-options ;
T{ ' with-apart s" --kept is not given with --separate" says ' with-free s" the options of a list" says -> 4 true 4 true }T

\ ---- Without a switch. The manual says what the program does.
: in-manual? ( c-addr u -- flag )
  s" docs/user/ELAB.md" slurp-file 2swap holds ;
T{ s" **Without a switch, `elab` is the run with `--kept`.**" in-manual?
   s" **Without a switch, `elab` is the run with `--no-kept`.**" in-manual?
   -> kept-unasked? dup 0= }T
\ Both answers are tried, whichever is the default. True: as with --kept, unless something
\ asked for forbids it.
: by-default! ( xt -- ) ['] kept-unasked? replace-word ;
:noname ( -- flag ) true ; by-default!
: default? ( xt -- flag )   \ xt sets what else was asked for
  fresh false el el-kept !  execute kept-default keeps? ;
T{ ' noop default?  [: true el el-all ! ;] default?  [: 2 al al-jobs ! ;] default?
   -> true true true }T
T{ [: true el el-no-kept ! ;] default?  [: true el el-final-run ! ;] default?
   [: true el el-trust ! ;] default?  [: s" m" el el-mark 2! ;] default?
   [: true el el-convert ! ;] default?  [: true al al-separate ! ;] default?
   -> false false false false false false }T
T{ [: times-on ;] default?  false tm tm-on !
   [: s" a.lf" el el-out 2! ;] default?  [: s" d" el el-out 2! true el el-all ! ;] default?
   -> false false true }T
: with-both ( -- ) fresh true el el-no-kept !  kept-default ;
T{ ' with-both s" --kept is not given with --no-kept" says -> 4 true }T
\ A list's option with one file is refused by its own name, not by that of a switch that
\ nobody gave.
: plain-with ( value a-addr -- ) ! kept-default ;
: with-spare ( -- ) fresh false el el-kept !  2 al al-spare plain-with ;
: with-memory ( -- ) fresh false el el-kept !  4000 al al-megabytes plain-with ;
T{ ' with-spare s" a list's options with --all" says  ' with-memory s" --kept is not given" says
   -> 4 true 4 false }T
: listed-spare ( -- ) fresh false el el-kept !  true el el-all !  2 al al-spare plain-with ;
T{ ' listed-spare refused-with keeps? -> 0 0 0 true }T
\ False: as with --no-kept. What one asks for by name is as before, and a list's option
\ with one file is refused in the same words.
:noname ( -- flag ) false ; by-default!
T{ ' noop default?  [: true el el-all ! ;] default?  [: true el el-no-kept ! ;] default?
   [: true el el-kept ! ;] default? -> false false false true }T
T{ ' with-both s" --kept is not given with --no-kept" says -> 4 true }T
: then-plainly ( -- ) with-spare ?plain-options ;
T{ ' then-plainly s" a list's options with --all" says keeps? -> 4 true false }T

\ ---- Why a run is made again without kept proofs.
create one-item /item allot   one-item /item erase
: again-for ( alone? -- c-addr u ) one-item it-alone !  one-item why-again ;
T{ false again-for s" ended in a fault" holds  true again-for s" two of its modules" holds
   -> true true }T

\ ---- Whose rows. Each file of LeanForth decides the number, the seeds told between do.
: seed-told ( c-addr u -- ) 2>r s" /s/init.seed" 2r> bytes-used ;
create first sha-digest-bytes allot
: own ( c-addr u -- )   \ the number with that text as the seed
  fresh keeping-begun seed-told rested-end  true kr kr-known !  own-ready ;
: own= ( -- flag ) kr kr-own sha-digest-bytes first over compare 0= ;
T{ s" a seed" own keeping? kr kr-own first sha-digest-bytes move  s" a seed" own own=  s" another" own own=
   -> true true false }T
\ Both files of Gforth count, its program and its image: without either it is not known.
[defined] replace-word [if]
T{ own-made -> true }T
\ How our words run counts too: machine code keeps apart from Forth, and no other mode does.
create first-own sha-digest-bytes allot
: own-as ( mode -- )
  code-mode !  fresh keeping-begun own-made 0= throw  threaded-code code-mode ! ;
: own-as= ( mode mode -- flag )
  own-as kr kr-own first-own sha-digest-bytes move
  own-as kr kr-own sha-digest-bytes first-own over compare 0= ;
T{ threaded-code machine-code own-as=  threaded-code other-gforth own-as=
   machine-code machine-code own-as= -> false true true }T
: but-program ( program? -- flag ) 0= ;
' but-program ' gforth+ replace-word
T{ own-made -> false }T
: but-image ( program? -- flag ) ;
' but-image ' gforth+ replace-word
T{ own-made -> false }T
: both-read ( program? -- flag ) drop true ;
' both-read ' gforth+ replace-word
[then]
\ A source file changed after the process began, and one that is gone.
T{ process-second swap 0> -> true true }T
T{ max-n true source-unsure?  false source-unsure? -> false true }T
[defined] $[]# [if]   \ (Gforth 0.7.3, where no elab starts, does not tell the files loaded)
T{ 0 true source-unsure? -> true }T
[then]
s" late.txt" scratch-file 2constant late
: touched ( -- ) late w/o create-file throw close-file throw ;
touched
T{ process-second drop late changed-after? nip -> true }T
[defined] $[]# [if]   \ (nor is a file's time known there: each counts as changed)
T{ 1 40 lshift late changed-after? nip -> false }T
[then]
late delete-file throw
T{ 1 40 lshift late changed-after? nip -> true }T
\ So right after a change of the source nothing is kept, and only then.
: ready ( -- flag ) fresh keeping-begun keeping-ready keeping? ;
T{ ready  process-second source-unsure? xor -> true }T
\ Off: nothing is read or written, and all three words say why.
T{ s" a seed" own s" a reason" keeping-off keeping? kept-why s" a reason" is-text
   unread-why s" a reason" is-text  unwritten-why s" a reason" is-text  keeping-ended  unwritten-why s" a reason" is-text
   -> false true true true true }T

\ Nor when a module file changed while it was mapped (ADR 0038).
lf-rt order+
: files-moved-now ( -- ) [: false ;] ['] regions-same? replace-word ;
: files-still ( -- ) [: true ;] ['] regions-same? replace-word ;
previous
T{ s" a seed" own keeping? files-moved-now keeping-ended files-still keeping?
   unwritten-why s" a module file changed while it was in use" is-text -> true false true }T

\ The rows of a run that goes on are written once a minute; never when nothing is kept.
: saved-ago ( seconds -- ) s" a seed" own  1000000 * steady-us swap - kr kr-saved ! ;
T{ 50 saved-ago saving-due?  70 saved-ago saving-due?  s" a reason" keeping-off saving-due?
   -> false true false }T
\ A minute from the last writing, not from the first.
T{ 70 saved-ago keeping-ended saving-due? -> false }T
\ And the first of them a minute after the modules are read.
: since-saved ( -- us ) steady-us kr kr-saved @ - ;
T{ 70 saved-ago keeping-begun kept-placed true modules-begun  0 kr kr-saved !  modules-ended drop  since-saved save-every < -> true }T

\ ---- Where. (The environment is the process's; what each names is asked in elab_kept.py.)
T{ s" a seed" own own-hex nip  own-hex kr kr-own rs rs-hex sha256-hex rs rs-hex 12 is-text -> 12 true }T
T{ made-path dup 0<> swap dec -> true }T
T{ path-found kept-path nip 0> keeping? -> true true }T
T{ kr-free kept-path nip keeping? -> 0 false }T

\ (A command that a list of files starts for one of them takes no --kept.)
: with-mark ( -- ) fresh s" mark" el el-mark 2! ?kept-options ;
T{ ' with-mark s" usage: elab" says -> 4 true }T

\ ---- The next look (K6): a check that did not end well, in which the kernel asked for
\ proofs, is made again with them whole; the third time with every proof.
: asking ( n -- )   \ for the proofs at the places 0 to n-1
  fresh one-listed  asked-none  0 ?do i kp kp-asked slab-push drop loop ;
: ended ( status -- flag ) pk part-status !  0 item asked-for? ;
: looked ( -- n rowless? ) 0 item look-again  0 item it-whole slab-count  0 item it-rowless @ ;
T{ 2 asking 2 ended 3 ended 0 ended  0 asking 2 ended -> true true false false }T
T{ 2 asking false el el-kept ! 2 ended -> false }T
T{ 2 asking looked looked looked  0 item it-state @ it-declared =  2 ended -> 2 false 4 false 4 true true false }T
\ That look takes nothing of a library's session, where they stand by their statements.
T{ 2 asking 0 item from-nothing? looked 2drop 0 item from-nothing? -> false true }T
\ When not all that it asked for is known, at once.
T{ 1 asking true kp kp-asked-more ! looked -> 0 true }T

\ A check with every proof uses no rows, and says why.
: rowless ( flag -- )
  fresh one-listed  kept-on  0 item it-rowless !  0 item ?rowless ;
T{ false rowless kept-on?  true rowless kept-on? kept-why s" the statements alone did not do" is-text
   -> true false true }T

\ The run that answers where this one cannot reads the file again: not one that is a pipe.
T{ fresh s" /dev/null" el el-file 2! one-listed  s" x" mk-string 0 item it-text !
   ' plain-instead refused-with
   s" can be read only once" holds -> exit-undecided true }T

\ ---- The words of the report.
: shown ( xt -- c-addr u ) >string-execute ;
T{ 20814 20814 ' .days shown s" 2026-12-27 (UTC)" is-text -> true }T
T{ 20814 20817 ' .days shown s" 2026-12-27 to 2026-12-30 (UTC)" is-text -> true }T
T{ fresh 5 el el-imported ! 2 el el-proofs ! ' .how-checked shown
   s" 3 checked in this run, 2 proofs kept from earlier checks" holds -> true }T
T{ fresh 5 el el-imported ! ' .how-checked shown s" kept" holds -> false }T
T{ s" its file is damaged" kept-off ' t-kept shown s\" kept proofs not used: its file is damaged\n" is-text -> true }T
T{ kept-gone ' t-kept shown nip -> 0 }T
\ The axioms of kept proofs, by name, each once.
: said-axiom ( c-addr u -- ) type space ;
: axioms-said ( -- ) -1 ['] said-axiom row-axioms-each ;
: with-bits ( bits -- c-addr u )   \ slot -1 counts as walked
  fresh el el-row-axioms !  -1 walk-key el el-walked 2!  ['] axioms-said shown ;
T{ 5 with-bits s" propext Quot.sound " is-text  0 with-bits nip -> true 0 }T
[defined] replace-word [if]
: no-slots ( d xt -- ) 2drop ;   \ (slot -1 has none)
' no-slots ' axioms-each replace-word
: axioms' ( -- ) -1 ['] .axiom ['] .row-axiom .rests ;
: also' ( -- ) -1 ['] .also ['] .also-row .rests ;
: json' ( -- ) json-tools-made j-open -1 j-axioms j-close ;
T{ 5 with-bits 2drop ' axioms' shown s" propext, Quot.sound" is-text  ' also' shown s" ; also on propext, Quot.sound" is-text
   ' json' shown s\" \"axioms\":[\"propext\",\"Quot.sound\"]" holds -> true true true }T
[then]
\ Proofs that the kernel asked for, checked again; as text and as JSON.
: asked-one' ( -- ) kept-gone  1 box s" t" dotted kp kp-whole nmap! ;
: j-kept' ( -- ) json-tools-made j-open j-kept j-close ;
T{ asked-one' ' t-asked-for shown s\" kept proofs that the kernel asked for, checked again: 1\n" is-text
   s" a reason" kept-off ' j-kept' shown s\" {\"keptNotUsed\":\"a reason\",\"proofsAskedFor\":1}\n" is-text
   -> true true }T
kept-gone
\ After the report: kept, nothing to keep, or why not.
T{ fresh kr-free ' t-keeping shown s" no checked proof is kept: no proof of an imported" holds -> true }T
T{ s" its file could not be written" kr kr-not-kept 2! ' t-keeping shown
   s\" no checked proof is kept: its file could not be written\n" is-text -> true }T
fresh kr-free
\ Module files that an earlier run found good (ADR 0039): what the report says of them, and
\ what a run does that went by them and may not.
create a-key sha-digest-bytes allot   s" x" a-key forth-sha256
: gone-by ( n day -- )   \ n modules believed, one part of that day
  pn-free  a-key swap 0 0 parts-good good-put  pn pn-modules ! ;
: j-parts' ( -- ) json-tools-made j-open j-parts j-close ;
T{ pn-free ' t-parts shown nip ' j-parts' shown s\" {}\n" is-text -> 0 true }T
T{ 7 20814 gone-by ' t-parts shown
   s" development run: 7 of 0 modules were found good by an earlier run (oldest: 2026-12-27) and not looked at again. For the final check: elab --final FILE"
   holds  ' j-parts' shown s\" {\"modulesBelieved\":7,\"modulesFrom\":\"2026-12-27\"}\n" is-text
   -> true true }T
\ A list says it of all its files.
T{ 7 20814 gone-by ' .parts-believed shown
   s\" development run: 7 of 0 modules were found good by an earlier run (oldest: 2026-12-27) and not looked at again. For the final check: elab --final --all LIST\n" is-text
   pn-free ' .parts-believed shown nip -> true 0 }T
: j-believed' ( -- ) json-tools-made j-open j-believed j-close ;
T{ 7 20814 gone-by  s" a reason" rows-unread ' j-believed' shown
   s\" \"keptNotUsed\":\"a reason\",\"modulesBelieved\":7,\"modulesFrom\":\"2026-12-27\"}\n" holds
   ' t-all shown 2dup s" kept proofs of earlier runs not used: a reason" holds
   -rot s" and not looked at again. For the final check: elab --final --all LIST" holds -> true true true }T
\ (With kept proofs too a line for each.)
T{ s" a reason" kept-off ' t-kept shown 2dup s" kept proofs not used" holds
   -rot s" not looked at again" holds -> true true }T
kept-gone pn-free
\ Also when a list goes on with rows of its own, whose files then say nothing of it; and
\ a run whose file was good says nothing.
: own-rows ( -- )   \ one, as the check of the list's library makes them
  1 /row kp kp-rows units-zeroed  1 kp kp-rows slab-data drop c!  ?kept-on ;
T{ fresh s" its file is damaged" rows-unread own-rows  kept-on? kept-why nip
   ' t-all shown s\" \nkept proofs of earlier runs not used: its file is damaged\n" holds
   ' j-believed' shown s\" {\"keptNotUsed\":\"its file is damaged\"}\n" is-text -> true 0 true true }T
T{ kept-gone kr-free own-rows ' .unread shown nip  ' j-believed' shown s\" {}\n" is-text -> 0 true }T
kept-gone
\ Parts alone are something to keep.
T{ fresh kr-free 1 20814 gone-by ' t-keeping shown s" the list of good module files is kept for the next run in " holds -> true }T
pn-free
lf-rt-private order+
\ Whoever must look at all and did not says nothing about the file.
: with-believed ( xt -- )   \ xt sets the run's way
  fresh execute  1 kn kn-believed !  ['] ?all-looked-at catch  0 kn kn-believed !  throw ;
previous
: kept-way ( -- ) ;
: final-way ( -- ) false el el-kept !  true el el-final ! ;
: warm-way ( -- ) true el el-warm ! ;
0 value way
: looked? ( xt -- n flag )
  to way  [: way with-believed ;] s" a module file was not looked at: nothing counts" says ;
T{ ' kept-way with-believed -> }T
T{ ' final-way looked? ' warm-way looked? -> exit-fault true exit-fault true }T
T{ fresh ' ?all-looked-at refused-with -> 0 0 0 }T
\ A file of a file's own code, read over one that was not looked at: not supported.
: read-over ( -- ) region-unlooked throw ;
T{ fresh ' read-over s" a file read over a module file that was not looked at" says -> exit-undecided true }T
\ The list was wrong: no verdict, the file is named and is out of its place.
: list-file ( -- c-addr u ) s" wrong.bin" scratch-file ;
: wrong-list ( -- )
  s" a seed" own  list-file msg-new kr kr-path held!  s" A.olean" msg-new pn pn-doubted ! ;
: list-put ( -- ) s" x" list-file w/o create-file throw >r r@ write-file throw r> close-file throw ;
\ (Why, is told by the file: here one that no LeanForth wrote.)
: damaged-taken ( -- ) fresh list-put  list-file kr kr-own kept-fetch rows-taken-in ;
T{ damaged-taken  unread-why nip 0>  kept-why unread-why compare -> true 0 }T
kept-gone kr-free
T{ fresh list-put wrong-list ' ?list-right s" wrong about A.olean: nothing counts. The list is now " says
   list-file file-status nip 0=  list-file s" .doubted" s+ delete-file -> exit-fault true false 0 }T
T{ fresh wrong-list ' ?list-right s" nothing counts. Delete " says -> exit-fault true }T
pn-free
T{ fresh s" a seed" own ' ?list-right refused-with -> 0 0 0 }T
\ Whether the list may be believed is the caller's word: warm's is no.
: in-list-file ( -- ) s" a seed" own  list-file msg-new kr kr-path held! ;
: believes? ( believe? -- flag )
  in-list-file modules-begun  pn pn-believes @  modules-ended drop kept-dropped ;
T{ false believes? true believes? -> false true }T
\ The parts found good go into the file at the end of a run, and the next one finds them.
: listed-day ( -- day | 0 ) a-key kept-part dup if row-found then ;
: next-list ( -- day | 0 )
  pn-free in-list-file true modules-begun  listed-day  modules-ended drop kept-dropped ;
T{ list-file delete-file drop  pn-free in-list-file  a-key 20814 0 0 parts-good good-put
   keeping-ended unwritten-why nip  next-list -> 0 20814 }T
T{ list-file delete-file -> 0 }T
pn-free
fresh kr-free
[defined] replace-word [if]
\ A copy whose rows cannot be made says that it has none; Ctrl-C there ends it.
variable code
: stops ( -- ) code @ throw ;
: said-none ( slab -- ) drop kp kp-new slab-count abort" rows were made" ;
' stops ' rows-checked replace-word   ' said-none ' rows-told replace-word
T{ fresh  -1 code !  0 rows-said  -28 code !  0 ' rows-said catch nip -> -28 }T
\ Of a library that broke no row is taken.
variable broken   variable taken   taken off
: broken-now ( -- flag ) broken @ ;
' broken-now ' library-broken? replace-word
: takes ( -- ) 1 taken +! ;
' takes ' rows-kept-here replace-word
T{ broken on library-rows taken @  broken off library-rows taken @ -> 0 1 }T
[then]
cr .( tests/cli/elab-kept.fs: all tests passed) cr bye
