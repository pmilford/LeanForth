\ Unit tests of cli/elab-all.fs without the seeds: its command line, the list, the guard of
\ the results file, what is read out of the text of a file's process, the record of a file
\ whose process was lost, the command of --separate. Whole runs are tests/elab/elab_all.py's.
include ../support/tester.fs
include ../support/scratch.fs
\ LEAN_PATH as a test sets it: the environment's own while test-path holds nothing.
2variable test-path   0 0 test-path 2!
: getenv ( c-addr u -- c-addr2 u2 )
  2dup s" LEAN_PATH" compare 0= test-path @ 0<> and if 2drop test-path 2@ else getenv then ;
variable no-pipe   no-pipe off   \ no process can be started
: open-pipe ( c-addr u fam -- wfileid ior )
  no-pipe @ if 2drop drop 0 77 else open-pipe then ;
require ../../src/load/elab.fs
decimal
lf-rt order+ lf-lib order+ lf-bridge order+ lf-bridge-private order+
wordlist dup order+ set-current
: holds ( c-addr u c-addr2 u2 -- flag ) search nip nip ;
: fresh ( -- ) al-free  json-tools-made  el /el erase  cli-start ;
\ An option and its value, as the command line gives them.
: option? ( c-addr u -- flag ) (all-option) dup 0= if nip nip then ;
T{ fresh s" --separate" option? s" --compare-all" option? al al-separate @ al al-compare @ s" --other" option?
   -> true true true true false }T
\ --trust-imports only with --separate, and never beside --compare-all.
: trusted-by ( separate? compare? -- n c-addr u )   \ the status (0: taken) and what is said
  fresh  true el el-trust !  al al-compare !  al al-separate !
  ['] ?options catch dup if status-of-throw then  el el-why @ dup if string-text else 0 then ;
: refused-by ( separate? compare? c-addr u -- n flag ) 2>r trusted-by 2r> holds ;
T{ true false trusted-by nip   true false trusted-by 2drop
   -> 0 0 0 }T
T{ false false s" --all takes --trust-imports only with --separate" refused-by
   true true s" --compare is not given with --trust-imports" refused-by -> 4 true 4 true }T
fresh

\ ---- The list: a path a line; empty lines, comments and a carriage return.
: listed ( c-addr u -- n )
  fresh /item 100 al al-items slab-init drop  ['] listed-line lines-each items# ;
: path ( k -- c-addr u ) item it-file @ string-text ;
T{ s\" # x\n\na b.lean\r\n\r\nc.lean" listed  0 path s" a b.lean" compare 1 path s" c.lean" compare -> 2 0 0 }T
T{ s" " listed -> 0 }T

\ ---- The results file: over an empty one or an earlier run's, never another.
s" elab-all-results" scratch-file 2constant results
: written ( c-addr u -- )
  results w/o create-file throw >r r@ write-file throw r> close-file throw ;
T{ s" " written results earlier-results?  s\" {\"format\":\"leanforth-elab-file\",\"v" written results earlier-results?
   -> true true }T
T{ s" theorem" written results earlier-results?  s\" {\"format\":" written results earlier-results?
   s" src" earlier-results?  s" none/such" earlier-results? -> false false false false }T

\ ---- The text of a process: what it printed, its report, its status, a few words.
7 al al-run !
: parts-of ( c-addr u -- flag ) 0 packed-parts ;
: whole ( -- c-addr u )
  s\" said\nleanforth-report 7 0\n{}\nmore\n\nleanforth-report 7 0\n{\"a\":1}\nleanforth-report 7 0 3 two words\n" ;
T{ whole parts-of pk part-status @ -> true 3 }T
T{ pk part-short 2@ s" two words" compare  pk part-report 2@ s\" {\"a\":1}\n" compare
   pk part-printed 2@ s\" said\nleanforth-report 7 0\n{}\nmore\n" compare -> 0 0 0 }T
\ Cut anywhere it is none, nor with another run's or file's mark, or something after it.
: cuts ( -- n ) 0 whole nip 0 ?do whole drop i parts-of if 1+ then loop ;
T{ cuts  whole 1 packed-parts  8 al al-run ! whole parts-of 7 al al-run ! -> 0 false false }T
T{ s\" \nleanforth-report 7 0\nleanforth-report 7 0 0 w\nx\n" parts-of
   s\" \nleanforth-report 7 0\nleanforth-report 7 0 w\n" parts-of
   s\" leanforth-report 7 0 0 w\n" parts-of
   s\" \nleanforth-report 7 0\n{}\nleanforth-report 8 0 0 w\n" parts-of -> false false false false }T
\ (A file's code that prints a whole report of its own: the last one counts.)
T{ s\" \nleanforth-report 7 0\n{\"b\":2}\nleanforth-report 7 0 0 ok\n\nleanforth-report 7 0\n{}\nleanforth-report 7 0 1 no\n" parts-of
   pk part-status @ pk part-report 2@ s\" {}\n" compare -> true 1 0 }T

\ (Its status is one of those that this command has; no table is asked beyond them.)
T{ s\" \nleanforth-report 7 0\nleanforth-report 7 0 7 x\n" parts-of  s\" \nleanforth-report 7 0\nleanforth-report 7 0 8 x\n" parts-of
   s\" \nleanforth-report 7 0\nleanforth-report 7 0 1152921504606846976 x\n" parts-of -> true false false }T

\ ---- A file whose process was lost: a record like any other, with the status and why.
: record ( k -- c-addr u ) item it-record @ string-text ;
T{ 11 bodies-pay? 12 bodies-pay? -> false true }T
T{ s" A.lean" listed drop  s" it was \n lost" msg-new exit-limit 0 item lost
   0 item it-status @  0 item it-state @  cli-worst @ -> 3 it-done 0 }T
\ (In the report as text a line end in the reason starts no line.)
T{ s\" two\nA.lean: fine" msg-new exit-limit 0 item lost
   0 item it-short @ string-text s" stopped: two\nA.lean: fine" compare -> 0 }T
T{ s" it was \n lost" msg-new exit-limit 0 item lost -> }T
T{ 0 record s\" ,\"file\":\"A.lean\",\"status\":3,\"wallMs\":" holds
   0 record s\" \"report\":[{\"format\":\"leanforth-elab-report\",\"version\":\"0.1\",\"final\":false,\"seeds\":\"not read\",\"machineCode\":false,\"stopped\":\"it was \\\\n lost\",\"leanErrorsShown\":false," holds
   0 record s\" \"accepted\":0," holds  0 record s\" ],\"declarations\":\"as the file's code handed them over\",\"printed\":\"\"}" holds
   -> true true true true }T
\ The processor time of its copies, in milliseconds; none for one in a process of its own.
T{ s" C.lean" listed drop  12345678 0 item it-spent !  s" x" msg-new exit-limit 0 item lost
   0 record s\" ,\"cpuMs\":12345," holds  true 0 item it-alone !
   s" x" msg-new exit-limit 0 item lost  0 record s\" \"cpuMs\"" holds -> true false }T
\ Of the memory of its copies the largest is told, whichever ended last; of their time the sum.
create a-copy  lf-lib-private >order /copy previous allot
: copy-took ( us pages -- )
  [ lf-lib-private >order ] a-copy copy-pages-cell !  a-copy copy-spent-cell ! [ previous ]
  a-copy 0 item measured ;
T{ s" C.lean" listed drop  2000 512 copy-took  3000 768 copy-took  4000 256 copy-took
   s" x" msg-new exit-limit 0 item lost  0 record s\" ,\"cpuMs\":9,\"ownMB\":3" holds -> true }T
\ A report's text with an escaped line end stays one line; bytes that are no text are shown.
T{ s" B.lean" listed drop  s\" a\xffb" lossy 0 item it-printed !
   s\" \n{\"x\":\"1\\n2\"}\n{\"y\":2}\n" 0 s" fine" 0 item item-done
   0 record s\" \"report\":[{\"x\":\"1\\n2\"},{\"y\":2}],\"declarations\":\"as the file's code handed them over\",\"printed\":\"a\xef\xbf\xbdb\"}" holds
   0 item it-short @ string-text s" fine" compare -> true 0 }T
\ A path is a Lean String from the start: bytes that are no text are shown as Lean reads
\ them; so is that of a module file.
T{ s\" a\xff.lean" listed  true al al-compare !  s\" b\xfe.olean" msg-new 0 item it-built !
   s" " 0 s" fine" 0 item item-done  0 record utf8-valid?
   0 record s\" \"file\":\"a\xef\xbf\xbd.lean\"" holds  0 record s\" \"builtModule\":\"b\xef\xbf\xbd.olean\"" holds
   -> 1 true true true }T
\ Compared is only a file whose report has the comparison's result, whatever it is: not one
\ that has a module file and whose report says why nothing was compared.
: told-compared ( report-addr report-u -- flags n )   \ in the record; files not compared
  s" C.lean" listed drop  s" built/C.olean" msg-new 0 item it-built !
  0 s" fine" 0 item item-done
  0 record s\" \"declarations\":\"compared with Lean's module file\"" holds  uncompared# ;
T{ s\" {\"a\":1}\n{\"comparedWith\":\"x\",\"same\":false}\n{\"b\":2}\n" told-compared -> true 0 }T
T{ s\" {\"comparedWith\":\"x\",\"notCompared\":\"\\\"same\\\":true\"}\n" told-compared -> false 1 }T
T{ s" " told-compared -> false 1 }T
\ (A line that is no object, which only a process that broke could send.)
T{ s\" [\"same\",1]\n" told-compared -> false 1 }T
\ A file set apart waits for a process of its own: no copy is made for it here.
T{ s" A.lean" listed drop  0 item to-copy?  apart-two 0 item set-apart  0 item to-copy? 0 item to-begin?
   0 item to-check? -> true false true false }T
T{ s" B.lean" listed -> 1 }T
\ How many of Lean's functions got no machine code, over all files; no line when none.
: refused-said ( -- c-addr u ) ['] .refused-code >string-execute ;
T{ refused-said nip  s\" {\"machineCodeRefused\":3}\n{\"a\":1}\n{\"machineCodeRefused\":4}\n" 0 s" fine" 0 item item-done
   refused-said s\" machine code refused, run as Forth: 7 of Lean's functions, over all files\n" compare
   ' t-all >string-execute s" 7 of Lean's functions" holds  0 al al-refused ! -> 0 0 true }T
: broken-report ( -- ) s\" {\n" 0 s" fine" 0 item item-done ;
T{ ' broken-report catch 0<> el el-why @ string-text s" the report of 'B.lean'" holds -> true true }T

\ ---- Which copy comes next: a check only of a file whose imports the library has gone
\ through, before another file; and no more files on their way than twice --jobs.
: state! ( state k -- ) item it-state ! ;
: next? ( -- check|-1 begin|-1 more? )
  ['] to-check? first-item  ['] to-begin? first-item  begin-more? ;
s\" a.lean\nb.lean\nc.lean" listed drop  1 al al-jobs !
T{ next? -> -1 0 true }T
it-declared 0 state!                          T{ next? -> -1 1 true }T
true 0 item it-planned !                      T{ next? -> 0 1 true }T
it-runs 1 state!                              T{ next? -> 0 2 false }T
it-checks 0 state!                            T{ next? -> -1 2 true }T
\ Nothing to make though there is room: both files on their way wait for the library.
s\" a.lean\nb.lean\nc.lean" listed drop  1 al al-jobs !  it-declared 0 state!  it-declared 1 state!
T{ next-begun -> false }T
\ A copy that ended while the library was at work is taken in, and no other is made.
: soon-served ( -- )   \ asked every half second, at most ten times
  10 0 do copies-served 0 item it-state @ it-done = if unloop exit then waited loop ;
: dies ( k slab -- ) 2drop 3 process-end ;
T{ 1 7 al al-copies copies-init  0 item begun  0 ' dies copy-made  it-runs 0 state!
   it-done 1 state! it-done 2 state!  soon-served  0 item it-state @ 0 item it-status @
   al al-copies copies-running -> outcome-ok it-done 5 0 }T
s\" a.lean\nb.lean\nc.lean" listed drop  1 al al-jobs !
\ The rows of --kept are looked after at each step of the library, between two files too.
[defined] replace-word [if]
variable looked   looked off
: looks ( -- ) 1 looked +! ;
' looks ' ?rows-saved replace-word
T{ copies-served looked @ -> 1 }T
[then]
\ Whether a report stands: with all accepted (or compared and other than Lean's), or when
\ the file was checked with its imports.
: stands? ( status -- flag ) pk part-status !  2 item may-stand? ;
T{ 0 stands? 7 stands? 1 stands? 2 stands? 3 stands? -> true true false false false }T
T{ 4 stands? 5 stands? 6 stands? -> false false false }T
s" 2 refused" pk part-short 2!  2 item doubted
T{ 1 stands? 2 stands? 2 item it-state @ 2 item it-again @ string-text
   s" over the constants checked before it: 2 refused" compare -> true true it-declared 0 }T
\ What is left when a check of the library threw: all that has no report, from its start.
it-done 0 state!  ' left-alone al al-items slab-each
T{ 0 item it-state @ 0 item it-alone @  2 item it-state @ 2 item it-alone @ -> it-done 0 it-waits true }T

\ One whose text came through a pipe has none left for a process of its own: no verdict.
\ (0: a file, 1: no file on the disk, 2: the same, not read yet.)
s\" tests/cli/elab-all.fs\n/dev/null\n/dev/null\n" listed drop
s" x" mk-string 0 item it-text !  s" x" mk-string 1 item it-text !
' ?read-out al al-items slab-each
T{ 0 item to-begin?  1 item it-state @ 1 item it-status @ 1 item it-short @ string-text
   s" can be read only once" search nip nip  2 item to-begin?
   -> true it-done exit-undecided true true }T

\ ---- The command of --separate: every argument one word, the limits before it.
: command-of ( -- c-addr u ) 0 command ;
s" it's.lean" listed drop  s" /s d" el el-seeds 2!
s" /l f/leanforth" al al-launcher 2!
T{ command-of s" '/l f/leanforth' elab --packed 'leanforth-report 0 0' --seeds '/s d' 'it'\''s.lean' 2>&1 </dev/null" holds
   -> true }T
3 al al-seconds !  2 al al-megabytes !  true el el-json !  true cli-strict-axioms!  true el el-trust !
T{ command-of s" --no-machine-code" holds  true el el-threaded !  command-of s"  --no-machine-code " holds
   -> false true }T
false el el-threaded !
T{ command-of s" --loaders" holds  1 el el-loaders !  command-of s"  --loaders 0 " holds
   5 el el-loaders !  command-of s"  --loaders 4 " holds -> false true true }T
0 el el-loaders !
s" -Dx=1" define-arg
T{ command-of s" ulimit -v 2048 && timeout 3 '" string-prefix?
   command-of s"  --json " holds command-of s"  --strict-axioms " holds
   command-of s" --trust-imports " holds
   command-of s" -D 'x=1' " holds -> true true true true true }T
s" built/It.olean" msg-new 0 item it-built !
T{ command-of s"  --compare 'built/It.olean' 'it" holds -> true }T
\ Without seeds or a module file: neither is named.
0 0 el el-seeds 2!  0 0 item it-built !
T{ command-of s" --seeds" holds  command-of s" --compare" holds -> false false }T
false el el-trust !
T{ command-of s" --trust-imports" holds -> false }T
\ The folder that this run holds closed is closed to that process too.
T{ command-of s" --closed" holds -> false }T
process-copies? [if]
T{ scratch-folder folder-held  command-of s"  --closed '" scratch-folder s+ s" ' " s+ holds  sf-free -> true true }T
[then]
\ F that can no longer be written to; one that cannot be opened is no earlier run's.
s" /dev/full" w/o open-file throw al al-file !
T{ s" x" ' shown-in-file catch nip nip 0<>  s" none/such" record-start starts-with? -> true false }T
al al-file @ close-file drop  0 al al-file !
\ A limit of timeout is the file's limit; anything else that ends without a report is a fault.
T{ 124 8 lshift process-loss nip  139 8 lshift process-loss nip  9 process-loss nip -> 3 5 5 }T

\ ---- -o FOLDER: the texts of the list's Lean files.
s" elab-texts" scratch-file 2constant folder
: with-folder ( list-addr list-u -- )   \ the list read, -o FOLDER given
  listed drop  folder el el-out 2!  ?options ;
: names-code ( list-addr list-u -- n )   \ the status of naming the texts, 0: they are named
  with-folder ['] lf-names catch dup if status-of-throw then ;
: text-name ( k -- c-addr u ) item it-lf @ ?dup if string-text folder nip 1+ /string else s" none" then ;
T{ s\" A/b.lean\n./c.lean\nd.lf" names-code 0 text-name s" A/b.lf" compare 1 text-name s" c.lf" compare
   2 text-name s" none" compare to-lf? texts? -> 0 0 0 0 false true }T
\ The folders are there now, and no file yet.
T{ folder file-status nip 0 item it-lf @ string-text file-status nip 0<> -> 0 true }T
T{ s" ../x.lean" names-code el el-why @ string-text s" -o FOLDER: the list has a file that is not below this folder" compare -> 4 0 }T
T{ s" /x/y.lean" names-code -> 4 }T
\ A file that stands where a folder is to be stays what it is.
s" elab-texts-file" scratch-file 2constant a-file
: keep-there ( c-addr u -- ) a-file w/o create-file throw dup >r write-file throw r> close-file throw ;
s" kept" keep-there
T{ s" A/b.lean" listed drop a-file el el-out 2! ?options ' lf-names catch status-of-throw
   el el-why @ string-text s" -o FOLDER: a text cannot be written there" compare -> 4 0 }T
T{ a-file slurp-file 2dup s" kept" compare -rot drop free -> 0 0 }T
a-file delete-file throw
T{ s" A/b.lean" listed drop ?options lf-names 0 item it-lf @ texts? -> 0 false }T
\ A text of the list is not the file of --results, nor the store of --kept, by any path.
: in-folder ( c-addr u -- c-addr' u' ) folder 2swap s+ ;
: results-named ( c-addr u -- status )   \ --results FOLDER/... with one text, A/b.lf
  s" A/b.lean" with-folder  in-folder al al-results 2!
  ['] lf-names catch dup if status-of-throw then  0 0 al al-results 2! ;
T{ s" /A/../A/b.lf" results-named  s" /A/c.lf" results-named -> 4 0 }T
\ With a folder that is not there yet: the same name is refused before it is made, and
\ another spelling, which nothing can know for the same before, when it is there.
s" elab-texts-new" scratch-file 2constant new-folder
: new-results ( c-addr u -- status folder-there? )   \ --results by that name in it
  s" b.lean" listed drop  new-folder el el-out 2!  ?options
  new-folder 2swap s+ al al-results 2!
  ['] lf-names catch dup if status-of-throw then  0 0 al al-results 2!
  new-folder file-status nip 0= ;
T{ s" /b.lf" new-results  s" /./b.lf" new-results  s" /./b.lf" new-results
   -> 4 false 4 true 4 true }T
T{ s" A/b.lean" with-folder lf-names  s" /A/../A/b.lf" in-folder kept-met?
   s" /A/c.lf" in-folder kept-met? -> true false }T
\ A file that is there is kept, unless the converter made it and nobody changed it since.
s" elab-text-there" scratch-file 2constant there
: put-there ( c-addr u -- ) there w/o create-file throw dup >r write-file throw r> close-file throw ;
: allowed? ( -- flag ) there may-replace? ;
lf-text order+
T{ s" mine" put-there allowed? there ' ?may-replace catch nip nip status-of-throw
   el el-why @ string-text s"  is kept: convert did not make it, or it was changed since (--write-over writes over it)" holds
   -> false 4 true }T
T{ el el-over on allowed? el el-over off -> true }T
T{ text-new s\" a\n" header-out mark-out text-made put-there allowed?  s" b" header-out text-made put-there allowed?
   -> true false }T
\ Asked again before the writing: what somebody put there meanwhile stays.
: put-now ( -- c-addr u )   \ what the file holds then
  there el el-out 2!  wt /written erase  true wt wt-ended !  text-new s\" new\n" header-out  text-put there slurp-file ;
T{ s" mine" put-there put-now s" mine" compare wt wt-put @ why-unwritten s"  is kept:" holds -> 0 0 true }T
T{ el el-over on put-now s" new" string-prefix? wt wt-put @ el el-over off  there may-replace? -> true true true }T
there delete-file throw
T{ allowed? s" none/such" may-replace? -> true true }T
T{ s" src" may-replace? -> false }T   \ a folder
T{ s" none/such" ours? -> false }T   \ one that cannot be read
\ The name of the text, told before anything runs: one that ends otherwise, a text made of a
\ text, a file that cannot be made; and no name, no question.
: out-refused ( out-addr out-u file-addr file-u c-addr u -- n flag )
  2>r el el-file 2! el el-out 2!  ['] ?lf-out catch dup if status-of-throw el el-why @ string-text else s" " then
  2r> holds ;
T{ s" x.txt" s" a.lean" s" the name of a LeanForth text ends in .lf" out-refused
   s" x.lf" s" a.lf" s" this is a LeanForth text" out-refused
   s" none/such.lf" s" a.lean" s" -o: the file cannot be written" out-refused -> 4 true 4 true 4 true }T
s" elab-text-new.lf" scratch-file 2constant new-lf
T{ new-lf s" a.lean" s" " out-refused  new-lf file-status nip 0<>  0 0 s" a.txt" s" " out-refused -> 0 true true 0 true }T
: put-into ( c-addr u ended? -- put? )   \ into the file c-addr u
  -rot el el-out 2!  wt wt-why held-go  wt /written erase  wt wt-ended !  text-new s" x" header-out  text-put wt wt-put @ ;
T{ new-lf true put-into 0<>  new-lf s" a.lean" s" is kept" out-refused  el el-over on  new-lf s" a.lean" s" " out-refused  el el-over off
   -> true 0 false 0 true }T
new-lf delete-file throw
T{ new-lf false put-into  new-lf file-status nip 0<>  s" none/such.lf" true put-into
   why-unwritten s" the file cannot be written: No such file or directory" compare -> 0 true 0 0 }T
\ The reason told before the run is the one told of the missing text after it.
T{ s" x.txt" s" a.lean" s" " out-refused why-unwritten s" -o: the name of a LeanForth text" string-prefix? -> 4 true true }T
\ A link in the text's place is neither followed nor replaced, wherever it leads and also
\ with --write-over: the Lean file behind it and the link stay.
: sh ( c-addr u -- ) system $? 0<> abort" shell" ;
s" elab-text-link.lf" scratch-file 2constant link-lf
s" elab-text-source.lean" scratch-file 2constant source$
: linked ( -- ) s" rm -f " link-lf s+ s"  && ln -s " s+ source$ s+ s"  " s+ link-lf s+ sh ;
: source-put ( c-addr u -- ) source$ w/o create-file throw dup >r write-file throw r> close-file throw ;
T{ linked link-lf link?  source$ link?  new-lf link? -> true false false }T
T{ link-lf s" a.lean" s" is that of a link" out-refused  link-lf link?  source$ file-status nip 0<> -> 4 true true true }T
s" def a := 1" source-put
T{ el el-over on  link-lf s" a.lean" s" is that of a link" out-refused  el el-over off
   link-lf link?  source$ slurp-file s" def a := 1" compare -> 4 true true 0 }T
link-lf delete-file throw  source$ delete-file throw
\ One to a stream is no such link, and a pipe is written to once, for whoever reads it: not
\ opened before. (In a copy that an alarm ends, as an open pipe can be waited for.)
s" ln -s /dev/null " link-lf s+ sh
T{ link-lf s" a.lean" s" " out-refused  link-lf true put-into 0<>  link-lf stream? -> 0 true true true }T
link-lf delete-file throw
T{ s" /dev/null" s" a.lean" s" " out-refused -> 0 true }T
: got-lf ( -- c-addr u ) link-lf s" .got" s+ ;
: piped ( -- n )   \ a bit for each: asked, and written
  process-signals-plain 30 process-alarm! drop
  link-lf s" a.lean" s" " out-refused drop 0= 1 and  link-lf true put-into 0<> 2 and + ;
: in-copy ( xt -- status ) process-fork ?dup if nip process-ended else execute process-end then ;
: got? ( -- flag ) got-lf file-status nip if false exit then  got-lf slurp-file nip 0<> ;
: come? ( -- flag )   \ the text at the reader's, within 30 s
  300 0 do got? if true unloop exit then s" sleep 0.1" sh loop false ;
T{ s" mkfifo " link-lf s+ s"  && (cat " s+ link-lf s+ s"  > " s+ got-lf s+ s"  &)" s+ sh  ' piped in-copy status-code
   come? got-lf slurp-file s" x" string-prefix? link-lf stream? -> 3 true true true true }T
got-lf delete-file throw  link-lf delete-file throw
\ A text that cannot be changed is refused before the run; where none can be made beside the
\ old one, the old one stays whole.
s" elab-text-folder" scratch-file 2constant shut
shut s" /x.lf" s+ 2constant shut-lf
: shut-put ( -- ) s" mkdir -p " shut s+ s"  && printf old > " s+ shut-lf s+ sh ;
: rights ( c-addr u name-addr name-u -- ) 2swap s" chmod " 2swap s+ s"  " s+ 2swap s+ sh ;
T{ shut-put  shut-lf text-writable?  s" 400" shut-lf rights  shut-lf text-writable?  s" 600" shut-lf rights -> true false }T
T{ s" 400" shut-lf rights  shut-lf ' ?text-writable catch status-of-throw nip nip  s" 600" shut-lf rights -> 4 }T
T{ s" 500" shut rights  el el-over on  shut-lf text-writable?  shut-lf true put-into  el el-over off
   why-unwritten s" cannot be written: Permission denied" holds  shut-lf slurp-file s" old" compare
   s" 700" shut rights -> false 0 true 0 }T
\ No folder can be made where a file stands.
T{ shut-lf s" /y.lf" s+ ' ?text-writable catch status-of-throw nip nip -> 4 }T
shut-lf delete-file throw  s" rmdir " shut s+ sh
\ Every name of a list is looked at before a folder is made for any.
T{ s\" sub/x.lean\n../y.lean" listed drop shut el el-out 2! ?options ' lf-names catch status-of-throw
   shut file-status nip 0<> -> 4 true }T
fresh  new-lf el el-out 2!
\ The end of a run: nothing without -o; with it a line, and status 2 when there is no text.
: told-end ( put? -- n c-addr u )   \ of a run that would have ended with 0
  wt wt-put !  cli-worst off  [: 0 text-told ;] >string-execute ;
T{ true told-end s" LeanForth file written, " string-prefix?  false told-end s" no LeanForth file was written: " string-prefix?
   -> 0 true 2 true }T
\ Signs of the same meaning are told.
T{ true 3 wt wt-alike ! told-end s" 3 of the commands in words have other signs of the same meaning" holds nip
   0 wt wt-alike !  true told-end s" other signs" holds nip -> true false }T
\ What #exit cuts off is told.
T{ true wt wt-cut !  true told-end s" the Lean file ends at #exit" holds nip
   ' j-text-out >string-execute s\" \"cutAtExit\":true}" holds
   wt wt-cut off  true told-end s" #exit" holds nip -> true true false }T
false wt wt-put !
T{ ' line-told >string-execute nip  s" M" el el-mark 2!  ' line-told >string-execute s\" \n{\"text\":{" string-prefix?
   false told-end nip  0 0 el el-out 2!  false told-end nip  0 0 el el-mark 2! -> 0 true 0 0 0 0 }T
\ What the file's process said of its text: out of what it printed, into the record, the last
\ lines and the status; and the process of --separate gets the name.
: line-of ( c-addr u -- ) 0 item printed-kept ;
: finished ( k -- ) >r s" " 0 s" fine" r> item item-done ;
: said-one ( -- c-addr u ) s\" hello\n{\"text\":{\"file\":\"f\",\"written\":true,\"translatedInFull\":false,\"commands\":9,\"translated\":2,\"withPicture\":0,\"mixed\":4,\"stillLean\":3,\"comments\":1}}\n" ;
s\" A/b.lean\nc.lean\nd.lf" names-code drop  json-tools-made  said-one line-of  0 finished 1 finished 2 finished
T{ 0 item it-printed @ string-text s\" hello" compare -> 0 }T
T{ 0 record s\" \"text\":{\"file\":\"f\",\"written\":true,\"translatedInFull\":false,\"commands\":9,\"translated\":2,\"withPicture\":0,\"mixed\":4,\"stillLean\":3,\"comments\":1}," holds
   1 record s\" \"text\":null," holds 2 record s\" \"text\":null," holds -> true true true }T
T{ texts-written  wt wt-translated texts-sum  wt wt-mixed texts-sum  wt wt-lean texts-sum -> 1 2 4 3 }T
: texts-said ( -- c-addr u ) ['] .texts >string-execute ;
T{ texts-said s\" b.lf: 9 commands: 2 translated, 0 with a picture, 4 mixed, 3 still Lean; and 1 comments on the module\n" holds
   texts-said s\" no LeanForth file was written: the file's process did not say that it was\n" holds
   texts-said s\" LeanForth files written: 1, translated in full: 0; of their commands 2 translated, 0 with a picture, 4 mixed, 3 still Lean\nwith a picture: " holds -> true true true }T
: json-counts ( -- c-addr u ) [: j-open j-counts-all j-close ;] >string-execute ;
T{ json-counts s\" \"textsWritten\":1,\"filesTranslatedInFull\":0,\"translated\":2,\"withPicture\":0,\"mixed\":4,\"stillLean\":3," holds -> true }T
T{ cli-worst off worst-coded cli-worst @ -> exit-undecided }T
T{ command-of s"  -o " holds  command-of s" --write-over" holds  true el el-over ! command-of s" --write-over" holds
   el el-over off -> true false true }T
\ All of them written: status 0. A line cut off is no line.
s\" A/b.lean" names-code drop  json-tools-made  said-one line-of  0 finished
T{ cli-worst off worst-coded cli-worst @  in-full# -> 0 0 }T
\ One translated in full: counted, and the other names need no telling.
s\" A/b.lean" names-code drop  json-tools-made
s\" {\"text\":{\"file\":\"f\",\"written\":true,\"commands\":2,\"translated\":2,\"withPicture\":0,\"mixed\":0,\"stillLean\":0,\"comments\":0}}\n" line-of  0 finished
T{ in-full#  texts-said s\" LeanForth files written: 1, translated in full: 1; of their commands 2 translated, 0 with a picture, 0 mixed, 0 still Lean\n" holds
   texts-said s" mixed: " holds -> 1 true false }T
s\" A/b.lean" names-code drop  json-tools-made  said-one 9 - line-of  0 finished
T{ 0 record s\" \"text\":null," holds texts-written wt wt-translated texts-sum -> true 0 0 }T
\ A line that is no JSON, though it begins as the line does.
s\" A/b.lean" names-code drop  json-tools-made  s\" {\"text\":" msg-new 0 item it-said held!
T{ 0 item said-object -> false }T
\ Without -o no record speaks of a text.
T{ s" A.lean" listed drop json-tools-made said-one line-of 0 finished 0 record s\" ,\"text\":" holds
   ' .texts >string-execute nip -> false 0 }T
fresh

\ ---- -o DIR: each file's module file by its module's name; what is left beside its place
\ goes there only when the file's status is 0 or 7.
s" lf-elab-all-out" scratch-file 2constant out-dir
: shell ( c-addr u -- ) system $? 0<> abort" shell" ;
: in-out ( c-addr u -- c-addr' u' ) out-dir 2swap s+ ;
: put ( c-addr u name-addr name-u -- )   \ a text in a file below DIR
  in-out w/o create-file throw >r r@ write-file throw r> close-file throw ;
: at-out? ( c-addr u -- flag ) in-out file-status nip 0= ;
: with-out ( list-addr list-u -- )   \ the list read, -o DIR given
  fresh /item 100 al al-items slab-init drop  ['] listed-line lines-each  out-dir output! ;
: readied ( -- ) ?outputs-named ?outputs ;
: caught ( xt -- n ) catch dup if status-of-throw then ;
: why-has ( c-addr u -- flag ) el el-why @ dup if string-text else 0 then 2swap holds ;
T{ s\" ./A/B.lean\nA/C.lean" with-out ' readied caught  output? outputs?
   0 item it-output @ string-text s" /A/B.olean" in-out compare  s" /A/" at-out?
   -> 0 false true 0 true }T
\ --results, asked before the run: nothing there, an earlier run's; never another file, nor
\ over a link to a file or to nothing; and a stream, by a link too. It is opened then.
: asked ( c-addr u -- status flag )
  al al-results 2!  0 al al-file !  el el-why held-go  ['] results-opened caught
  al al-file @ ?dup if close-file throw then  s" --results: there is another file '" why-has ;
: link-to ( c-addr u name-addr name-u -- )
  2>r s" ln -sfn " 2swap s+ s"  '" s+ 2r> in-out s+ s" '" s+ shell ;
results delete-file throw
T{ results asked  results asked  s" theorem" written results asked  s" src" asked
   -> 0 false 0 false 4 true 4 true }T
T{ results s" /link" link-to  s" /link" in-out asked  results slurp-file s" theorem" compare
   s" lf-nowhere" s" /link" link-to  s" /link" in-out asked  s" /lf-nowhere" at-out? -> 4 true 0 4 true false }T
T{ s" /dev/null" asked  s" /dev/null" s" /link" link-to  s" /link" in-out asked -> 0 false 0 false }T
s" /link" in-out delete-file results delete-file or throw  0 0 al al-results 2!
\ A path that is no module's; one module twice; the folder the imports are read from, by
\ another path; a file there that is no module file; a folder that cannot be made.
T{ s" ../B.lean" with-out ' readied caught s" no module can have the path '../B.lean'" why-has -> 4 true }T
T{ s\" A/B.lean\nA/C.lean\n./A/B.lean" with-out ' readied caught
   s" another file of the list has the module of './A/B.lean'" why-has -> 4 true }T
s" /r/lib" mk-string constant r-lib
T{ s" /r/lib" r-lib in-that?  s" /r/lib/A/B" r-lib in-that?  s" /r/library" r-lib in-that?
   s" /r" r-lib in-that?  s" /q/lib" r-lib in-that? -> true true false false false }T
\ With the imports in src and in tests, by any spelling; one that is not there is none.
: into-imports ( list-addr list-u dir-addr dir-u -- status )
  2>r with-out 2r> output!  s" none:src:./tests/cli/.." test-path 2!
  ['] readied caught  0 0 test-path 2! ;
: named-folder? ( c-addr u -- flag )   \ the refusal names that folder
  s" -o: the imports are read from the folder '" 2swap s+ s" '" s+ why-has ;
T{ s" A.lean" s" ./src/../tests" into-imports  s" ./src/../tests" named-folder? -> 4 true }T
\ A folder below one of them is refused too.
T{ s" A.lean" s" tests/cli" into-imports  s" tests/cli" named-folder? -> 4 true }T
\ DIR around it, or a link below DIR that leads there: the file's own folder is named, the
\ last file's too, and a file that stays outside is no reason.
s" mkdir -p " out-dir s+ s" /in" s+ shell
s\" ln -s \"$PWD/tests\" " out-dir s+ s" /in/Link" s+ shell
T{ s\" A.lean\nLink/cli/B.lean" out-dir s" /in" s+ into-imports  out-dir s" /in/Link/cli/" s+ named-folder?
   -> 4 true }T
T{ s\" A.lean\nC/B.lean" out-dir s" /in" s+ into-imports -> 0 }T
\ A link in an import folder that leads to where the list's files go; one that leads elsewhere.
s" mkdir -p " out-dir s+ s" /imp " s+ out-dir s+ s" /in/M" s+ shell
s" ln -s ../in/M " out-dir s+ s" /imp/M" s+ shell
: from-imp ( list-addr list-u -- status )
  with-out  out-dir s" /in" s+ output!  out-dir s" /imp" s+ test-path 2!
  ['] readied caught  0 0 test-path 2! ;
T{ s\" A.lean\nM/Sub/B.lean" from-imp  out-dir s" /in/M/Sub/" s+ named-folder? -> 4 true }T
T{ s\" A.lean\nN/B.lean" from-imp -> 0 }T
T{ s" src/A.lean" s" ." into-imports  s" ./src/" named-folder? -> 4 true }T
s" rm -r " out-dir s+ s" /in" s+ shell
T{ s" no module file" s" /A/B.olean" put  s" A/B.lean" with-out ' readied caught
   s" there is another file, no module file" why-has -> 4 true }T
s" /A/B.olean" in-out delete-file throw
T{ s" no module file" s" /A/B.ir" put  s" A/B.lean" with-out ' readied caught
   s" there is another file, no module file: " why-has  s" /A/B.ir" why-has -> 4 true true }T
s" /A/B.ir" in-out delete-file throw
T{ s" " s" /x" put  s" x/B.lean" with-out ' readied caught  s" -o: cannot make the folder '" why-has
   s" /x/': File exists" why-has -> 4 true true }T
T{ s" A/B.lean" with-out  no-pipe on  ' readied caught  no-pipe off
   s" the system refused to start a process" why-has -> 3 true }T
\ --results: no file of the list, and no part of a module file, by any path or link; what
\ was made to find that out goes, and what was there stays.
: results-refused ( list-addr list-u results-addr results-u -- status flag )
  2swap with-out  al al-results 2!  [: ?outputs-named ?results ;] caught
  s" --results: the run itself reads or writes the file '" why-has ;
: over-results ( c-addr u -- status flag )   \ below DIR
  in-out 2>r s\" A/C.lean\nA/B.lean" 2r> results-refused ;
T{ s" /A/B.olean" over-results s" /A/B.olean" at-out?  s" /A/../A/C.ir.sig" over-results s" /A/C.ir.sig" at-out?
   -> 4 true false 4 true false }T
\ (A part that is a link to it: the link stays, what it leads to goes.)
s" ln -s F-new " s" /A/B.olean.server" in-out s+ shell
T{ s" /A/F-new" over-results  s" /A/F-new" at-out?  s" test -L " s" /A/B.olean.server" in-out s+ system $?
   -> 4 true false 0 }T
s" /A/B.olean.server" in-out delete-file throw
T{ s" " s" /A/B.ir" put  s" /A/./B.ir" over-results  s" /A/B.ir" at-out? -> 4 true true }T
s" /A/B.ir" in-out delete-file throw
T{ s\" none.lean\nsrc/README.md" s" src/../src/README.md" results-refused
   s\" none.lean\nB.lean" s" none.lean" results-refused  s" none.lean" file-status nip 0= -> 4 true 4 true false }T
\ Another file is opened and stays; so without -o.
: results-taken ( -- status flag ) s" A/B.lean" s" /A/results" in-out results-refused ;
T{ results-taken s" /A/results" at-out? al al-file @ dup close-file swap 0<> -> 0 false true 0 true }T
T{ fresh s" /A/B.olean" in-out al al-results 2!  al al-results 2@ part-met -> 0 }T
s" /A/results" in-out delete-file throw
\ Nor does the store of --kept: one of these files that is empty now would count as its own.
variable by-name   by-name on
: kept-at ( kept-addr kept-u -- status flag )
  msg-new kr kr-path held!  true kr kr-known !  by-name @ el el-kept-named !
  ['] ?kept-place caught  s" --kept: the run itself reads or writes the file '" why-has ;
s" " s" /A/F" put   s" " s" /A/E.lean" put
: results-too ( -- ) s" /A/F" in-out al al-results 2! ;
: kept-beside ( kept-addr kept-u xt -- status flag )   \ xt sets what the run has besides
  >r s" A/B.lean" with-out ?outputs-named r> execute  kept-at ;
T{ s" /A/../A/F" in-out ' results-too kept-beside -> 4 true }T
T{ s" /A/F" in-out :noname s" /A/F" in-out el el-olean 2! ; kept-beside -> 4 true }T
T{ s" /A/E.lean" in-out 2dup listed drop kept-at -> 4 true }T
T{ s" /A/F" in-out ' noop kept-beside -> 0 false }T
\ Without a switch the run goes on, keeps nothing, and says which file is in the way; the
\ first reason stands.
: unkept ( kept-addr kept-u xt -- status flag )   \ and s" ..." not-because
  by-name off kept-beside by-name on drop keeping? ;
: not-because ( c-addr u -- flag ) unwritten-why compare 0= ;
T{ s" /A/../A/F" in-out ' results-too unkept
   s" the run itself reads or writes the file '" s" /A/../A/F" in-out s+ s" '" s+ not-because -> 0 false true }T
T{ s" /A/none/../F" in-out ' results-too unkept
   s" '..' after a folder that is not there, in '" s" /A/none/../F" in-out s+ s" '" s+ not-because -> 0 false true }T
T{ s" src/README.md" ' noop unkept  s" there is another file 'src/README.md'" not-because -> 0 false true }T
kr-free
T{ s" /A/F" in-out ' noop unkept  unwritten-why nip -> 0 true 0 }T
T{ s" /A/B.ir" in-out ' noop kept-beside -> 4 true }T
T{ s" " ' noop kept-beside nip -> false }T
\ A part of -o is there after the check only: its folder and its name tell. And a name that
\ goes up from a folder that is not there yet is no one file's: it could be any of these.
s" /A/B.ir.sig" in-out delete-file drop
T{ s" /./A/../A/B.ir.sig" in-out ' noop kept-beside -> 4 true }T
T{ s" /A/none/../F" in-out ' results-too kept-beside  s" '..' after a folder that is not there" why-has
   -> 4 false true }T
\ The one file's own -o is still set after the question.
T{ s" A/B.lean" with-out ?outputs-named  s" /A/F" in-out part-met output? -> 0 false }T
s" /A/own.olean" in-out output!
T{ s" /A/F" in-out part-met  output-file s" /A/own.olean" in-out compare -> 0 0 }T   0 0 output!
kr-free  s" /A/F" in-out delete-file throw  s" /A/E.lean" in-out delete-file throw
\ In a copy, the file's own module file is the one that is written.
T{ s\" A/B.lean\nA/C.lean" with-out readied  output?  1 this-item drop
   output-file s" /A/C.olean" in-out compare -> false 0 }T

\ The end of a file: its five parts were left by its process.
: left ( -- )
  s" olean-1" s" /A/B.olean.5.partial" put  s" olean-server" s" /A/B.olean.server.5.partial" put
  s" olean-private" s" /A/B.olean.private.5.partial" put  s" olean-sig" s" /A/B.ir.sig.5.partial" put
  s" olean" s" /A/B.ir.5.partial" put ;
: left-three ( -- )   \ as with compiler.postponeCompile
  s" olean-1" s" /A/B.olean.3.partial" put  s" olean-server" s" /A/B.olean.server.3.partial" put
  s" olean-private" s" /A/B.olean.private.3.partial" put ;
: ends-with ( status -- status' )
  s" {}" rot s" short" 0 item item-done  0 item it-status @ ;
: partials? ( -- flag )
  s" /A/B.olean.5.partial" at-out? s" /A/B.olean.server.5.partial" at-out? or
  s" /A/B.olean.private.5.partial" at-out? or s" /A/B.ir.sig.5.partial" at-out? or
  s" /A/B.ir.5.partial" at-out? or ;
: files? ( -- olean? ir? ) s" /A/B.olean" at-out?  s" /A/B.ir" at-out? ;
: recorded? ( c-addr u -- flag ) 0 record 2swap holds ;
: told? ( c-addr u -- flag ) 0 item it-told @ string-text 2swap holds ;
: begin-B ( -- ) s" A/B.lean" with-out readied ;
T{ begin-B left 1 ends-with  files? partials?  s\" \"written\":false,\"reason\":\"not everything was accepted\",\"olderThere\":false}]" recorded?
   -> 1 false false false true }T
T{ begin-B left 6 ends-with  files? partials? placed# -> 6 false false false 0 }T
T{ begin-B left 0 ends-with  files? partials? placed# -> 0 true true false 1 }T
T{ s\" \"written\":true,\"parts\":[{\"file\":\"" recorded?  s\" /A/B.olean\",\"bytes\":7}," recorded?
   s\" /A/B.ir\",\"bytes\":5}" recorded?  s" (5 parts)" told? -> true true true true }T
T{ ' .placed >string-execute s\" module files written: 1 of 1\n" compare -> 0 }T
T{ ' j-all >string-execute s\" \"moduleFiles\":1," holds -> true }T
\ An older one stays after a file that is not accepted, and is said to be there.
\ The line of a file whose check believed kept proofs says so; the next file's does not.
: ends-over-kept ( status -- status' )
  s\" {\"importedKept\":2}" rot s" short" 0 item item-done  0 item it-status @ ;
T{ begin-B left 0 ends-over-kept  s\" \"written\":true,\"overKept\":true,\"parts\":[" recorded?
   0 item over-kept?  begin-B left 0 ends-with  s" overKept" recorded? -> 0 true true 0 false }T
T{ begin-B left 0 ends-over-kept  el el-over-kept @  0 ends-with drop  el el-over-kept @ -> 0 true false }T
T{ begin-B left 2 ends-with  files? partials?  s" (an older one is still there)" told? placed# -> 2 true true false true 0 }T
T{ begin-B left 7 ends-with  files? partials? placed# -> 7 true true false 1 }T
\ Accepted, but nothing was left: no module file, and a status that says so.
T{ begin-B 0 ends-with  partials?  s" its process left none" told? placed# -> 3 false true 0 }T
\ A part that was left and is lost, empty or cannot be read spoils the set: none is placed,
\ and an older module file stays whole.
: not-whole? ( -- flag ) s" its parts are not those that Lean writes" told? ;
: lost-part ( c-addr u -- status placed# partials? flag )
  begin-B left in-out delete-file throw  0 ends-with placed# partials? not-whole? ;
T{ s" /A/B.olean.5.partial" lost-part  s" /A/B.ir.5.partial" lost-part  s" /A/B.olean.server.5.partial" lost-part
   -> 5 0 false true 5 0 false true 5 0 false true }T
T{ begin-B left  s" /A/B.ir.5.partial" in-out delete-file throw  s" /A/B.ir.sig.5.partial" in-out delete-file throw
   0 ends-with placed# partials? not-whole? -> 5 0 false true }T
T{ begin-B left 0 ends-with drop -> }T
T{ begin-B left s" " s" /A/B.ir.5.partial" put 0 ends-with placed# partials? not-whole? -> 5 0 false true }T
T{ begin-B s" " s" /A/B.olean.5.partial" put 0 ends-with placed# partials? not-whole? -> 5 0 false true }T
: folder-left ( -- status placed# )   \ a folder where the first partial was
  begin-B left  s" /A/B.olean.5.partial" in-out delete-file throw
  s" mkdir " s" /A/B.olean.5.partial" in-out s+ shell  0 ends-with placed# ;
T{ folder-left s" cannot write '" told?  s" /A/B.olean.server.5.partial" at-out?  files? -> 4 0 true false true true }T
s" rmdir " s" /A/B.olean.5.partial" in-out s+ shell
\ The partials of another run are none of this one: they are neither taken nor touched.
T{ s" A/B.lean" with-out  77 al al-run !  readied  left  0 ends-with partials?
   s" its process left none" told? -> 3 true true }T
T{ begin-B left 0 ends-with drop placed# partials? -> 1 false }T
\ Two old parts more than the new set: put aside, and told in text and in F.
T{ begin-B left-three
   0 ends-with  s" an old part was put aside as " told?  s\" \"putAside\":[\"" recorded?  files?
   -> 0 true true true false }T
\ A place that cannot be taken: nothing of the run stays, and the old FILE.olean does.
T{ s" /A/B.ir" in-out delete-file drop  begin-B left
   s" mkdir '" s" /A/B.ir" in-out s+ s" '" s+ shell
   0 ends-with  s" cannot write '" told?  s" /A/B.olean" at-out? partials? -> 4 true true false }T
\ Such a folder is found before anything is checked, when it is there by then.
T{ s" A/B.lean" with-out  ' readied caught  s" there is another file, no module file: " why-has -> 4 true }T
s" rmdir '" s" /A/B.ir" in-out s+ s" '" s+ shell
\ A final run of one file leaves that to its end (final-run.fs).
T{ begin-B left  0 el el-all !  true el el-final-run !  0 ends-with  files? partials?
   -> 0 true false true }T
false el el-final-run !
\ A file whose process was lost. (The old one is still there.)
T{ begin-B left s" it was lost" msg-new exit-fault 0 item lost  0 item it-status @ files? partials?
   s" module file not written: " told? -> 5 true false false true }T
\ No -o: no word of a module file.
T{ s" A.lean" listed drop 0 ends-with  s" moduleFile" recorded?  0 item it-told @  outputs? -> 0 false 0 false }T
T{ ' .placed >string-execute nip  ' j-all >string-execute s" moduleFiles" holds -> 0 false }T
\ The command of --separate names its module file and the package.
s" /l/leanforth" al al-launcher 2!
T{ begin-B s" /l/leanforth" al al-launcher 2!  s" ma'th" package!
   command-of s"  --package 'ma'\''th' " holds  command-of s" /A/B.olean' 'A/B.lean' 2>&1" holds
   -> true true }T
\ ---- A helper of a copy (--jobs with one file) closes the way of its maker's message.
include ../support/open-files.fs
2 al al-helpers !  helpers-allowed
process-copies? [if]
lf-lib-private order+
: way-shut ( -- n )   \ how many descriptors fewer there are when a helper begins
  pipe-open 0= abort" no pipe"  1+ al al-copies cs-out !
  open#  ah ah-shut @ execute  open# -  swap fd-close ;
T{ way-shut al al-copies cs-out @ -> 1 0 }T
\ ... and that to the system's hash, which its record then does not name.
T{ s" abc" pad system-sha256  hsh hsh-kept @ 0<>  ah ah-shut @ execute  hsh hsh-kept @
   -> true true 0 }T
[then]
output /output erase
s" rm -r '" out-dir s+ s" '" s+ shell
fresh
cr .( tests/cli/elab-all.fs: all tests passed) cr bye
