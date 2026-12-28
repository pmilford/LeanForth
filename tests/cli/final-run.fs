\ Unit tests of cli/final-run.fs and cli/rested-on.fs without the seeds: which options go with
\ --final, the names of the list, its form, its number, and what makes it no list. Whole runs
\ are tests/elab/elab_final.py's.
include ../support/tester.fs
include ../support/scratch.fs
require ../../src/load/elab.fs
decimal
lf-rt order+ lf-lib order+ lf-bridge order+ lf-bridge-private order+
wordlist dup order+ set-current
: holds ( c-addr u c-addr2 u2 -- flag ) search nip nip ;
: is-text ( c-addr u c-addr2 u2 -- flag ) compare 0= ;
: fresh ( -- )
  al-free  output /output erase  el /el erase  cli-start  true el el-final-run !  s" a/f.lean" el el-file 2! ;
: refused-with ( xt -- n c-addr u )   \ the status (0: taken) and what is said
  catch dup if status-of-throw then  el el-why @ dup if string-text else 0 then ;
: says ( xt c-addr u -- n flag ) 2>r refused-with 2r> holds ;

\ ---- The command line.
T{ fresh ' ?final-options refused-with -> 0 0 0 }T
: with-trust ( -- ) fresh true el el-trust ! ?final-options ;
: with-times ( -- ) fresh times-on ?final-options ;
T{ ' with-trust s" a final run takes nothing on trust" says
   ' with-times s" --times is not given with --final" says -> 4 true 4 true }T
false tm tm-on !
\ An option of a list, with one file.
: with-field ( addr -- ) true swap ! ?final-options ;
T{ fresh al al-jobs ' with-field catch nip 0<>  fresh al al-spare ' with-field catch nip 0<>
   fresh al al-separate ' with-field catch nip 0<>  fresh al al-compare ' with-field catch nip 0<>
   -> true true true true }T
T{ fresh al al-megabytes ' with-field catch nip 0<>  fresh al al-seconds ' with-field catch nip 0<>
   -> true true }T
T{ fresh list-options?  true al al-megabytes ! list-options?  fresh true al al-seconds ! list-options?
   -> false true true }T
: with-results ( -- ) fresh s" r" al al-results 2! ?final-options ;
T{ ' with-results catch 0<> -> true }T
\ With a list, every file by a process of its own; without --final nothing is asked.
T{ fresh ?final al al-separate @  fresh false el el-final-run !  true el el-trust ! ?final al al-separate @
   -> true 0 }T
\ One file, or all of a list.
T{ fresh final-one?  true el el-all ! final-one? final-run?  fresh false el el-final-run ! final-one?
   -> true false true false }T

\ ---- The file of --rested-on: a new one, an empty one or an earlier list.
s" final-list" scratch-file 2constant list-file
list-file delete-file drop
: put-in ( c-addr u name-addr name-u -- )
  w/o create-file throw >r r@ write-file throw r> close-file throw ;
: put ( c-addr u -- ) list-file put-in ;
: to-list ( -- ) fresh list-file el el-rested 2! ?final-options ;
T{ ' to-list refused-with 2drop  s" " put ' to-list refused-with 2drop
   s\" # leanforth-rested-on 0.1\nx" put ' to-list refused-with 2drop -> 0 0 0 }T
T{ s" theorem" put ' to-list s" --rested-on: there is another file '" says
   s" # leanforth-rested" put ' to-list s" there is another file" says -> 4 true 4 true }T
: got ( -- c-addr u ) list-file slurp-file ;
T{ fresh list-file el el-rested 2! s" # new" list-written got s" # new" is-text -> true }T
\ (Nothing asked for: nothing written.)
T{ fresh s" # other" list-written got s" # new" is-text -> true }T
: to-full ( -- ) fresh s" /dev/full" el el-rested 2! s" text" list-written ;
: to-nowhere ( -- ) fresh s" none/such/list" el el-rested 2! s" text" list-written ;
T{ ' to-full s" --rested-on: cannot write '/dev/full'" says
   ' to-nowhere s" --rested-on: cannot write '" says -> 4 true 4 true }T
list-file delete-file throw

\ ---- -o: asked before the run, as without --final; and never the list's own file.
s" final-out.olean" scratch-file 2constant out-file
: with-out ( -- ) fresh out-file output! ?final-options ;
: to-nowhere' ( -- ) fresh s" no/such/o.olean" output! ?final-options ;
: with-both ( c-addr u -- ) fresh el el-rested 2!  out-file output!  ?final-options ;
: over-itself ( -- ) out-file with-both ;
: over-part ( -- ) out-file s" .private" s+ with-both ;
T{ ' with-out refused-with 2drop  ' to-nowhere' s" its folder does not exist" says -> 0 4 true }T
T{ ' over-itself s" -o: --rested-on writes this file" says  ' over-part s" -o: --rested-on writes this file" says
   -> 4 true 4 true }T
\ This process puts the parts into place, by its own number; one that a list started leaves that
\ to the list, whose number is in the mark.
T{ with-out one-listed  0 item it-output @ string-text out-file is-text
   output out-run @ io-process-get-pid = -> true true }T
: listed-too ( -- ) fresh  s" leanforth-report 88 3" el el-mark 2!  out-file output! ?final-options one-listed ;
T{ listed-too 0 item it-output @ output out-run @ -> 0 88 }T
T{ fresh one-listed 0 item it-output @ -> 0 }T

\ ---- Names: below their folder, wherever that is.
T{ s" /x/lib/A/B.olean" s" /x/lib" below-folder s" A/B.olean" is-text
   s" /x/lib//A.olean" s" /x/lib/" below-folder s" A.olean" is-text
   s" /x/library/A.olean" s" /x/lib" below-folder s" /x/library/A.olean" is-text
   s" A.olean" s" " below-folder s" A.olean" is-text -> true true true true }T
\ The folder inside another wins, in both orders; empty parts are none.
T{ s" /x/lib/in/A.olean" s" /x/lib:/x/lib/in" below-each s" A.olean" is-text
   s" /x/lib/in/A.olean" s" /x/lib/in::/x/lib" below-each s" A.olean" is-text
   s" /y/A.olean" s" /x/lib:/z" below-each s" /y/A.olean" is-text -> true true true }T
T{ fresh s" /s/seeds" el el-seeds 2!
   s" a/f.lean" short-name s" f.lean" is-text  s" /s/seeds/lean.seed" short-name s" lean.seed" is-text
   own-folder msg-new s" src/cli/elab.fs" msg+ string-text short-name s" src/cli/elab.fs" is-text
   -> true true true }T
T{ s" A/B c.olean" odd-name?  s\" A\nB" odd-name?  s" A\B" odd-name?  s\" A\rB" odd-name?  s" " odd-name?
   -> false true true true false }T

\ ---- The list. SHA-256 of `abc` is of the standard.
: abc# ( -- c-addr u ) s" ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" ;
T{ s" abc" digest$ abc# is-text -> true }T
: tells ( -- ) s" a/f.lean" s" abc" bytes-used ;
: listed ( report-addr report-u -- c-addr u ) rested-begin tells rested-end 0 rested-list ;
\ Its head: versions, options, how many files, the report, the status; then the hashes.
T{ fresh s\" f: accepted\nlast\n" listed 2dup s\" # leanforth-rested-on 0.1\n# Gforth " string-prefix? -rot
   2dup s\" ; Lean 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc\n# options: --final\n# files 1\n# f: accepted\n# last\n# status 0\n" holds -rot
   s\" ad  f.lean\n" holds rested# -> true true true 1 }T
\ After rested-end nothing more is taken in; a second list begins empty.
T{ tells rested# s" " listed nip rested# swap 0> -> 1 1 true }T
\ LeanForth's own source comes first, before a line of the file has run: the words that check,
\ and the scripts that start it.
: own-listed ( -- c-addr u ) fresh rested-begin rested-own rested-end s" " 0 rested-list ;
T{ own-listed s\"   src/cli/rested-on.fs\n" holds  own-listed s\"   bin/leanforth\n" holds
   own-listed s" /home" holds -> true true false }T
\ The second part: what was opened while the file's code ran, by the names that its process
\ handed over, each as it is after the run; a file that is gone, or a device, has no hash.
s" opened-file" scratch-file 2constant opened-file
s" abc" opened-file put-in
: units-of ( -- c-addr u )   \ a text as the file's process hands it over
  s\" u 0 1 0\nw " msg-new opened-file msg+ s\" \nw no/such\nw /dev/zero\nf 1\n" msg+ string-text ;
: with-opened ( -- c-addr u )
  fresh opened-file 1- el el-file 2!  rested-begin tells rested-end
  units-of save-mem rested-opened  s" " 0 rested-list ;
T{ with-opened s\" # opened while the file's code ran, as its process says:\nba7816bf8f01cfea" holds
   with-opened s\" 015ad  opened-file\n# not read after the run: no/such\n# not read after the run: /dev/zero\n" holds
   with-opened s\" # files 1\n" holds  rested# rested-opened# -> true true true 1 1 }T
T{ opened-file plain-file?  s" /dev/zero" plain-file?  s" src" plain-file?  s" no/such" plain-file?
   -> true false false false }T
\ One that is there and cannot be read has none either.
: closed-to-all ( c-addr u -- ) 2>r pad 0 s" chmod 000 " bytes-append 2r> bytes-append system ;
opened-file closed-to-all
T{ with-opened s\" # not read after the run: opened-file\n# not read after the run: no/such\n" holds  opened-file plain-file?
   -> true true }T
opened-file delete-file throw
\ A name that no list can hold is refused there too.
: odd-opened ( -- )
  fresh rested-begin rested-end  s\" w a%0Ab\n" save-mem rested-opened  s" " 0 rested-list 2drop ;
T{ ' odd-opened s" no list of a final run can hold it" says -> 4 true }T
\ Options that change a verdict or the form are in it, a path never is.
: optioned ( -- c-addr u )
  fresh true el el-json !  s" /p/q.olean" el el-olean 2!  s" /s/seeds" el el-seeds 2!
  s" -Dx=1" define-arg s" " listed ;
T{ fresh s" p" package!  s" " listed s\" # options: --final --package p\n" holds -> true }T
T{ optioned s\" # options: --final --json --compare -D x=1\n" holds  optioned s" /" holds -> true false }T
\ The same bytes under the same name give the same number, other bytes another.
: number-of ( file-addr file-u c-addr u -- digest-cell )
  rested-begin 2swap 2dup el el-file 2! 2swap bytes-used rested-end
  s" " 0 rested-list digest$ drop @ ;
T{ fresh s" a/f.lean" s" abc" number-of  s" /else/where/f.lean" s" abc" number-of =
   s" a/f.lean" s" abd" number-of  s" a/f.lean" s" abc" number-of =
   s" a/g.lean" s" abc" number-of  s" a/f.lean" s" abc" number-of = -> true false false }T
\ A name that could begin a line of its own, and no memory: no list.
: odd-list ( -- ) fresh rested-begin s\" x\ny" s" abc" bytes-used rested-end s" " 0 rested-list 2drop ;
: full-list ( -- ) fresh rested-begin outcome-exhausted rested-fault rested-end s" " 0 rested-list 2drop ;
T{ ' odd-list s" of a final run can hold it" says  ' full-list s" no memory for the list" says
   -> 4 true 3 true }T
\ (The first fault is the one that is told.)
T{ rested-begin outcome-invalid rested-fault outcome-exhausted rested-fault rs rs-fault @ rested-end -> outcome-invalid }T

\ ---- LeanForth's own source: what is loaded of src, and the scripts; no test, none of Gforth's.
: own-list ( -- c-addr u ) fresh rested-begin rested-end rested-own s" " 0 rested-list ;
T{ own-list s"   src/kernel/whnf.fs" holds  own-list s"   src/cli/rested-on.fs" holds
   own-list s"   bin/leanforth" holds  own-list s"   scripts/gforth-options" holds
   own-list s" tests/" holds  own-list s" /gforth/" holds -> true true true true false false }T
: missing-own ( -- ) s" none/such.fs" own-file+ ;
T{ fresh ' missing-own s" LeanForth's own file cannot be read: none/such.fs" says -> 5 true }T
T{ s" none/such" hashed-file s" unknown" is-text  true gforth-file nip  false gforth-file nip
   -> true 64 64 }T

\ ---- The one file in a list of one: checked from nothing, no process that could take its
\ place, and what a list's process of its own is started with.
: one ( final? -- item ) fresh el el-final-run !  /item 10 al al-items slab-init drop  s" f.lean" item+  0 item ;
T{ true one from-nothing?  false one from-nothing? -> true false }T
: stands? ( final? -- flag ) one 1 pk part-status ! may-stand? ;
T{ true stands? false stands? -> true false }T
: apart ( why final? -- state status ) one tuck set-apart dup it-state @ swap it-status @ ;
: short-has? ( c-addr u -- flag ) 0 item it-short @ string-text 2swap holds ;
T{ apart-two true apart 2 = swap it-done =  s" one theorem over different axioms" short-has?  s" not known" short-has?
   -> true true true false }T
T{ apart-unknown true apart 2 = swap it-done =  s" different axioms is not known" short-has? -> true true true }T
T{ apart-two false apart drop it-done =  apart-unknown false apart drop it-done = -> false false }T
\ What a checking copy says then in the place of its report: why; but errors of Lean's are
\ told, and a check that stopped tells that itself when the answer is not known.
: said-of ( why stopped? -- c-addr u )
  fresh if s" gone" msg-new why! then  al al-apart ! true un un-finished !
  s" report" ?apart  units-let-go ;
T{ fresh apart-two al al-apart ! s" report" ?apart s" report" is-text -> true }T
T{ 0 false said-of s" report" is-text  apart-two false said-of apart-two apart-why is-text
   apart-two true said-of apart-two apart-why is-text  apart-unknown false said-of apart-unknown apart-why is-text
   apart-unknown true said-of s" report" is-text -> true true true true true }T
: flags$ ( final? -- c-addr u ) one drop bytes-new flags+ bytes$ ;
T{ true flags$ s" --final " holds  false flags$ s" --final" holds -> true false }T
\ --final has --strict-axioms with it.
T{ fresh false el el-final-run !  s" --final" (all-option) final-run? cli-tally-state tallied-strict @
   -> true true true }T
\ A report that its process did not finish, as text and as JSON.
: lost-text ( json? -- c-addr u ) fresh el el-json ! s" why" msg-new why! lost-report ;
T{ false lost-text s\" error: why\n" is-text  true lost-text s\" \"stopped\":\"why\"" holds -> true true }T
\ What Lean's module file is called in a final report: by its name alone.
T{ fresh s" /p/q.olean" el el-olean 2! compared-file s" q.olean" is-text
   false el el-final-run ! compared-file s" /p/q.olean" is-text -> true true }T
T{ s" q" file-part s" q" is-text  s" a/" file-part nip -> true 0 }T

\ ---- The report of the one file: what it printed, its check's report as it came, the list.
: ended ( json? status c-addr u -- )   \ the file's process ended so, with these few words
  {: json? status a u :}  true one {: it :}  json? el el-json !  json-tools-made
  s\" said\n" msg-new it it-printed !  s\" f: a line\n" msg-new it it-record !
  a u msg-new it it-short !  status it it-status !  rested-begin tells ;
: one-told ( -- n c-addr u )   \ the exit status, and all that is printed
  [: 0 item ['] one-reported catch ?dup if nip status-of-throw else 0 then ;] >string-execute ;
2variable said   \ a run's text, kept while it is asked for several things
: told-as ( json? status c-addr u -- n ) ended one-told save-mem said 2! ;
: has ( c-addr u -- flag ) said 2@ 2swap holds ;
T{ false 0 s" 1 accepted" told-as
   said 2@ s\" said\n\n---- LeanForth's report ----\nFINAL RUN (--final): " string-prefix?
   s\" handed over\nf: a line\nrested on " has  s" files; SHA-256 of their list: " has
   s" Gforth " has -> 0 true true true true }T
T{ true 0 s" 1 accepted" told-as
   s\" said\n\n\nf: a line\n{\"format\":\"leanforth-elab-rested-on\",\"version\":\"0.1\",\"files\":" has
   s\" \"gforthImageSha256\":\"" has  s" FINAL RUN" has -> 0 true true false }T
\ With -o what became of the module file, after the report and before the last line.
: ended-out ( json? -- n )
  0 s" 1 accepted" ended  s" o.olean" msg-new 0 item it-output held!
  s\" written\n" msg-new 0 item it-told held!  s\" {written}\n" msg-new 0 item it-written held!
  one-told save-mem said 2! ;
T{ false ended-out  s\" f: a line\nwritten\nrested on " has -> 0 true }T
T{ true ended-out  s\" f: a line\n{written}\n{\"format\":\"leanforth-elab-rested-on" has -> 0 true }T
\ The status is the file's, in the report and in the list.
T{ false 6 s" 1 NOT PROVED" told-as  rs rs-list slab-data s\" \n# status 6\n" holds -> 6 true }T
\ A run that stopped: no number, as text one line that says so.
T{ false 2 s" stopped: why" told-as  s" there is no list of what it rested on" has
   s" SHA-256" has  rested# -> 2 true false 1 }T
T{ true 2 s" stopped: why" told-as s" rested" has -> 2 false }T
rested-end
\ With --rested-on the report names the list, and its number is that of the file written.
: named-list ( -- n )
  false 0 s" 1 accepted" ended  list-file el el-rested 2!  one-told save-mem said 2! ;
T{ named-list  s" final-list)" has  got digest$ has  got s\" # f: a line\n# status 0\n" holds
   -> 0 true true true }T
rested-end  list-file delete-file throw

\ The one file is the list's one item, with --compare's module file; copies can be made here.
T{ fresh one-listed items# 0 item it-file @ string-text s" a/f.lean" is-text 0 item it-built @
   -> 1 true 0 }T
T{ fresh s" o.olean" el el-olean 2! one-listed 0 item it-built @ string-text s" o.olean" is-text -> true }T
T{ fresh ' ?final-copies refused-with 2drop al al-jobs @ -> 0 1 }T

\ No memory for a file's line is a fault that the list's end tells. (Nothing is thrown.)
: short-list ( -- ) fresh rested-begin  rs rs-hashes slab-free  1 4 rs rs-hashes slab-init drop
  tells rested-end s" " 0 rested-list 2drop ;
T{ ' short-list s" no memory for the list" says -> 3 true }T
\ The report's few words, for the process of a list, are those of the file's check.
T{ fresh s" few words" msg-new el el-short !  ' .in-short >string-execute s" few words" is-text -> true }T

\ ---- What stops a run has no list.
T{ s" stopped: x" stopped-short?  s" 2 accepted" stopped-short?  s" " stopped-short? -> true false false }T
\ (Last, as it changes a word of Gforth's.) An image that is not found has no hash.
: no-image ( c-addr u path -- ior ) drop 2drop -1 ;
' no-image ' open-path-file replace-word
T{ false gforth-file s" unknown" is-text -> true }T
fresh
cr .( tests/cli/final-run.fs: all tests passed) cr bye
