\ bin/leanforth seeds --from DIR --out SEEDS [--json] ... (docs/user/BUILD.md;
\ docs/design/OWN_SEEDS.md, slice 4b-1): the three files with Lean's code from which
\ LeanForth starts, and the index beside them, made anew from the module files of Init,
\ Std and Lean below DIR, without any program of Lean's own.
\
\ What writes them is the Lean program scripts/dump_ir.lean. A copy of this process
\ elaborates its text, with DIR as the only folder for imports, and one command behind it
\ for each seed. It tells which module files it opened, each with its sum. This process
\ holds the sums against the records that `build` writes beside its module files
\ (build-record.fs), hashes the three seeds, compares them with the ones that LeanForth
\ knows (il/seed-pins.fs), and makes the index when all three are those (ADR 0040: a run
\ takes no index for others).
\
\ Untrusted: whoever uses the seeds compares them again. So nothing is refused here for
\ what a record says or lacks, nor for a seed that is another; both are told.
\
\ All files or none: they are made in the new folder SEEDS.new, which then gets its name.
\
\ Entry: seeds-run ( -- n )  the command line run; the exit status plus 100.
\ State: one context record, ss, and those of build.fs and what it uses.

base @ decimal
require ../il/index-make.fs
require ./build.fs

bridge-open
lf-bridge-private set-current
begin-structure /ss
  2 cells +field ss-from       \ --from DIR
  2 cells +field ss-out        \ --out SEEDS
  field: ss-folder             \ DIR's real path, a String. All Strings are owned
  field: ss-place              \ SEEDS, by the real path of the folder that it is in
  field: ss-new                \ the same with .new
  field: ss-begun              \ whether this run made that folder
  field: ss-dumper             \ the SHA-256 of dump_ir.lean, a String
  field: ss-printed            \ what the copy printed, a String
  field: ss-why                \ how it ended, in a few words, a String
  /memo +field ss-met          \ the files that it opened, by name: 1 + the place in
  field: ss-sums               \ their sums, an Array of Strings
  /record +field ss-record     \ the record being read
  field: ss-modules            \ how many modules it read,
  field: ss-ours               \ how many of them have a record of ours that fits,
  field: ss-own                \ how many of these were made with own seeds,
  field: ss-stage0             \ and how many as by a stage 0 of Lean
  field: ss-other              \ the first without such a record, a String, or 0
  field: ss-made               \ the sums of the seeds and of the index made, an Array
  field: ss-known              \ how many of the seeds are the known ones
end-structure
/ss context-record: ss
: ss-free ( -- )
  ss ss-folder held-go  ss ss-place held-go  ss ss-new held-go  ss ss-dumper held-go
  ss ss-printed held-go  ss ss-why held-go  ss ss-sums held-go  ss ss-other held-go
  ss ss-made held-go  ss ss-record record-free  ss ss-met nmap-free  ss /ss erase ;
' ss-free context-teardown

\ ---- The command line.
: seeds-usage ( -- s )
  s" usage: seeds [--seeds DIR | --own-seeds DIR] [--json] [--no-machine-code]" msg-new
  s"  --from DIR --out NEW-DIR" msg+ ;
: seeds-arg ( c-addr u -- )
  s" --from" option-is if value-arg ss ss-from 2! exit then
  s" --out" option-is if value-arg ss ss-out 2! exit then
  s" --json" option-is if true el el-json ! exit then
  seeds-option ?exit  threaded-option ?exit  2drop usage ;
\ (What runs is the code of the seeds, and what it reads the module files of DIR: the two
\ may be of different rounds, so no code is taken from the one for a name of the other.)
: seeds-line ( -- )
  begin next-arg dup while seeds-arg repeat 2drop
  ss ss-from absent-arg?  ss ss-out absent-arg? or if usage then
  s" interpreter.prefer_native=false" define+  1 al al-jobs ! ;

\ ---- The folders.
: from-found ( -- )
  ss ss-from 2@ real-folder swap ss ss-folder held!
  0= if s" --from: there is no folder '" ss ss-from cannot-use then ;
: no-last-slash ( c-addr u -- c-addr u' )
  begin dup 1 > while 2dup slash-ended? while 1- repeat then ;
: out-folder ( -- s )   \ the one that SEEDS will be in
  ss ss-out 2@ no-last-slash folder-of real-folder 0= if
    drop s" --out: its folder does not exist, of '" ss ss-out cannot-use then ;
: out-named ( -- )
  out-folder s" /" msg+ ss ss-out 2@ no-last-slash file-part msg+ ss ss-place held!
  ss ss-place @ string-text msg-new s" .new" msg+ ss ss-new held! ;
: ?nameable ( a-addr -- )   \ that name goes through Lean's Strings
  dup 2@ utf8-valid? if drop exit then
  s" a folder's name has to be UTF-8, not '" rot cannot-use ;
: ?out-free ( -- )
  ss ss-place @ string-text false name-mode if   \ (a link that leads nowhere is one too)
    s" --out: something has that name already: '" ss ss-out cannot-use then ;
: new-refused ( ior -- )
  s" cannot make the folder '" msg-new ss ss-new @ string-text msg+ s" ': " msg+
  over errno+  swap ior-errno errno-there = if
    s"  (one that an ended run left can be deleted)" msg+ then
  exit-malformed status-fail ;
: new-made ( -- )
  ss ss-new @ string-text folder-new ?dup if new-refused then  true ss ss-begun ! ;
: seed-file ( k s -- s' )   \ that seed's name in a folder, a new String
  string-text msg-new swap seed-texts texts-at msg+ ;
: file-dropped ( s -- ) dup string-text delete-file drop  dec ;
: seed-dropped ( k -- )   \ (scripts/dump_ir.lean writes NAME.new first)
  dup ss ss-new @ seed-file file-dropped
  ss ss-new @ seed-file s" .new" msg+ file-dropped ;
\ Only what this run wrote there: with anything else in it the folder stays.
: new-dropped ( -- )
  ss ss-begun @ 0= if exit then
  seeds# 1+ 0 do i seed-dropped loop  ss ss-new @ string-text folder-gone drop ;

\ ---- The text: the dumper's, and a command for each seed.
: dumper-name ( -- s ) own-folder msg-new s" scripts/dump_ir.lean" msg+ ;
: dumper-got ( -- s )
  dumper-name dup string-text file-slurped 0= if
    string-text s" cannot read LeanForth's own file '" exit-malformed cannot then
  rot dec  2dup sum-of-text ss ss-dumper held!  2dup msg-new -rot drop free drop ;
\ As a string literal of Lean's: what Lean's JSON writes for a string is one. (It is
\ UTF-8: a String made here is.)
: lean-quoted ( c-addr u -- )
  true jl jw-lean !  ['] byte+ jl jw-start  jl jw-string  false jl jw-lean !
  jl jw-end ?room ;
: dump-command+ ( k -- )
  s\" \n#eval show IO Unit from do\n  let r ← dumpRoots " byte+
  dup ss ss-new @ seed-file dup string-text lean-quoted dec
  s\"  [\"" byte+  seed-roots texts-at byte+
  s\" \"]\n  unless r == 0 do throw (IO.userError \"a seed was not written\")\n" byte+ ;
: dump-text ( -- s )
  bytes-new  dumper-got dup string-text byte+ dec
  seeds# 0 do i dump-command+ loop  bytes$ lossy ;

\ ---- The run of it, in a copy. Its message: a line `status whybytes`, why, and the lines
\ of bridge/units.fs on the files that it opened.
: dump-said ( slab -- )
  bytes-new  cli-worst @ number.  el el-short @ string-text nip number.  s\" \n" byte+
  el el-short @ string-text byte+  files-opened$ byte+
  bytes$ rot slab-append ?room ;
: dump-copy ( k slab -- )
  nip own-tally  ['] opened-summed bytes-wanted!
  s" DumpIr" el el-name 2!  s" scripts/dump_ir.lean" el el-file 2!
  [: file-ended drop ;] ended-how  dump-said  io-flush-all ;
: dump-got ( c-addr u -- status )
  rest!  line-next n-field exit-not-leans bounded -rot  n-field nip nip
  bytes-taken msg-new ss ss-why held! ;

\ ---- Which modules it read, and which of them have a record that says so: `build` made
\ them here. (A part that it did not open is no question.)
: opened-sum+ ( name-addr name-u mark sum-addr sum-u -- )
  msg-new ss ss-sums held+  drop
  path-key ss ss-sums @ array-size swap ss ss-met nmap-number! ;
: sum-told ( c-addr u -- s | 0 )
  path-key dup ss ss-met nmap-number swap dec
  dup if 1- ss ss-sums @ swap array-uget-borrowed then ;
: part-ours? ( names k -- flag )
  {: names k :}  names k array-uget-borrowed string-text sum-told {: s :}
  s 0= if true exit then
  k ss ss-record rc-sums @ array-size < 0= if false exit then
  s string-text k ss ss-record record-sum? ;
: part-amiss? ( names k -- names flag ) over swap part-ours? 0= ;
: parts-ours? ( names -- flag )
  dup array-size ['] part-amiss? find-index if drop false else true then ;
: module-named ( c-addr u -- s )   \ by its first part's name
  ss ss-folder @ string-text nip 1+ /string
  path-name dup 0= if drop 0 box then  s" " msg-new swap msg-name+ ;
: record-slurped ( c-addr u -- c-addr' u' true | false )
  without-ending msg-new s" .json" msg+ dup string-text file-slurped
  if rot dec true else dec false then ;
: record-stands? ( c-addr u -- flag )
  record-slurped 0= if false exit then
  2dup ss ss-record record-alone?  nip swap free drop ;
: built-here? ( c-addr u -- flag )
  2dup module-named {: a u name :}
  ss ss-record record-free  name ss ss-record rc-name !
  a u record-stands? if a u parts-of-module dup parts-ours? swap dec else false then
  name dec ;
: ours+ ( -- )
  1 ss ss-ours +!  ss ss-record rc-own-seeds @ if 1 ss ss-own +! then
  ss ss-record rc-stage0 @ if 1 ss ss-stage0 +! then ;
: module-counted ( c-addr u -- )
  1 ss ss-modules +!  2dup built-here? if 2drop ours+ exit then
  ss ss-other @ if 2drop else module-named ss ss-other ! then ;
: opened-file ( name-addr name-u mark sum-addr sum-u -- )
  2drop drop  2dup ss ss-folder @ in-that? >r  2dup s" .olean" text-ends? r> and
  if module-counted else 2drop then ;
: modules-asked ( -- )
  mk-empty-array ss ss-sums held!  bd bd-rest 2@ ['] opened-sum+ units-files
  bd bd-rest 2@ ['] opened-file units-files ;
: dump-heard ( copy -- status )
  {: copy :}  copy copy-printed lossy ss ss-printed held!
  copy copy-message if dump-got modules-asked
  else copy loss swap ss ss-why held! then  copy copy-done ;
: dumped ( -- )
  dump-text el el-text held!  0 ['] dump-copy copy-made
  al al-copies copies-next dump-heard
  dup whole-status? if drop else ss ss-why @ counted swap status-fail then ;

\ ---- What came out.
: ?dumped ( path flag -- )   \ or the run ends
  if drop exit then  string-text s" the dump did not write '" exit-fault cannot ;
: made-summed ( k -- )
  ss ss-new @ seed-file >r  r@ string-text file-slurped r@ swap ?dumped
  2dup sum-of-text ss ss-made held+  drop free drop  r> dec ;
: made-sum ( k -- c-addr u ) ss ss-made @ swap array-uget-borrowed string-text ;
: made-known? ( k -- flag ) dup made-sum rot seed-pin hex$ compare 0= ;
: all-known? ( -- flag ) true seeds# 0 do i made-known? and loop ;
: ?indexed ( outcome -- )
  dup ok? if drop exit then
  s" the index was not made: " msg-new over outcome-text msg+
  swap outcome>code status-fail ;
: index-added ( -- )   \ (only for the known seeds: ADR 0040 takes no other)
  all-known? 0= if exit then
  ss ss-new @ string-text index-folder ?indexed
  made-digest hex$ msg-new ss ss-made held+ ;
292 constant read-only   \ r--r--r--, as nothing has to write a seed again
: seed-closed ( k -- )
  ss ss-new @ seed-file {: s :}
  s string-text read-only name-mode! ?dup if
    s" cannot make a seed read-only: " msg-new swap errno+ exit-malformed status-fail then
  s dec ;
: put-in-place ( -- )
  ss ss-new @ string-text ss ss-place @ string-text rename-new ?dup if
    s" cannot give the new folder its name: " msg-new swap errno+
    exit-malformed status-fail then ;
: seeds-made ( -- )
  search-path  ['] set-up al al-copies copies-setup!  dumped
  mk-empty-array ss ss-made held!  seeds# 0 do i made-summed loop
  index-added  seeds# 0 do i seed-closed loop  put-in-place ;

\ ---- The report.
: sums# ( -- n ) ss ss-made @ array-size ;
: seed-file-name ( k -- c-addr u ) seed-texts texts-at 1 /string ;
: known-word ( k -- c-addr u ) made-known? if s" known" else s" other" then ;
\ (Of the index its header's, as the pin is: that has the sums of all its parts.)
: .made ( k -- )
  dup seed-file-name type ." : " dup known-word type ." , SHA-256 "
  dup seeds# = if ." of its header " then  made-sum type cr ;
: .how-built ( -- )
  ss ss-own @ ?dup if ."  (with own seeds: " .decimal ." )" then
  ss ss-stage0 @ ?dup if ."  (as by a stage 0 of Lean: " .decimal ." )" then ;
: .modules ( -- )
  ." module files read: of " ss ss-modules @ .decimal ."  modules; built here, as their "
  ." records say: " ss ss-ours @ .decimal  .how-built
  ss ss-other @ ?dup if ." ; not built here, the first: " string-text .text then cr ;
: .others ( -- )
  all-known? if exit then
  ." a run takes these seeds only by --own-seeds: they are not the ones that LeanForth "
  ." was made for" cr ;
: t-seeds ( -- )
  ss ss-printed @ string-text .printed
  ." made by scripts/dump_ir.lean, SHA-256 " ss ss-dumper @ string-text type cr
  .modules  sums# 0 ?do i .made loop  .others
  ." written: " ss ss-place @ string-text .text cr ;
: j-seeds-head ( -- )
  j-open  s" leanforth-seeds" s" format" j-text  s" 0.1" s" version" j-text
  seeds-word s" seeds" j-text ;
: j-made ( k -- )
  jw jw-open-object  dup seed-file-name s" name" j-text  dup made-sum s" sha256" j-text
  made-known? s" known" j-flag  jw jw-close-object ;
: j-modules ( -- )
  ss ss-modules @ s" modules" j-n  ss ss-ours @ s" builtHere" j-n
  ss ss-own @ s" withOwnSeeds" j-n  ss ss-stage0 @ s" asStage0" j-n
  ss ss-other @ ?dup if string-text s" firstNotBuiltHere" j-text then ;
: j-seeds ( -- )
  j-seeds-head  ss ss-dumper @ string-text s" dumper" j-text  j-modules
  ss ss-printed @ string-text s" printed" j-text
  s" files" jw jw-key jw jw-open-array  sums# 0 ?do i j-made loop  jw jw-close-array
  ss ss-place @ string-text s" written" j-text  cli-worst @ s" status" j-n  j-close ;
: j-seeds-stopped ( -- )
  j-seeds-head  ss ss-printed @ string-of s" printed" j-text
  stop-text s" stopped" j-text  cli-worst @ s" status" j-n  j-close ;
: t-seeds-stopped ( -- )
  ss ss-printed @ string-of .printed  ." error: " stop-text type cr ;
: seeds-stopped ( code -- )
  run-stopped  ['] j-seeds-stopped ['] t-seeds-stopped reported ;

\ ---- The command.
: from-only ( -- list ) ss ss-folder @ string-text mk-string 0 box list-cons ;
: .which-seeds ( -- ) seeds-strange? if .own-seeds cr then ;
: seeds-begun ( -- )
  ?can-copy  run-numbered al al-run @ output-run!  json-tools-made
  ss ss-from ?nameable  ss ss-out ?nameable
  from-found out-named ?out-free  ['] seeds-loaded part-seeds during
  s" no seeds are made" ['] .which-seeds seeds-asked ;
\ (Whatever ends the work, a copy that is still at it is ended first.)
: made-or-gone ( -- )
  [: new-made seeds-made ;] catch
  ?dup if al al-copies copies-stop new-dropped throw then ;
: seeds-command ( -- )
  seeds-line seeds-begun  made-or-gone  ['] j-seeds ['] t-seeds reported ;
lf-bridge set-current
: seeds-run ( -- n )
  s" LEANFORTH_SEEDS" getenv el el-seeds 2!  cli-start
  ['] seeds-usage el el-usage !  ['] from-only el el-paths !
  ['] seeds-command catch ?dup if seeds-stopped then  cli-worst @ 100 + ;
bridge-close
base !
