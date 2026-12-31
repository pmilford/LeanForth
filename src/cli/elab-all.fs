\ bin/leanforth elab --all LIST [--jobs N] [--results F] [--separate] [--compare-all]
\ [--max-memory MB] [--max-seconds S] [--free MB] [-o DIR] [the options of elab]: many
\ Lean files in one run (ADR 0025; docs/user/ELAB.md). LIST has a path a line; an empty
\ line and one that begins with # are passed over. Each file gets the verdict and the
\ report of `elab FILE.lean`, in one of two ways:
\   - in this run: this process loads the seeds and reads every module file the list's
\     files import, and runs no code of theirs. For each file it makes two copies of
\     itself, one after the other (lib/copies.fs): the first runs Lean's code on the file
\     and hands over what it declares (bridge/units.fs); the second, made from this
\     process again, checks that and gives the report. So no code of a file ever runs in a
\     process that gives a verdict, and none can reach another file's. This process checks
\     the constants of the imports itself, each once, before the files that use them
\     (bridge/library-plan.fs; which, it reads from the modules that Lean built of the
\     files, where LEAN_PATH has them), and the second copy goes on in that session. Only
\     when it accepts all of a file is its report kept: any other file is checked once
\     more in a third copy, imports and all, as if nothing had been checked before;
\   - with the file (--separate, or where the system has no copies): `elab FILE.lean` in a
\     process of its own, started anew, which shares nothing with any other.
\ -o FOLDER: the LeanForth text of each Lean file A/B.lean is written as FOLDER/A/B.lf, by
\ the first copy (cli/text-out.fs), whose last line says what became of it.
\ --jobs with one file (--final, --kept): the constants of its imports are checked by its
\ checking copy and N copies of that (bridge/ahead.fs), and by no library beside it. In a
\ list N is how many files run at once, and the library is checked by one process.
\ --compare-all: each file that has a module file made by Lean in LEAN_PATH is compared
\ with it, as by --compare; no verdict rests on that. The report says so only of a file
\ whose comparison was made: not when Lean reported errors or the run stopped.
\ -o DIR: the module file of each file below DIR, by the module's name. The process that
\ runs a file's code leaves the parts beside their places (cli/elab-output.fs); this one,
\ which runs none, puts them there when the file's status is 0 or 7, or deletes them.
\ A file whose process dies or passes a limit has a report that says so, and the others go
\ on. The reports are kept in this process and printed when the last file is done; F gets
\ each as it is done, a JSON object a line (schemas/elab-all-0.1.schema.json), and only
\ shows how far the run is: a file's code could write to it.
\ The status is the most severe of the files' (cli/tally.fs).
\
\ With --final each file is checked by a process of its own that is started anew and does
\ what cli/final-run.fs says: the two copies above for one file, no library.
\
\ With --kept (cli/elab-kept.fs) proofs of the imports that were checked before are
\ believed, by the library as by the checks of the files: those of earlier runs, read
\ before any file's code runs, and those of this one, from this process and the checking
\ copies. Only this process keeps them, about once a minute and at the end.
\
\ Entry: elab.fs's elab-all, for a command line with --all.
\ State: one context record, al, and elab.fs's.

base @ decimal
require ../lib/slab.fs
require ../lib/bytes.fs
require ../lib/decimal.fs
require ../lib/fields.fs   \ field-number
require ../lib/find.fs
require ../lib/json.fs
require ../lib/json-write.fs
require ../lib/copies.fs
require ../lib/shell-word.fs
require ../lib/folders.fs
require ../rt/region.fs
require ./elab.fs
require ./elab-output.fs   \ errno+
require ./kept-run.fs
require ../bridge/kept.fs
require ./text-out.fs
require ../bridge/library-plan.fs

bridge-open
lf-bridge-private set-current
\ How far a file is.
0 constant it-waits   1 constant it-runs   2 constant it-declared   3 constant it-checks
4 constant it-done
begin-structure /item
  field: it-state
  field: it-file            \ its path, a String
  field: it-built           \ --compare-all: Lean's module file of it, a String, or 0
  field: it-lf              \ -o: the LeanForth text to write of it, a String, or 0
  field: it-said            \ what its process said of that text, a line of JSON, or 0
  field: it-text            \ its text, a String, read once before any file's code; or 0
  field: it-printed         \ what its process printed, a String, or 0
  field: it-module          \ the data of the module Lean built of it (borrowed), or 0
  field: it-planned         \ true: what it needs was checked, or could not be planned
  field: it-again           \ why it is checked once more, a String, or 0
  field: it-alone           \ true: in a process of its own, started anew
  field: it-looks           \ --kept: how often its check was made with more proofs whole
  field: it-rowless         \ true: no proof of an earlier run is believed for it
  /slab +field it-whole     \ the places of the theorems whose proofs it is given
  /slab +field it-units     \ what it declares (units.fs)
  field: it-compared        \ true: its constants were compared with it-built's
  field: it-status
  field: it-short           \ the report in a few words, a String
  field: it-record          \ the report, a line of JSON, a String
  2 cells +field it-begun   \ when it began, in microseconds
  field: it-spent           \ the processor time of its copies, in microseconds
  field: it-own             \ the most memory that one of them had to itself, in bytes
  field: it-output          \ -o: its module file's name, a String, or 0
  field: it-written         \ what became of that, a line of JSON, a String, or 0
  field: it-told            \ and as text
  field: it-placed          \ true: the module file is there
  field: it-pipe            \ --separate: its process's output, a fileid
end-structure
10 constant json-depth   \ of a line of a report
begin-structure /al
  2 cells +field al-list    \ LIST
  2 cells +field al-results \ F
  2 cells +field al-texts   \ -o's FOLDER, or nothing
  2 cells +field al-output  \ -o: DIR
  2 cells +field al-ready   \ the folder last made for module files
  field: al-imports         \ the folders of LEAN_PATH, their real paths, an Array, or 0
  field: al-jobs
  field: al-helpers         \ of one file's checking copy (bridge/ahead.fs)
  field: al-separate        \ true: --separate
  2 cells +field al-launcher   \ bin/leanforth, which it starts
  field: al-compare         \ true: --compare-all
  field: al-megabytes  field: al-seconds   \ the limits of a file's process
  field: al-spare           \ --free: MB free before another copy is begun, or 0
  field: al-run             \ this run's number
  field: al-apart           \ in a checking copy: why its file is set apart, or 0
  field: al-file            \ F, open, or 0
  field: al-beside          \ xt ( item -- ), run while a file's check runs, or 0
  field: al-refused         \ the files' machineCodeRefused, their sum
  /slab +field al-items     \ /item each
  /slab +field al-bytes     \ a text being made
  /copies +field al-copies
  /json +field al-json      \ a report's line, read
  2 json-depth + 0 jw-size +field al-writer
end-structure
/al context-record: al
: seen-json ( -- view ) al al-json ;
: jl ( -- writer ) al al-writer ;
: helped? ( -- flag ) al al-helpers @ 1 > ;
: item ( k -- a-addr ) al al-items slab-at ;
: items# ( -- n ) al al-items slab-count ;
: item-free ( item -- )
  dup it-file held-go dup it-built held-go dup it-text held-go dup it-printed held-go
  dup it-lf held-go dup it-said held-go dup it-short held-go dup it-record held-go
  dup it-again held-go dup it-output held-go dup it-written held-go dup it-told held-go
  dup it-whole slab-free  it-units slab-free ;
: al-free ( -- )
  ['] item-free al al-items slab-free-each  al al-bytes slab-free
  seen-json json-free  al al-imports held-go  al /al erase ;
' al-free context-teardown
\ A text made at the end of al-bytes.
: bytes-new ( -- )
  1 al al-bytes units-anew ;
: byte+ ( c-addr u -- ) al al-bytes slab-append ?room ;
: bytes$ ( -- c-addr u ) al al-bytes slab-data ;
\ The same as a word of a command of the shell; a number.
: word+ ( c-addr u -- )
  al al-bytes shell-word ?dup if
    drop s" a zero byte in an argument" exit-malformed fail then s"  " byte+ ;
: count+ ( u -- ) u>decimal byte+ ;
: begun ( item -- ) utime rot it-begun 2! ;
: status-fail ( s n -- ) swap why! elab-stop ;

\ ---- The command line.
: number-arg ( -- u )
  value-arg field-number 0= if usage 0 then dup 0= if usage then ;
: all-word ( c-addr u -- true | c-addr u false )   \ those without a number
  s" --separate" option-is if true al al-separate ! true exit then
  s" --compare-all" option-is if true al al-compare ! true exit then
  s" --results" option-is if value-arg al al-results 2! true exit then
  s" --all" option-is if true el el-all !  value-arg al al-list 2! true else false then ;
: final-word ( c-addr u -- true | c-addr u false )
  s" --final" option-is dup
  if true el el-final-run ! true cli-strict-axioms! true ks-text! then ;
: all-number ( c-addr u -- a-addr true | c-addr u false )   \ where its number goes
  s" --jobs" option-is if al al-jobs true exit then
  s" --max-memory" option-is if al al-megabytes true exit then
  s" --max-seconds" option-is if al al-seconds true exit then
  s" --free" option-is if al al-spare true else false then ;
: (all-option) ( c-addr u -- true | c-addr u false )
  all-word if true exit then  final-word if true exit then
  all-number if number-arg swap ! true else false then ;
' (all-option) is all-option
\ (In this run the verdicts rest on the imports' real constants: nothing to trust.)
: ?trust-apart ( -- )
  el el-trust @ al al-separate @ 0= and 0= if exit then
  s" --all takes --trust-imports only with --separate" exit-malformed fail ;
: ?final-seeds ( -- )
  el el-own-seeds @
  s" --final is not given with --own-seeds: it takes only the seeds that LeanForth knows"
  ?malformed ;
\ --final checks everything, and whatever the way each file by a process of its own.
: ?final ( -- )
  final-run? 0= if exit then  el el-trust @
  s" --final is not given with --trust-imports: a final run takes nothing on trust"
  ?malformed  ?final-seeds
  true al al-separate ! ;
\ (What belongs to one file has no place here.)
\ -o FOLDER is the list's: each file gets a name of its own from it.
: texts-folder ( -- ) text-file al al-texts 2!  0 0 el el-out 2! ;
: ?options ( -- )
  ?final  times? compare? or packed? or if usage then
  al al-compare @ ?untrusted  ?trust-apart
  al al-jobs @ 0= if 1 al al-jobs ! then  texts-folder ;

\ ---- The files.
: item+ ( c-addr u -- )
  al al-items slab-claim-one ?room {: it :}  it /item erase
  msg-new it it-file ! ;
: listed-line ( c-addr u -- )
  13 before-char  dup 0= if 2drop exit then
  2dup s" #" string-prefix? if 2drop else item+ then ;
: cannot ( c-addr u c-addr2 u2 n -- ) >r msg-new -rot msg+ s" '" msg+ r> status-fail ;
\ The same of a file that the command line names; a-addr holds its name.
: cannot-use ( c-addr u a-addr -- ) 2@ 2swap exit-malformed cannot ;
: cannot-name ( c-addr u a-addr -- ) @ string-text 2swap exit-malformed cannot ;
: list-text ( -- c-addr u )
  al al-list 2@ ['] slurp-file catch if
    s" cannot read the list '" al al-list cannot-use then ;
: list-read ( -- )
  /item al al-items slab-open ?room
  list-text 2dup ['] listed-line lines-each drop free throw
  items# 0= if s" no file is named in '" al al-list cannot-use then ;
\ F is written over only when it is empty or an earlier run's, and is no file that the run
\ reads or writes besides, whatever path names it.
: record-start ( -- c-addr u ) s\" {\"format\":\"leanforth-elab-file\"" ;
: starts-with? ( file-addr file-u c-addr u -- flag )   \ or empty
  {: file n a u | fid head[ 64 ] :}
  file n r/o open-file if drop false exit then to fid
  head[ 64 fid read-file if drop 1 then  fid close-file drop
  dup 0= if drop true exit then  head[ swap a u string-prefix? ;
: earlier-results? ( c-addr u -- flag ) record-start starts-with? ;
: ?replaceable ( c-addr u -- )
  ['] earlier-results? -rot may-write? 0= if
    s" --results: there is another file '" al al-results cannot-use then ;
\ --compare-all: the module file that Lean made of a list's file, where LEAN_PATH has one:
\ by the module's name, which is the file's path below the current folder.
: lossy ( c-addr u -- s ) mk-string-from-bytes ;   \ any bytes, as Lean reads a text
: built-of ( item -- s | 0 )
  it-file @ string-text el el-file 2!  main-name dup 0= if exit then
  dup s" LEAN_PATH" getenv mp-in-path swap dec
  dup string-text file-status nip if dec 0 then ;
: built-found ( -- )
  al al-compare @ if [: dup built-of swap it-built ! ;] al al-items slab-each then ;

\ ---- -o: the names of the texts, their folders made; before any file is run.
: texts? ( -- flag ) al al-texts 2@ nip 0<> ;
: ?below ( item -- )
  it-file @ string-text below-here path-name ?dup if dec exit then
  s" -o FOLDER: the list has a file that is not below this folder" out-usage ;
: ?text-writable ( c-addr u -- )
  2dup folders-made 0= if text-writable? if exit then else 2drop then
  s" -o FOLDER: a text cannot be written there" out-usage ;
: lf-named ( item -- )
  dup it-file @ string-text lean-file? 0= if drop exit then  dup ?below
  dup it-file @ string-text al al-texts 2@ lf-below tuck swap it-lf !
  string-text 2dup ?no-link ?may-replace ;
: lf-readied ( item -- ) it-lf @ ?dup if string-text ?text-writable then ;
: list-text? ( c-addr u -- flag )   \ the name of a text that -o FOLDER writes
  {: a u :}  false items# 0 ?do drop
    i item it-lf @ ?dup if string-text a u same-place? else false then
    dup if leave then loop ;
: results-met ( -- )
  s" --results: the run itself reads or writes the file '" al al-results cannot-use ;
: ?results-no-text ( -- )
  al al-results 2@ dup 0= if 2drop exit then  list-text? if results-met then ;
\ The names of the texts (.lf) that -o FOLDER writes, not Lean names. No folder is made
\ before every name was looked at; --results is asked again when the folders are there, as
\ two spellings of one place are known to be one only then (folders.fs, same-place?).
: lf-names ( -- )
  texts? 0= if exit then
  ['] lf-named al al-items slab-each  ?results-no-text
  ['] lf-readied al al-items slab-each  ?results-no-text ;
\ What a file's process printed, kept without the line about its text.
: printed-kept ( c-addr u item -- )
  {: it :}  it it-lf @ if told-cut dup if 2dup msg-new it it-said held! then 2drop then
  lossy it it-printed held! ;

\ ---- A file's report done: kept, and shown in F.
: json-tools-made ( -- )
  json-depth seen-json json-init ?room  2 json-depth + 0 jl jw-init 0= throw ;
: jl-text ( c-addr u key-addr key-u -- ) jl jw-key jl jw-string ;
: jl-n ( n key-addr key-u -- ) jl jw-key jl jw-n ;
\ Whether the line read is that of a comparison made (elab.fs's j-compared).
: tells-same? ( -- flag ) c" same" 0 seen-json json-has? ;
: uncoded-told ( -- )   \ what the line says of Lean's functions without machine code
  c" machineCodeRefused" 0 seen-json json-find if
    seen-json json-u if al al-refused +! then then ;
: seeds-heard ( -- )     \ and of the seeds, for the list's own report
  c" seeds" 0 seen-json json-find if
    seen-json json-string-of if seeds-told then then ;
: line-copied ( compared? c-addr u -- compared?' )
  dup 0= if 2drop exit then   \ (a report of a stop begins with an empty line)
  seen-json json-parse ok? if
    0 seen-json jl jw-copy  uncoded-told seeds-heard  tells-same? or
  else outcome-invalid jl jw-fail then ;
: in-run? ( item -- flag ) it-alone @ al al-separate @ or 0= ;
: way-of ( flag -- c-addr u ) if s" in-this-run" else s" with-file" then ;
: ms-since ( ud -- n ) utime 2swap d- 1000 um/mod nip ;
: string-of ( s|0 -- c-addr u ) ?dup if string-text else s" " then ;
\ What stands for the list of a file's declarations being the whole one: the word of the
\ process that ran its code, unless they were compared with a module file of Lean's.
: handed-way ( item -- c-addr u )
  it-compared @ if s" compared with Lean's module file"
  else s" as the file's code handed them over" then ;
: record-way ( item -- )
  dup in-run? if handed-way s" declarations" jl-text else drop then ;
: record-again ( item -- )
  it-again @ ?dup if string-text s" checkedAgain" jl-text then ;
: record-times ( item -- )   \ (A process of its own is not measured.)
  dup it-begun 2@ ms-since s" wallMs" jl-n
  dup in-run? 0= if drop exit then
  dup it-spent @ 1000 / s" cpuMs" jl-n  it-own @ 20 rshift s" ownMB" jl-n ;
: record-head ( item -- )
  {: it :}  s" leanforth-elab-file" s" format" jl-text  s" 0.1" s" version" jl-text
  al al-run @ s" run" jl-n  it in-run? way-of s" way" jl-text
  it it-file @ string-text s" file" jl-text  it record-again
  it it-status @ s" status" jl-n  it record-times ;
: record-built ( item -- )
  al al-compare @ 0= if drop exit then  s" builtModule" jl jw-key
  it-built @ ?dup if string-text jl jw-string else jl jw-null then ;
\ (0, too, of a file that has none to write.)
: said-object ( item -- object true | false )
  it-said @ ?dup 0= if false exit then  string-text seen-json json-parse ok?
  if c" text" 0 seen-json json-find else false then ;
: record-text ( item -- )
  texts? 0= if drop exit then  s" text" jl jw-key
  said-object if seen-json jl jw-copy else jl jw-null then ;
: record-made ( item -- ) dup record-built record-text ;
: lines-of ( report-addr report-u item -- )
  {: it :}  false -rot ['] line-copied lines-each
  it it-written @ string-of line-copied  it it-compared ! ;
: record-of ( report-addr report-u item -- )
  {: it :}  ['] byte+ jl jw-start  jl jw-open-object  it record-head  it record-made
  s" report" jl jw-key jl jw-open-array
  it lines-of  jl jw-close-array  it record-way
  it it-printed @ string-of s" printed" jl-text  jl jw-close-object ;
: shown-in-file ( c-addr u -- )
  al al-file @ ?dup 0= if 2drop exit then
  dup >r write-line r@ flush-file or r> drop if
    s" --results: the file cannot be written" exit-malformed fail then ;
: recorded ( report-addr report-u item -- )
  {: it :}  bytes-new it record-of  jl jw-end ok? 0= if
    it it-file @ string-text s" no JSON text is the report of '" exit-fault cannot then
  bytes$ msg-new it it-record held!  bytes$ shown-in-file ;
\ ---- -o DIR: where each file's module file goes, and what becomes of it.
\ What the command in al-bytes prints, a String, and whether it ended well.
: shell-said ( -- s flag )
  bytes$ r/o open-pipe if
    drop s" the system refused to start a process" exit-limit fail then {: fid :}
  fid slurp-fid 2dup lossy -rot drop free throw  fid close-pipe drop 0= ;
\ The path of a folder without links and dots; false for one that is not there.
: real-folder ( c-addr u -- s flag )
  bytes-new s" CDPATH= cd -- " byte+ word+
  s\" 2>/dev/null && p=$(pwd -P; echo /) && printf %s \"${p%??}\"" byte+ shell-said ;
: import+ ( c-addr u -- )
  real-folder if al al-imports held+ else dec then ;
: imports-found ( -- )
  mk-empty-array al al-imports held!  s" LEAN_PATH" getenv begin dup while
    2dup [char] : before-char import+  [char] : after-char repeat 2drop ;
\ Whether the folder of that real path is the folder s or below it.
: in-that? ( c-addr u s -- flag )
  string-text {: a u b v :}  a u b v string-prefix? 0= if false exit then
  a u v /string  dup 0= if 2drop true exit then  s" /" string-prefix? ;
: import-folder? ( s -- flag )
  string-text al al-imports @ [: >r 2dup r> in-that? ;] array-first nip nip ;
\ (Every file reads the modules that Lean built, never one that this run writes. So asked
\ of each folder that a file goes to: a link can lead there, or DIR lie around it.)
: imports-in ( c-addr u -- )
  s" -o: the imports are read from the folder '" exit-malformed cannot ;
: ?apart-from-imports ( c-addr u -- )
  2dup real-folder if dup import-folder? else false then swap dec
  if imports-in else 2drop then ;
\ The other way round: a link in an import folder that leads to where its modules go here.
: seen-in? ( c-addr u s -- flag )   \ DIR/REL c-addr u is what s/REL leads to
  {: a u s :}
  s string-text msg-new s" /" msg+ a u al al-output 2@ nip /string msg+ {: there :}
  a u there string-text same-file?  there dec ;
: ?not-seen ( c-addr u -- )
  al al-imports @ [: >r 2dup r@ seen-in? r> and ;] array-first
  if imports-in else 2drop then ;
: output-named ( item -- )
  {: it :}  it it-file @ string-text el el-file 2!  main-name ?dup 0= if
    s" -o: no module can have the path '" it it-file cannot-name then
  dup al al-output 2@ in-folder it it-output held!  dec ;
: same-output? ( item k -- item flag )
  over it-output @ swap item it-output @ string-eq 0<> ;
: ?own-output ( k -- )   \ (Two spellings of one path are one module.)
  {: k :}  k item k ['] same-output? find-index 0= if exit then
  drop s" -o: another file of the list has the module of '" k item it-file cannot-name ;
\ Before anything is made: where each file's module file goes.
: ?outputs-named ( -- )
  output? 0= if exit then  output-file al al-output 2!  al al-run @ output-run!
  ['] output-named al al-items slab-each  items# 0 ?do i ?own-output loop  0 0 output! ;
: outputs? ( -- flag ) al al-output 2@ nip 0<> ;

\ --results, asked when its file is there, so that the system can say which file it is.
: absent? ( c-addr u -- flag ) file-status nip 0<> ;
\ A run that is refused leaves no file that it made, by either name; a link stays.
: plain-gone ( c-addr u -- )
  2dup false name-mode stat-plain? if delete-file drop else 2drop then ;
: made-gone ( made? c-addr u s -- )
  string-text {: made? a u b v :}  made? if a u plain-gone b v plain-gone then ;
\ Whether a file that the run writes is one that it has already, by any path: a part of a
\ module file, or a Lean file of the list.
: part-met ( c-addr u -- s | 0 )
  output-file {: a u was n :}
  0 items# 0 ?do drop  i item it-output @ ?dup if string-text output! then
    a u over-part dup if leave then loop  was n output! ;
: listed? ( c-addr u -- flag )
  {: a u :}  false items# 0 ?do drop  i item it-file @ string-text a u same-file?
    dup if leave then loop ;
: results-opened ( -- )
  al al-results 2@ 2dup ?replaceable
  w/o create-file if s" --results: cannot write '" al al-results cannot-use then
  al al-file ! ;
: ?results ( -- )
  al al-results 2@ nip 0= if exit then  al al-results 2@ listed? if results-met then
  al al-results 2@ absent?  results-opened
  al al-results 2@ part-met ?dup 0= if drop exit then
  al al-results 2@ rot made-gone results-met ;
: folders-readied ( c-addr u -- )   \ those above the module file c-addr u
  2dup folders-made ?dup 0= if
    folder-of 2dup ?apart-from-imports ?not-seen exit then
  -rot folder-of s" -o: cannot make the folder '" msg-new -rot msg+ s" ': " msg+
  swap errno+ exit-malformed status-fail ;
: output-ready ( item -- )   \ (Most files go to the folder of the one before.)
  it-output @ string-text 2dup output!
  2dup folder-of al al-ready 2@ compare if
    2dup folders-readied 2dup folder-of al al-ready 2! then
  2drop ?output ;
: ?outputs ( -- )
  outputs? 0= if exit then
  imports-found  al al-output 2@ ?apart-from-imports
  ['] output-ready al al-items slab-each  0 0 output! ;
\ What this run writes, module files or texts, is closed to the files' code.
: ?folder-held ( -- )
  outputs? if al al-output 2@ folder-held drop then
  texts? if al al-texts 2@ folder-held drop then ;
: t-placed ( -- )
  ."   module file written: " output-file .text
  ."  (" output-parts# .decimal ."  parts)" cr  t-olds ;
: t-unplaced ( c-addr u -- ) ."   " t-unwritten ;
: placed-told ( item -- )
  {: it :}  ['] j-written printed-text msg-new it it-written held!
  ['] t-placed printed-text msg-new it it-told held!  true it it-placed ! ;
: unplaced-told ( c-addr u item -- )
  {: a u it :}  a u ['] j-unwritten printed-text msg-new it it-written held!
  a u ['] t-unplaced printed-text msg-new it it-told held! ;
: whole-status? ( n -- flag ) dup 0= swap exit-not-leans = or ;
\ Whether a report says all that another check could: seeds that nobody named give 6 at
\ best.
: at-best? ( n -- flag )
  dup whole-status? swap exit-not-proved = seeds-unnamed? and or ;
: output-kept ( status item -- status' )
  {: st it :}  output-place ?dup 0= if it placed-told st exit then
  {: s code :}  s string-text it unplaced-told  s dec code ;
: output-judged ( status item -- status' )
  {: st it :}  st whole-status? 0= if
    output-drop  st unwhole-why it unplaced-told  st exit then
  output-none? 0= if st it output-kept exit then
  s" its process left none (what that printed can say why)" it unplaced-told  exit-limit ;
\ This process, which ran no code of the file, decides; the status is worse when nothing
\ could be written.
: output-settled ( status item -- status' )
  dup it-output @ ?dup 0= if drop exit then
  string-text output!  output-adopt  output-judged  0 0 output! ;
\ (The report of --final's or --kept's one file stays as its check printed it.)
: report-kept ( report-addr report-u item -- )
  one-file? if >r msg-new r> it-record held! else recorded then ;
\ (A final run of one file still reads there which files its code opened, and places the
\ module file last: final-run.fs.)
: ?units-gone ( item -- ) final-one? if drop else it-units slab-free then ;
\ Whether a JSON report's check believed a proof that was checked before (--kept).
: says-kept? ( report-addr report-u -- flag ) s\" \"importedKept\":" search nip nip ;
: item-done ( report-addr report-u status short-addr short-u item -- )
  {: it :}  msg-new it it-short held!  >r 2dup says-kept? el el-over-kept ! r>
  final-one? 0= if it output-settled then  it it-status !  it report-kept
  it-done it it-state !  it ?units-gone  it it-text held-go ;
\ One whose process said nothing: a report as of a run that stopped.
: t-lost ( -- ) ." error: " stop-text .text cr ;
: lost-report ( -- c-addr u )
  one-file? json? 0= and if ['] t-lost else [: false j-stopped ;] then printed-text ;
\ (This process keeps no status of a file: its copies would begin with it.)
: lost ( s status item -- )
  {: st it :}  why!  st cli-code!  lost-report  cli-worst off
  st ['] .stopped printed-text it item-done  el el-why held-go ;

\ ---- What a process of a file's own ends with (elab.fs's --packed): the text it printed,
\ the report's lines, the status and the report in a few words.
: item-mark ( k -- s )
  s" leanforth-report " msg-new al al-run @ msg-u+ s"  " msg+ swap msg-u+ ;
begin-structure /parts
  2 cells +field part-printed  2 cells +field part-report
  field: part-status  2 cells +field part-short
end-structure
/parts context-record: pk
\ (The mark's line follows an empty line's end, elab.fs's .begin.)
\ Where the last line that is the mark begins and where the line after it, and where the
\ last line of all begins; the first is -1 without such a line.
: marked ( c-addr u mark-addr mark-u -- at after last )
  {: a u ma mu | after last :}  -1 a u begin dup while
    over a - to last  2dup 10 before-char ma mu compare 0= if
      rot drop last -rot  last mu + 1+ to after then
    10 after-char repeat 2drop after last ;
\ The last line: the mark, the status and the report in a few words.
: end-read ( c-addr u mark-addr mark-u -- flag )
  {: l lu ma mu :}  l lu mu 1+ lu min /string number-after {: whole? :}
  pk part-status !  pk part-short 2!  l lu ma mu string-prefix? whole? and
  pk part-status @ exit-code? and ;
\ The text cut at its two marks: what was printed before, the report between them.
: parts-cut ( c-addr at after last -- )
  {: a at after last :}  a at 1- 0 max pk part-printed 2!
  a after + last after - pk part-report 2! ;
: parts-read ( c-addr u mark-addr mark-u -- flag )
  {: a u ma mu :}  a u ma mu marked {: at after last :}  a at after last parts-cut
  a last + u last - 1- ma mu end-read  at 0< 0= and  after last > 0= and ;
: packed-parts ( c-addr u k -- flag )
  item-mark {: m :}
  2dup lines-whole? if m string-text parts-read else 2drop false then  m dec ;

\ ---- This way: the modules read, then two copies for each file.
\ The modules that the list's files import, a line each for lines-ahead, by Lean's parser.
\ It is Lean's own code, but reads what the files say, so a copy does it.
: import-line ( name module? import -- s )
  swap need-mark s" " mk-string swap string-push  swap msg-name+ s\" \n" msg+ ;
: import-name+ ( slab module? import -- slab module? )
  {: slab module? import :}  import import-of ?dup if
    module? import import-line dup string-text slab slab-append ?room  dec then
  slab module? ;
: header-names ( slab text -- slab )
  header-syntax dup counted module-syntax? 0<> swap
  1 syntax-imports ['] import-name+ array-each drop ;
\ (A header that is wrong is its own file's to report.)
: one-planned ( slab k -- )
  item dup it-file @ string-text el el-file 2!  it-text @ ?dup 0= if drop exit then
  ['] header-names catch if 2drop else drop then ;
: planned ( item slab -- ) nip items# 0 ?do dup i one-planned loop drop ;
: module-kept ( c-addr u -- )
  mp-closure  line-name dotted dup mp-read dec ;
\ Every module file the list's files need, kept for the whole run: after this nothing that
\ a file's code does to them on the disk is seen. (One that cannot be read is reported by
\ each file that needs it.)
: modules-kept ( c-addr u -- )
  ['] file-of ['] 2drop ['] 2drop mp-start  ['] module-kept lines-each ;
: copies-read ( -- ) al al-copies copies-heard ;
\ (Copies run already that can print more than a pipe holds.)
: modules-indexed ( -- )
  ['] copies-read mp-meanwhile!  mp-closure mp-index-all mp-proofs-compared
  0 mp-meanwhile! ;
\ The data of the module that Lean built of a file: read now, before any file's code can
\ write to it, or found when the index is made, of a module that another file imports; 0
\ for none.
: built-data ( s -- md | 0 )
  mp-closure  s" built" dotted dup rot mp-file swap dec ;
: indexed-data ( name -- md | 0 )
  dup mp-number swap dec dup 0< if drop 0 else md@ then ;
: item-module ( item -- name | 0 ) it-file @ string-text el el-file 2!  main-name ;
: imported-here? ( item -- flag )
  item-module dup if dup mp-met? swap dec then ;
: built-read ( item -- md | 0 )
  dup imported-here? if drop 0 exit then  built-of dup if built-data then ;
\ (The one that --compare-all reads is kept too.)
: planned-here? ( -- flag ) final-run? helped? or 0= ;
: built-kept ( item -- )
  planned-here? if dup built-read over it-module ! then
  it-built @ ?dup if counted built-data drop then ;
: ?built-found ( item -- )
  dup it-module @ if drop exit then
  dup item-module ?dup if indexed-data swap it-module ! else drop then ;
: builts-found ( -- ) planned-here? if ['] ?built-found al al-items slab-each then ;
\ (A file that cannot be read has its report now: nothing is read again later.)
: text-read ( item -- )
  {: it :}  it begun  it it-file @ string-text el el-file 2!
  ['] file-text catch ?dup if status-of-throw el el-why @ counted swap it lost
  else it it-text ! then ;
: texts-read ( -- ) ['] text-read al al-items slab-each ;

\ No step of a check, no session, no task and no output waits: a copy may be made.
: ?at-rest ( -- )
  kss-open? kss-ready? 0= and tasks-idle? 0= or if
    s" a copy was asked for while something was being done" exit-fault fail then ;
\ (A process refused by the system is asked for again: the number of them may be at its
\ limit for a moment. The wait is the system's, without Gforth's ms, which executes what
\ it finds in the event pipe.)
10 constant fork-tries
: waited ( -- ) 0 0 500 polls-wait drop ;   \ milliseconds, for no descriptor
: one-of-copies ( k xt copies -- )
  {: cs :}  ?at-rest  fork-tries 0 do
    2dup cs copy-start ok? if 2drop unloop exit then waited loop
  2drop s" the system refused to make a copy of the process" exit-limit fail ;
: copy-made ( k xt -- ) al al-copies one-of-copies ;
: set-up ( -- )   \ in a copy: what is this process's alone
  0 bytes-used!  0 bytes-wanted!  0 al al-file !  hasher-shut ;
: this-item ( k -- item )
  item dup it-file @ string-text el el-file 2!  dup it-text @ el el-text !
  dup it-built @ ?dup if string-text el el-olean 2! then
  dup it-output @ ?dup if string-text output! then ;
\ A file that reaches two proofs of one theorem over other axioms is not answered here:
\ which of them Lean has for it, the process of its own finds out. Nor is a file of which
\ that is not known. Its check's message is then only why, whatever the check said; but
\ errors that Lean reported are told as ever, and a check that stopped, on a module that
\ cannot be read, say, tells that itself: neither names an axiom.
1 constant apart-two   2 constant apart-unknown
: apart-why ( u -- c-addr u )
  apart-two = if s" two modules that it imports prove one theorem over different axioms"
  else s" whether two of its modules prove one theorem over different axioms is not known"
  then ;
: item-imports ( -- ) elab-imports  mp-two-proofs? if apart-two al al-apart ! then ;
: ?apart ( c-addr u -- c-addr' u' )
  handed-finished? al al-apart @ and {: why :}
  why 0= why apart-unknown = cut-short? and or if exit then  2drop why apart-why ;
\ (The first copy needs nothing of the library, nor does one that checks a file again.)
: first-copy ( k slab -- )
  library-left  final-one? if ['] file-opened bytes-wanted! then
  swap this-item it-lf @ ?dup if string-text el el-out 2! then
  elab-first-half ;
: item-reported ( c-addr u -- ) ['] item-imports elab-second-half drop ;
\ (--kept: a file looked at again too, as the library has the theorem whose proof the
\ kernel asked for by its statement alone.)
: from-nothing? ( item -- flag ) dup it-again @ swap it-looks @ or 0<> final-run? or ;
\ ... and its report is one of a check that took nothing from the library's session.
: session-its-own? ( item -- flag ) from-nothing? keeps? kss-open? 0= and or ;
\ Asked of the run's index before library-left lets it go. A module that no view can have
\ (module-view.fs), as its parts differ, say, hides the answer: then it is not known.
: ?two-proofs ( -- )
  [: ['] item-imports catches? cl-ok? 0= or
    if apart-unknown al al-apart ! then ;] cl-quietly ;
: as-packed ( k -- )   \ (one file's own run as text keeps the text of its report)
  one-file? json? 0= and el el-plain !  item-mark string-text el el-mark 2! ;
\ The index of the module files stays with --kept, which says what the rows are of, and
\ in a final run: this process's maker, which runs no code of a file, made it of the
\ bytes that it read before that code began. It says which constant a name means; each
\ is checked here.
: index-stays? ( -- flag ) keeps? final-one? or ;
: library-apart ( -- )
  index-stays? if library-session-left else ?two-proofs library-left then ;
: whole-given ( item -- ) [: @ kept-whole ;] swap it-whole slab-each ;
: ?rowless ( item -- )
  it-rowless @ kept-on? and if s" the statements alone did not do" kept-off then ;
\ What a checking copy of --kept says before its report: the proofs that it checked, and
\ those that the kernel asked for. (A fault in the first loses no more than them.)
: rows-said ( slab -- )
  keeps? 0= if drop exit then  ['] rows-checked catches? if rows-none then  rows-told ;
: proofs-given ( item -- item )
  dup from-nothing? if library-apart then  dup ?rowless  dup whole-given ;
\ (A copy of the checking copy has no use for the way of its message.)
: message-way-shut ( -- ) al al-copies copies-own-shut hasher-shut ;
: helpers-allowed ( -- ) al al-helpers @ ahead-steps ['] message-way-shut ahead-for ;
: second-copy ( k slab -- )
  swap {: slab k :}  regions-only-kept  helpers-allowed
  k as-packed  k this-item proofs-given
  it-units slab-data ['] item-reported printed-text ?apart
  slab rows-said  slab slab-append ?room ;
: file-begun ( k -- )
  dup item begun  dup ['] first-copy copy-made  it-runs swap item it-state ! ;
\ (What al-beside does with the item's units no copy sees: the check has its own of them.)
: check-begun ( k -- )
  dup ['] second-copy copy-made  item it-checks over it-state !
  al al-beside @ ?dup if execute else drop then ;
: over-limit ( -- s )
  s" the process of this file passed its limit of time or memory" msg-new
  s" , or sent too much" msg+ ;
: died ( wait-status -- s )
  status-signal if s" the process of this file was ended by signal " msg-new swap msg-u+
  else s" the process of this file ended without its whole message" msg-new then ;
\ Why a copy sent no whole message, and the status of that.
: loss ( copy -- s status )
  dup copy-over? if drop over-limit exit-limit else copy-status died exit-fault then ;
\ (A first check that died is no verdict either; one over its limit would pass it again.)
: once-more? ( copy -- flag )
  dup copy-item item dup it-state @ it-checks = swap from-nothing? 0= and
  swap copy-over? 0= and ;
: again-begun ( s item -- ) {: it :}  it it-again held!  it-declared it it-state ! ;
: copy-lost ( copy -- )
  true over copy-item item it-rowless !
  dup once-more? if dup copy-status died swap copy-item item again-begun exit then
  dup loss rot copy-item item lost ;
: has-declared ( copy -- )
  dup copy-item item {: it :}
  copy-message drop  1 it it-units slab-open ?room
  it it-units slab-append ?room  it-declared it it-state ! ;
: reported-parts ( item -- )
  {: it :}  pk part-report 2@ pk part-status @ pk part-short 2@ it item-done ;
\ A report over the library's constants is one only when all of the file was accepted
\ (and, if it was asked for, compared); else the file is checked again without them.
\ (So does any that was checked with all its imports.)
: may-stand? ( item -- flag ) session-its-own?  pk part-status @ at-best? or ;
: doubted ( item -- )
  s" over the constants checked before it: " msg-new pk part-short 2@ msg+
  swap again-begun ;
: left-alone ( item -- )
  dup it-state @ it-done = if drop exit then
  true over it-alone !  it-waits swap it-state ! ;
\ (A final run of one file has no other process to ask: it does not know which proof Lean
\ has.)
: set-apart ( why item -- )
  {: why it :}  why apart-why msg-new
  final-one? if exit-undecided it lost else it again-begun it left-alone then ;
\ Why a check's message says that its file is set apart, or 0. (A report begins with an
\ empty line, so none is one of these texts.)
: said? ( c-addr u why -- flag ) apart-why compare 0= ;
: apart-of ( c-addr u -- why | 0 )
  {: a u :}
  a u apart-two said? if apart-two exit then
  a u apart-unknown said? apart-unknown and ;
\ --kept: a report that is not a whole one, of a check in which the kernel asked for the
\ proof of a theorem that it had by its statement, says nothing (ADR 0029 K6). The check
\ is made again with these proofs, or, when that does not end or not all of them are
\ known, with every proof.
3 constant looks-most
: places-added ( item -- )
  it-whole dup slab-live? 0= if 0 over cells-zeroed then
  asked-places 0 ?do 2dup i cells + @ swap slab-push ?room loop 2drop ;
: look-again ( item -- )
  {: it :}  1 it it-looks +!
  asked-all? it it-looks @ looks-most < and if it places-added
  else true it it-rowless ! then  it-declared it it-state ! ;
: asked-for? ( item -- flag )
  it-rowless @ 0= keeps? and asked-any? and  pk part-status @ at-best? 0= and ;
\ A checking copy's report, without what --kept has before it; false: no whole message.
: checker-said ( copy -- c-addr u true | false )
  copy-message drop keeps? if rows-heard ?kept-on else true then ;
: report-heard ( c-addr u copy -- )
  {: copy :}  2dup apart-of ?dup if nip nip copy copy-item item set-apart exit then
  copy copy-item packed-parts 0= if copy copy-lost exit then
  copy copy-item item dup asked-for? if look-again exit then
  dup may-stand? if reported-parts else doubted then ;
: checked ( copy -- ) dup checker-said if rot report-heard else copy-lost then ;
: copy-heard ( copy -- )   \ its message came
  dup copy-item item it-state @ it-runs = if has-declared else checked then ;
: measured ( copy item -- )
  {: it :} dup copy-spent it it-spent +!  copy-own it it-own @ max it it-own ! ;
: copy-ended ( copy -- )
  dup copy-item item {: it :}  dup it measured
  it it-state @ it-runs = if dup copy-printed it printed-kept then
  dup copy-message if 2drop dup copy-heard else dup copy-lost then copy-done ;
\ The next copy to make: the check of a file that has declared all, once the library has
\ what it needs, else the next file. No more files wait for their check than twice the
\ copies that run at once: each holds what it declared.
: item-asked ( xt k -- xt flag ) item over execute ;   \ xt ( item -- flag )
: first-item ( xt -- k | -1 ) items# ['] item-asked find-index 0= if -1 then ;
: items-with ( xt -- n ) items# ['] item-asked count-index ;
: to-begin? ( item -- flag ) it-state @ it-waits = ;
: to-copy? ( item -- flag ) dup to-begin? swap it-alone @ 0= and ;
: to-check? ( item -- flag ) dup it-state @ it-declared = swap it-planned @ 0<> and ;
: on-its-way? ( item -- flag ) it-state @ dup it-runs = swap it-declared = or ;
: begin-more? ( -- flag ) ['] on-its-way? items-with al al-jobs @ 2* < ;
\ (Once the library is broken no copy goes on from this process: with-file does the rest.)
: next-begun ( -- flag )
  library-broken? if false exit then
  ['] to-check? first-item dup 0< 0= if check-begun true exit then drop
  begin-more? if ['] to-copy? first-item else -1 then
  dup 0< 0= if file-begun true else drop false then ;
\ With --free no copy is begun while the machine has less memory left than that, unless
\ none runs: those that run go on, and give theirs back.
: memory-free? ( -- flag )
  al al-spare @ dup 0= if 0= exit then
  available-bytes if 20 rshift > 0= else drop true then ;
: copy-room? ( -- flag )
  al al-copies copies-room? 0= if false exit then
  al al-copies copies-running 0= memory-free? or ;
: copies-filled ( -- ) begin copy-room? if next-begun else false then while repeat ;
\ --kept: what the library has accepted so far, for the view of its last plan; and all
\ rows written, now and then: a list that is stopped loses the proofs of the last minute.
: library-rows ( -- ) keeps? library-broken? 0= and if rows-kept-here then ;
: ?rows-saved ( -- ) keeps? if saving-due? if library-rows keeping-ended then then ;
: all-copied ( -- )
  begin copies-filled al al-copies copies-next ?dup while copy-ended ?rows-saved repeat ;
\ The library, file after file, while the copies run; they are looked after between two
\ steps of it.
: copies-served ( -- )
  begin copies-filled al al-copies copies-now ?dup while copy-ended repeat
  ?rows-saved ;
: item-planned ( item -- )
  dup it-state @ it-done <> if
    dup it-module @ ?dup if ['] copies-served library-plan drop library-rows then then
  true swap it-planned !  copies-served ;
: library-planned ( -- ) ['] item-planned al al-items slab-each ;
\ The limits of a copy: beside the memory that it has from this process.
: limits ( -- memory cpu wall ) al al-megabytes @ 20 lshift  al al-seconds @ dup ;
\ A file in the store's place that is none stays, and so does one that the run has for
\ something else, though it is empty now (--results). With --kept by name the run ends
\ before a check; without a switch it keeps nothing, says why and goes on.
: kept-unfit ( file-addr file-u why-addr why-u -- )
  msg-new s"  '" msg+ string-text {: b v :}
  el el-kept-named @ if
    s" --kept: " msg-new b v msg+ string-text exit-malformed cannot then
  {: a u :}  b v msg-new a u msg+ s" '" msg+ string-text keeping-off ;
: kept-met? ( c-addr u -- flag )
  {: a u :}  u 0= if false exit then
  a u listed? if true exit then  a u part-met if true exit then
  a u list-text? if true exit then
  a u al al-results 2@ same-file?  a u el el-olean 2@ same-file? or ;
: ?kept-own ( -- )
  kept-path 2dup kept-met? 0= if 2drop exit then
  s" the run itself reads or writes the file" kept-unfit ;
\ (Its folder made, X/../F is F: asked before that, the system knows of no such file.)
: ?kept-known ( -- )
  kept-path 2dup up-from-none? 0= if 2drop exit then
  s" '..' after a folder that is not there, in" kept-unfit ;
: ?kept-none ( -- )
  kept-path 2dup kept-place? if 2drop exit then  s" there is another file" kept-unfit ;
\ (Each asked only while nothing was wrong before it.)
: ?kept-place ( -- )
  ?kept-known  keeping? if ?kept-own then  keeping? if ?kept-none then ;
: modules-ahead ( c-addr u -- )   \ read, by workers first, and kept
  keeps? if modules-begun then  2dup loaders lines-ahead  modules-kept
  keeps? if modules-ended then ;
: planning-ended ( -- )
  al al-copies copies-next dup copy-message 0= if
    copy-done s" the headers of the files could not be read" exit-fault fail then
  true regions-keep  keeps? if kept-placed then  keeping? if ?kept-place then
  modules-ahead  ['] built-kept al al-items slab-each  copy-done ;
\ All that a run reads of the disk before the code of its files is in memory now: their
\ texts, the modules, and the file of kept proofs (ADR 0029 K8). So the first files are
\ begun, and what the checks need is made beside them.
: library-made ( -- )
  copies-filled  modules-indexed  keeps? if rows-ready then  builts-found ;
\ Every body of Lean's code compiled before the copies are made, which else compile what
\ they run, each again. It takes 24 s and 1.7 GB once and saves a file 2.3 s (two files of
\ Mathlib, 2026-12-22, gforth-fast), so a short list is quicker without it.
12 constant bodies-pay-from
: bodies-pay? ( files -- flag ) bodies-pay-from < 0= ;
: ?bodies-made ( -- ) items# bodies-pay? if el el-loader @ elab-bodies-made then ;
: seeds-for-list ( -- )
  items# bodies-pay? el el-seeds-whole !  ['] seeds-loaded part-seeds during ;
: in-this-run ( -- )
  keeps? if keeping-begun then  seeds-for-list
  keeps? if keeping-ready then  ?bodies-made  search-path  texts-read
  limits al al-copies copies-limits!  ['] set-up al al-copies copies-setup!
  0 ['] planned copy-made planning-ended library-made  library-planned all-copied ;

\ ---- The other way: each file by the command a user types, in processes of their own.
: ?launcher ( -- )
  s" LEANFORTH_LAUNCHER" getenv dup 0= if
    s" LEANFORTH_LAUNCHER does not name bin/leanforth" exit-malformed fail then
  al al-launcher 2! ;
: limits+ ( -- )
  al al-megabytes @ ?dup if s" ulimit -v " byte+ 10 lshift count+ s"  && " byte+ then
  al al-seconds @ ?dup if s" timeout " byte+ count+ s"  " byte+ then ;
: option+ ( flag c-addr u -- ) {: a u :} if a u byte+ then ;
: way+ ( -- )   \ how it is run
  json? s" --json " option+  final-run? s" --final " option+
  el el-threaded @ s" --no-machine-code " option+ ;
: loaders-option+ ( -- )
  el el-loaders @ if s" --loaders " byte+ loaders count+ s"  " byte+ then ;
: flags+ ( -- )
  cli-tally-state tallied-strict @ s" --strict-axioms " option+
  el el-trust @ s" --trust-imports " option+
  el el-over @ s" --write-over " option+ ;
: seeds-option$ ( -- c-addr u )
  el el-own-seeds @ if s" --own-seeds " else s" --seeds " then ;
: options+ ( -- )   \ those of elab that every file has
  el el-seeds 2@ dup if seeds-option$ byte+ word+ else 2drop then
  way+ flags+ loaders-option+
  shuts# 0 ?do s" --closed " byte+ i shut-name word+ loop
  package? if s" --package " byte+ output-package word+ then
  el el-defines @ ?dup if [: s" -D " byte+ string-text word+ ;] array-each then ;
: file-option ( s|0 c-addr u -- )
  2 pick if byte+ string-text word+ else 2drop drop then ;
: its-own+ ( item -- )   \ those that one file has
  dup it-built @ s" --compare " file-option  dup it-output @ s" -o " file-option
  it-lf @ s" -o " file-option ;
: command ( k -- c-addr u )
  bytes-new limits+ al al-launcher 2@ word+ s" elab --packed " byte+
  dup item-mark dup string-text word+ dec  options+
  item dup its-own+
  it-file @ string-text word+ s" 2>&1 </dev/null" byte+ bytes$ ;
: process-begun ( k -- )
  dup item {: it :}  it begun  command r/o open-pipe
  if drop s" the system refused to start a process" exit-limit fail then
  it it-pipe !  it-runs it it-state ! ;
124 constant timed-out    \ timeout's exit code
: process-loss ( wait-status -- s status )
  dup 8 rshift timed-out = if drop
    s" the process of this file passed its limit of time" msg-new exit-limit exit then
  s" the process of this file ended without its whole report, with status " msg-new
  swap msg-u+ exit-fault ;
: process-heard ( k -- )
  dup item {: k it :}  it it-pipe @ dup slurp-fid {: a u :}  close-pipe drop {: st :}
  a u k packed-parts if
    pk part-printed 2@ it printed-kept  it reported-parts
  else a u it printed-kept  st process-loss it lost then  a free throw ;
\ The next one begun, when fewer than --jobs run from the oldest on.
: one-more? ( oldest -- flag )
  al al-jobs @ +  ['] to-begin? first-item tuck >  over 0< 0= and
  if process-begun true else drop false then ;
\ (The oldest is read to its end first; the others go on meanwhile.)
: with-file ( -- )
  ?launcher  0 {: oldest :}  begin oldest items# < while
    begin oldest one-more? while repeat
    oldest item it-state @ it-runs = if oldest process-heard then
    oldest 1+ to oldest repeat ;
\ A process of its own reads the file again. One that is no file on the disk, a pipe say,
\ gave this run its text and has none left: nothing is said of that then.
: no-plain-file? ( c-addr u -- flag ) {: a u :}  a u absent? a u plain-file? or 0= ;
: read-out? ( item -- flag )
  {: it :}  it it-text @ 0<>  it it-file @ string-text no-plain-file?  and ;
: read-out-why ( -- c-addr u )
  s" it is to be checked by a process of its own, and its text can be read only once" ;
: ?read-out ( item -- )
  {: it :}  it to-begin? it read-out? and if
    read-out-why msg-new exit-undecided it lost then ;
\ What a run whose library broke has not checked, and the files set apart.
: ?rest-alone ( -- )
  library-broken? if ['] left-alone al al-items slab-each then
  ['] ?read-out al al-items slab-each
  ['] to-begin? items-with if with-file then ;

\ --kept: the files whose checks believed a proof that was checked before.
: over-kept? ( item -- flag ) it-record @ string-of says-kept? ;
: over-kept# ( -- n ) ['] over-kept? items-with ;

\ ---- The end of the run.
\ wt as in the file's process, and the text's name.
: text-seen ( item -- )
  wt /written erase  dup it-lf @ string-text el el-out 2!
  said-object if seen-json said-read else
    s" the file's process did not say that it was" reason! then ;
: with-texts ( i*x xt -- j*x )   \ xt ( i*x -- j*x ), for each file with a text to write
  [: ( xt item -- xt ) dup it-lf @ if text-seen dup >r execute r> else drop then ;]
  al al-items slab-each drop ;
: text-coded ( -- ) wt wt-put @ 0= if exit-undecided cli-code! then ;
: worst-coded ( -- )
  [: it-status @ cli-code! ;] al al-items slab-each  ['] text-coded with-texts ;
: with-status ( n -- u )
  items# [: ( n k -- n flag ) item it-status @ over = ;] count-index ;
: t-file ( item -- )
  {: it :}  it it-file @ string-text .text ." : " it it-short @ string-text type
  ."  (status " it it-status @ .decimal ." )" cr  it it-told @ string-of type ;
\ How many texts there are, and the sum of a field of wt over them.
: texts-written ( -- n ) 0 [: wt wt-put @ 0<> - ;] with-texts ;
: texts-sum ( addr -- n ) 0 [: wt wt-put @ if over @ + then ;] with-texts nip ;
: in-full# ( -- n ) 0 [: wt wt-put @ 0<> in-full? and - ;] with-texts ;
: .sums ( -- )
  ." LeanForth files written: " texts-written .decimal
  ." , translated in full: " in-full# .decimal ." ; of their commands "
  wt wt-translated texts-sum  wt wt-mixed texts-sum  wt wt-lean texts-sum .shares cr ;
: .texts ( -- )
  texts? 0= if exit then  [: ."   " .text-end ;] with-texts  .sums
  in-full# texts-written < if .names-said then ;
: .checked ( -- )
  ." ; each checked "
  al al-separate @ if ." in a process of its own" else ." in this run" then cr ;
: again# ( -- n ) [: it-again @ 0<> ;] items-with ;
: .fault ( -- )
  ." the check of the library ended in a fault: the files after it were checked each in "
  ." a process of its own" cr ;
: library-checked# ( -- n ) library-taken# library-stated# - ;
: .stated ( -- )
  library-stated# ?dup if
    ." theorems whose statement was checked once for all files, and "
    ." the proof before that: " .decimal cr then ;
: .over-kept ( -- )
  over-kept# ?dup if ." development run: proofs checked before were believed for "
    .decimal ."  files. For the final check: elab --final --all LIST" cr then ;
: .library ( -- )
  al al-separate @ if exit then
  ." imported constants checked once for all files: " library-checked# .decimal
  ." ; files checked again with all their imports: " again# .decimal cr
  library-broken? if .fault then ;
: uncompared# ( -- n ) [: it-compared @ 0= ;] items-with ;
: .handed ( -- )
  al al-separate @ if exit then  uncompared# ?dup if
    ." declarations checked as the file's code handed them over, "
    ." not compared with a module file of Lean's: "
    .decimal ."  files" cr then ;
: placed# ( -- n ) [: it-placed @ ;] items-with ;
: .placed ( -- )
  outputs? 0= if exit then
  ." module files written: " placed# .decimal ."  of " items# .decimal cr ;
: .refused-code ( -- )   \ (each file's process makes its own)
  al al-refused @ ?dup if ." machine code refused, run as Forth: " .decimal
    ."  of Lean's functions, over all files" cr then ;
: .report-begins ( -- )
  cr ." ---- LeanForth's report ----" cr  .seeds-said .code-mode
  final-run? if .final-run then ;
\ Why no proof of an earlier run was used; those of this run may have been all the same.
: .unread ( -- )
  unread-why dup if ." kept proofs of earlier runs not used: " type cr else 2drop then ;
: .all-checked ( -- )
  .library .stated .handed  .unread .over-kept ;
: t-all ( -- )
  [: it-printed @ string-of type ;] al al-items slab-each
  .report-begins  ['] t-file al al-items slab-each
  ." files: " items# .decimal ." ; with status 0: " 0 with-status .decimal
  .checked .texts .placed .all-checked .refused-code .way-line ;
: j-believed ( -- )   \ --kept
  library-stated# ?dup if s" libraryKept" j-n then
  over-kept# ?dup if s" filesOverKept" j-n then
  unread-why j-why-unused ;
: j-library ( -- )
  al al-separate @ if exit then
  library-checked# s" libraryConstants" j-n  library-refused# s" libraryNotTaken" j-n
  j-believed  again# s" filesCheckedAgain" j-n
  s" libraryFault" jw jw-key library-broken? jw jw-bool ;
: j-lf-texts ( -- )
  texts-written s" textsWritten" j-n  in-full# s" filesTranslatedInFull" j-n
  wt wt-translated texts-sum s" translated" j-n
  wt wt-mixed texts-sum s" mixed" j-n  wt wt-lean texts-sum s" stillLean" j-n ;
: j-counts-all ( -- )
  j-library  outputs? if placed# s" moduleFiles" j-n then
  items# s" files" j-n  0 with-status s" status0" j-n
  texts? if j-lf-texts then  cli-worst @ s" status" j-n ;
\ (An empty line, also after a line left open: code of a file can have written lines like
\ these before them.)
: j-way ( -- )
  al al-separate @ 0= way-of s" way" j-text  s" final" jw jw-key final-run? jw jw-bool
  seeds-word s" seeds" j-text ;
: j-all ( -- )
  cr cr  [: it-record @ string-text type cr ;] al al-items slab-each
  j-open s" leanforth-elab-all" s" format" j-text s" 0.1" s" version" j-text
  al al-run @ s" run" j-n  j-way  j-counts-all  j-close ;
: copies? ( -- flag ) al al-jobs @ utime drop al al-copies copies-init ok? ;
: no-copies ( -- )
  s" leanforth elab: this system makes no copies of a process: " stderr write-file drop
  s" each file is checked in one of its own" stderr write-line drop
  true al al-separate ! ;
\ (The copies' messages have a number of their own: this run's is shown in F, which the
\ code of a later file can read.)
: ?copies ( -- )
  al al-separate @ if exit then  copies? 0= if no-copies then ;
: all-told ( -- ) worst-coded  true el el-ended !  ['] j-all ['] t-all reported ;
: all-ended ( -- ) cli-worst @ ?dup if elab-stop then ;
: run-numbered ( -- ) utime 1000 um/mod nip al al-run ! ;
: list-begun ( -- )
  run-numbered json-tools-made  list-read ?outputs-named lf-names ?results ;
: (elab-all) ( -- )
  ?options list-begun ?copies built-found ?outputs ?folder-held
  al al-separate @ if index-told with-file else in-this-run ?rest-alone then
  all-told all-ended ;
' (elab-all) is elab-all
bridge-close
base !
