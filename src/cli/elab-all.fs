\ bin/leanforth elab --all LIST [--jobs N] [--results F] [--separate] [--compare-all]
\ [--max-memory MB] [--max-seconds S] [the options of elab]: many Lean files in one run (ADR 0025;
\ docs/user/ELAB.md). LIST has a path a line; an empty line and one that begins with # are
\ passed over. Each file gets the verdict and the report of `elab FILE.lean`, in one of two
\ ways:
\   - in this run: this process loads the seeds and reads every module file the list's files
\     import, and runs no code of theirs. For each file it makes two copies of itself, one
\     after the other (lib/copies.fs): the first runs Lean's code on the file and hands over
\     what it declares (bridge/units.fs); the second, made from this process again, checks
\     that and gives the report. So no code of a file ever runs in a process that gives a
\     verdict, and none can reach another file's;
\   - with the file (--separate, or where the system has no copies): `elab FILE.lean` in a
\     process of its own, started anew, which shares nothing with any other.
\ --compare-all: each file that has a module file made by Lean in LEAN_PATH is compared with
\ it, as by --compare; no verdict rests on that.
\ A file whose process dies or passes a limit has a report that says so, and the others go
\ on. The reports are kept in this process and printed when the last file is done; F gets
\ each as it is done, a JSON object a line (schemas/elab-all-0.1.schema.json), and only
\ shows how far the run is: a file's code could write to it.
\ The status is the most severe of the files' (cli/tally.fs).
\
\ Entry: elab.fs's elab-all, for a command line with --all.
\ State: one context record, al, and elab.fs's.

base @ decimal
require ../lib/slab.fs
require ../lib/bytes.fs
require ../lib/decimal.fs
require ../lib/fields.fs   \ field-number
require ../lib/json.fs
require ../lib/json-write.fs
require ../lib/copies.fs
require ../lib/shell-word.fs
require ../rt/region.fs
require ./elab.fs

bridge-open
lf-bridge-private set-current
\ How far a file is.
0 constant it-waits   1 constant it-runs   2 constant it-declared   3 constant it-checks
4 constant it-done
begin-structure /item
  field: it-state
  field: it-file            \ its path, a String
  field: it-built           \ --compare-all: Lean's module file of it, a String, or 0
  field: it-text            \ its text, a String, read once before any file's code; or 0
  field: it-printed         \ what its process printed, a String, or 0
  /slab +field it-units     \ what it declares (units.fs)
  field: it-status
  field: it-short           \ the report in a few words, a String
  field: it-record          \ the report, a line of JSON, a String
  2 cells +field it-begun   \ when it began, in microseconds
  field: it-pipe            \ --separate: its process's output, a fileid
end-structure
begin-structure /al
  2 cells +field al-list    \ LIST
  2 cells +field al-results \ F
  field: al-jobs
  field: al-separate        \ true: --separate
  2 cells +field al-launcher   \ bin/leanforth, which it starts
  field: al-compare         \ true: --compare-all
  field: al-megabytes  field: al-seconds   \ the limits of a file's process
  field: al-run             \ this run's number
  field: al-file            \ F, open, or 0
  /slab +field al-items     \ /item each
  /slab +field al-bytes     \ a text being made
  /copies +field al-copies
end-structure
/al context-record: al
: item ( k -- a-addr ) al al-items slab-at ;
: items# ( -- n ) al al-items slab-count ;
: item-free ( item -- )
  dup it-file held-go dup it-built held-go dup it-text held-go dup it-printed held-go
  dup it-short held-go dup it-record held-go it-units slab-free ;
: al-free ( -- )
  ['] item-free al al-items slab-free-each  al al-bytes slab-free  al /al erase ;
' al-free context-teardown
\ A text made at the end of al-bytes.
: bytes-new ( -- ) al al-bytes slab-free  1 dup slab-limit-max al al-bytes slab-init ?room ;
: byte+ ( c-addr u -- ) al al-bytes slab-append ?room ;
: bytes$ ( -- c-addr u ) al al-bytes slab-data ;
: held! ( s a-addr -- ) dup held-go ! ;
: begun ( item -- ) utime rot it-begun 2! ;
: status-fail ( s n -- ) >r why! r> elab-stop ;

\ ---- The command line.
: number-arg ( -- u )
  value-arg field-number 0= if usage 0 then dup 0= if usage then ;
: (all-option) ( c-addr u -- true | c-addr u false )
  2dup s" --all" compare 0= if 2drop true el el-all ! value-arg al al-list 2! true exit then
  2dup s" --separate" compare 0= if 2drop true al al-separate ! true exit then
  2dup s" --compare-all" compare 0= if 2drop true al al-compare ! true exit then
  2dup s" --jobs" compare 0= if 2drop number-arg al al-jobs ! true exit then
  2dup s" --results" compare 0= if 2drop value-arg al al-results 2! true exit then
  2dup s" --max-memory" compare 0= if 2drop number-arg al al-megabytes ! true exit then
  2dup s" --max-seconds" compare 0= if 2drop number-arg al al-seconds ! true exit then
  false ;
' (all-option) is all-option
\ (What belongs to one file has no place here.)
: ?options ( -- )
  times? compare? or packed? or if usage then  al al-jobs @ 0= if 1 al al-jobs ! then ;

\ ---- The files.
: item+ ( c-addr u -- )
  al al-items slab-claim-one ?room {: it :}  it /item erase
  msg-new it it-file ! ;
: listed-line ( c-addr u -- )
  dup if 2dup + 1- c@ 13 = + then  dup 0= if 2drop exit then  over c@ [char] # = if 2drop exit then item+ ;
: cannot ( c-addr u c-addr2 u2 n -- ) >r msg-new -rot msg+ s" '" msg+ r> status-fail ;
\ (xt may change its line: json.fs decodes a text where it lies.)
: lines-each ( c-addr u xt -- )   \ xt ( c-addr u -- )
  {: xt :} begin dup while 2dup 10 after-char 2>r 10 before-char xt execute 2r> repeat 2drop ;
: list-read ( -- )
  /item dup slab-limit-max al al-items slab-init ?room
  al al-list 2@ {: a u :}
  a u ['] slurp-file catch if 2drop a u s" cannot read the list '" exit-malformed cannot then
  2dup ['] listed-line lines-each drop free throw
  items# 0= if a u s" no file is named in '" exit-malformed cannot then ;
\ F is written over only when it is empty or an earlier run's: so never a file of the list,
\ whatever path names it.
: record-start ( -- c-addr u ) s\" {\"format\":\"leanforth-elab-file\"" ;
: results-like? ( c-addr u -- flag )
  r/o open-file if drop false exit then {: | fid head[ 64 ] :} to fid
  head[ 64 fid read-file if drop 1 then  fid close-file drop
  dup 0= if drop true exit then  head[ swap record-start string-prefix? ;
: writable? ( c-addr u -- flag )
  2dup file-status nip if 2drop true else results-like? then ;
: ?results ( -- )
  al al-results 2@ {: a u :}  u 0= if exit then
  a u writable? 0= if
    a u s" --results: there is another file '" exit-malformed cannot then
  a u w/o create-file if drop a u s" --results: cannot write '" exit-malformed cannot then
  al al-file ! ;

\ --compare-all: the module file that Lean made of a list's file, where LEAN_PATH has one: by
\ the module's name, which is the file's path below the current folder.
: built-of ( item -- s | 0 )
  it-file @ string-text el el-file 2!  main-name dup 0= if exit then
  dup s" LEAN_PATH" getenv mp-in-path swap dec
  dup string-text file-status nip if dec 0 then ;
: built-found ( -- )
  al al-compare @ if [: dup built-of swap it-built ! ;] al al-items slab-each then ;

\ ---- A file's report done: kept, and shown in F.
10 constant json-depth
json: seen-json
2 json-depth + 0 json-writer: jl
: jl-text ( c-addr u key-addr key-u -- ) jl jw-key jl jw-string ;
: jl-n ( n key-addr key-u -- ) jl jw-key jl jw-n ;
: line-copied ( c-addr u -- )   \ (a report of a stop begins with an empty line)
  dup 0= if 2drop exit then
  seen-json json-parse ok? if 0 seen-json jl jw-copy else outcome-invalid jl jw-fail then ;
: way ( -- c-addr u ) al al-separate @ if s" with-file" else s" in-this-run" then ;
: ms-since ( ud -- n ) utime 2swap d- 1000 um/mod nip ;
: lossy ( c-addr u -- s ) mk-string-from-bytes ;   \ any bytes, as Lean reads a text
: string-of ( s|0 -- c-addr u ) ?dup if string-text else s" " then ;
: record-of ( report-addr report-u item -- )
  {: it :}  ['] byte+ jl jw-start  jl jw-open-object
  s" leanforth-elab-file" s" format" jl-text  s" 0.1" s" version" jl-text
  al al-run @ s" run" jl-n  way s" way" jl-text  it it-file @ string-text s" file" jl-text
  it it-status @ s" status" jl-n  it it-begun 2@ ms-since s" wallMs" jl-n
  al al-compare @ if s" builtModule" jl jw-key
    it it-built @ ?dup if string-text jl jw-string else jl jw-null then then
  s" report" jl jw-key jl jw-open-array ['] line-copied lines-each jl jw-close-array
  it it-printed @ string-of s" printed" jl-text
  jl jw-close-object ;
: shown-in-file ( c-addr u -- )
  al al-file @ ?dup 0= if 2drop exit then
  dup >r write-line r@ flush-file or r> drop if
    s" --results: the file cannot be written" exit-malformed fail then ;
: item-done ( report-addr report-u status short-addr short-u item -- )
  {: it :}  msg-new it it-short held!  it it-status !
  bytes-new it record-of  jl jw-end ok? 0= if
    it it-file @ string-text s" no JSON text is the report of '" exit-fault cannot then
  bytes$ msg-new it it-record held!  bytes$ shown-in-file
  it-done it it-state !  it it-units slab-free  it it-text held-go ;
\ One whose process said nothing: a report as of a run that stopped.
: lost-report ( -- c-addr u ) [: false j-stopped ;] >string-execute ;
\ (This process keeps no status of a file: its copies would begin with it.)
: lost ( s status item -- )
  {: st it :}  why!  st cli-code!  lost-report  cli-worst off
  st s" stopped: " msg-new el el-why @ string-text msg+ dup >r string-text it item-done r> dec
  el el-why held-go ;

\ ---- What a process of a file's own ends with (elab.fs's --packed): the text it printed,
\ the report's lines, the status and the report in a few words.
: item-mark ( k -- s ) s" leanforth-report " msg-new al al-run @ msg-u+ s"  " msg+ swap msg-u+ ;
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
: number-after ( c-addr u -- c-addr' u' n flag )   \ "N REST"
  2dup bl after-char 2swap bl before-char field-number dup 0= if 0 swap then ;
: packed-parts ( c-addr u k -- flag )
  item-mark dup string-text {: a u m ma mu :}
  a u lines-whole? 0= if m dec false exit then
  a u ma mu marked {: at after last :}
  a at 1- 0 max pk part-printed 2!  a after + last after - pk part-report 2!
  at 0< 0=  after last > 0= and  a last + u last - 1- {: l lu :}
  l lu ma mu string-prefix? and
  l lu mu 1+ lu min /string number-after {: ok? :} pk part-status !  pk part-short 2!
  m dec ok? and ;

\ ---- This way: the modules read, then two copies for each file.
\ The names of the modules that the list's files import, a line each, by Lean's parser. It
\ is Lean's own code, but reads what the files say, so a copy does it.
: import-name+ ( slab import -- slab )
  import-of ?dup if spelled 2 pick slab-append ?room s\" \n" 2 pick slab-append ?room then ;
: header-names ( slab text -- slab )
  header-syntax 1 header-imports ['] import-name+ array-each ;
\ (A header that is wrong is its own file's to report.)
: one-planned ( slab k -- )
  item dup it-file @ string-text el el-file 2!  it-text @ ?dup 0= if drop exit then
  ['] header-names catch if 2drop else drop then ;
: planned ( item slab -- ) nip items# 0 ?do dup i one-planned loop drop ;
: module-kept ( c-addr u -- )
  ['] mp-find ['] none-pass ['] cl-at-once cl-start  dotted dup mp-read dec ;
\ Every module file the list's files need, kept for the whole run: after this nothing that
\ a file's code does to them on the disk is seen. (One that cannot be read is reported by
\ each file that needs it.)
: modules-kept ( c-addr u -- )
  ['] file-of ['] 2drop ['] 2drop mp-start
  ['] module-kept lines-each  mp-free ;
: built-kept ( item -- )
  it-built @ ?dup if ['] mp-find ['] none-pass ['] cl-at-once cl-start
    s" built" dotted dup rot counted mp-file drop dec mp-free then ;
\ (A file that cannot be read has its report now: nothing is read again later.)
: text-read ( item -- )
  {: it :}  it begun  it it-file @ string-text el el-file 2!
  ['] file-text catch ?dup if status-of-throw el el-why @ counted swap it lost
  else it it-text ! then ;
: texts-read ( -- ) ['] text-read al al-items slab-each ;

\ No step of a check, no session, no task and no output waits: a copy may be made.
: ?at-rest ( -- )
  kss-open? tasks-idle? 0= or if
    s" a copy was asked for while something was being done" exit-fault fail then ;
\ (A process refused by the system is asked for again: the number of them may be at its
\ limit for a moment.)
10 constant fork-tries   500 constant fork-pause-ms
: copy-made ( k xt -- )
  ?at-rest  fork-tries 0 do
    2dup al al-copies copy-start ok? if 2drop unloop exit then fork-pause-ms ms loop
  2drop s" the system refused to make a copy of the process" exit-limit fail ;
: set-up ( -- )   \ in a copy: what is this process's alone
  al al-file @ ?dup if close-file drop then
  el el-loader @ elab-files-again 0= if 1 throw then ;
: this-item ( k -- item )
  item dup it-file @ string-text el el-file 2!  dup it-text @ el el-text !
  dup it-built @ ?dup if string-text el el-olean 2! then ;
: first-copy ( k slab -- ) swap this-item drop elab-first-half ;
: second-copy ( k slab -- )
  swap {: slab k :}  regions-only-kept  k item-mark string-text el el-mark 2!
  k this-item it-units slab-data [: ['] elab-imports elab-second-half drop ;] >string-execute
  slab slab-append ?room ;
: file-begun ( k -- ) dup item begun  dup ['] first-copy copy-made  it-runs swap item it-state ! ;
: check-begun ( k -- ) dup ['] second-copy copy-made  it-checks swap item it-state ! ;
\ Why a copy sent no whole message, and the status of that.
: loss ( copy -- s status )
  dup copy-over? if drop
    s" the process of this file passed its limit of time or memory, or sent too much" msg-new
    exit-limit exit then
  copy-status status-signal if
    s" the process of this file was ended by signal " msg-new swap msg-u+ else
    s" the process of this file ended without its whole message" msg-new then exit-fault ;
: copy-lost ( copy -- ) dup loss rot copy-item item lost ;
: has-declared ( copy -- )
  dup copy-item item {: it :}
  copy-message drop  1 dup slab-limit-max it it-units slab-init ?room
  it it-units slab-append ?room  it-declared it it-state ! ;
: reported-parts ( item -- )
  {: it :}  pk part-report 2@ pk part-status @ pk part-short 2@ it item-done ;
: checked ( copy -- )
  dup copy-message drop 2 pick copy-item packed-parts
  if copy-item item reported-parts else copy-lost then ;
: copy-ended ( copy -- )
  dup copy-item item {: it :}
  it it-state @ it-runs = if dup copy-printed lossy it it-printed held! then
  dup copy-message if 2drop
    dup it it-state @ it-runs = if has-declared else checked then
  else dup copy-lost then copy-done ;
\ The next copy to make: the check of a file that has declared all, else the next file.
: in-state ( state -- k | -1 )
  items# 0 ?do dup i item it-state @ = if drop i unloop exit then loop drop -1 ;
: next-begun ( -- flag )
  it-declared in-state dup 0< 0= if check-begun true exit then drop
  it-waits in-state dup 0< 0= if file-begun true else drop false then ;
: copies-filled ( -- )
  begin al al-copies copies-room? if next-begun else false then while repeat ;
: all-copied ( -- )
  begin copies-filled al al-copies copies-next ?dup while copy-ended repeat ;
\ The limits of a copy: beside the memory that it has from this process.
: limits ( -- memory cpu wall ) al al-megabytes @ 20 lshift  al al-seconds @ dup ;
: planning-ended ( -- )
  al al-copies copies-next dup copy-message 0= if
    copy-done s" the headers of the files could not be read" exit-fault fail then
  true regions-keep modules-kept  ['] built-kept al al-items slab-each  copy-done ;
: in-this-run ( -- )
  ['] seeds-loaded part-seeds during  search-path  texts-read
  limits al al-copies copies-limits!  ['] set-up al al-copies copies-setup!
  0 ['] planned copy-made planning-ended  all-copied ;

\ ---- The other way: each file by the command a user types, in processes of their own.
: ?launcher ( -- )
  s" LEANFORTH_LAUNCHER" getenv dup 0= if
    s" LEANFORTH_LAUNCHER does not name bin/leanforth" exit-malformed fail then
  al al-launcher 2! ;
: word+ ( c-addr u -- )
  al al-bytes shell-word ?dup if
    drop s" a zero byte in an argument" exit-malformed fail then s"  " byte+ ;
: count+ ( u -- ) u>decimal byte+ ;
: limits+ ( -- )
  al al-megabytes @ ?dup if s" ulimit -v " byte+ 10 lshift count+ s"  && " byte+ then
  al al-seconds @ ?dup if s" timeout " byte+ count+ s"  " byte+ then ;
: command ( k -- c-addr u )
  bytes-new limits+ al al-launcher 2@ word+ s" elab --packed " byte+
  dup item-mark dup string-text word+ dec
  el el-seeds 2@ dup if s" --seeds " byte+ word+ else 2drop then
  json? if s" --json " byte+ then
  cli-tally-state tallied-strict @ if s" --strict-axioms " byte+ then
  el el-defines @ ?dup if [: s" -D " byte+ string-text word+ ;] array-each then
  item dup it-built @ ?dup if s" --compare " byte+ string-text word+ then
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
: process-ended ( k -- )
  dup item {: k it :}  it it-pipe @ dup slurp-fid {: a u :}  close-pipe drop {: st :}
  a u k packed-parts if
    pk part-printed 2@ lossy it it-printed held!  it reported-parts
  else a u lossy it it-printed held!  st process-loss it lost then  a free throw ;
\ (The oldest is read to its end first; the others go on meanwhile.)
: with-file ( -- )
  ?launcher  0 {: oldest :}  begin oldest items# < while
    begin it-waits in-state dup 0< if drop false else
      dup oldest al al-jobs @ + < if process-begun true else drop false then then while repeat
    oldest process-ended  oldest 1+ to oldest repeat ;

\ ---- The end of the run.
: worst-coded ( -- ) [: it-status @ cli-code! ;] al al-items slab-each ;
: with-status ( n -- u )
  0 items# 0 ?do over i item it-status @ = if 1+ then loop nip ;
: t-file ( item -- )
  {: it :}  it it-file @ string-text .text ." : " it it-short @ string-text type
  ."  (status " it it-status @ .decimal ." )" cr ;
: t-all ( -- )
  [: it-printed @ string-of type ;] al al-items slab-each
  cr ." ---- LeanForth's report ----" cr  ['] t-file al al-items slab-each
  ." files: " items# .decimal ." ; with status 0: " 0 with-status .decimal
  ." ; each checked "  al al-separate @ if ." in a process of its own" else ." in this run" then cr ;
: j-all ( -- )
  [: it-record @ string-text type cr ;] al al-items slab-each
  j-open s" leanforth-elab-all" s" format" j-text s" 0.1" s" version" j-text
  al al-run @ s" run" j-n  way s" way" j-text  items# s" files" j-n
  0 with-status s" status0" j-n  cli-worst @ s" status" j-n j-close ;
: no-copies ( -- )
  s" leanforth elab: this system makes no copies of a process: each file is checked in one of its own"
  stderr write-line drop  true al al-separate ! ;
: ?copies ( -- )
  al al-separate @ if exit then
  al al-jobs @ al al-run @ al al-copies copies-init ok? 0= if no-copies then ;
: (elab-all) ( -- )
  ?options  utime 1000 um/mod nip al al-run !  json-depth seen-json json-init ?room
  list-read ?results ?copies built-found
  al al-separate @ if with-file else in-this-run then
  worst-coded  true el el-ended !  ['] j-all ['] t-all reported  cli-worst @ ?dup if elab-stop then ;
' (elab-all) is elab-all
bridge-close
base !
