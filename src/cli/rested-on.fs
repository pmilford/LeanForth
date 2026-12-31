\ What a final run of elab rested on (ADR 0029 K17a): a list of files with the SHA-256 of
\ their bytes, a line each in the form of sha256sum, and one SHA-256 over that list. It
\ has two parts:
\   - what the check rested on: LeanForth's own source and start scripts, the seeds, the
\     Lean file and the parts of every module (.olean, .olean.server, .olean.private);
\   - what the process that ran the file's code opened beside these: the .ir and .ir.sig
\     files, which hold the code of imported macros and tactics, and what the file's own
\     code read or wrote (include_str). They decide what the declarations say. Their names
\     are that process's word, which a file made to deceive can change, and they are read
\     here after that process has ended.
\ Not in it: what that code asked of the system without opening a file (the time, the
\ environment, whether a file is there), and what was declared, for which --compare is.
\ What it says is worth something only beside the list or the number of another
\ machine: a LeanForth that somebody changed can print any number.
\
\ The list, a text of lines:
\   # leanforth-rested-on 0.1
\   # Gforth 1.0.2; Lean 4.35.0 GITHASH
\   # options: ...            what can change a verdict or the report's form
\   # files N
\   # ...                     the report, a line each
\   # status N
\   HASH  NAME                the first part, in the order they were read: LeanForth's own
\                             source, the seeds, the Lean file, the modules
\   # opened while the file's code ran, as its process says:
\   HASH  NAME                the second
\   # not read after the run: NAME    one that was removed since, cannot be read, or is a
\                             device
\ sha256sum -c passes over the lines with #. A name is below the folder it was found in
\ (of LEAN_PATH, of the seeds, of LeanForth, of the Lean file), so that the list is
\ the same on every machine that has the same files, wherever they are.
\ The bytes of the first part are those that the readers used (lib/bytes-used.fs), but for
\ LeanForth's own source and start scripts, which are read again before any code of the
\ file runs. Of a seed too: it is read once, and its records and bodies come from the
\ bytes that were hashed (il/load.fs). Gforth's program and image are not in it,
\ which differ from machine to machine as they were built there: of them the list has the
\ version alone, and the report names their hashes apart.
\
\ Words (lf-bridge-private, for cli/final-run.fs):
\   rested-begin ( -- )  the list empty; from now on each file read is added
\   rested-own ( -- )  LeanForth's own source is added
\   rested-end ( -- )  no more; then
\   rested-opened ( c-addr u -- )  the second part, from the text that the file's process
\       handed over (units-files); rested-opened# ( -- n )  how many files that has;
\       rested-whole? ( -- flag )  it was done since rested-begin
\   rested-list ( report-addr report-u status -- c-addr u )  the whole list
\   rested# ( -- n )  how many files its first part has
\   digest$ ( c-addr u -- c-addr' u' )  the SHA-256 of a text in hexadecimal digits, valid
\       until the next; hex$ ( digest -- c-addr u ) those digits of a sum that is there
\   gforth-file ( program? -- c-addr u )  the same of Gforth's program, or of its image;
\       `unknown` where it cannot be read
\ State: one context record, rs.

base @ decimal
require ../lib/span-sha256.fs
require ../lib/bytes-used.fs
require ../lib/process.fs
require ../lib/slab.fs
require ../lib/texts.fs
require ./elab.fs

bridge-open
lf-bridge-private set-current
2 sha-digest-bytes * constant hex-digits
begin-structure /rs
  /slab +field rs-hashes      \ the lines HASH  NAME
  /slab +field rs-list        \ the whole list
  field: rs-files             \ how many
  field: rs-opened            \ and how many beside them the file's process opened
  field: rs-whole             \ true: these are in it, too
  field: rs-fault             \ why the list is not whole: an outcome, or 0
  sha-digest-bytes +field rs-digest
  hex-digits +field rs-hex
end-structure
/rs context-record: rs
: rested-free ( -- ) rs rs-hashes slab-free  rs rs-list slab-free ;
' rested-free context-teardown
: rested# ( -- n ) rs rs-files @ ;
: rested-opened# ( -- n ) rs rs-opened @ ;
: rested-whole? ( -- flag ) rs rs-whole @ ;
: hex$ ( digest -- c-addr u ) rs rs-hex sha256-hex  rs rs-hex hex-digits ;
: digest$ ( c-addr u -- c-addr' u' ) rs rs-digest told-sha256  rs rs-digest hex$ ;

\ ---- Names.
\ LeanForth's folder: this file's own path without its place there.
: own-place ( -- c-addr u ) s" src/cli/rested-on.fs" ;
sourcefilename own-place nip - 0 max save-mem 2constant own-folder
\ A name below a folder, or as it is (elab.fs's below), the folder without its last slash.
: below-folder ( c-addr u folder-addr folder-u -- c-addr' u' )
  dup 0= if 2drop exit then
  msg-new s" /" msg+ {: folder :}  folder string-text below  folder dec ;
\ The shorter of two: where one folder is inside another, the inner one's.
: shorter ( c-addr u c-addr2 u2 -- c-addr' u' )
  {: a u b v :} u v u> if b v else a u then ;
: below-each ( c-addr u folders-addr folders-u -- c-addr' u' )   \ parted by colons
  {: a u f n :}  a u begin n while
    a u f n folder-first below-folder shorter
    f n [char] : after-char to n to f repeat ;
: file-folder ( -- c-addr u ) el el-file 2@ [char] / before-last-char ;
: short-name ( c-addr u -- c-addr' u' )
  {: a u :}  a u el el-file 2@ compare 0= if a u file-part exit then  a u
  s" LEAN_PATH" getenv below-each  a u el el-seeds 2@ below-folder shorter
  a u own-folder below shorter  a u file-folder below-folder shorter ;
\ One that sha256sum would write otherwise: it could also begin a line of its own.
: odd-name? ( c-addr u -- flag )
  2dup 10 byte-scan nip >r  2dup 13 byte-scan nip >r
  [char] \ byte-scan nip r> or r> or 0<> ;

\ ---- A file more. (Told in the middle of a reading, so what is wrong with it is noted
\ and told at the end. Only a lack of memory is thrown: the reader lets go of its file and
\ throws on, and the run ends without a verdict.)
: rested-fault ( outcome -- ) rs rs-fault @ 0= if rs rs-fault ! else drop then ;
: hash+ ( c-addr u -- ) rs rs-hashes slab-append ?dup if rested-fault then ;
: list-name+ ( c-addr u -- )   \ the line's end with it
  short-name  2dup odd-name? if outcome-invalid rested-fault then
  hash+ s\" \n" hash+ ;
: rested+ ( name-addr name-u c-addr u -- )
  digest$ hash+  rs rs-digest bytes-sum!  s"   " hash+  list-name+  1 rs rs-files +! ;
: rested-begin ( -- )
  1 rs rs-hashes units-anew  0 rs rs-files !  0 rs rs-opened !
  0 rs rs-fault !  false rs rs-whole !  ['] rested+ bytes-used! ;
: rested-end ( -- ) 0 bytes-used! ;

\ ---- LeanForth's own source: each file of its folder src that Gforth has loaded
\ (Gforth's own can lie in LeanForth's .tools), and the scripts that started it.
texts-begin
texts+ bin/leanforth scripts/leanforth-run.sh
texts+ scripts/start-limit.sh scripts/gforth-options
texts-end constant start-scripts
4 constant #start-scripts
: unreadable-own ( c-addr u -- )
  s" LeanForth's own file cannot be read: " msg-new -rot msg+
  string-text exit-fault fail ;
: own-file+ ( c-addr u -- )
  2dup ['] slurp-file catch if 2drop unreadable-own exit then
  {: a u :}  a u rested+  a free throw ;
\ (Gforth 0.7.3 keeps the names in another way; no final run starts there.)
[defined] $[]# [if]
: loaded-each ( xt -- )   \ xt ( c-addr u -- ) on the name of each file loaded
  {: xt :} included-files $[]# 0 ?do i included-files $[]@ xt execute loop ;
[else]
: loaded-each ( xt -- ) drop ;
[then]
: below-own? ( c-addr u -- flag ) own-folder below s" src/" string-prefix? ;
: ?own-file+ ( c-addr u -- ) 2dup below-own? if own-file+ else 2drop then ;
: script+ ( k -- )
  own-folder msg-new swap start-scripts texts-at msg+ dup string-text own-file+ dec ;
: rested-own ( -- )
  ['] ?own-file+ loaded-each  #start-scripts 0 do i script+ loop ;
: hashed-file ( c-addr u -- c-addr' u' )
  file-slurped 0= if s" unknown" exit then
  {: a u :}  a u digest$  a free throw ;
: image-path ( -- c-addr u )
  s" gforth.fi" fpath open-path-file if s" " exit then  rot close-file drop ;
: gforth-file ( program? -- c-addr u )
  if s" /proc/self/exe" else image-path then hashed-file ;

\ ---- The second part: what the process that ran the file's code opened.
: no-file+ ( c-addr u -- )
  s" # not read after the run: " hash+  list-name+ ;
: read-after+ ( c-addr u mark sum-addr sum-u -- )
  2drop drop  2dup plain-file? 0= if no-file+ exit then
  2dup ['] slurp-file catch if 2drop no-file+ exit then
  {: a u :}  a u rested+  a free throw ;
: rested-opened ( c-addr u -- )
  rested# {: n :}  s\" # opened while the file's code ran, as its process says:\n" hash+
  ['] read-after+ units-files  rested# n - rs rs-opened !  n rs rs-files !
  true rs rs-whole ! ;

\ ---- The list.
: odd-refused ( -- )
  s" a file of this run has a name with a line's end or a backslash in it: no list "
  msg-new s" of a final run can hold it" msg+ string-text exit-malformed fail ;
: ?rested-whole ( -- )
  rs rs-fault @ ?dup 0= if exit then  outcome-invalid = if odd-refused then
  s" no memory for the list of what the run rested on" exit-limit fail ;
: list+ ( c-addr u -- ) rs rs-list slab-append ?room ;
: remark ( c-addr u -- ) s" # " list+ list+ s\" \n" list+ ;
: .options ( -- )
  ." options: --final" el el-json @ if ."  --json" then
  el el-olean 2@ nip if ."  --compare" then
  package? if ."  --package " output-package .text then
  el el-defines @ ?dup if [: ."  -D " string-text .text ;] array-each then ;
: .number ( object -- ) unbox .decimal ;
: .versions ( -- )
  ." Gforth " version-string type ." ; Lean " 0 version-get-major .number ." ."
  0 version-get-minor .number ." ." 0 version-get-patch .number space
  0 get-githash dup string-text type dec ;
: .files ( -- ) ." files " rested# .decimal ;
: .status ( n -- ) ." status " .decimal ;
: remarked ( i*x xt -- j*x ) printed-text remark ;   \ what xt prints, a line
: list-head ( -- )
  s" leanforth-rested-on 0.1" remark
  ['] .versions remarked  ['] .options remarked  ['] .files remarked ;
: rested-list ( report-addr report-u status -- c-addr u )
  {: status :}  ?rested-whole  1 rs rs-list units-anew  list-head
  ['] remark lines-each  status ['] .status remarked
  rs rs-hashes slab-data list+  rs rs-list slab-data ;
: list-start ( -- c-addr u ) s" # leanforth-rested-on " ;
bridge-close
base !
