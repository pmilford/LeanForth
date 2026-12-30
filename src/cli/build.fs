\ bin/leanforth build LIB --source S -o DIR [--limit N] [--jobs N] ...
\ (docs/user/BUILD.md; ADR 0025, amendment of 2026-12-30; docs/design/OWN_BUILD.md, 3b-1):
\ module files of LIB and of all that it imports, made from the sources below S alone, in
\ the order of their imports, and written to the new folder DIR.
\
\ This process runs no code of any file. A first copy of it reads the headers and gives
\ back which modules there are, their imports and their texts. Then each file is run by a
\ copy, begun when all that it imports is accepted: it hands over how the file ended and
\ the bytes of its module file's parts, never a name on the disk. Here, one after another
\ in their order, the bytes are read, held against the header, and every constant is
\ checked (bridge/built.fs). Only then the parts are written and the module is there for
\ the others, from memory: no module file is read from a disk at all.
\
\ To a file's code DIR looks as if it held the modules accepted when its copy was made,
\ and nothing else. It can neither write there nor read there but through that.
\
\ Entry: build-run ( -- n )  the command line run; the exit status plus 100.
\ State: one context record, bd, and those of elab.fs, elab-all.fs and bridge/built.fs.

base @ decimal
require ../lib/fields.fs
require ../lib/ways.fs
require ../lib/folders.fs
require ../lib/work-order.fs
require ../bridge/built.fs
require ./tally.fs
require ./elab-output.fs
require ./elab-all.fs
require ./kept-closed.fs

bridge-open
lf-bridge-private set-current
begin-structure /mod
  /made +field mod-made        \ for bridge/built.fs
  field: mod-name              \ its dotted name, a String
  field: mod-done              \ true: accepted, written and given out
  field: mod-status            \ how its file's process ended,
  field: mod-why               \ in a few words, a String, or 0
  field: mod-examples          \ how many examples that process says that it judged
end-structure
begin-structure /bd
  2 cells +field bd-library    \ LIB
  2 cells +field bd-source     \ S
  2 cells +field bd-dir        \ -o DIR
  field: bd-limit              \ --limit, or 0
  field: bd-folder             \ DIR's real path, a String
  /memo +field bd-met         \ by module: 1 + its number (headers' copy: 1 begun, 2 done)
  /memo +field bd-there       \ below DIR: 2 a file, 3 a folder, by path
  2 cells +field bd-rest       \ of a message being read
  field: bd-next               \ how many modules are settled: judged, or not tried
  /work-order +field bd-order  \ which is judged when
  /copies +field bd-looks      \ the copy that reads a module's bytes before this process
  field: bd-unlisted           \ of the module judged last: how many constants rest on an
                               \ axiom that is not one of Lean's three,
  field: bd-axioms             \ and which such axioms it declares, an Array of Strings
  /slab +field bd-mods         \ /mod each, beside elab-all.fs's items
end-structure
/bd context-record: bd
: mod ( k -- a-addr ) bd bd-mods slab-at ;
: mod-free ( mod -- )
  dup mod-name held-go dup mod-why held-go dup made-name held-go
  dup made-imports held-go made-files held-go ;
: bd-free ( -- )
  ['] mod-free bd bd-mods slab-free-each  bd bd-folder held-go
  bd bd-axioms held-go
  bd bd-order work-free  bd bd-looks copies-free
  bd bd-met nmap-free  bd bd-there nmap-free  bd /bd erase ;
' bd-free context-teardown

\ ---- The command line.
: build-path ( c-addr u -- true | c-addr u false )
  s" --source" option-is if value-arg bd bd-source 2! true exit then
  s" --seeds" option-is if value-arg el el-seeds 2! true exit then
  s" -o" option-is if value-arg bd bd-dir 2! true else false then ;
: build-flag ( c-addr u -- true | c-addr u false )
  s" --json" option-is if true el el-json ! true exit then
  threaded-option if true exit then
  s" --strict-axioms" option-is if true cli-strict-axioms! true else false then ;
: build-number ( c-addr u -- true | c-addr u false )
  s" --limit" option-is if bd bd-limit true else all-number then
  if number-arg swap ! true else false then ;
: build-option ( c-addr u -- )
  2dup s" -D" string-prefix? if define-arg exit then
  build-path ?exit  build-flag ?exit  build-number ?exit  2drop usage ;
: library-arg ( c-addr u -- ) bd bd-library 2@ nip if usage then  bd bd-library 2! ;
: build-line ( -- )
  begin next-arg dup while
    2dup minus? if build-option else library-arg then repeat 2drop
  bd bd-library 2@ nip 0= bd bd-source 2@ nip 0= or bd bd-dir 2@ nip 0= or if usage then
  al al-jobs @ 0= if 1 al al-jobs ! then ;

\ ---- DIR: a new folder, not in S.
: folder-fail ( c-addr u -- ) bd bd-dir cannot-use ;
: source-folder ( -- s )   \ its real path
  bd bd-source 2@ real-folder 0= if
    drop s" --source: there is no folder '" bd bd-source cannot-use then ;
: dir-parent ( -- s )
  bd bd-dir 2@ folder-of real-folder 0= if
    drop s" -o: its folder does not exist, of '" folder-fail then ;
: ?dir-new ( -- )
  bd bd-dir 2@ file-status nip 0= if s" -o: there is something already '" folder-fail then
  source-folder dir-parent string-text rot in-that?
  if s" -o: it would be among the sources, '" folder-fail then ;
: dir-new ( -- )   \ (whether it was made is asked of the folder itself)
  bd bd-dir 2@ msg-new s" /it" msg+ dup string-text folders-made drop dec ;
: dir-made ( -- )
  ?dir-new dir-new  bd bd-dir 2@ real-folder swap bd bd-folder held!
  0= if s" -o: cannot make the folder '" folder-fail then ;

\ ---- What the names below DIR are to a file's code.
: path-key ( c-addr u -- name ) 0 box -rot name-dot ;
: there! ( n c-addr u -- ) path-key bd bd-there nmap-number! ;
: there@ ( c-addr u -- n | 0 ) path-key dup bd bd-there nmap-number swap dec ;
: folder ( -- c-addr u ) bd bd-folder @ string-text ;
: below-dir? ( c-addr u -- flag ) bd bd-folder @ in-that? ;
: to-dir? ( c-addr u -- flag ) 2dup below-dir? if 2drop true exit then
  ['] below-dir? way-any? ;
\ (A spelling with . or .. or // inside is not one that Lean makes of a module's name.)
: odd-spelling? ( c-addr u -- flag )
  2dup s" /." search nip nip -rot s" //" search nip nip or ;
1 constant not-there   2 constant a-file   3 constant a-folder   4 constant not-asked
: dir-answer ( c-addr u -- n )
  2dup below-dir? 0= if to-dir? if not-asked else 0 then exit then
  2dup there@ ?dup if nip nip exit then
  odd-spelling? if not-asked else not-there then ;
: build-closed? ( c-addr u -- flag ) 2dup kept-closed? if 2drop true else to-dir? then ;
: folders-there ( c-addr u -- )   \ those from DIR to that file
  begin folder-of 1- 2dup nip folder nip > while a-folder -rot 2dup 2>r there! 2r> repeat
  2drop ;
: file-there ( s -- ) string-text 2dup a-file -rot there!  folders-there ;
: dir-only ( -- list ) folder mk-string 0 box list-cons ;

\ ---- The headers: a copy reads them, from LIB on, a module after all that it imports.
\ Its message: `ok N`, then for each module a line `NAME header? textbytes imports` with
\ `NAME marks` for each import, and the text; or `no STATUS` and why.
: name-byte? ( c -- flag )   \ of a file's name, and of a field of the message
  dup bl > swap dup [char] . <> swap [char] / <> and and ;
: plain-at? ( addr k -- addr flag ) over + c@ name-byte? ;
: name-part? ( s -- flag )
  string-text {: a u :}
  u 0<>  a u ['] plain-at? all? nip and ;
: plain-module? ( name -- flag )
  dup scalar? if drop false exit then
  begin dup scalar? 0= while
    dup obj-tag 1 <> if drop false exit then
    dup name-last name-part? 0= if drop false exit then  name-pre repeat drop true ;
: ?plain-module ( name -- )
  dup plain-module? if drop exit then
  s" a module with such a name cannot be built: " msg-new swap msg-name+
  exit-undecided status-fail ;
: below-named ( name folder-addr folder-u ending-addr ending-u -- s )
  2>r msg-new s" /" msg+ swap s" /" msg-parts+ 2r> msg+ ;
: source-of ( name -- s ) bd bd-source 2@ s" .lean" below-named ;
: met-mark ( name -- n ) bd bd-met nmap-number ;
: mark-met! ( n name -- ) bd bd-met nmap-number! ;
: enough? ( -- flag ) bd bd-limit @ dup if bd bd-next @ > 0= then ;
: number. ( u -- ) count+ s"  " byte+ ;
: import. ( import -- )
  dup import-of spelled byte+ s"  " byte+  import-marks number. ;
: module. ( text imports module? name -- )
  spelled byte+ s"  " byte+  0<> 1 and number.
  over string-text nip number.  dup array-size number.
  ['] import. array-each  s\" \n" byte+  string-text byte+  1 bd bd-next +! ;
: header-read ( name -- text imports module? )
  source-of dup string-text el el-file 2!  drop  text-from-file
  dup counted header-syntax  dup counted module-syntax? 0<> >r
  1 syntax-imports r> ;
: ?no-circle ( name -- )
  dup met-mark 1 <> if drop exit then
  s" these imports go in a circle, by " msg-new swap msg-name+ exit-rejected status-fail ;
defer walk ( name -- )
: walk-import ( import -- )
  import-of ?dup 0= if s" a header has an import without a name" exit-fault fail then
  walk ;
: walk-over ( name text imports module? -- )
  {: name text imports module? :}  imports ['] walk-import array-each
  enough? 0= if text imports module? name module. then  2 name mark-met! ;
:noname ( name -- )
  enough? over met-mark 2 = or if drop exit then
  dup ?no-circle  dup ?plain-module  1 over mark-met!
  dup header-read walk-over ; is walk
: walk-all ( -- ) bytes-new  bd bd-library 2@ dotted walk ;
: headers-read ( k slab -- )
  nip {: slab :}  ['] walk-all catch ?dup if
    status-of-throw s" no " msg-new swap msg-u+ s\" \n" msg+ el el-why @ string-of msg+
  else s" ok " msg-new bd bd-next @ msg-u+ s\" \n" msg+ bytes$ msg+ then
  string-text slab slab-append ?room ;

\ ---- That message read, strictly.
: malformed-list ( -- )
  s" the process that read the headers did not say all of them" exit-fault fail ;
: rest! ( c-addr u -- ) bd bd-rest 2! ;
: line-next ( -- c-addr u )
  bd bd-rest 2@ 2dup 10 byte-index over = if malformed-list then
  2dup 10 after-char rest!  10 before-char ;
: bytes-taken ( u -- c-addr u )   \ that many bytes
  bd bd-rest 2@ {: n a u :}  n u u> if malformed-list then  a n + u n - rest!  a n ;
: n-field ( c-addr u -- c-addr' u' n ) field-next field-number 0= if malformed-list then ;
\ (compare.fs's import-marks has the first mark as the highest bit.)
: import-new ( name marks -- import )
  {: marks :}  0 1 3 alloc-ctor 0 field!
  3 0 do dup cell i + marks 2 i - mask-bit? 1 and ctor-set-uint8 loop ;
: imports-got ( c-addr u n -- imports )
  mk-empty-array swap 0 ?do >r field-next dotted >r n-field r> swap import-new
    r> swap array-push loop
  nip nip ;
: files-named ( mod -- )
  {: m :}  m made-name @ folder s" .olean" below-named {: s :}
  s string-text output!  output-names counted m made-files !  0 0 output!  s dec ;
: main-file ( mod -- c-addr u ) made-files @ 0 array-uget-borrowed string-text ;
: mod-new ( -- mod ) bd bd-mods slab-claim-one ?room dup /mod erase ;
: item-got ( u mod -- )   \ the text of so many bytes
  made-name @ dup source-of string-text item+  items# swap mark-met!
  bytes-taken msg-new  items# 1- item it-text ! ;
: module-got ( -- )
  mod-new {: m :}  line-next field-next 2dup msg-new m mod-name !  dotted m made-name !
  n-field m made-module? !  n-field >r  n-field imports-got m made-imports !
  m files-named  r> m item-got ;
: status-got ( c-addr u -- )
  field-number 0= if malformed-list then  bd bd-rest 2@ msg-new swap status-fail ;
: list-got ( c-addr u -- )
  rest!  /item al al-items slab-open ?room  /mod bd bd-mods slab-open ?room
  line-next field-next s" ok" compare if status-got then
  field-number 0= if malformed-list then  0 ?do module-got loop
  bd bd-rest 2@ nip items# 0= or if malformed-list then ;
: headers-heard ( -- )
  0 ['] headers-read copy-made  al al-copies copies-next {: copy :}
  copy copy-message 0= if copy loss status-fail then  list-got  copy copy-done ;

\ ---- A file, in its copy. Its message: a line `status parts examples whybytes`, one
\ with the length of each part, why, and the parts.
: examples# ( -- n ) 0 [: ( n d cinfo -- n' ) nip info-name example? - ;] ks-each ;
: file-run ( -- )
  ['] code-ended io-exit!  elaborated ?undisturbed all-refused ?broken
  no-errors? 0= if exit-rejected cli-code! then ;
: ended-how ( -- )   \ el-short and cli-worst say it from here on
  ['] file-run catch ?dup
  if status-of-stop cli-code! ['] .stopped else ['] .own-short then
  printed-text msg-new el el-short held! ;
: parts-told# ( -- n ) cli-worst @ whole-status? if saves-held# else 0 then ;
: part-sent ( slab fname c-addr u -- slab ) 3 pick slab-append ?room drop ;
: examples-told# ( -- n ) kss-open? ks-broken? 0= and if examples# else 0 then ;
: message-head ( -- )
  bytes-new  cli-worst @ number.  parts-told# number.  examples-told# number.
  el el-short @ string-text nip number.  s\" \n" byte+
  parts-told# if [: number. 2drop ;] saves-held-each then  s\" \n" byte+
  el el-short @ string-text byte+ ;
: message-made ( slab -- )
  {: slab :}  message-head bytes$ slab slab-append ?room
  parts-told# if slab ['] part-sent saves-held-each drop then ;
: this-module ( k -- )   \ what the elaborator is to know of it
  dup this-item drop  mod dup mod-name @ string-text el el-name 2!  main-file output! ;
: file-copy ( k slab -- )
  library-left  regions-only-kept  swap this-module  ended-how
  own-saves? if exit-undecided cli-code! then  message-made  io-flush-all ;

\ ---- The message of a file's copy, kept until the module's turn.
: mod-lost ( s status mod -- ) tuck mod-status ! mod-why held! ;
: lengths-got ( mod n -- )
  {: m n :}  line-next n 0 ?do n-field 0 swap m made-bytes i 2* cells + 2! loop 2drop ;
: parts-got ( mod n -- )
  {: m n :}  n 0 ?do m made-bytes i 2* cells + dup @ bytes-taken rot 2! loop ;
: bounded ( n limit -- n ) over u< if malformed-list then ;
: file-got ( c-addr u mod -- )
  {: m :}  rest!  line-next n-field exit-not-leans bounded m mod-status !
  n-field most-parts bounded >r  n-field m mod-examples !  n-field nip nip
  m r@ lengths-got  bytes-taken msg-new m mod-why held!  m r@ parts-got  r> m made-parts !
  bd bd-rest 2@ nip if malformed-list then ;
: message-kept ( c-addr u item -- c-addr' u' )   \ (the parts stay in it)
  it-units {: s :}  1 s slab-open ?room  s slab-append ?room  s slab-data ;
: ?got ( c-addr u k -- )
  {: k :}  k item message-kept  k mod ['] file-got catch if
    2drop drop  el el-why held-go
    s" the process of this file did not send its whole message" msg-new
    exit-fault k mod mod-lost then ;
: file-heard ( copy -- )
  dup copy-item {: copy k :}  copy k item measured  copy copy-printed k item printed-kept
  copy copy-message if k ?got else copy loss k mod mod-lost then
  it-declared k item it-state !  copy copy-done ;

\ ---- The order in which the modules are judged and told, made from the sources before any
\ is begun: that in which so many copies would end if a file took time by its length, the
\ longest chain of files first (ADR 0025, W5b). It is the same for every --jobs.
4 constant order-copies
: mod-number ( name -- k | -1 ) bd bd-met nmap-number 1- ;
: import-waited ( k import -- k )
  import-of mod-number dup 0< if drop else over bd bd-order work-needs ?room then ;
: mod-reckoned ( k -- )
  dup item it-text @ string-text nip  over bd bd-order work-cost!
  dup mod made-imports @ ['] import-waited array-each drop ;
: order-made ( -- )
  items# order-copies bd bd-order work-begin ?room
  items# 0 ?do i mod-reckoned loop  bd bd-order work-ordered ?room ;
: turn ( n -- k ) bd bd-order work-turn ;
: next# ( -- k ) bd bd-next @ turn ;

\ ---- Which file is begun: the first in that order whose imports are all there. No more of
\ them wait to be judged than twice the copies that run at once. (The next to be judged is
\ the first of all, so it never waits for room that later ones have.)
: import-there? ( import -- flag )
  import-of mod-number dup 0< if drop false else mod mod-done @ then ;
: all-there? ( k -- flag ) mod made-imports @ [: import-there? 0= ;] array-first 0= ;
: ready? ( x n -- x flag ) turn dup item to-begin? if all-there? else drop false then ;
: ready-first ( -- k | -1 ) 0 items# ['] ready? find-index if turn else -1 then ;
: files-begun ( -- )
  begin copy-room? begin-more? and if ready-first else -1 then dup 0< 0= while
    dup item begun  dup ['] file-copy copy-made
    it-runs swap item it-state ! repeat drop ;

\ ---- A module judged, written and given out; or refused, and nothing of it left.
: mod-refused ( s status k -- )
  {: s st k :}  s k mod mod-why held!  st k item it-status !  st cli-code! ;
: parts-written ( mod -- )
  {: m :}  m made-parts @ output-expect  m made-parts @ 0 ?do
    m made-files @ i array-uget-borrowed  i 2* cells m made-bytes + 2@ output-part loop ;
\ (A folder on the way to a file, DIR too, that somebody made a link leads elsewhere.)
: folder-itself? ( c-addr u -- flag )
  {: | st[ /stat ] :}  st[ false name-stat if false exit then
  st[ stat-mode stat-folder? ;
: own-folders? ( c-addr u -- flag )
  begin folder-of 1- 2dup nip folder nip >= while
    2dup folder-itself? 0= if 2drop false exit then repeat 2drop true ;
: elsewhere ( -- s code )
  s" one of its folders is not a folder of this build any more" msg-new exit-malformed ;
: no-folder ( ior -- s code )
  s" cannot make its folder: " msg-new swap ior-errno strerror msg+ exit-malformed ;
: mod-written ( mod -- 0 | s code )
  dup main-file {: m a u :}  a u output!
  a u folders-made ?dup if no-folder exit then  a u own-folders? 0= if elsewhere exit then
  m parts-written  a u own-folders? if output-place else output-drop elsewhere then ;
: given-out ( k -- )
  mod {: m :}  m made-parts @ 0 ?do m made-files @ i array-uget-borrowed file-there loop
  true m mod-done ! ;
: ?given ( -- )
  built-given 0= if
    s" a module file was read before it was accepted" exit-fault fail then ;
: placed-or-back ( k -- )
  {: k :}  k mod mod-written ?dup if built-back k mod-refused exit then
  ?given k given-out ;
: ?session-lost ( -- )
  built-broken? if s" the kernel's session stopped: no module can be judged any more"
    exit-fault fail then ;
\ A copy goes through the bytes first (ADR 0025, W2). When it does not come to its end, this
\ process never looks at them. It decides nothing else.
: looked-at ( k slab -- ) swap mod built-looked  s" ok" rot slab-append ?room ;
: look-lost ( copy -- s status )
  loss {: s st :}  s" in a first reading of its module file: " msg-new
  s string-text msg+ s dec  st ;
: first-look ( k -- 0 | s status )
  ['] looked-at bd bd-looks one-of-copies  bd bd-looks copies-next {: copy :}
  copy copy-message if 2drop 0 else copy look-lost then  copy copy-done ;
: judged-one ( k -- )
  {: k :}  k first-look ?dup if k mod-refused exit then  k mod built-judged dup ok? if drop k placed-or-back exit then
  outcome>code built-why counted swap k mod-refused  ?session-lost ;
: file-judged ( k -- )
  {: k :}  k mod mod-status @ {: st :}
  st whole-status? 0= if k mod mod-why @ counted st k mod-refused exit then
  k mod made-parts @ if k judged-one exit then
  s" its process sent no module file" msg-new exit-fault k mod-refused ;
: missing-import ( k -- s )
  mod made-imports @ [: dup import-there? if drop 0 then ;] array-first
  s" not tried: it imports " msg-new swap import-of msg-name+ ;
: not-tried ( k -- ) dup missing-import swap exit-undecided swap mod-refused ;

\ ---- The report: a line for each module, in their order; then how many.
: axiom+ ( name -- ) spelled msg-new bd bd-axioms held+ ;
: axiom-rest ( name d -- )
  dup lf-env-unlisted? 0= if 2drop exit then
  1 bd bd-unlisted +!  1 cli-not-proved +!  cli-not-proved-code
  lf-axd-axiom? if axiom+ else drop then ;
: one-counted ( n name d -- n+1 ) axiom-rest 1+ ;
: constants-counted ( -- n )   \ of the module judged last; and its axioms
  0 bd bd-unlisted !  mk-empty-array bd bd-axioms held!
  lf-env-view ok? 0= if axioms-unread throw then
  0 ['] one-counted built-each  lf-env-clear ;
: done? ( k -- flag ) mod mod-done @ ;
: mod-why$ ( k -- c-addr u ) mod mod-why @ string-of ;
: mod-name$ ( k -- c-addr u ) mod mod-name @ string-text ;
: .listed ( s -- ) string-text s" " .before .text ;
: .axiom-names ( -- ) 0 el el-listed !  bd bd-axioms @ ['] .listed array-each ;
: .rests-on ( -- )
  bd bd-unlisted @ ?dup 0= if exit then
  ."   resting on an axiom that is not one of Lean's three: " .decimal
  bd bd-axioms @ array-size if ." ; such axioms declared here: " .axiom-names then cr ;
: .other-counts ( k -- )
  built-relaxed# ?dup if ." ; passed Lean's relaxed check: " .decimal then
  built-seconds# ?dup if ." ; second proofs: " .decimal then
  mod mod-examples @ ?dup if ." ; examples, by its own process's word: " .decimal then ;
: t-built ( k -- )
  ." : accepted: " constants-counted .decimal ."  constants" .other-counts cr .rests-on ;
: t-module ( k -- )
  dup item it-printed @ string-of type
  dup mod-name$ .text  dup done? if t-built exit then
  ." : not accepted (status " dup item it-status @ .decimal ." ): " mod-why$ .text cr ;
: j-axiom-names ( -- )
  s" axioms" jw jw-key jw jw-open-array
  bd bd-axioms @ [: string-text jw jw-string ;] array-each  jw jw-close-array ;
: j-built ( k -- )
  constants-counted s" constants" j-n  built-relaxed# s" relaxed" j-n
  built-seconds# s" secondProofs" j-n  bd bd-unlisted @ s" onOtherAxioms" j-n
  j-axiom-names  mod dup mod-examples @ s" examplesClaimed" j-n
  made-parts @ s" parts" j-n ;
: j-spent ( item -- )
  dup it-spent @ 1000 / s" cpuMs" j-n  it-own @ 20 rshift s" ownMB" j-n ;
: j-module ( k -- )
  j-open  dup mod-name$ s" module" j-text  dup item it-status @ s" status" j-n
  dup item j-spent  dup item it-printed @ string-of s" printed" j-text
  dup done? if j-built else mod-why$ s" reason" j-text then  j-close ;
: accepted# ( -- n ) 0 items# 0 ?do i done? - loop ;
: t-end ( -- )
  ." modules: " items# .decimal ." ; accepted and written: " accepted# .decimal
  ." ; not accepted: " items# accepted# - .decimal cr  cli-not-proved-noted .way-line ;
: j-build ( -- )
  j-open  s" leanforth-build" s" format" j-text  s" 0.1" s" version" j-text ;
: j-end ( -- )
  j-build  items# s" modules" j-n  accepted# s" accepted" j-n
  cli-not-proved @ s" notProved" j-n  cli-worst @ s" status" j-n  j-close ;

\ ---- The command.
: next-item ( -- item ) next# item ;
: next-settled ( -- )   \ its message is no longer needed
  next# ['] j-module ['] t-module reported
  next-item dup it-units slab-free  dup it-text held-go  it-done swap it-state !
  1 bd bd-next +! ;
: declared-next? ( -- flag ) next-item it-state @ it-declared = ;
\ (One that waits with all its imports there only waits for room.)
: hopeless-next? ( -- flag )
  next-item to-begin? if next# all-there? 0= else false then ;
: one-step ( -- )
  declared-next? if next# file-judged next-settled exit then
  hopeless-next? if next# not-tried next-settled exit then
  al al-copies copies-next file-heard ;
: all-built ( -- )
  0 bd bd-next !  begin files-begun  bd bd-next @ items# < while one-step repeat ;
: ?opened ( outcome -- )
  ok? 0= if s" the kernel's session could not be opened" exit-fault fail then ;
: looks-ready ( -- )
  1 utime drop bd bd-looks copies-init ?room
  limits bd bd-looks copies-limits!  ['] set-up bd bd-looks copies-setup! ;
: made-ready ( -- )
  regions-only-kept  true regions-keep  built-begin ?opened
  ['] copies-read ks-after!  limits al al-copies copies-limits!  looks-ready ;
: ?can-copy ( -- )
  copies? 0= if
    s" build: this system makes no copies of a process" exit-undecided fail then ;
: headers-ready ( -- )
  ['] set-up al al-copies copies-setup!  headers-heard  ?bodies-made
  a-folder folder there! ;
: build-lib ( -- )
  build-line  ?can-copy  dir-made  json-tools-made
  ['] seeds-loaded part-seeds during  search-path  headers-ready
  order-made made-ready all-built  ['] j-end ['] t-end reported ;
: build-hooks ( -- )
  true el el-build !  [: dir-only search-path! ;] is search-path
  [: ['] build-closed? io-closed!  ['] dir-answer io-answers! ;] is names-closed ;
: j-build-stopped ( -- )
  j-build  stop-text s" stopped" j-text  cli-worst @ s" status" j-n  j-close ;
: t-build-stopped ( -- ) ." error: " stop-text type cr ;
: build-stopped ( code -- )
  status-of-stop cli-code!  ['] j-build-stopped ['] t-build-stopped reported ;
lf-bridge set-current
: build-run ( -- n )
  s" LEANFORTH_SEEDS" getenv el el-seeds 2!  cli-start  build-hooks
  ['] build-lib catch ?dup if build-stopped then  cli-worst @ 100 + ;
bridge-close
base !
