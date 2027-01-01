\ bin/leanforth build LIB.. (--source S | --packages FILE) -o DIR [--limit N] ...
\ (docs/user/BUILD.md; ADR 0025, amendment of 2026-12-30; docs/design/OWN_BUILD.md, 3b-1):
\ module files of each LIB and of all that it imports, made from the sources below S
\ alone, in an order that respects the imports (lib/work-order.fs), and written to the
\ folder DIR: a new one, or one that a build made before, which this one goes on with
\ (build-lock.fs).
\
\ This process runs no code of any file. A first copy of it reads the headers and gives
\ back which modules there are, their imports and their texts. Then each file is run by a
\ copy, begun when all that it imports is accepted: it hands over how the file ended and
\ the bytes of its module file's parts, never a name on the disk. Here, one after another
\ in their order, the bytes are read, held against the header, and every constant is
\ checked (bridge/built.fs). Only then the parts are written and the module is there for
\ the others, from memory. Beside them stands a record of what they were made from
\ (build-record.fs). When one that is there fits, the module's code is not run again, and
\ its parts are read from the disk in the place of a message: they are judged like one.
\ Two more copies do what this process should not: the first reading of a module's bytes,
\ which could end the process, and the check of a file's examples, which are in no module.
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
require ./folder-closed.fs
require ./build-lock.fs
require ./build-record.fs
require ./packages.fs

bridge-open
lf-bridge-private set-current
begin-structure /mod
  /made +field mod-made        \ for bridge/built.fs
  field: mod-name              \ its dotted name, a String
  field: mod-done              \ true: accepted, written and given out
  field: mod-status            \ how its file's process ended,
  field: mod-why               \ in a few words, a String, or 0
  field: mod-examples          \ how many examples were judged: by a copy of this process,
                               \ or in the earlier run that it was taken from,
  field: mod-on-others         \ and how many rest on an axiom not one of Lean's three
  2 cells +field mod-units     \ what its file's process declared, in its message
  field: mod-mine              \ in a file's copy: true, the file rests on this one
  field: mod-taken             \ true: made by an earlier run, whose record fits
  /record +field mod-record    \ what is written beside its parts
end-structure
begin-structure /bd
  field: bd-asked              \ each LIB, an Array of Strings, or 0
  2 cells +field bd-source     \ S, or
  2 cells +field bd-packages   \ the file with the list of packages
  2 cells +field bd-dir        \ -o DIR
  field: bd-limit              \ --limit, or 0
  field: bd-final              \ --final: no record of an earlier run is believed
  field: bd-folder             \ DIR's real path, a String
  /memo +field bd-met         \ by module: 1 + its number (headers' copy: 1 begun, 2 done)
  /memo +field bd-there       \ below DIR: 1 + its module's number, by a file's path
  /memo +field bd-near         \ in a file's copy: the folders below DIR with its imports
  2 cells +field bd-rest       \ of a message being read
  field: bd-next               \ how many modules are settled: judged, or not tried
  /work-order +field bd-order  \ which is judged when
  /copies +field bd-looks      \ the copy that reads a module's bytes before this process
  /slab +field bd-units        \ in a file's copy: what it declares
  field: bd-changed            \ the files that were changed after this run wrote them, an
                               \ Array of Strings
  field: bd-constants          \ of the module judged last: how many safe constants,
  field: bd-unlisted           \ how many of them rest on an
                               \ axiom that is not one of Lean's three,
  field: bd-on-sorry           \ how many on Lean's sorryAx,
  field: bd-axioms             \ and which such axioms it declares, an Array of Strings
  /slab +field bd-mods         \ /mod each, beside elab-all.fs's items
end-structure
/bd context-record: bd
: mod ( k -- a-addr ) bd bd-mods slab-at ;
: mod-free ( mod -- )
  dup mod-name held-go dup mod-why held-go dup made-name held-go
  dup made-imports held-go dup made-files held-go  mod-record record-free ;
: bd-strings-go ( -- )
  bd bd-folder held-go
  bd bd-axioms held-go  bd bd-changed held-go  bd bd-asked held-go ;
: bd-maps-free ( -- )
  bd bd-met nmap-free  bd bd-there nmap-free  bd bd-near nmap-free ;
: bd-free ( -- )
  ['] mod-free bd bd-mods slab-free-each  bd-strings-go  bd bd-units slab-free
  bd bd-order work-free  bd bd-looks copies-free  bd-maps-free  bd /bd erase ;
' bd-free context-teardown

\ ---- The command line.
\ (That option, with a path behind it, which is put there.)
: place-option ( c-addr u name-addr name-u a-addr -- true | c-addr u false )
  >r option-is dup if value-arg r@ 2! then rdrop ;
: build-path ( c-addr u -- true | c-addr u false )
  s" --source" bd bd-source place-option if true exit then
  s" --packages" bd bd-packages place-option if true exit then
  seeds-option if true exit then  s" -o" bd bd-dir place-option ;
: run-kind ( c-addr u -- true | c-addr u false )
  s" --final" option-is if true bd bd-final ! true exit then
  s" --as-stage0" option-is if true runtime-stage0! true else false then ;
: strict-option ( c-addr u -- true | c-addr u false )
  s" --strict-axioms" option-is if true cli-strict-axioms! true else false then ;
: build-flag ( c-addr u -- true | c-addr u false )
  s" --json" option-is if true el el-json ! true exit then
  threaded-option if true exit then  run-kind if true exit then  strict-option ;
: build-number ( c-addr u -- true | c-addr u false )
  s" --limit" option-is if bd bd-limit true else all-number then
  if number-arg swap ! true else false then ;
: build-option ( c-addr u -- )
  2dup s" -D" string-prefix? if define-arg exit then
  build-path ?exit  build-flag ?exit  build-number ?exit  2drop usage ;
: library-arg ( c-addr u -- )
  2dup dotted-gap? if usage then  msg-new bd bd-asked held-more ;
: absent-arg? ( a-addr -- flag ) 2@ nip 0= ;
\ (The options of a list are in the list: -D would change those of every package.)
: one-source? ( -- flag ) bd bd-source absent-arg? bd bd-packages absent-arg? <> ;
: options-beside? ( -- flag ) bd bd-packages absent-arg? 0= el el-defines @ 0<> and ;
: sources-wrong? ( -- flag ) one-source? 0= options-beside? or ;
: ?line-whole ( -- )
  bd bd-asked @ 0=  sources-wrong? or  bd bd-dir absent-arg? or  if usage then ;
: build-line ( -- )
  begin next-arg dup while
    2dup minus? if build-option else library-arg then repeat 2drop
  ?line-whole  al al-jobs @ 0= if 1 al al-jobs ! then ;

\ ---- DIR: a new folder, or one that a build made (build-lock.fs); not in S, nor S in it,
\ nor LeanForth or its seeds.
: folder-fail ( c-addr u -- ) bd bd-dir cannot-use ;
: sources-known ( -- )
  bd bd-packages 2@ dup if packages-read
  else 2drop bd bd-source 2@ el el-defines @ package-alone then ;
: either-in? ( s s2 -- flag )   \ one of two folders lies in the other
  2dup string-text rot in-that? >r  swap string-text rot in-that? r> or ;
: dir-parent ( -- s )
  bd bd-dir 2@ folder-of real-folder 0= if
    drop s" -o: its folder does not exist, of '" folder-fail then ;
\ (S is not among them: that is the caller's question.)
: or-among ( s flag pack -- s flag' )   \ one of the two lies in the other
  pk-real @ >r over r> either-in? or ;
: ?no-sources ( s -- )
  false ['] or-among packages-each nip
  if s" -o: it would be among the sources, or hold them, '" folder-fail then ;
: holds-folder? ( s c-addr u -- s flag )
  dup 0= if 2drop false exit then
  real-folder 0= if dec false exit then  2dup string-text rot in-that?  swap dec ;
: ?no-toolchain ( s -- )
  own-folder holds-folder?  swap el el-seeds 2@ holds-folder? nip or
  if s" -o: it holds LeanForth itself or its seeds, '" folder-fail then ;
: or-inside ( s flag pack -- s flag' )
  pk-real @ >r over string-text r> in-that? or ;
: ?not-source ( -- )
  dir-parent false ['] or-inside packages-each swap dec
  if s" -o: it would be among the sources, '" folder-fail then ;
: dir-there? ( -- flag ) bd bd-dir 2@ file-status nip 0= ;
\ (One that another build has just made is as good as an old one: the lock decides.)
: dir-new ( -- )
  bd bd-dir 2@ folder-new 0= dir-there? or if exit then
  s" -o: cannot make the folder '" folder-fail ;
: ?dir-held ( -- )
  bd bd-folder @ lock-taken dup 0= if drop exit then
  s" -o: " msg-new -rot msg+ s" , '" msg+ string-text folder-fail ;
: dir-made ( -- )
  dir-there? 0= if ?not-source dir-new then
  bd bd-dir 2@ real-folder swap bd bd-folder held!
  bd bd-dir 2@ folder-held and 0= if s" -o: cannot use the folder '" folder-fail then
  bd bd-folder @ dup ?no-sources ?no-toolchain  ?dir-held ;

\ ---- What the names below DIR are to a file's code.
: path-key ( c-addr u -- name ) 0 box -rot name-dot ;
: path! ( n c-addr u memo -- ) >r path-key r> nmap-number! ;
: path@ ( c-addr u memo -- n | 0 ) >r path-key dup r> nmap-number swap dec ;
: folder ( -- c-addr u ) bd bd-folder @ string-text ;
: below-dir? ( c-addr u -- flag ) bd bd-folder @ in-that? ;
\ (A spelling with . or .. or // inside is not one that Lean makes of a module's name.)
: odd-spelling? ( c-addr u -- flag )
  2dup s" /." search nip nip -rot s" //" search nip nip or ;
: slash-ended? ( c-addr u -- flag ) dup if + 1- c@ [char] / = else nip then ;
: file-inside ( n -- n' ) dup answer-file = if drop answer-none then ;
\ Of what lies below DIR a file's code learns only what it rests on. Whether another
\ module is there already hangs on --jobs, and on what an earlier run left.
: import-file? ( c-addr u -- flag ) bd bd-there path@ dup if 1- mod mod-mine @ then ;
: imports-answer ( c-addr u -- n | 0 )
  2dup bd bd-near path@ if 2drop answer-folder exit then
  import-file? if answer-file else 0 then ;
: disk-answer ( c-addr u -- n ) in-shut? if answer-refused else answer-disk then ;
: none-answer ( c-addr u -- n )
  folder nip /string odd-spelling? if answer-refused else answer-none then ;
: dir-answer ( c-addr u -- n ) recursive
  2dup slash-ended? if 1- dir-answer file-inside exit then
  2dup below-dir? 0= if disk-answer exit then
  2dup imports-answer ?dup if nip nip else none-answer then ;
: folder-above ( c-addr u -- c-addr' u' flag )   \ whether it is DIR or below
  folder-of 1-  dup folder nip < 0= ;
\ (A folder on the way to a file, DIR too, that somebody made a link leads elsewhere.)
: folder-itself? ( c-addr u -- flag ) false name-mode stat-folder? ;
: own-folders? ( c-addr u -- flag )
  begin folder-above while
    2dup folder-itself? 0= if 2drop false exit then repeat 2drop true ;
: folders-near ( c-addr u -- )   \ those from DIR to that file
  begin folder-above while
    2dup bd bd-near path@ if 2drop exit then  2dup 1 -rot bd bd-near path! repeat 2drop ;
: file-there ( k s -- ) >r 1+ r> string-text bd bd-there path! ;
: dir-only ( -- list ) folder mk-string 0 box list-cons ;

\ ---- The headers: a copy reads them, from the first LIB on, a module after all that it
\ imports.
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
\ What --as-stage0 is for: the three libraries that a stage 0 of Lean's makers compiles.
\ (Lake is another; a build of it as they do it has not been tried.) Each module met is
\ asked, as one of those libraries could import another's.
texts-begin texts+ Init Std Lean
texts-end constant seed-roots
: stage0-built? ( c-addr u -- flag )
  [char] . before-char seed-roots text-entry 0<> ;
: ?as-stage0 ( name -- )
  runtime-stage0? 0= if drop exit then
  dup spelled stage0-built? if drop exit then
  s" --as-stage0 is for Init, Std and Lean alone, and not for " msg-new swap msg-name+
  exit-malformed status-fail ;
: source-of ( name -- s )
  dup spelled package-of pk-folder @ string-text s" .lean" below-named ;
: met-mark ( name -- n ) bd bd-met nmap-number ;
: mod-number ( name -- k | -1 ) bd bd-met nmap-number 1- ;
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
  dup ?no-circle  dup ?plain-module  dup ?as-stage0  1 over mark-met!
  dup header-read walk-over ; is walk
: walk-all ( -- )
  bytes-new  bd bd-asked @ [: string-text dotted walk ;] array-each ;
: headers-read ( k slab -- )
  nip {: slab :}  ['] walk-all catch ?dup if
    status-of-throw s" no " msg-new swap msg-u+ s\" \n" msg+ el el-why @ string-of msg+
  else s" ok " msg-new bd bd-next @ msg-u+ s\" \n" msg+ bytes$ msg+ then
  string-text slab slab-append ?room ;

\ ---- That message read, strictly.
: malformed-list ( -- )
  s" a process of this build did not say all that it had to" exit-fault fail ;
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
: import-got ( c-addr u -- c-addr' u' import )
  field-next dotted {: name :}  n-field name swap import-new ;
: imports-got ( c-addr u n -- imports )
  mk-empty-array {: imports :}
  0 ?do import-got imports swap array-push to imports loop  2drop imports ;
: parts-of-module ( c-addr u -- names )   \ those of a module, by its first one's name
  output! output-names counted  0 0 output! ;
: files-named ( mod -- )
  {: m :}  m made-name @ folder in-folder {: s :}
  s string-text parts-of-module m made-files !  s dec ;
: main-file ( mod -- c-addr u ) made-files @ 0 array-uget-borrowed string-text ;
: mod-new ( -- mod ) bd bd-mods slab-claim-zeroed ?room ;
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

\ ---- A file, in its copy. Its message: a line `status parts whybytes`, one with the
\ length of each part, why, the parts, and the text of bridge/units.fs. That one has the
\ files that it opened and, when it declared an example, which no module holds, all that
\ it declared. (What it made and dropped again no report names, as `elab`'s does not.)
: examples# ( -- n ) 0 [: ( n d cinfo -- n' ) nip info-name example? - ;] ks-each ;
: units-made-text ( -- )
  1 bd bd-units units-anew  examples# 0<> {: any? :}  any? if ?paired ?readable then
  el el-final @  any? if el el-env @ else 0 then  el el-public @
  bd bd-units units-write 0= if unwritten then ;
: file-ended ( -- flag )   \ whether Lean reported no error
  ['] code-ended io-exit!  elaborated ?undisturbed all-refused ?broken
  no-errors? dup 0= if exit-rejected cli-code! then ;
: file-run ( -- ) file-ended if units-made-text then ;
: ended-how ( xt -- )   \ xt ( -- ) runs it; el-short and cli-worst say it from here on
  catch ?dup
  if status-of-stop cli-code! ['] .stopped else ['] .own-short then
  printed-text msg-new el el-short held! ;
: parts-told# ( -- n ) cli-worst @ whole-status? if saves-held# else 0 then ;
: part-sent ( slab fname c-addr u -- slab ) 3 pick slab-append ?room drop ;
: message-head ( -- )
  bytes-new  cli-worst @ number.  parts-told# number.
  el el-short @ string-text nip number.  s\" \n" byte+
  parts-told# if [: number. 2drop ;] saves-held-each then  s\" \n" byte+
  el el-short @ string-text byte+ ;
: message-made ( slab -- )
  {: slab :}  message-head bytes$ slab slab-append ?room
  parts-told# 0= if exit then  slab ['] part-sent saves-held-each drop
  bd bd-units slab-data slab slab-append ?room ;
: mod-pack ( mod -- pack ) mod-name @ string-text package-of ;
: this-package ( pack -- )
  dup pk-options @ dup if counted then el el-defines held!
  pk-name @ ?dup if string-text package! then ;
: met-first? ( mod -- flag ) mod-mine dup @ 0= swap on ;
: mark-mine ( import -- ) recursive
  import-of mod-number dup 0< if drop exit then  mod
  dup met-first? 0= if drop exit then
  dup main-file folders-near  made-imports @ ['] mark-mine array-each ;
: imports-marked ( k -- )
  1 folder bd bd-near path!  mod made-imports @ ['] mark-mine array-each ;
: this-module ( k -- )   \ what the elaborator is to know of it
  dup imports-marked  dup this-item drop  mod dup mod-pack this-package
  dup mod-name @ string-text el el-name 2!  main-file output! ;
\ With a list, a file's code runs in its workspace. A name that it gives relatively is
\ noted as one of the workspace (build-record.fs), also when the file lies in a package.
: run-there ( -- )
  packages-space ?dup if string-text set-dir if
    s" cannot go to the workspace of the list of packages" exit-fault fail then then
  file-run ;
: noted-name ( name-addr name-u mark-addr mark-u -- s )
  msg-new -rot
  2dup s" /" string-prefix? packages-space 0= or 0= if rot s" @/" msg+ -rot then msg+ ;
\ Below /proc a name means another thing to each process, /proc/self/cwd to begin with,
\ and links lead there: /dev/stdin. What is said of it says nothing to a later run.
: in-proc? ( c-addr u -- flag ) s" /proc" same-file? ;
\ (A name of no bytes is no name to the system, and the workspace to a record.)
: says-nothing? ( c-addr u -- flag )
  dup 0= if 2drop true else ['] in-proc? way-any? then ;
: gone-answer ( name-addr name-u -- c-addr u ) 2drop s" gone" ;
: believed ( name-addr name-u xt -- name-addr name-u xt' )
  >r 2dup says-nothing? if rdrop ['] gone-answer else r> then ;
: noted-under ( xt name-addr name-u s -- )
  dup >r string-text file-noted? if rot execute noted-ended else drop then  r> dec ;
: noted-here ( name-addr name-u xt mark-addr mark-u -- )
  2>r believed  -rot 2dup 2r> noted-name noted-under ;
: opened-here ( name-addr name-u -- ) ['] hashed-file s" " noted-here ;
\ (The Strings stay until the process ends, one for each name.)
: answer$ ( name-addr name-u -- c-addr u ) true name-answer string-text ;
: itself$ ( name-addr name-u -- c-addr u ) false name-answer string-text ;
\ What the code of a file asks about: nothing below DIR, where its imports alone answer.
\ An act that changes the disk is never believed later, but done again.
: ask-mark ( how -- c-addr u )
  dup asks-act = if drop s" ?*" else if s" ?=" else s" ?!" then then ;
: how-answered ( name-addr name-u how -- xt )
  >r  io-answer 0<>  r@ asks-act = or if rdrop ['] gone-answer exit then
  r> if ['] answer$ else ['] itself$ then ;
: asked-here ( name-addr name-u how -- )
  >r  2dup below-dir? if rdrop 2drop exit then
  2dup r@ how-answered  r> ask-mark noted-here ;
\ (What came of the files before is no business of this one.)
: own-tally ( -- ) cli-worst off  0 cli-not-proved ! ;
: files-noted ( -- ) ['] opened-here bytes-wanted!  ['] asked-here io-asks! ;
: none-noted ( -- ) 0 bytes-wanted!  0 io-asks! ;
: file-copy ( k slab -- )
  own-tally  library-left  files-noted  regions-only-kept
  swap this-module  ['] run-there ended-how  none-noted
  own-saves? if own-saves-told cli-code! el el-short held! then
  message-made  io-flush-all ;

\ ---- The message of a file's copy, kept until the module's turn.
: mod-lost ( s status mod -- ) tuck mod-status ! mod-why held! ;
: lengths-got ( mod n -- )
  {: m n :}  line-next n 0 ?do n-field 0 swap m made-bytes i 2* cells + 2! loop 2drop ;
: parts-got ( mod n -- )
  {: m n :}  n 0 ?do m made-bytes i 2* cells + dup @ bytes-taken rot 2! loop ;
: bounded ( n limit -- n ) over u< if malformed-list then ;
\ (With parts there is a line at least: units.fs ends its text with one.)
: ?units-whole ( mod -- )
  dup mod-units 2@ rot made-parts @ if lines-whole? else nip 0= then
  0= if malformed-list then ;
: file-got ( c-addr u mod -- )
  {: m :}  rest!  line-next n-field exit-not-leans bounded m mod-status !
  n-field most-parts bounded >r  n-field nip nip
  m r@ lengths-got  bytes-taken msg-new m mod-why held!  m r@ parts-got  r> m made-parts !
  bd bd-rest 2@ m mod-units 2!  m ?units-whole ;
: message-kept ( c-addr u item -- c-addr' u' )   \ (the parts stay in it)
  it-units {: s :}  1 s slab-open ?room  s slab-append ?room  s slab-data ;
: ?got ( c-addr u k -- )
  {: k :}  k item message-kept  k mod ['] file-got catches? if
    2drop drop  el el-why held-go
    s" the process of this file did not send its whole message" msg-new
    exit-fault k mod mod-lost then ;
: file-heard ( copy -- )
  dup copy-item {: copy k :}  copy k item measured  copy copy-printed k item printed-kept
  copy copy-message if k ?got else copy loss k mod mod-lost then
  it-declared k item it-state !  copy copy-done ;

\ ---- The order in which the modules are judged and told, made from the sources before
\ any is begun: that in which so many copies would end if a file took time by its length,
\ the longest chain of files first (ADR 0025, W5b). It is the same for every --jobs.
4 constant order-copies
: ?ordered ( outcome -- )
  dup outcome-invalid = if s" the modules are in no order" exit-fault fail then ?room ;
: import-waited ( k import -- k )
  import-of mod-number dup 0< if drop else over bd bd-order work-needs ?ordered then ;
: mod-reckoned ( k -- )
  dup item it-text @ string-text nip  over bd bd-order work-cost!
  dup mod made-imports @ ['] import-waited array-each drop ;
: order-made ( -- )
  items# order-copies bd bd-order work-begin ?room
  items# 0 ?do i mod-reckoned loop  bd bd-order work-ordered ?room ;
: turn ( n -- k ) bd bd-order work-turn ;
: next# ( -- k ) bd bd-next @ turn ;

\ ---- What an earlier run left (ADR 0025, W9): its records are read before any file's
\ code runs; a module's parts when all that it imports is accepted. They come in the place
\ of the message of its file's process, and go through every check that such a message
\ does.
: record-file ( mod -- s ) made-name @ folder s" .json" below-named ;
: older-record ( mod -- )   \ the text of the record that is there, if it fits so far
  {: m :}  m record-file {: s :}  s string-text file-slurped if
    2dup m mod-record record-found  drop free drop then  s dec ;
: sources-placed ( pack r -- ) >r dup pk-folder @ swap pk-real @ r> record-sources ;
: package-placed ( pack r -- ) >r dup pk-options @ swap pk-name @ r> record-package ;
: record-placed ( mod -- )
  dup mod-pack swap mod-record  2dup sources-placed  tuck package-placed
  packages-space swap record-space ;
: record-starts ( k mod -- )
  >r  r@ mod-name @  swap item it-text @  r@ made-imports @  r> mod-record record-begun ;
: record-got ( k -- )
  dup mod tuck record-starts  dup record-placed
  bd bd-final @ if drop else older-record then ;
: records-got ( -- ) items# 0 ?do i record-got loop ;
: import-key ( keys import -- keys )
  import-of mod-number mod mod-record record-key counted array-push ;
: imports-keyed ( mod -- )
  dup mk-empty-array swap made-imports @ ['] import-key array-each
  swap mod-record record-keys ;
\ (Behind a link lies a file that is not this folder's own.)
: own-file? ( c-addr u -- flag )
  2dup own-folders? -rot false name-mode stat-plain? and ;
: own-slurped ( c-addr u -- c-addr' u' true | false )
  2dup own-file? if file-slurped else 2drop false then ;
: part-fetched? ( slab mod k -- flag )
  {: s m k :}  m made-files @ k array-uget-borrowed string-text own-slurped
  0= if false exit then  {: a u :}
  a u k m mod-record record-part?
  dup if a u s slab-append ?room then  a free drop ;
: parts-fetched? ( slab mod -- flag )
  {: s m :}  1 s units-anew
  m mod-record rc-lengths @ array-size dup m made-parts !
  0 ?do s m i part-fetched? 0= if false unloop exit then loop true ;
: parts-placed-at ( c-addr mod -- )
  {: m :}  m made-parts @ 0 ?do
    m mod-record rc-lengths @ i array-uget-borrowed unbox
    2dup i 2* cells m made-bytes + 2!  + loop drop ;
: taken-now ( k -- )
  dup item swap mod {: it m :}  it it-units slab-data drop m parts-placed-at
  m mod-record rc-status @ m mod-status !  m mod-record rc-examples @ m mod-examples !
  m mod-record rc-on-others @ m mod-on-others !
  true m mod-taken !  it-declared it it-state ! ;
: taken-over? ( k -- flag )
  dup mod {: k m :}  m mod-record record-fits? 0= if false exit then
  k item it-units m parts-fetched?
  dup if k taken-now else k item it-units slab-free then ;

\ ---- Which file is begun: the first in that order whose imports are all there. No more
\ of them wait to be judged than twice the copies that run at once. (The next to be judged
\ is the first of all, so it never waits for room that later ones have.)
: import-there? ( import -- flag )
  import-of mod-number dup 0< if drop false else mod mod-done @ then ;
: all-there? ( k -- flag ) mod made-imports @ [: import-there? 0= ;] array-first 0= ;
: ready? ( x n -- x flag ) turn dup item to-begin? if all-there? else drop false then ;
: ready-first ( -- k | -1 ) 0 items# ['] ready? find-index if turn else -1 then ;
: mod-begun ( k -- ) dup ['] file-copy copy-made  it-runs swap item it-state ! ;
: module-begun ( k -- )
  dup item begun  dup mod imports-keyed  dup taken-over? if drop else mod-begun then ;
: files-begun ( -- )
  begin copy-room? begin-more? and if ready-first else -1 then dup 0< 0= while
    module-begun repeat drop ;

\ ---- What the module judged last has: how many constants, and which axioms.
: axiom+ ( name -- ) spelled msg-new bd bd-axioms held+ ;
: sorry-slot? ( d -- flag ) slot-lean-name dup s" sorryAx" name-is? swap dec ;
: on-sorry? ( d -- flag )
  false swap [: ( f d' -- f' ) sorry-slot? or ;] axioms-each ;
: axiom-rest ( name d -- )
  dup lf-env-unlisted? 0= if 2drop exit then
  1 bd bd-unlisted +!  dup on-sorry? 1 and bd bd-on-sorry +!
  lf-axd-axiom? if axiom+ else drop then ;
: one-counted ( n name d -- n+1 ) axiom-rest 1+ ;
: constants-counted ( -- )   \ of the module judged last; and its axioms
  0 bd bd-unlisted !  0 bd bd-on-sorry !  mk-empty-array bd bd-axioms held!
  lf-env-view ok? 0= if axioms-unread throw then
  0 ['] one-counted built-each bd bd-constants !  lf-env-clear ;
\ ---- A module judged, written and given out; or refused, and nothing of it left.
: mod-refused ( s status k -- )
  {: s st k :}  s k mod mod-why held!  st k item it-status !  st cli-code! ;
: parts-written ( mod -- )
  {: m :}  m made-parts @ output-expect  m made-parts @ 0 ?do
    m made-files @ i array-uget-borrowed  i 2* cells m made-bytes + 2@ output-part loop ;
: elsewhere ( -- s code )
  s" one of its folders is not a folder of this build any more" msg-new exit-malformed ;
: no-folder ( ior -- s code )
  s" cannot make its folder: " msg-new swap errno+ exit-malformed ;
\ DIR is still the folder that this build made: by the name that was given, and by the
\ real path under which the files are written.
: ?dir-stands ( -- )
  shut-stands? folder folder-same? and if exit then
  s" the folder given by -o was moved, or another is in its place" exit-malformed fail ;
: ?lock-held ( -- )
  lock-held? 0= if
    s" the file .lock of its folder was replaced: another build may be at work there"
    exit-malformed fail then ;
: ?place-held ( -- ) ?dir-stands ?lock-held ;
: parts-put ( mod -- 0 | s code )
  dup main-file {: m a u :}  a u output!
  a u folders-made ?dup if no-folder exit then  a u own-folders? 0= if elsewhere exit then
  m ['] parts-written or-dropped
  a u own-folders? if output-place else output-drop elsewhere then ;
\ The record: gone before its parts are replaced, and written after them. When it cannot
\ be written they go too: without it no later run would know them.
: record-gone ( mod -- 0 | s code )
  record-file {: s :}
  s string-text file-status nip if 0 else s string-text delete-file then  s dec
  dup if s" cannot delete the record of an earlier run: " msg-new
    swap errno+ exit-malformed then ;
: parts-deleted ( mod -- )
  made-files @ [: string-text delete-file drop ;] array-each ;
: j-what-it-has ( -- )
  bd bd-constants @ s" constants" j-n  built-relaxed# s" relaxed" j-n
  built-seconds# s" secondProofs" j-n  bd bd-unlisted @ s" onOtherAxioms" j-n
  bd bd-on-sorry @ s" onSorry" j-n
  bd bd-axioms @ s" axioms" j-strings ;
: unwritable ( ior -- s code )
  s" cannot write its record: " msg-new over errno+  swap ior-errno failure-code ;
: record-put ( mod -- 0 | s code )
  {: m | pt[ /partial ] :}  pt[ partial-init  m record-file {: s :}
  ['] j-what-it-has m mod-record record-whole
  s string-text  pt[ partial-filled  ?dup 0= if pt[ partial-place then  s dec
  dup if m parts-deleted unwritable then ;
\ (LeanForth's own files could not all be read, or changed: then no record can say what
\ made the module.)
: record-due ( mod -- 0 | s code ) keeping? if record-put else drop 0 then ;
: mod-written ( mod -- 0 | s code )
  {: m :}  ?place-held  m record-gone ?dup if exit then
  m parts-put ?dup if exit then  ?place-held  m record-due ;
: given-out ( k -- )
  dup mod  dup made-parts @ 0 ?do
    2dup made-files @ i array-uget-borrowed file-there loop
  true swap mod-done !  drop ;
: ?given ( -- )
  built-given 0= if
    s" a module file was read before it was accepted" exit-fault fail then ;
\ (What an earlier run left is there already.)
: ?mod-written ( mod -- 0 | s code ) dup mod-taken @ if drop 0 else mod-written then ;
: placed-or-back ( k -- )
  {: k :}  constants-counted
  k mod ?mod-written dup if built-back k mod-refused exit then drop
  ?given k given-out ;
: ?session-lost ( k -- )
  built-broken? 0= if drop exit then
  s" the kernel's session stopped: no module can be judged any more; it was judging "
  msg-new swap mod made-name @ msg-name+ exit-fault status-fail ;
\ A copy goes through the bytes first (ADR 0025, W2). When it does not come to its end,
\ this process never looks at them. It decides nothing else.
: looked-at ( k slab -- ) swap mod built-looked  s" ok" rot slab-append ?room ;
: look-lost ( copy -- s status )
  loss {: s st :}  s" in a first reading of its module file: " msg-new
  s string-text msg+ s dec  st ;
: first-look ( k -- 0 | s status )
  ['] looked-at bd bd-looks one-of-copies  bd bd-looks copies-next {: copy :}
  copy copy-message if 2drop 0 else copy look-lost then  copy copy-done ;
: ?looked ( k -- flag )   \ true: refused
  dup first-look dup if rot mod-refused true else nip then ;
\ What the module does not hold, examples above all, is checked by another copy, as `elab`
\ checks a file's declarations in a second process, over the modules accepted so far (W6).
\ Its message: a line `status examples others`, others those of them that rest on an
\ axiom that is not one of Lean's three, and its report in a few words.
\ (A module that imports nothing is checked from nothing: the session has it already.)
: ?library-left ( k -- ) mod made-imports @ array-size 0= if library-left then ;
\ (What rests on another axiom is no reason here, whatever the options: the report asks
\ that, of a module taken over as of a new one.)
: beside-checked ( k -- )
  own-tally  false cli-strict-axioms!  regions-only-kept
  dup this-item drop  dup ?library-left
  mod dup mod-name @ string-text el el-name 2!
  mod-units 2@ ['] item-reported printed-text 2drop ;
\ (One that passed Lean's relaxed check only proves nothing by any axiom.)
: on-other? ( d cinfo -- flag )
  info-name example? 0= over lf-env-relaxed or if drop false else proved? 0= then ;
: on-others# ( -- n ) 0 [: ( n d cinfo -- n' ) on-other? - ;] ks-each ;
: example-counts ( -- examples others ) kss-open? if examples# on-others# else 0 0 then ;
: examples-checked ( k slab -- )
  {: k slab :}  k beside-checked  bytes-new
  cli-worst @ number.  example-counts swap number. number.  s\" \n" byte+
  ['] .in-short printed-text byte+  bytes$ slab slab-append ?room ;
: verdict-noted ( c-addr u k -- status )
  mod {: m :}  rest!  line-next n-field -rot  n-field m mod-examples !
  n-field m mod-on-others !  2drop ;
: verdict-got ( c-addr u k -- 0 | s status )
  verdict-noted {: st :}  st whole-status? if 0 exit then
  s" what its file declared beside it, such as an example: " msg-new
  bd bd-rest 2@ msg+ st ;
: verdict-asked ( k -- 0 | s status )
  {: k :}  k ['] examples-checked bd bd-looks one-of-copies
  bd bd-looks copies-next {: copy :}
  copy copy-message if k verdict-got else copy loss then  copy copy-done ;
: any-units? ( mod -- flag ) mod-units 2@ s\" \nu " search nip nip ;
: ?examples ( k -- flag )   \ true: refused
  dup mod any-units? 0= if drop false exit then
  dup verdict-asked dup if rot mod-refused true else nip then ;
: parts-summed ( mod -- sums lengths )
  {: m :}  mk-empty-array mk-empty-array
  m made-parts @ 0 ?do  i 2* cells m made-bytes + 2@ {: a u :}
    u box array-push  swap a u sum-of-text array-push  swap loop ;
: ?summed ( mod -- )   \ the sums of its parts, for its record and its importers'
  {: m :}  m mod-taken @ if exit then  m parts-summed m mod-record record-parts
  m mod-status @ m mod-examples @ m mod-on-others @ m mod-record record-ended
  m mod-units 2@ m mod-record record-opened ;
: refused-why ( k -- s )
  built-why counted  swap mod mod-taken @ if
    s" ; its parts are of an earlier run; --final makes it again" msg+ then ;
: judged-one ( k -- )
  {: k :}  k ?looked if exit then  k ?examples if exit then
  k mod dup ?summed built-judged dup ok? if drop k placed-or-back exit then
  outcome>code k refused-why swap k mod-refused  k ?session-lost ;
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
: not-proved+ ( k -- )   \ among its constants, or its examples
  mod mod-on-others @ if cli-not-proved-code then
  bd bd-unlisted @ ?dup if cli-not-proved +!  cli-not-proved-code then ;
: done? ( k -- flag ) mod mod-done @ ;
: mod-why$ ( k -- c-addr u ) mod mod-why @ string-of ;
: mod-name$ ( k -- c-addr u ) mod mod-name @ string-text ;
: .listed ( s -- ) string-text s" " .before .text ;
: .axiom-names ( -- ) 0 el el-listed !  bd bd-axioms @ ['] .listed array-each ;
: .rests-on ( -- )
  bd bd-unlisted @ ?dup 0= if exit then
  ."   resting on an axiom that is not one of Lean's three: " .decimal
  bd bd-on-sorry @ ?dup if ."  (on sorryAx: " .decimal ." )" then
  bd bd-axioms @ array-size if ." ; such axioms declared here: " .axiom-names then cr ;
: .on-others# ( n -- )
  ?dup if ."  (on an axiom that is not one of Lean's three: " .decimal ." )" then ;
: .other-counts ( k -- )
  built-relaxed# ?dup if ." ; passed Lean's relaxed check: " .decimal then
  built-seconds# ?dup if ." ; second proofs: " .decimal then
  mod dup mod-examples @ ?dup if ." ; examples: " .decimal then
  mod-on-others @ .on-others# ;
: .taken ( k -- ) mod mod-taken @ if ." ; its parts are of an earlier run" then ;
: t-built ( k -- )
  dup not-proved+  dup mod-name$ .text ." : " accepted-text type
  ." : " bd bd-constants @ .decimal ."  constants"
  dup .other-counts .taken cr .rests-on ;
: older-there? ( k -- flag )   \ files of an earlier run, which this one did not take over
  mod main-file file-status nip 0= ;
\ What a file printed stands behind a mark with which no line of the report begins, so
\ that it cannot pass for one: a byte that could move the cursor is shown as ?.
: .printed ( c-addr u -- ) [: ." | " type-plain cr ;] lines-each ;
: t-not-accepted ( k -- )
  dup mod-name$ .text ." : not accepted (status " dup item it-status @ .decimal
  ." ): " dup mod-why$ .text
  older-there? if ."  (its files of an earlier run are still there)" then cr ;
: t-module ( k -- )
  dup item it-printed @ string-of .printed
  dup done? if t-built else t-not-accepted then ;
: j-built ( k -- )
  dup not-proved+  j-what-it-has  mod dup mod-examples @ s" examples" j-n
  dup mod-on-others @ s" examplesOnOtherAxioms" j-n
  dup made-parts @ s" parts" j-n  mod-taken @ s" taken" j-flag ;
: j-spent ( item -- )
  dup it-spent @ 1000 / s" cpuMs" j-n  it-own @ 20 rshift s" ownMB" j-n ;
: j-not-accepted ( k -- )
  dup mod-why$ s" reason" j-text  older-there? s" olderThere" j-flag ;
: j-ran ( item -- )
  dup it-status @ s" status" j-n  dup j-spent
  it-printed @ string-of s" printed" j-text ;
: j-module ( k -- )
  j-open  dup mod-name$ s" module" j-text  seeds-word s" seeds" j-text  j-stage0
  dup item j-ran  dup done? if j-built else j-not-accepted then  j-close ;
: accepted# ( -- n ) 0 items# 0 ?do i done? - loop ;
: taken# ( -- n ) 0 items# 0 ?do i done? i mod mod-taken @ and 0<> - loop ;
: unrecorded ( -- c-addr u )   \ why no records are written, or an empty text
  keeping? if s" " else unwritten-why then ;
: .unrecorded ( -- )
  unrecorded dup if ." no records are written, so no later run can go on from this one: "
    type cr else 2drop then ;
: .where-from ( -- )
  taken# ?dup 0= if exit then  ." elaborated in this run: " accepted# over - .decimal
  ." ; taken from an earlier run: " .decimal
  ." . Of these every constant was checked again;"
  ."  their examples and messages are that run's" cr ;
: .changed ( s -- )
  ." changed or gone since this run accepted it: " string-text .text cr ;
\ The first LIB that --limit left out; each comes after all that it imports.
: left-one ( s -- s | 0 ) dup string-text dotted dup met-mark swap dec if drop 0 then ;
: left-out ( -- s | 0 ) bd bd-asked @ ['] left-one array-first ;
: worded ( s v -- s' ) >r s"  " msg+  r> string-text msg+ ;
: asked$ ( -- s )   \ (a module's name has no blank)
  s" " msg-new  bd bd-asked @ ['] worded array-each ;
: asked-for ( xt -- )   \ xt ( c-addr u -- ) on these names, with a blank between
  asked$ dup >r  string-text 1 /string rot execute  r> dec ;
: .option ( s -- ) ."  -D " string-text .text ;
\ What the files' code read besides the sources (ProofWidgets' ready-made JavaScript):
\ used as it is; nobody made or checked it here. Each once, of the modules accepted.
: beside+ ( array s -- array' )
  over [: over string-eq ;] array-first if dec else array-push then ;
: mod-besides ( array mod -- array' )
  dup mod-done @ if ['] beside+ swap mod-record opened-each else drop then ;
: besides ( -- array ) mk-empty-array ['] mod-besides bd bd-mods slab-each ;
: .besides ( -- )
  besides dup array-size if
    ." read besides the sources, used as they are, not made here:" cr
    dup [: ."   " string-text .text cr ;] array-each then dec ;
: j-besides ( -- ) besides dup s" readBesides" j-strings dec ;
: .with-options ( options|0 -- ) ?dup if ." , with" ['] .option array-each then cr ;
: of-pack? ( pack k -- pack flag ) mod mod-pack over = ;
: pack-used? ( pack -- flag ) items# ['] of-pack? any? nip ;
: if-used ( pack xt -- ) over pack-used? if execute else 2drop then ;
: .pack-name ( pack -- )
  pk-name @ ?dup if ." , package " string-text .text then ;
: .package ( pack -- )
  ."  " dup pk-roots @ [: ."  " string-text .text ;] array-each
  dup .pack-name  ." : " dup pk-folder @ string-text .text  pk-options @ .with-options ;
: .packages ( -- )
  packages-sum ?dup 0= if exit then
  ." packages: the list with the SHA-256 " string-text type
  ." , workspace " packages-space string-text .text cr
  [: ['] .package if-used ;] packages-each ;
: .what ( -- )
  ." asked for: " ['] .text asked-for  el el-defines @ .with-options  .packages  .besides
  left-out ?dup if
    ." stopped by --limit: " string-text .text ."  itself was not built" cr then ;
: .on-others ( -- )
  cli-not-proved @ ?dup if ." constants resting on another axiom: " .decimal cr then ;
: .modules# ( -- )
  ." modules: " items# .decimal ." ; " accepted-text type
  ."  and written: " accepted# .decimal
  ." ; not accepted: " items# accepted# - .decimal cr ;
: t-end ( -- )
  bd bd-changed @ ['] .changed array-each  .unrecorded  .what  .on-others
  .modules#  .where-from  cli-not-proved-noted .way-line ;
: j-build ( -- )
  j-open  s" leanforth-build" s" format" j-text  s" 0.1" s" version" j-text
  seeds-word s" seeds" j-text  j-stage0 ;
: j-pack-name ( pack -- )
  pk-name @ ?dup if string-text s" name" j-text then ;
: j-package ( pack -- )
  jw jw-open-object  dup pk-roots @ s" roots" j-strings
  dup j-pack-name  dup pk-folder @ string-text s" folder" j-text
  pk-options @ s" options" j-strings  jw jw-close-object ;
: j-list ( s -- )   \ s: the list's SHA-256
  string-text s" packagesList" j-text  packages-space string-text s" workspace" j-text ;
: j-packages ( -- )
  packages-sum ?dup 0= if exit then  j-list
  s" packages" jw jw-key jw jw-open-array
  [: ['] j-package if-used ;] packages-each  jw jw-close-array ;
: j-ending ( -- )
  left-out dup s" stoppedByLimit" j-flag
  ?dup if string-text s" stoppedBefore" j-text then  bd bd-changed @ s" changed" j-strings
  unrecorded dup if s" noRecords" j-text else 2drop then ;
\ (With own seeds under a name of its own, as in a file's report: elab.fs's j-taken#.)
: j-modules# ( -- )
  items# s" modules" j-n  accepted# seeds-strange? if
    0 s" accepted" j-n  s" acceptedWithSeeds" else s" accepted" then j-n
  taken# s" taken" j-n ;
: j-end ( -- )
  j-build  [: s" library" j-text ;] asked-for  el el-defines @ s" options" j-strings
  j-packages  j-besides  j-ending  j-modules#
  cli-not-proved @ s" notProved" j-n  cli-worst @ s" status" j-n  j-close ;

\ ---- At the end the parts are read again (W8). A file that is not what this run accepted
\ is named, and the status says it.
: part-same? ( mod k -- flag )
  {: m k :}  m made-files @ k array-uget-borrowed string-text file-slurped
  0= if false exit then  over >r  k m mod-record record-part?  r> free drop ;
: part-compared ( mod k -- )
  2dup part-same? if 2drop exit then
  swap made-files @ swap array-uget-borrowed counted bd bd-changed held+
  exit-malformed cli-code! ;
: mod-asked ( mod -- )
  dup mod-done @ if dup made-parts @ 0 ?do dup i part-compared loop then drop ;
: disk-asked ( -- )
  ?place-held  mk-empty-array bd bd-changed held!  ['] mod-asked bd bd-mods slab-each ;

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
: set-up-apart ( -- ) set-up lock-shut ;   \ (a copy does not have the lock)
: looks-ready ( -- )
  1 utime drop bd bd-looks copies-init ?room
  limits bd bd-looks copies-limits!  ['] set-up-apart bd bd-looks copies-setup! ;
: made-ready ( -- )
  regions-only-kept  true regions-keep  built-begin ?opened
  ['] copies-read ks-after!  limits al al-copies copies-limits!  looks-ready ;
: ?can-copy ( -- )
  copies? 0= if
    s" this system makes no copies of a process" exit-undecided fail then ;
: headers-ready ( -- )
  ['] set-up-apart al al-copies copies-setup!  headers-heard  ?bodies-made ;
\ A module file does not say which seeds made it: with seeds that nobody named none is
\ written, so no file is run at all (ADR 0040).
: unnamed-refused ( c-addr u -- )   \ what is not made
  s" the seeds are not those that this LeanForth was made for: " msg-new -rot msg+
  s"  with them (--own-seeds DIR says that they are your own)" msg+
  exit-malformed status-fail ;
: ?seeds-named ( c-addr u -- )
  ?seeds-compared  seeds-unnamed? if unnamed-refused else 2drop then ;
: seeds-asked ( c-addr u xt -- )   \ xt ( -- ) says which they are, in the report as text
  >r ?seeds-named  r> json? if drop else execute then ;
: .as-stage0 ( -- )
  runtime-stage0? 0= if exit then
  ." AS STAGE 0 (--as-stage0): Lean's code is told that it is the older Lean that "
  ." compiles a release: it takes any constant for the name of a syntax" cr ;
: .what-runs ( -- ) .seeds-said .as-stage0 ;
: ?build-seeds ( -- ) s" no module file is made" ['] .what-runs seeds-asked ;
: run-ready ( -- )
  build-line  ?can-copy  run-numbered al al-run @ output-run!  json-tools-made ;
\ (Before the first module as well as at the end: a library can take hours.)
: ?unrecorded-told ( -- ) json? 0= if .unrecorded then ;
: build-lib ( -- )
  run-ready  keeping-begun  ['] seeds-loaded part-seeds during  ?build-seeds
  keeping-ready  sources-known  dir-made  search-path
  headers-ready  records-got  order-made
  ?unrecorded-told  made-ready all-built  disk-asked  ['] j-end ['] t-end reported ;
: build-shut ( -- ) names-shut  ['] dir-answer io-answers! ;
: build-ways ( -- )
  true el el-build !  ['] dir-only el el-paths !  ['] build-shut el el-closer ! ;
: j-build-stopped ( -- )
  j-build  stop-text s" stopped" j-text  cli-worst @ s" status" j-n  j-close ;
: t-build-stopped ( -- ) ." error: " stop-text type cr ;
: build-cut ( -- status )
  s" interrupted" msg-new why!  exit-undecided ;
\ (Files written before the end came are not read again, as disk-asked does.)
: ?unasked ( -- )
  bd bd-next @ 0= if exit then
  stop-text msg-new
  s" ; the modules reported as accepted were written, and not compared again" msg+ why! ;
: run-stopped ( code -- )
  dup user-interrupt = if drop build-cut else status-of-stop then cli-code! ;
: build-stopped ( code -- )
  run-stopped  ?unasked
  ['] j-build-stopped ['] t-build-stopped reported ;
lf-bridge set-current
: build-run ( -- n )
  s" LEANFORTH_SEEDS" getenv el el-seeds 2!  cli-start  build-ways
  ['] build-lib catch ?dup if build-stopped then  cli-worst @ 100 + ;
bridge-close
base !
