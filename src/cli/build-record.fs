\ What a build writes beside each module's parts, NAME.json, and believes of an earlier
\ one (ADR 0025, W9): from what the module was made, and which bytes came of it. It is
\ believed for one thing: that Lean's code need not run again, when all that went in is
\ the same and the parts have the sums that it names. Every constant of such a module is
\ checked as if it were new; so nothing that a record says can make a wrong module
\ accepted.
\
\ What went in is the beginning of the text, always written alike: LeanForth itself with
\ its seeds and Gforth (kept-run.fs's number), the module's name, the sum of its source,
\ the options, and for each import its marks and its key. A record fits when it begins
\ with the very bytes that this run would write; no part of that is read otherwise. The
\ key of a module is a sum over its parts' sums and its imports' keys, so it changes with
\ anything below it. The files that the file's process says it opened besides
\ (include_str) stand in the rest, with the sums that it took as it opened them. A name
\ below the folder of the sources stands as its place there, ./ first, and is asked below
\ the folder of the run that reads the record. One that the code gave relatively, in the
\ workspace of a list of packages, stands with @/ first, and is asked in the workspace of
\ that run, wherever the file lies. A name that the code only asked about, whether it is
\ there and what, stands with the answer and is asked again.
\ Without a list the file of a relative name hangs on where
\ the build was started: such a name, and a file
\ changed since it was opened have no sum: such a module is made again.
\
\ Words (lf-bridge-private, for cli/build.fs), on a /record, zero at first:
\   record-begun ( name source imports r -- )  begun: the module's name and its text,
\       Strings, and its Array of Imports, all borrowed until record-free
\   record-sources ( s real r -- )  then: the folder of the sources, as it was given and
\       by its real path, Strings, borrowed as well
\   record-package ( options|0 name|0 r -- )  record-space ( space|0 r -- )  then: its
\       options, its package's name, and the folder in which its code runs, borrowed too
\   record-found ( c-addr u r -- )  the text of the record that is there: kept
\       if it is of the same LeanForth, source and options, else let go
\   record-keys ( keys r -- )  the imports' keys, an Array of Strings (taken)
\   record-fits? ( r -- flag )  then: the text found is of the same imports too, and says
\       the rest whole: rc-status, rc-examples, rc-sums, rc-lengths; and the files that it
\       names as opened have their sums still. (Once: the text is used up)
\   record-alone? ( c-addr u r -- flag )  or, for a reader of a folder, begun with a name
\       alone (rc-name): the text is a whole record of that module, by any LeanForth and
\       from any source; nothing that it names is asked. rc-own-seeds then says whether
\       it was made with seeds that LeanForth does not know, rc-stage0 whether as by a
\       stage 0
\   record-part? ( c-addr u k r -- flag )  these bytes are its k-th part's
\   record-sum? ( c-addr u k r -- flag )  this is its k-th part's sum
\   record-parts ( sums lengths r -- )  or: the parts made in this run (taken)
\   record-opened ( c-addr u r -- )  and the files opened and the names asked about, from
\       lines as units.fs has them
\   name-answer ( c-addr u follow? -- s )  what is there under a name, a new String
\   opened-each ( i*x xt r -- j*x )  xt ( s -- ) on where each other file lies that the
\       file's process opened, a String that xt takes
\   opened-summed ( name-addr name-u -- )  makes these lines, in the file's process
\   record-ended ( status examples others r -- )  and how its process ended; so many of
\       its examples rest on an axiom that is not one of Lean's three
\   record-key ( r -- s )  its key, borrowed, when it has the sums and the imports' keys
\   record-whole ( xt r -- c-addr u )  the whole text, in the bytes' buffer; xt ( -- )
\       writes the report's own members
\   sum-of-text ( c-addr u -- s )  the SHA-256 of a text in hexadecimal digits, a new
\       String
\   sum-of-file ( c-addr u -- s | 0 )  a file's; 0: there is no plain file that can be
\       read
\   record-free ( r -- )
\ Example (cli/build.fs):  rec record-fits? if ... then
\ State: the caller's records. It uses elab-all.fs's buffer of bytes and its JSON reader,
\ and elab.fs's writer.

base @ decimal
require ../lib/json.fs
require ../lib/json-write.fs
require ../lib/process.fs
require ./rested-on.fs
require ./kept-run.fs
require ./elab-all.fs

bridge-open
lf-bridge-private set-current
begin-structure /record
  field: rc-name            \ the module's, a String, borrowed,
  field: rc-imports         \ and its Array of Imports, borrowed
  field: rc-folder          \ of the sources, as it was given, and
  field: rc-real            \ its real path, borrowed
  field: rc-options         \ what `-D` says for it, an Array of Strings, or 0,
  field: rc-package         \ what Lake calls its package, a String, or 0, and
  field: rc-space           \ the folder in which its code runs, or 0; all borrowed
  field: rc-source          \ the sum of its text. All below are owned
  field: rc-keys            \ an Array of Strings
  field: rc-found           \ a String, or 0
  field: rc-own-seeds       \ true: made with seeds that LeanForth does not know
  field: rc-stage0          \ true: with `build --as-stage0`
  field: rc-status          \ how the file's process ended
  field: rc-examples        \ how many examples that says that it judged,
  field: rc-on-others       \ and how many rest on an axiom that is not one of Lean's
  field: rc-sums            \ of its parts, an Array of Strings
  field: rc-lengths         \ and their lengths, an Array of boxed numbers
  field: rc-opened          \ an Array of Strings: a name, its sum, and so on
  field: rc-asked           \ and another: a name, what was there, and so on; or 0
  field: rc-key
end-structure
: record-free ( r -- )
  dup rc-source held-go dup rc-keys held-go dup rc-found held-go dup rc-sums held-go
  dup rc-lengths held-go dup rc-opened held-go dup rc-asked held-go
  dup rc-key held-go  /record erase ;

\ ---- Sums.
: sum-of-text ( c-addr u -- s ) digest$ msg-new ;
: sum-of-file ( c-addr u -- s | 0 )
  hashed-file 2dup s" unknown" compare if msg-new else 2drop 0 then ;

\ ---- The text's beginning: what went in.
: own-sum ( -- c-addr u ) kr kr-own hex$ ;
: j-array ( xt array key-addr key-u -- )   \ xt ( x -- ) writes one
  jw jw-key jw jw-open-array  ?dup if swap array-each else drop then  jw jw-close-array ;
: j-held ( s -- ) string-text jw jw-string ;
: j-flag ( flag key-addr key-u -- ) jw jw-key 0<> jw jw-bool ;
\ (Only when it is so: what is made without it has the record that it always had.)
: j-stage0 ( -- ) runtime-stage0? if true s" asStage0" j-flag then ;
: j-strings ( array|0 key-addr key-u -- ) 2>r ['] j-held swap 2r> j-array ;
: ours-said ( -- )
  s" leanforth-module" s" format" j-text  s" 0.1" s" version" j-text
  s" 4.35.0" s" lean" j-text  own-sum s" leanforth" j-text
  seeds-word s" seeds" j-text  j-stage0 ;
: pack-said ( r -- )
  dup rc-options @ s" options" j-strings
  rc-package @ ?dup if string-text s" package" j-text then ;
: head-said ( r -- )
  bytes-new  ['] byte+ jw jw-start  jw jw-open-object  ours-said
  dup rc-name @ string-text s" module" j-text
  dup rc-source @ string-text s" source" j-text  pack-said ;
: import-said ( r k -- )
  {: r k :}  jw jw-open-object
  r rc-imports @ k array-uget-borrowed dup import-of spelled s" module" j-text
  import-marks s" marks" j-n
  r rc-keys @ k array-uget-borrowed string-text s" key" j-text  jw jw-close-object ;
: imports-said ( r -- )
  s" imports" jw jw-key jw jw-open-array
  dup rc-imports @ array-size 0 ?do dup i import-said loop drop  jw jw-close-array ;
: begins-so? ( r -- flag ) rc-found @ string-text bytes$ string-prefix? ;
: record-begun ( name source imports r -- )
  {: r :}  r record-free  r rc-imports !
  string-text sum-of-text r rc-source !  r rc-name ! ;
: record-sources ( s real r -- ) tuck rc-real !  rc-folder ! ;
: record-package ( options|0 name|0 r -- ) tuck rc-package !  rc-options ! ;
: record-space ( space|0 r -- ) rc-space ! ;
: record-found ( c-addr u r -- )
  {: r :}  msg-new r rc-found held!
  r head-said  r begins-so? 0= if r rc-found held-go then ;
: record-keys ( keys r -- ) rc-keys held! ;

\ ---- A record found, read strictly.
: member-at ( key object -- value )
  dup seen-json json-object json-kind-at? 0= ?bad  seen-json json-find 0= ?bad ;
: at-least-text ( key object -- c-addr u ) member-at seen-json json-string-of 0= ?bad ;
: at-least-u ( key object -- u ) member-at seen-json json-u 0= ?bad ;
: ?array ( value -- value ) dup seen-json json-array json-kind-at? 0= ?bad ;
: array-at ( key -- index ) 0 member-at ?array ;
: held-text ( c-addr u a-addr -- ) >r msg-new r> held+ ;
: sum-held ( object a-addr -- )
  >r c" sha256" swap at-least-text  dup hex-digits <> ?bad  r> held-text ;
: part-said ( r object -- r )
  2dup swap rc-sums sum-held  c" bytes" swap at-least-u box over rc-lengths held+ ;
: opened-said ( r object -- r )
  2dup c" name" swap at-least-text rot rc-opened held-text  over rc-opened sum-held ;
: asked-said ( r object -- r )
  2dup c" name" swap at-least-text rot rc-asked held-text
  c" answer" swap at-least-text msg-new over rc-asked held+ ;
: member-is? ( c-addr u key -- flag ) 0 at-least-text compare 0= ;
: format-read ( -- )   \ (always so when it begins as this run's would)
  s" leanforth-module" c" format" member-is? s" 0.1" c" version" member-is? and 0= ?bad ;
: whose-read ( r -- )
  dup rc-name @ string-text c" module" member-is? 0= ?bad
  s" own" c" seeds" member-is?  dup s" known" c" seeds" member-is? or 0= ?bad
  swap rc-own-seeds ! ;
: stage0-read ( r -- )   \ (not there, or true)
  c" asStage0" 0 seen-json json-find
  if seen-json json-kind@ json-true <> ?bad true else false then  swap rc-stage0 ! ;
: verdict-read ( r -- )
  c" status" 0 at-least-u dup whole-status? 0= ?bad over rc-status !
  c" examples" 0 at-least-u over rc-examples !
  c" examplesOnOtherAxioms" 0 at-least-u swap rc-on-others ! ;
\ (A record of an older LeanForth has none: whoever goes on from a build never fits it.)
: asked-read ( r -- )
  c" asked" 0 seen-json json-has? 0= if rc-asked held-go exit then
  ['] asked-said c" asked" array-at seen-json json-each drop ;
: files-read ( r -- )
  ['] part-said c" files" array-at seen-json json-each
  dup rc-sums @ array-size whole-number? 0= ?bad
  ['] opened-said c" opened" array-at seen-json json-each  asked-read ;
: record-read ( r -- )
  dup rc-found @ string-text seen-json json-parse ok? 0= ?bad  format-read
  dup whose-read  dup stage0-read  dup verdict-read  files-read ;
: lists-new ( r -- )
  mk-empty-array over rc-sums held!  mk-empty-array over rc-lengths held!
  mk-empty-array over rc-opened held!  mk-empty-array swap rc-asked held! ;
: same-sum? ( s c-addr u -- flag )   \ that file has this sum
  sum-of-file dup 0= if nip exit then
  tuck string-text rot string-text compare 0=  swap dec ;
\ Where a name of a record is in this run.
: found-below ( c-addr u s|0 -- s' )   \ (no folder: a name that no file has)
  ?dup 0= if 2drop s" " msg-new exit then  string-text msg-new -rot 1 /string msg+ ;
: file-found ( c-addr u r -- s )
  >r  2dup s" ./" string-prefix? if r> rc-folder @ found-below exit then
  2dup s" @/" string-prefix? if r> rc-space @ found-below exit then  rdrop msg-new ;
: pair-placed ( r k array -- s ) swap array-uget-borrowed string-text rot file-found ;
: opened-place ( r k -- s ) over rc-opened @ pair-placed ;
: pair-value ( array k -- s ) 1+ array-uget-borrowed ;
: opened-one-same? ( r k -- flag )
  2dup opened-place >r  swap rc-opened @ swap pair-value
  r@ string-text same-sum?  r> dec ;
\ xt ( s -- ) on the place of each file that the record names, taken by xt.
: place-given ( i*x xt r k -- j*x xt r )
  over >r opened-place  swap dup >r execute  r> r> ;
: opened-each ( i*x xt r -- j*x )
  dup rc-opened @ dup if array-size then  0 ?do i place-given 2 +loop 2drop ;
: opened-same? ( r -- flag )
  true over rc-opened @ array-size 0 ?do over i opened-one-same? and 2 +loop nip ;
\ ---- What code learned of a name that it did not open: none, folder, other, link, file-N
\ with its N bytes, or error-N; behind itself- when it asked of a link and not of what
\ that leads to. (The times are not in it, nor the number of links: Lean asks for them
\ whenever it reads a file, and a folder that was copied has others.)
: size-kind+ ( s st -- s' ) swap s" file-" msg+  swap stat-size msg-u+ ;
: mode-kind ( mode -- c-addr u )
  dup stat-folder? if drop s" folder" exit then
  stat-link? if s" link" else s" other" then ;
: kind+ ( s st -- s' )
  dup stat-mode stat-plain? if size-kind+ else stat-mode mode-kind msg+ then ;
: errno-kind+ ( s errno -- s' )
  dup errno-none = if drop s" none" msg+ else swap s" error-" msg+ swap msg-u+ then ;
: answer-begun ( follow? -- s ) if s" " else s" itself-" then msg-new ;
\ locals: no value, but room that the system call fills, this call's own on every path.
: name-answer ( c-addr u follow? -- s )
  {: | st[ /stat ] :}  dup answer-begun >r  st[ swap name-stat
  r> swap ?dup if errno-kind+ else st[ kind+ then ;
: answered-now ( place-s c-addr u -- s' )   \ asked as that answer was; place-s is taken
  s" itself-" string-prefix? 0= >r  dup string-text r> name-answer  swap dec ;
: asked-place ( r k -- s ) over rc-asked @ pair-placed ;
: answer-then ( r k -- s ) swap rc-asked @ swap pair-value ;   \ borrowed
: question-held-same? ( r k -- flag )
  2dup asked-place -rot answer-then  tuck string-text answered-now
  tuck string-eq  swap dec ;
: asked-same? ( r -- flag )
  dup rc-asked @ 0= if drop false exit then
  true over rc-asked @ array-size 0 ?do over i question-held-same? and 2 +loop nip ;
: record-told? ( r -- flag )
  dup lists-new  ['] record-read catches? if drop false else true then ;
: record-alone? ( c-addr u r -- flag ) {: r :}  msg-new r rc-found held!  r record-told? ;
: same-beginning? ( r -- flag )
  dup rc-found @ 0= if drop false exit then  dup head-said  dup imports-said  begins-so? ;
: still-as-told? ( r -- flag ) dup opened-same? if asked-same? else drop false then ;
: record-fits? ( r -- flag )
  dup same-beginning? 0= if drop false exit then
  dup record-told? if still-as-told? else drop false then ;
: record-sum? ( c-addr u k r -- flag )
  rc-sums @ swap array-uget-borrowed string-text compare 0= ;
: record-part? ( c-addr u k r -- flag )
  {: k r :}  dup r rc-lengths @ k array-uget-borrowed unbox <> if 2drop false exit then
  digest$ k r record-sum? ;

\ ---- What this run made.
: record-parts ( sums lengths r -- )
  dup lists-new  tuck rc-lengths held!  rc-sums held! ;
: record-ended ( status examples others r -- )
  {: r :}  r rc-on-others !  r rc-examples !  r rc-status ! ;
: below-folder$ ( c-addr u s -- s' true | false )   \ its place there
  >r  2dup r@ in-that? 0= if rdrop 2drop false exit then
  r> string-text nip /string  s" ." msg-new -rot msg+  true ;
: below-sources$ ( c-addr u r -- s true | false )
  >r  2dup r@ rc-folder @ below-folder$ if rdrop nip nip true exit then
  r> rc-real @ below-folder$ ;
: lasting-name ( c-addr u r -- s true | false )   \ how any later run finds that file
  >r  2dup s" @/" string-prefix? if rdrop msg-new true exit then
  2dup r> below-sources$ if nip nip true exit then
  2dup s" /" string-prefix? if msg-new true else 2drop false then ;
: found-mark ( c-addr u r -- mark ) file-found dup string-text file-mark swap dec ;
: name-lasting ( r c-addr u -- r s flag )   \ false: it says nothing for a later run
  3dup rot lasting-name if nip nip true else msg-new false then ;
\ (No text has the sum `gone`, and no name that answer.)
: gone-unless ( flag c-addr u -- c-addr' u' ) rot 0= if 2drop s" gone" then ;
: still-marked? ( r c-addr u mark -- r c-addr u flag ) >r  3dup rot found-mark r> = ;
: both-held ( s2 s a-addr -- ) tuck held+ held+ ;   \ s comes first there
: opened-one ( r c-addr u mark sum-addr sum-u -- r )
  2>r  still-marked? r@ hex-digits = and >r  name-lasting r> and
  2r> gone-unless msg-new  swap 2 pick rc-opened both-held ;
: question-held ( r c-addr u answer-addr answer-u -- r )
  2>r name-lasting  2r> gone-unless msg-new  swap 2 pick rc-asked both-held ;
\ A name that was asked about stands behind a ? and a character for the kind of question:
\ so one name can have a line for each, and one for being opened.
: past-mark ( c-addr u -- c-addr' u' ) 2 /string ;
: question-line? ( c-addr u -- flag )
  2dup s" ?" string-prefix? if nip 1 > else 2drop false then ;
: line-held ( r c-addr u mark text-addr text-u -- r )
  2>r >r  2dup question-line? if rdrop past-mark 2r> question-held
  else r> 2r> opened-one then ;
: record-opened ( c-addr u r -- ) -rot ['] line-held units-files drop ;
\ In the file's process, for bytes-wanted!: the sum is taken as the file is opened.
: opened-summed ( name-addr name-u -- ) 2dup file-noted? if hashed-file noted-ended then ;
: line+ ( s -- ) string-text al al-bytes slab-line+ ?room ;
: key-summed ( r -- s )
  bytes-new  dup rc-name @ line+  dup rc-sums @ ['] line+ array-each
  rc-keys @ ['] line+ array-each  bytes$ sum-of-text ;
: record-key ( r -- s )
  dup rc-key @ 0= if dup key-summed over rc-key ! then  rc-key @ ;
: file-said ( r k -- )
  {: r k :}  jw jw-open-object
  r rc-lengths @ k array-uget-borrowed unbox s" bytes" j-n
  r rc-sums @ k array-uget-borrowed string-text s" sha256" j-text  jw jw-close-object ;
: files-said ( r -- )
  s" files" jw jw-key jw jw-open-array
  dup rc-sums @ array-size 0 ?do dup i file-said loop drop  jw jw-close-array ;
: pair-said ( a key k -- )   \ key: a counted string, here and below
  swap >r  jw jw-open-object  2dup array-uget-borrowed string-text s" name" j-text
  pair-value string-text r> count j-text  jw jw-close-object ;
: pairs-said ( a key name-addr name-u -- )
  jw jw-key jw jw-open-array  over array-size
  0 ?do 2dup i pair-said 2 +loop  2drop  jw jw-close-array ;
: names-said ( r -- )
  dup rc-opened @ c" sha256" s" opened" pairs-said
  rc-asked @ c" answer" s" asked" pairs-said ;
: verdict-said ( r -- )
  dup rc-status @ s" status" j-n  dup rc-examples @ s" examples" j-n
  rc-on-others @ s" examplesOnOtherAxioms" j-n ;
: record-whole ( xt r -- c-addr u )
  dup head-said  dup imports-said
  dup verdict-said  dup files-said names-said  execute
  jw jw-close-object  jw jw-end ?room  s\" \n" byte+  bytes$ ;
bridge-close
base !
