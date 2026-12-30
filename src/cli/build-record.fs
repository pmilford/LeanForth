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
\ (include_str) stand in the rest, with the sums that they had after it.
\
\ Words (lf-bridge-private, for cli/build.fs), on a /record, zero at first:
\   record-begun ( name source imports r -- )  begun: the module's name and its text,
\       Strings, and its Array of Imports, all borrowed until record-free
\   record-found ( c-addr u r -- )  the text of the record that is there: kept
\       if it is of the same LeanForth, source and options, else let go
\   record-keys ( keys r -- )  the imports' keys, an Array of Strings (taken)
\   record-fits? ( r -- flag )  then: the text found is of the same imports too, and says
\       the rest whole: rc-status, rc-examples, rc-sums, rc-lengths; and the files that it
\       names as opened have their sums still. (Once: the text is used up)
\   record-part? ( c-addr u k r -- flag )  these bytes are its k-th part's
\   record-parts ( sums lengths r -- )  or: the parts made in this run (taken)
\   record-opened ( c-addr u r -- )  and the files opened, from lines as units.fs has them
\   record-ended ( status examples r -- )  and how its process ended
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
require ./rested-on.fs
require ./kept-run.fs
require ./elab-all.fs

bridge-open
lf-bridge-private set-current
begin-structure /record
  field: rc-name            \ the module's, a String, borrowed,
  field: rc-imports         \ and its Array of Imports, borrowed
  field: rc-source          \ the sum of its text. All below are owned
  field: rc-keys            \ an Array of Strings
  field: rc-found           \ a String, or 0
  field: rc-status          \ how the file's process ended
  field: rc-examples        \ how many examples that says that it judged
  field: rc-sums            \ of its parts, an Array of Strings
  field: rc-lengths         \ and their lengths, an Array of boxed numbers
  field: rc-opened          \ an Array of Strings: a name, its sum, and so on
  field: rc-key
end-structure
: record-free ( r -- )
  dup rc-source held-go dup rc-keys held-go dup rc-found held-go dup rc-sums held-go
  dup rc-lengths held-go dup rc-opened held-go dup rc-key held-go  /record erase ;

\ ---- Sums.
: sum-of-text ( c-addr u -- s ) digest$ msg-new ;
: sum-of-file ( c-addr u -- s | 0 )
  hashed-file 2dup s" unknown" compare if msg-new else 2drop 0 then ;

\ ---- The text's beginning: what went in.
: own-sum ( -- c-addr u ) kr kr-own rs rs-hex sha256-hex  rs rs-hex hex-digits ;
: j-array ( xt array key-addr key-u -- )   \ xt ( x -- ) writes one
  jw jw-key jw jw-open-array  ?dup if swap array-each else drop then  jw jw-close-array ;
: j-held ( s -- ) string-text jw jw-string ;
: ours-said ( -- )
  s" leanforth-module" s" format" j-text  s" 0.1" s" version" j-text
  s" 4.35.0" s" lean" j-text  own-sum s" leanforth" j-text ;
: head-said ( r -- )
  bytes-new  ['] byte+ jw jw-start  jw jw-open-object  ours-said
  dup rc-name @ string-text s" module" j-text
  rc-source @ string-text s" source" j-text
  ['] j-held el el-defines @ s" options" j-array ;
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
: record-found ( c-addr u r -- )
  {: r :}  msg-new r rc-found held!
  r head-said  r begins-so? 0= if r rc-found held-go then ;
: record-keys ( keys r -- ) rc-keys held! ;

\ ---- The rest of a record found, read strictly.
: at-least-text ( key object -- c-addr u )
  seen-json json-find 0= ?bad  seen-json json-string-of 0= ?bad ;
: at-least-u ( key object -- u ) seen-json json-find 0= ?bad  seen-json json-u 0= ?bad ;
: array-at ( key -- index )
  0 seen-json json-find 0= ?bad  dup seen-json json-array json-kind-at? 0= ?bad ;
: held-text ( c-addr u a-addr -- ) >r msg-new r> held+ ;
: sum-held ( object a-addr -- )
  >r c" sha256" swap at-least-text  dup hex-digits <> ?bad  r> held-text ;
: part-said ( r object -- r )
  2dup swap rc-sums sum-held  c" bytes" swap at-least-u box over rc-lengths held+ ;
: opened-said ( r object -- r )
  2dup c" name" swap at-least-text rot rc-opened held-text  over rc-opened sum-held ;
: verdict-read ( r -- )
  c" status" 0 at-least-u dup whole-status? 0= ?bad over rc-status !
  c" examples" 0 at-least-u swap rc-examples ! ;
: record-read ( r -- )
  {: r :}  r rc-found @ string-text seen-json json-parse ok? 0= ?bad  r verdict-read
  r ['] part-said c" files" array-at seen-json json-each
  ['] opened-said c" opened" array-at seen-json json-each drop
  r rc-sums @ array-size whole-number? 0= ?bad ;
: lists-new ( r -- )
  mk-empty-array over rc-sums held!  mk-empty-array over rc-lengths held!
  mk-empty-array swap rc-opened held! ;
: same-sum? ( s c-addr u -- flag )   \ that file has this sum
  sum-of-file dup 0= if nip exit then
  tuck string-text rot string-text compare 0=  swap dec ;
: opened-same? ( r -- flag )
  rc-opened @ {: a :}  true a array-size 0 ?do
    a i 1+ array-uget-borrowed a i array-uget-borrowed string-text same-sum? and 2 +loop ;
: record-fits? ( r -- flag )
  dup rc-found @ 0= if drop false exit then
  dup head-said dup imports-said  dup begins-so? 0= if drop false exit then
  dup lists-new  dup ['] record-read catch if 2drop false exit then  opened-same? ;
: record-part? ( c-addr u k r -- flag )
  {: k r :}  dup r rc-lengths @ k array-uget-borrowed unbox <> if 2drop false exit then
  digest$ r rc-sums @ k array-uget-borrowed string-text compare 0= ;

\ ---- What this run made.
: record-parts ( sums lengths r -- )
  dup lists-new  tuck rc-lengths held!  rc-sums held! ;
: record-ended ( status examples r -- ) tuck rc-examples !  rc-status ! ;
: opened-one ( a-addr c-addr u -- a-addr )   \ (gone: no text has that sum)
  {: to n u :}  n u to held-text
  n u sum-of-file ?dup 0= if s" gone" msg-new then to held+  to ;
: record-opened ( c-addr u r -- ) rc-opened -rot ['] opened-one units-files drop ;
: line+ ( s -- ) string-text byte+ s\" \n" byte+ ;
: key-made ( r -- s )
  bytes-new  dup rc-name @ line+  dup rc-sums @ ['] line+ array-each
  rc-keys @ ['] line+ array-each  bytes$ sum-of-text ;
: record-key ( r -- s )
  dup rc-key @ 0= if dup key-made over rc-key ! then  rc-key @ ;
: file-said ( r k -- )
  {: r k :}  jw jw-open-object
  r rc-lengths @ k array-uget-borrowed unbox s" bytes" j-n
  r rc-sums @ k array-uget-borrowed string-text s" sha256" j-text  jw jw-close-object ;
: files-said ( r -- )
  s" files" jw jw-key jw jw-open-array
  dup rc-sums @ array-size 0 ?do dup i file-said loop drop  jw jw-close-array ;
: open-said ( a k -- )
  {: a k :}  jw jw-open-object  a k array-uget-borrowed string-text s" name" j-text
  a k 1+ array-uget-borrowed string-text s" sha256" j-text  jw jw-close-object ;
: opened-files-said ( r -- )
  s" opened" jw jw-key jw jw-open-array
  rc-opened @ dup array-size 0 ?do dup i open-said 2 +loop drop  jw jw-close-array ;
: record-whole ( xt r -- c-addr u )
  dup head-said  dup imports-said
  dup rc-status @ s" status" j-n  dup rc-examples @ s" examples" j-n
  dup files-said opened-files-said  execute
  jw jw-close-object  jw jw-end ?room  s\" \n" byte+  bytes$ ;
bridge-close
base !
