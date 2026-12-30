\ A request to bin/leanforth warm (docs/user/WARM.md; schemas/warm-0.1.schema.json): one
\ line, read into a record. A line that begins with { is a JSON object, any other the name
\ of a Lean file. Untrusted: it says what is to be tried, and nothing of an answer.
\
\ Words (lf-bridge-private, for cli/warm.fs):
\   requests-begin ( seconds MB -- )  the limits that a request can have at most, and has
\       when it names none
\   request-read ( c-addr u -- why-addr why-u )  why the line is refused, or an empty
\       text; the line may be changed. What was read is in the record rq:
\       rq-id  its id, a String, or 0; also when the line is refused for something else
\       rq-op  a number of asked-ops: op-try, op-status or op-end
\       rq-file  the file's name, a String, or 0
\       rq-text  the attempt's text, a String: of the file, read here once
\       rq-seconds, rq-megabytes  its limits
\       rq-after  the id of the attempt to go on from, a String, or 0
\       rq-keep  true: later ones may go on from this one
\       rq-quick  true: what an attempt that went on from another came to is told, with
\                 no run of the text alone
\ State: one context record, rq.

base @ decimal
require ../lib/json.fs
require ../lib/text-run.fs   \ text-any?
require ./elab-all.fs   \ lossy

bridge-open
lf-bridge-private set-current
4 constant asked-depth
200 constant id-most          \ bytes
begin-structure /rq
  field: rq-id  field: rq-op  field: rq-file  field: rq-text
  field: rq-after  field: rq-keep  field: rq-quick
  field: rq-seconds  field: rq-megabytes
  field: rq-most-seconds  field: rq-most-megabytes
  2 cells +field rq-sought  \ a text looked for in a table
  /json +field rq-json
  /slab +field rq-ids       \ those used: a line feed, then each with one after it
end-structure
/rq context-record: rq
: rq-free ( -- )
  rq rq-id held-go  rq rq-file held-go  rq rq-text held-go  rq rq-after held-go
  rq rq-json json-free  rq rq-ids slab-free  rq /rq erase ;
' rq-free context-teardown
: request-json ( -- view ) rq rq-json ;
: requests-begin ( seconds megabytes -- )
  rq-free  rq rq-most-megabytes !  rq rq-most-seconds !
  asked-depth request-json json-init ?room
  1 rq rq-ids slab-open ?room  s\" \n" rq rq-ids slab-append ?room ;

\ ---- The parts. Each gives why it is refused, or an empty text; the next one is looked
\ at when nothing was wrong.
: no-fault ( -- c-addr u ) s" " ;
: then-asked ( c-addr u xt -- c-addr' u' )   \ xt ( -- c-addr u )
  over if drop else nip nip execute then ;
: given? ( key -- flag ) 0 request-json json-has? ;
: member-text ( key view -- c-addr u true | false )   \ of the object that the text is
  >r 0 r@ json-find if r@ json-string-of else false then r> drop ;
: given-text ( key -- c-addr u true | false ) request-json member-text ;
: text-or-none? ( key -- flag )
  dup given? if given-text dup if nip nip then else drop true then ;
: text-among ( c-addr u table -- i | -1 )
  -rot rq rq-sought 2!  rq rq-sought ['] text-at= rot texts-index ;
texts-begin
texts+ id op file text after keep quick seconds memoryMB
texts-end constant request-keys
: known-key? ( c-addr u -- flag ) request-keys text-among 0< 0= ;
\ Twice the same key: which of the two was meant?
: key-once? ( key-token -- flag )
  request-json json-text@ {: a u | n :}  0 to n
  0 request-json json-contents swap {: end :} begin dup end < while
    dup request-json json-text@ a u compare 0= if n 1+ to n then
    1+ request-json json-next repeat drop  n 1 = ;
: keys-right? ( -- flag )
  true 0 request-json json-contents swap {: end :} begin dup end < while
    dup request-json json-text@ known-key? over key-once? and rot and swap
    1+ request-json json-next repeat drop ;
: keys-asked ( -- c-addr u )
  keys-right? if no-fault
  else s" a member of the request is not known, or is there twice" then ;
: texts-asked ( -- c-addr u )
  c" id" text-or-none?  c" op" text-or-none? and  c" file" text-or-none? and
  c" text" text-or-none? and  c" after" text-or-none? and
  if no-fault else s" id, op, file, text and after are texts" then ;
\ A limit: a whole number from 1 to the most; that when none is given.
: limit-asked ( key most a-addr -- flag )
  {: key most a :}  most a !  key given? 0= if true exit then
  key 0 request-json json-find drop request-json json-u 0= if false exit then
  dup a !  1 most 1+ within ;
: limits-asked ( -- c-addr u )
  c" seconds" rq rq-most-seconds @ rq rq-seconds limit-asked
  c" memoryMB" rq rq-most-megabytes @ rq rq-megabytes limit-asked and if no-fault
  else s" seconds and memoryMB are whole numbers, from 1 to the limits of the run" then ;

\ ---- The id. It has no control character, so that a line of the list is one id.
: printing? ( c-addr u -- flag )
  [: ( char -- flag ) bl < ;] text-any? 0= ;
: id-line ( s -- s' ) s\" \n" msg-new swap string-text msg+ s\" \n" msg+ ;
: used-id? ( s -- flag )
  id-line {: s :}  rq rq-ids slab-data s string-text search nip nip  s dec ;
: id-noted ( -- )
  rq rq-id @ id-line dup string-text 1 /string rq rq-ids slab-append ?room dec ;
: id-fault ( c-addr u -- why-addr why-u )
  dup 1 id-most 1+ within 0= if 2drop s" an id has from 1 to 200 bytes" exit then
  printing? if no-fault else s" an id has no control character" then ;
: id-asked ( -- c-addr u )
  c" id" given-text 0= if no-fault exit then
  2dup id-fault dup if 2nip exit then  2drop msg-new rq rq-id !
  rq rq-id @ used-id? if s" this id was used before" else id-noted no-fault then ;

\ ---- What is asked for.
texts-begin
texts+ try status end
texts-end constant asked-ops
0 constant op-try   1 constant op-status   2 constant op-end
: op-asked ( -- c-addr u )
  c" op" given-text 0= if no-fault exit then
  asked-ops text-among dup rq rq-op !
  0< if s" op is try, status or end" else no-fault then ;
: bool-or-none? ( key -- flag )
  dup given? 0= if drop true exit then
  0 request-json json-find drop request-json json-bool dup if nip then ;
: bool-asked ( key default -- flag )
  over given? 0= if nip exit then
  drop 0 request-json json-find drop request-json json-bool drop ;
\ Who goes on from an attempt will do so again, unless he says otherwise.
: keep-asked? ( -- flag ) c" keep"  rq rq-after @ 0<>  bool-asked ;
\ (An id of its own is one that was used by now.)
: after-id ( -- c-addr u )
  c" after" given-text 0= if no-fault exit then  msg-new rq rq-after !
  rq rq-after @ used-id? 0= if s" after: no request before this one had that id" exit then
  rq rq-id @ ?dup if string-text rq rq-after @ string-text compare 0= else false then
  if s" after: that is the id of this request" else no-fault then ;
: ways-asked ( -- c-addr u )
  c" keep" bool-or-none?  c" quick" bool-or-none? and
  0= if s" keep and quick are true or false" exit then
  c" quick" false bool-asked rq rq-quick !  no-fault ;
: after-asked ( -- c-addr u )
  ways-asked  ['] after-id then-asked  dup if exit then 2drop
  keep-asked? rq rq-keep !  rq rq-keep @ rq rq-id @ 0= and
  if s" an attempt that is kept for others to go on from has an id" else no-fault then ;
\ Its bytes, to be freed. (No pipe or device: no limit runs while it is read.)
: file-bytes ( c-addr u -- c-addr' u' true | false )
  2dup plain-file? 0= if 2drop false exit then
  ['] slurp-file catches? if 2drop false else true then ;
\ (A name with a line feed could not be told apart from what follows it.)
: file-asked ( c-addr u -- why-addr why-u )
  2dup printing? 0= over 0= or if 2drop s" this can be no file's name" exit then
  2dup msg-new rq rq-file held!
  file-bytes 0= if s" the file cannot be read" exit then
  2dup lossy rq rq-text held!  drop free throw  no-fault ;
: attempt-asked-for ( -- c-addr u )
  rq rq-op @ op-try <> if no-fault exit then
  c" file" given? c" text" given? = if s" an attempt has a text or a file" exit then
  c" file" given-text if file-asked exit then
  c" text" given-text drop msg-new rq rq-text held!  no-fault ;
: object-read ( c-addr u -- why-addr why-u )
  request-json json-parse ok? 0= if s" the line is no JSON text" exit then
  texts-asked  ['] id-asked then-asked  ['] keys-asked then-asked  ['] op-asked then-asked
  ['] limits-asked then-asked  ['] after-asked then-asked
  ['] attempt-asked-for then-asked ;
: request-anew ( -- )
  rq rq-id held-go  rq rq-file held-go  rq rq-text held-go  op-try rq rq-op !
  rq rq-after held-go  false rq rq-keep !  false rq rq-quick !
  rq rq-most-seconds @ rq rq-seconds !  rq rq-most-megabytes @ rq rq-megabytes ! ;
: request-read ( c-addr u -- why-addr why-u )
  request-anew  2dup s" {" string-prefix?
  if object-read else 13 before-char file-asked then ;
bridge-close
base !
