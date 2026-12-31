\ The packages whose sources a build reads (docs/design/OWN_CIRCLE.md, section 3): from
\ which folder a module's source comes, which options it gets, and what Lean is told that
\ its package is called. They come from a list, a JSON file as
\ schemas/packages-0.1.schema.json describes it, written by hand and read once, before any
\ file's code runs; or there is one, for every module, as `--source DIR` with the options
\ of -D says.
\
\ Words (lf-bridge-private, for cli/build.fs):
\   packages-read ( c-addr u -- )  the list in that file; one that is no such list, or
\       names a folder that is not there, stops with status 4 and why
\   package-alone ( c-addr u options|0 -- )  one package for every module, with that
\       folder and an Array of Strings, borrowed
\   package-of ( c-addr u -- pack )  a module's, by the first part of its dotted name;
\       status 4 when the list has none for it
\   packages-each ( i*x xt -- j*x )  xt ( pack -- )
\   packages-sum ( -- s | 0 )  the SHA-256 of the list's bytes, borrowed; 0 without one
\   packages-space ( -- s | 0 )  the real path of the list's `workspace`, the folder in
\       which the code of each file is to run; borrowed; 0 without a list
\   pk-name pk-folder pk-real pk-options  of a /pack: Strings and an Array of Strings,
\       borrowed; a name and options can be 0. pk-folder is as it was given, behind the
\       real path of the list's folder when it was relative; pk-real is its real path
\ Example (cli/build.fs):  s" Mathlib.Order.Notation" package-of pk-options @
\ State: one context record, packs.

base @ decimal
require ../lib/slab.fs
require ../lib/texts.fs
require ./build-record.fs

bridge-open
lf-bridge-private set-current
begin-structure /pack
  field: pk-name               \ a String, or 0
  field: pk-roots              \ an Array of Strings; 0: every module is its
  field: pk-folder
  field: pk-real
  field: pk-options            \ an Array of Strings, or 0
end-structure
begin-structure /packs
  /slab +field packs-all
  field: packs-file            \ the list's name, a String,
  field: packs-sum             \ its bytes' SHA-256, or 0,
  field: packs-place           \ the real path of its folder,
  field: packs-space           \ and that of its workspace
end-structure
/packs context-record: packs
: pack-free ( pack -- )
  dup pk-name held-go dup pk-roots held-go dup pk-folder held-go dup pk-real held-go
  pk-options held-go ;
: packs-free ( -- )
  ['] pack-free packs packs-all slab-free-each
  packs packs-file held-go  packs packs-sum held-go
  packs packs-place held-go  packs packs-space held-go ;
' packs-free context-teardown

: packages-each ( i*x xt -- j*x ) packs packs-all slab-each ;
: packages-sum ( -- s | 0 ) packs packs-sum @ ;
: packages-space ( -- s | 0 ) packs packs-space @ ;
: pack-new ( -- pack ) packs packs-all slab-claim-zeroed ?room ;
: list-wrong ( c-addr u -- ) packs packs-file cannot-name ;

\ ---- Whose a module is.
: root-is? ( c-addr u root -- c-addr u flag ) >r 2dup r> string-text compare 0= ;
: has-root? ( c-addr u pack -- c-addr u flag )
  pk-roots @ dup if ['] root-is? array-first else 0= then ;
: pack-with ( c-addr u -- pack | 0 )
  packs packs-all slab-count 0 ?do
    i packs packs-all slab-at has-root?
    if 2drop i packs packs-all slab-at unloop exit then loop 2drop 0 ;
: package-of ( c-addr u -- pack )
  2dup [char] . before-char pack-with ?dup if nip nip exit then
  s" --packages: no package of the list has the module '" exit-malformed cannot ;

\ ---- Its folder.
: real-held ( s a-addr c-addr u -- )   \ (that text and the name s, if it is not there)
  {: s at a u :}  s string-text real-folder swap at held!
  0= if s string-text a u exit-malformed cannot then ;
: pack-real ( pack c-addr u -- ) 2>r dup pk-folder @ swap pk-real 2r> real-held ;
: packs-begun ( -- ) packs-free  /pack packs packs-all units-anew ;
: package-alone ( c-addr u options|0 -- )
  packs-begun  dup if counted then  pack-new {: pack :}
  pack pk-options !  msg-new pack pk-folder !
  pack s" --source: there is no folder '" pack-real ;

\ ---- The list, read strictly: no member that is not known, none twice.
texts-begin texts+ format version workspace packages
texts-end constant list-members
texts-begin texts+ name roots folder
s" options" text,  texts-end constant pack-members
: ?member ( key object table -- )
  {: key object table | t[ 16 ] :}
  key seen-json json-text@ t[ 2!  t[ ['] text-at= table texts-find ?dup 0= ?bad
  object seen-json json-find-last 0= ?bad  key 1+ <> ?bad ;
: ?members ( object table -- )
  {: object table :}  object seen-json json-object json-kind-at? 0= ?bad
  object seen-json json-contents begin 2dup > while
    dup object table ?member  1+ seen-json json-next repeat 2drop ;
: member-there? ( key object -- flag ) seen-json json-has? ;
: text-at ( value -- c-addr u )
  seen-json json-string-of 0= ?bad  dup 0= ?bad ;
: root-held ( a-addr value -- a-addr )
  text-at  2dup [char] . before-char nip over <> ?bad
  2dup pack-with if s" --packages: a root stands there twice, in '" list-wrong then
  2 pick held-text ;
: setting-held ( a-addr value -- a-addr )   \ NAME=VALUE
  text-at  2dup [char] = before-char nip dup 0= ?bad over = ?bad  2 pick held-text ;
: texts-held ( a-addr value xt -- )
  {: a value xt :}  value seen-json json-array json-kind-at? 0= ?bad
  mk-empty-array a held!  a xt value seen-json json-each drop ;
: placed-below ( c-addr u folder-addr folder-u -- s ) msg-new s" /" msg+ -rot msg+ ;
: from-list ( c-addr u -- s )   \ (a relative name is meant from the list's folder)
  2dup s" /" string-prefix? if msg-new exit then
  packs packs-place @ string-text placed-below ;
: folder-why ( -- c-addr u ) s" --packages: there is no folder '" ;
: list-placed ( -- )
  packs packs-file @ string-text folder-of msg-new
  dup packs packs-place folder-why real-held  dec ;
: space-found ( -- )   \ the list's own folder, when it names none
  s" ." c" workspace" 0 member-there? if 2drop c" workspace" 0 member-at text-at then
  from-list  dup packs packs-space folder-why real-held  dec ;
: pack-named ( object pack -- )
  {: object pack :}  c" name" object member-there? if
    c" name" object member-at text-at msg-new pack pk-name ! then
  c" folder" object member-at text-at from-list pack pk-folder ! ;
: roots-held ( object pack -- )
  pk-roots dup rot c" roots" swap member-at ['] root-held texts-held
  @ array-size 0= ?bad ;
: settings-held ( object pack -- )
  c" options" 2 pick member-there? 0= if 2drop exit then
  pk-options swap c" options" swap member-at ['] setting-held texts-held ;
: pack-read ( object -- )
  dup pack-members ?members  pack-new  mk-empty-array over pk-roots !
  2dup pack-named  2dup roots-held  tuck settings-held  folder-why pack-real ;
: list-headed ( -- )
  0 list-members ?members
  s" leanforth-packages" c" format" member-is? 0= ?bad
  s" 0.1" c" version" member-is? 0= ?bad ;
: list-parsed ( c-addr u -- )
  seen-json json-parse ok? 0= ?bad  list-headed
  list-placed  space-found
  c" packages" array-at dup seen-json json-items@ 0= ?bad
  ['] pack-read swap seen-json json-each ;
1000000 constant list-longest   \ bytes
: list-long? ( -- flag )   \ (one that is not there is not long)
  {: | st[ /stat ] :}  packs packs-file @ string-text st[ true name-stat
  if false else st[ stat-size list-longest > then ;
: list-bytes ( -- c-addr u )
  list-long? if s" --packages: more than 1 MB is no list, '" list-wrong then
  packs packs-file @ string-text file-slurped 0= if
    s" --packages: cannot read '" list-wrong then ;
: list-told ( a-addr -- ) 2@  2dup sum-of-text packs packs-sum held!  list-parsed ;
: list-let-go ( a-addr -- ) cell+ @ free drop ;   \ (the text's address)
: list-taken ( -- )
  {: | t[ 16 ] :}  list-bytes t[ 2!  t[ ['] list-told ['] list-let-go finally ;
: packages-read ( c-addr u -- )
  packs-begun  msg-new packs packs-file held!  ['] list-taken catch
  dup units-malformed <> if throw exit then  drop
  s" --packages: no list as schemas/packages-0.1.schema.json has it, '" list-wrong ;

bridge-close
base !
