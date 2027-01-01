\ A file's declarations handed from the process that ran Lean's code on it to the one that
\ checks them (ADR 0025, D14 and D17): the text that one writes and the other reads. This
\ module alone knows the text's form. The writer runs beside the file's code, so nothing
\ it says is believed: what is read says which declarations are to be checked and what was
\ meant by their names, and none is accepted that this process's kernel refused. But the
\ text is the file's word for what the file is: code that leaves lines out of it (a
\ refusal, a declaration, a name that the finished file has otherwise) can give the file a
\ better status than it deserves. The report says so: "as the file's code handed them
\ over".
\
\ Words (lf-bridge):
\   units-write ( env kenv public|0 slab -- flag )  after pass 1 of the file
\       (add-decl.fs), whose final Environment is env and its Kernel.Environment kenv
\       (borrowed), the text at the end of a slab of bytes: every declaration that
\       recheck.fs would check, as the lines of its export, with the units it uses; what
\       each name of an import meant; the imports that the finished file has otherwise
\       than its modules (replaced.fs); the refusals of pass 1; the constants no slot
\       holds; the names that the public part of the file's module (its ModuleData,
\       borrowed) misshows (settled.fs); whether the file still has the imports of its
\       text (text-imports.fs); the operations refused and the kernel's lesser
\       answers (io.fs, ask.fs). False: that part cannot be read, or the
\       modules (then recheck-why says why, cl-outcome how). Without
\       kenv (0: Lean reported errors) only the refusals and what was refused or lesser
\   units-failed? ( c-addr u -- flag )  such a text says that Lean reported errors: a
\       look at it that reads and changes nothing, and gives no verdict
\   units-stopped ( s code told? slab -- )  the text of a run that stopped early: why (a
\       String, borrowed), its status, whether Lean's messages were printed; with
\       the refusals and the operations
\   units-read ( c-addr u -- flag )  a text (its bytes are changed, and must live until
\       units-let-go); false: it is not one that units-write or units-stopped wrote whole
\   What was read, until units-let-go ( -- ):
\   handed# ( -- n )  the units, in order; handed@ ( k -- a-addr ) a /handed record
\   handed-lines ( handed xt -- outcome )  xt ( c-addr u -- outcome ) on each export line
\       of a unit, from the first until one is not ok (the line is the reader's copy)
\   handed-finished? ( -- flag )  Lean reported no error; handed-text-imports? ( -- flag )
\       such a file has the imports of its text
\   handed-stop ( -- s code | 0 0 ), handed-told? ( -- flag )  units-stopped's
\       (the refusals are added to add-decl.fs's as they are read)
\   handed-notes! ( -- )  what the other process noted of operations refused (rt/io.fs)
\       and of the kernel's answers to its code (ask.fs) is now this one's
\   handed-meant ( -- a )  an Array of triples: a name, the name of the module that shows
\       it (or box 0) and, boxed, the address of the object, or meant-smuggled,
\       meant-changed or, for an import that the file sees, meant-foreign;
\   handed-replaced ( name -- state | 0 )  how the finished file has an import otherwise
\       (replaced.fs's states); handed-replaced? ( -- flag )  there is one
\   handed-unowned ( -- a )  the names of the constants no slot holds;
\       handed-beside? ( name -- flag )  such a one that the kernel did check, but that
\       the finished file has another constant beside; handed-misshown ( -- a )  an Array
\       of pairs: a misshown name and, boxed, whether the finished file lacks it;
\       handed-own# ( -- n )  how many constants of its own the file ended with, -1 not
\       said
\   The files that this process opened, by name, for the list of a final run; the file's
\   code can add or leave out any:
\   file-opened ( name-addr name-u -- )  one more, for bytes-wanted! (lib/bytes-used.fs);
\       units-write and units-stopped hand over each name once
\   file-noted? ( name-addr name-u as-addr as-u -- name-addr name-u true | false )  one
\       more with its sum, under the name as, for whoever reads the list from another
\       folder; true: as is new, and the caller, before the file is opened, ends its line:
\   noted-ended ( c-addr u -- )  with the sum, a text without a space
\   files-opened$ ( -- c-addr u )  their lines so far, for units-files
\   units-files ( i*x c-addr u xt -- j*x )  xt ( i*x name-addr name-u mark sum-addr sum-u
\       -- j*x ) on each in such a text, once, as its bytes are changed; whether or not
\       units-read had it. The sum is - when none was taken
\   file-mark ( name-addr name-u -- mark )  the mark: of the file as the system knew it
\       before it was opened, 0 for none there; another one when it was changed since
\   What the layer above says of names, for the report (cli/statement.fs), as untrusted:
\   handed-texts ( -- a )  an Array of pairs: a name and an Array of Strings
\   texts-told ( a -- )  units-write hands these over (a taken)
\   What `initialize` leaves in the file's module, as untrusted (inits.fs; --compare):
\   inits-told ( entries | 0 -- )  units-write hands these over (taken)
\   told-inits ( -- entries | 0 )  this process's own again (borrowed)
\   handed-inits ( -- entries | 0 )  as read (borrowed); 0 when they were not said
\   What the layer above says of its machine code, for the report, as untrusted:
\   bodies-now ( -- n )  a deferred word: how many functions this process ran as Forth, as
\       no machine code could be made of them; units-write and units-stopped hand over it
\   handed-bodies ( -- n )  that number, as read; 0 when it was not said
\
\ The text: lines of fields (lib/fields.fs), a word first. Names are written once, as
\ "s PREFIX TEXT" or "n PREFIX NUMBER", numbered from 1 in their order, 0 the anonymous
\ one. "u MUTUAL FINAL STATE USES..." begins a unit, its lines follow, each after "l ".
\ "c COUNT" says how many constants of its own the file ended with, "a BESIDE NAME" is one
\ that no slot holds, "p LACKING NAME" a name that the public part misshows, "v STATE
\ NAME" an import that the finished file has otherwise, "w TEXT MARK SUM" a
\ file opened, "y NAME TEXT..." what texts-told gave of a name, "m COUNT" what bodies-now
\ gave, when it is not 0, "b" that what inits-told gave follows, each as "t BUILTIN FILLED
\ PROGRAM". The last line of a file without an error is "f IMPORTS", 1 when
\ it has the imports of its text.
\
\ State: three context records, un, fn (the files opened) and tt (texts-told).
base @ decimal
require ../lib/slab.fs
require ../lib/fields.fs
require ../lib/decimal.fs
require ../lib/hash64.fs
require ../lib/process.fs
require ../lib/xt-table.fs
require ./ask.fs
require ./recheck.fs
require ./settled.fs
require ./replaced.fs
require ./text-imports.fs
require ./inits.fs

bridge-open
lf-bridge set-current
1 constant meant-changed   2 constant meant-smuggled   \ no address of an object
3 constant meant-foreign
begin-structure /handed
  field: handed-mutual  field: handed-final  field: handed-state
  field: handed-uses                    \ the numbers of units before it, a List, boxed
  2 cells +field handed-text            \ its lines, as they came
end-structure
lf-bridge-private set-current
begin-structure /un-arrays  \ each holds an Array that is the record's, or 0
  field: un-list            \ reading: the names by number - 1
  field: un-meant   field: un-unowned   field: un-beside   field: un-misshown
  field: un-texts           \ handed-texts's
  field: un-inits           \ reading: handed-inits's, or 0
  field: un-built           \ reading: the texts of a line
end-structure
begin-structure /un
  /un-arrays +field un-arrays   \ first, so that their names serve here
  field: un-out             \ the slab being written to
  /memo +field un-names     \ writing: a Name -> its number, boxed
  field: un-name#           \ the names written
  /slab +field un-units     \ /handed each
  /slab +field un-line      \ a copy of the line being given out
  /memo +field un-replaced  \ reading: an import's name -> its state, boxed
  field: un-own             \ how many constants the file ended with; read: one more, or 0
  field: un-finished  field: un-told
  field: un-text-imports    \ read: true: the last line says so
  field: un-operations  2 cells +field un-answers   \ the masks of rt/io.fs and ask.fs
  field: un-code  field: un-why     \ units-stopped's, side by side (handed-stop)
  field: un-bodies          \ read: handed-bodies
  field: un-whole           \ true: the last line was read
  /slab +field un-numbers   \ writing: a unit's number in the text
end-structure
/un context-record: un
begin-structure /fn         \ the files opened: this process's, whatever text is made
  /slab +field fn-lines
  /memo +field fn-once  \ by the hash of the name, so that each is there once
end-structure
/fn context-record: fn
1 cells context-record: tt    \ what texts-told gave, or 0
1 cells context-record: ti    \ what inits-told gave, or 0
: fn-free ( -- )
  fn fn-lines slab-free  fn fn-once memo-free  tt held-go  ti held-go ;
' fn-free context-teardown
: handed-free ( a-addr -- ) handed-uses held-go ;
lf-bridge set-current
: units-let-go ( -- )
  ['] handed-free un un-units slab-free-each  un un-line slab-free  un un-names nmap-free
  un un-arrays /un-arrays bounds held-all-go  un un-why held-go
  un un-numbers slab-free  un un-replaced nmap-free  un /un erase ;
' units-let-go context-teardown
: handed# ( -- n ) un un-units slab-count ;
: handed@ ( k -- a-addr ) un un-units slab-at ;
: handed-finished? ( -- flag ) un un-finished @ ;
: handed-text-imports? ( -- flag ) un un-text-imports @ ;
: handed-told? ( -- flag ) un un-told @ ;
: handed-stop ( -- s code | 0 0 ) un un-code 2@ ;
: handed-notes! ( -- )
  un un-operations @ io-refused-mask!  un un-answers 2@ kernel-told! ;
: handed-meant ( -- a ) un un-meant @ ;
: handed-replaced ( name -- state | 0 ) un un-replaced nmap-number ;
: handed-replaced? ( -- flag ) un un-replaced memo-count 0<> ;
: handed-unowned ( -- a ) un un-unowned @ ;
: handed-texts ( -- a ) un un-texts @ ;
: texts-told ( a -- ) tt held-go  tt ! ;
: inits-told ( entries | 0 -- ) ti held-go  ti ! ;
: told-inits ( -- entries | 0 ) ti @ ;
: handed-inits ( -- entries | 0 ) un un-inits @ ;
defer bodies-now ( -- n )   :noname ( -- 0 ) 0 ; is bodies-now
: handed-bodies ( -- n ) un un-bodies @ ;
: handed-misshown ( -- a ) un un-misshown @ ;
: handed-beside? ( name -- flag ) un un-beside @ named-in? ;
: handed-own# ( -- n ) un un-own @ 1- ;

\ ---- Writing.
lf-bridge-private set-current
\ (A slab that takes no more ends the process: the reader finds no whole message.)
: put ( c-addr u -- ) un un-out @ slab-append ?room ;
: text+ ( c-addr u -- ) s"  " put un un-out @ field-append ?room ;
: number+ ( u -- ) s"  " put u>decimal put ;
: flag+ ( flag -- ) 0<> 1 and number+ ;
: line. ( -- ) s\" \n" put ;
\ A name's line, after its prefix's, and its number.
: name-put ( name prefix# -- )
  over name-str? if s" s" put number+ name-last string-text text+
  else s" n" put number+ name-last nat>decimal text+ then line. ;
: name-numbered ( name -- u )
  1 un un-name# +!  un un-name# @ tuck swap un un-names nmap-number! ;
: name>number ( name -- u ) recursive
  dup scalar? if drop 0 exit then  dup un un-names nmap@ if nip unbox exit then
  dup dup name-pre name>number name-put name-numbered ;
: fn-new? ( c-addr u -- flag )
  1 1 fn fn-once memo-once ?room
  0 murmur64a {: h :}  h 0 fn fn-once memo@ if drop false exit then
  true h 0 fn fn-once memo! ?room  true ;
: fn-put ( c-addr u -- ) fn fn-lines slab-append ?room ;
lf-bridge set-current
\ (No program can set the time of the last change; a file moved to that name has another.
\ 0 for no file, and on Gforth 0.7.3, which cannot ask.)
: file-mark ( name-addr name-u -- mark )
  {: | st[ /stat ] :}  st[ true name-stat if 0 exit then
  st[ stat-size  st[ stat-changed mix-hash mix-hash
  st[ stat-modified mix-hash mix-hash  1 rshift ;
: ?fn-open ( -- ) fn fn-lines slab-live? 0= if 1 fn fn-lines slab-open ?room then ;
lf-bridge-private set-current
: fn-named ( as-addr as-u -- ) ?fn-open  s" w " fn-put  fn fn-lines field-append ?room ;
: fn-marked ( name-addr name-u -- )
  s"  " fn-put  file-mark u>decimal fn-put  s"  " fn-put ;
lf-bridge set-current
: file-noted? ( name-addr name-u as-addr as-u -- name-addr name-u true | false )
  2dup fn-new? if fn-named  2dup fn-marked true else 2drop 2drop false then ;
: noted-ended ( c-addr u -- ) fn fn-lines slab-line+ ?room ;
: file-opened ( name-addr name-u -- ) 2dup file-noted? if 2drop s" -" noted-ended then ;
: files-opened$ ( -- c-addr u )
  fn fn-lines slab-live? if fn fn-lines slab-data else s" " then ;
lf-bridge-private set-current
: names-first ( list -- ) [: name>number drop ;] list-each ;
: names+ ( list -- ) [: name>number number+ ;] list-each ;
: refusal-line ( refusal -- )
  dup refusal-name @ name>number drop  dup refusal-names @ names-first
  s" r" put  dup refusal-code @ number+  dup refusal-checked @ flag+
  dup refusal-text @ string-text text+  dup refusal-name @ name>number number+
  refusal-names @ names+ line. ;
: bodies-line ( -- ) bodies-now ?dup if s" m" put number+ line. then ;
: writing ( slab -- )
  units-let-go un un-out !
  refusals 0 ?do i refusal@ refusal-line loop
  s" o" put io-refused-mask@ number+ kernel-told@ swap number+ number+ line.  bodies-line
  files-opened$ put ;

\ What a name of an import meant: the module that shows it and the object, when they are
\ the final Environment's too (recheck.fs's env-mine?).
: meant-by ( name -- module|-1 x ) {: n :}
  n env-home {: h :}
  h 0< if -1 n env-seen if meant-smuggled else meant-changed then exit then
  n as-met? if h n env-seen else -1 meant-foreign then ;
: shown-by ( number -- name )
  dup 0< if drop 0 box else modules swap array-uget-borrowed module-name then ;
: meant-line ( name -- )
  dup meant-by {: x :} shown-by name>number swap name>number
  s" i" put number+ number+ x number+ line. ;
: meant-lines ( -- ) [: ( a-addr -- ) @ [: hd meant-line ;] list-each ;] meant memo-each ;

\ The units recheck.fs would check, numbered in their order; and one of them.
: numbers-made ( -- )
  units# un un-numbers cells-zeroed
  0 units# 0 ?do
    i unit@ unit-wanted @ if dup i un un-numbers slab-at ! 1+ then loop drop ;
: state-of ( cinfo -- state )
  dup info-name counted rv rv-kenv @ counted swap environment-find option-held
  dup 0= if 2drop state-dropped exit then
  one-constant? if state-same else state-changed then ;
: unit-state ( unit -- state )
  state-same swap unit-cinfos @ [: ( u cinfo -- u' ) state-of max ;] array-each ;
: unit-in-file? ( unit -- flag )
  rv rv-kenv @ swap unit-cinfos @ 0 array-uget-borrowed ks-finds? ;
: unit-line ( unit -- )
  s" u" put  dup unit-mutual @ flag+  dup unit-in-file? flag+  dup unit-state number+
  unit-uses @ [: unbox un un-numbers slab-at @ number+ ;] list-each line. ;
: export-line ( c-addr u -- outcome ) s" l " put put line. outcome-ok ;
: unit-written ( unit -- )
  dup unit-line  dup unit-cinfos @ swap unit-mutual @ ['] export-line ks-lines-to ?room ;
: units-written ( -- )
  numbers-made  units# 0 ?do
    i unit@ dup unit-wanted @ if unit-written else drop then loop ;
: own#-line ( -- )
  [: ( cinfo -- ) drop 1 un un-own +! ;] rv rv-kenv @ own-constants-each
  s" c" put un un-own @ number+ line. ;
: flagged-line ( name flag c-addr u -- )   \ "WORD FLAG NAME"
  2>r swap name>number swap 2r> put flag+ number+ line. ;
\ (One that the session inserted, but not what the finished file has of its name.)
: unowned-line ( cinfo -- )
  dup ks-inserted? {: beside? :}
  beside? if rv rv-kenv @ over ks-finds? if drop exit then then
  info-name beside? s" a" flagged-line ;
: misshown-line ( name lacking? -- ) s" p" flagged-line ;
: replaced-line ( name state -- )
  swap name>number swap  s" v" put number+ number+ line. ;
\ What the names of imports meant, and which of them the finished file has otherwise.
: imports-told ( public|0 -- flag )
  rv rv-kenv @ swap public-judged dup 0= if exit then drop
  meant-lines  ['] replaced-line replaced-each ;
\ (A text of no byte cannot be told from none at the line's end: field-append says %.)
: texts-line ( pair -- )
  dup hd name>number  s" y" put number+
  tl [: ( s -- ) string-text text+ ;] array-each line. ;
: texts-lines ( -- ) tt @ ?dup if ['] texts-line array-each then ;
: init-line ( builtin? entry -- builtin? )
  pair-parts ['] name>number 2each
  s" t" put  2 pick flag+  swap number+  number+  line. ;
: inits-lines ( -- )
  ti @ ?dup 0= if exit then  s" b" put line.
  false swap [: ( flag a -- true ) ['] init-line array-each 0= ;] array-each drop ;
: own-told ( -- )
  texts-lines  inits-lines  units-written  ['] misshown-line misshown-each
  ['] unowned-line rv rv-kenv @ own-constants-each  own#-line ;
: finished-line ( -- )
  s" f" put  rv rv-env @ rv rv-kenv @ text-imports? flag+ line. ;
lf-bridge set-current
: units-write ( env kenv public|0 slab -- flag )
  writing {: public :}  dup 0= if 2drop s" e" put line. true exit then
  recheck-units  public imports-told dup if own-told finished-line then ;
: units-failed? ( c-addr u -- flag )
  {: a u :}  false a u [: ( flag c-addr u -- flag' ) s" e" compare 0= or ;] lines-each ;
: units-stopped ( s code told? slab -- )
  writing  s" x" put flag+ number+ string-text text+ line. ;

\ ---- Reading.
lf-bridge-private set-current
-4139 constant units-malformed   \ THROW code
: ?bad ( flag -- ) if units-malformed throw then ;
: field ( c-addr u -- c-addr' u' f-addr f-u ) field-next field-decode ok? 0= ?bad ;
: number ( c-addr u -- c-addr' u' n ) field field-number 0= ?bad ;
\ (A status that a refusal or a stop may have: never 0, which would say that all is well.)
: code ( c-addr u -- c-addr' u' code ) number dup 1 exit-fault 1+ within 0= ?bad ;
: flag ( c-addr u -- c-addr' u' flag ) number dup 2 u< 0= ?bad 0<> ;
: ended ( c-addr u -- ) nip 0<> ?bad ;
\ The name of a number, borrowed.
: name-of ( u -- name )
  ?dup 0= if 0 box exit then
  1- dup un un-list @ array-size u< 0= ?bad un un-list @ swap array-uget-borrowed ;
: a-name ( c-addr u -- c-addr' u' name ) number name-of ;
: name-list ( c-addr u -- list )
  mk-empty-array {: a :}
  begin dup while a-name counted a swap array-push to a repeat 2drop  a array-to-list ;
: string-name-read ( c-addr u -- )
  a-name >r field mk-string r> counted swap name-mk-str un un-list held+ ended ;
: number-name-read ( c-addr u -- )
  a-name >r number r> counted swap cell-to-nat name-mk-num un un-list held+ ended ;
: refusal-read ( c-addr u -- )
  code {: k :} flag {: checked :} field mk-string {: text :} a-name {: name :}
  name-list  refusal+ {: r :}  r refusal-names !  name counted r refusal-name !
  text r refusal-text !  checked r refusal-checked !  k r refusal-code ! ;
: operations-read ( c-addr u -- )
  number un un-operations !  number {: bare :} number bare swap un un-answers 2! ended ;
: meant-read ( c-addr u -- )
  a-name counted {: n :} a-name counted {: m :} number {: x :} ended
  n m x box 0 ctor-3 un un-meant held+ ;
: unowned-read ( c-addr u -- )
  flag {: beside? :} a-name {: n :} ended  n counted un un-unowned held+
  beside? if n counted un un-beside held+ then ;
: misshown-read ( c-addr u -- )
  flag {: lacking? :} a-name counted {: n :} ended
  n lacking? 1 and box 0 ctor-2 un un-misshown held+ ;
: replaced-read ( c-addr u -- )
  number {: state :}  state 1 state-apart 1+ within 0= ?bad
  a-name {: name :} ended  state box name un un-replaced nmap! ;
1000000 constant bodies-most   \ more than Lean has functions
: bodies-read ( c-addr u -- )
  number dup bodies-most u> ?bad un un-bodies ! ended ;
: own#-read ( c-addr u -- ) number 1+ un un-own ! ended ;
: last-handed ( -- handed ) handed# dup 0= ?bad 1- handed@ ;
\ (A unit uses only units before it.)
: uses-read ( c-addr u -- list )
  0 box {: l :} begin dup while
    number dup handed# 1- u< 0= ?bad box l list-cons to l repeat 2drop l ;
: unit-read ( c-addr u -- )
  un un-units slab-claim-zeroed ?room drop
  flag last-handed handed-mutual !  flag last-handed handed-final !
  number dup state-dropped u> ?bad last-handed handed-state !
  uses-read last-handed handed-uses ! ;
\ The lines of a unit lie one after another, each beginning where the last ended.
: line-read ( c-addr u -- )
  {: a u :} last-handed handed-text {: t :}
  t 2@ nip 0= if a 0 t 2! else t 2@ + 1+ a <> ?bad then
  t 2@ drop a u + over - t 2! ;
: stop-read ( c-addr u -- )
  flag un un-told !  code un un-code !  field mk-string un un-why !
  ended  true un un-whole ! ;
: finished-read ( c-addr u -- )
  flag un un-text-imports !  ended  true un un-finished ! true un un-whole ! ;
: errors-read ( c-addr u -- ) ended true un un-whole ! ;
\ (The names of files are no part of what is checked: units-files reads them.)
: opened-read ( c-addr u -- )
  field-next 0= ?bad drop  number drop  field-next 0= ?bad drop  ended ;
: told-texts-read ( c-addr u -- )
  a-name >r  mk-empty-array un un-built held!
  begin dup while field mk-string un un-built held+ repeat 2drop
  r> counted un un-built cell-take 0 ctor-2 un un-texts held+ ;
: inits-read ( c-addr u -- )   \ what follows is known; none yet
  ended  un un-inits @ ?bad
  mk-empty-array array-of-one mk-empty-array array-push un un-inits ! ;
: names-entry ( c-addr u -- entry )   \ a pair of the two names that end a line
  a-name -rot a-name >r ended r>  ['] counted 2each 0 ctor-2 ;
\ (Nothing is counted up before the line is known to be whole.)
: init-slot ( i -- a-addr ) cells un un-inits @ array-cptr + ;   \ the i-th list
: init-read ( c-addr u -- )
  un un-inits @ 0= ?bad  flag 1 and init-slot -rot names-entry swap held+ ;
\ Who reads the rest of a line, by its first letter; any other is of no text.
: unknown-read ( c-addr u -- ) true ?bad ;
: letter ( char -- i ) [char] a - ;
26 ' unknown-read xt-table: line-words
: by-letter ( xt "letter" -- ) char letter line-words xt-table! ;
' string-name-read by-letter s   ' number-name-read by-letter n
' refusal-read by-letter r   ' operations-read by-letter o   ' meant-read by-letter i
' unit-read by-letter u   ' unowned-read by-letter a   ' misshown-read by-letter p
' replaced-read by-letter v   ' own#-read by-letter c   ' finished-read by-letter f
' bodies-read by-letter m   ' opened-read by-letter w   ' told-texts-read by-letter y
' inits-read by-letter b   ' init-read by-letter t
' errors-read by-letter e   ' stop-read by-letter x
: one-read ( c-addr u -- )
  un un-whole @ ?bad  2dup s" l " string-prefix? if line-read exit then
  field 1 <> ?bad c@ letter line-words xt-table@ execute ;
: all-read ( c-addr u -- ) ['] one-read lines-each ;
: lines-whole? ( c-addr u -- flag ) dup if + 1- c@ 10 = else nip then ;
: arrays-begun ( -- )
  mk-empty-array un un-list !  mk-empty-array un un-meant !
  mk-empty-array un un-unowned !  mk-empty-array un un-beside !
  mk-empty-array un un-misshown !  mk-empty-array un un-texts ! ;
: read-begun ( -- )
  units-let-go  arrays-begun
  /handed un un-units slab-open ?room
  1 chars un un-line slab-open ?room ;
lf-bridge set-current
: units-read ( c-addr u -- flag )
  read-begun  2dup lines-whole? 0= if 2drop false exit then
  ['] all-read catch dup units-malformed = if drop 2drop false exit then throw
  un un-whole @ ;
lf-bridge-private set-current
: file-given ( i*x xt c-addr u -- j*x xt )
  2dup s" w " string-prefix? 0= if 2drop exit then
  2 /string field-next field-decode ok? 0= if 2drop 2drop exit then
  2swap field-next field-number 0= if 2drop 2drop exit then
  {: xt name length sum sum# mark :}  name length mark sum sum# xt execute  xt ;
lf-bridge set-current
: units-files ( i*x c-addr u xt -- j*x )
  {: a u xt :}  xt a u ['] file-given lines-each drop ;
lf-bridge-private set-current
: line-given ( c-addr u xt -- outcome )
  {: xt :}  un un-line slab-clear  un un-line slab-append ?room
  un un-line slab-data xt execute ;
lf-bridge set-current
: handed-lines ( handed xt -- outcome )
  {: xt :}  handed-text 2@ begin dup while
    2dup 10 before-char 2 /string xt line-given dup ok? 0= if nip nip exit then drop
    10 after-char repeat 2drop outcome-ok ;
bridge-close
base !
