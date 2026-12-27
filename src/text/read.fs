\ The words of a LeanForth text: they read one command and make Lean's text of it (docs/
\ design/LEANFORTH_TEXT.md, sections 3 to 5; docs/user/LF_TEXT.md for who writes such a
\ text). Untrusted: Lean's parser and elaborator read what they make, and LeanForth's
\ kernel checks the result.
\
\ How a text is read. As Forth reads one: the next token between blanks; a word of the
\ list lf-spellings is run (rows.fs gives the words their spellings), digits are a number,
\ and anything else is a name or a sign. Values are pieces (piece.fs) on the data stack. A
\ library name takes as many of them as its type shows explicit arguments, which
\ `takes-of` asks; a variable of the command takes none; the name being declared takes
\ those of its own header. A sign takes two: how tightly it binds is asked of `sign-of`.
\
\   command-read ( c-addr u from -- n )  the command of the text c-addr u at the byte
\       offset from: text-command, Lean's text of it in command-text ( -- c-addr u );
\       text-ended, there is none; or text-refused, and refusal ( -- c-addr u from ) says
\       why and where. read-to ( -- offset ) is where the next command is looked for:
\       after a refusal, behind the command's `end NAME` or at the next command
\   command-name ( -- c-addr u )  the name declared, or nothing; command-place ( -- from )
\       where it stands
\   variables-each ( xt -- )  xt ( a-addr -- ) on each variable of the header, a text to
\       2@, in order
\   lean-parts ( -- n )  how many lean[ ]lean the command has; header-lean? ( -- flag )
\       whether one stands before its `:=`
\   bad-place ( c-addr u -- from | -1 )  of a whole text: the first character that does not
\       show or turns the text round, a CR that ends no line, or bytes that are not UTF-8
\
\ Example, with sign-of and takes-of as tests/text/read.fs has them:
\   s" theorem t  Nat explicit: a  a a =  :=  a rfl'  end t" 0 command-read .
\   command-text type     \ prints 1 theorem t ( a : Nat ) : a = a := rfl' a
\
\ State: one record in the task's context, rd, of the command being read. Nothing in it
\ is needed from one command to the next. Memory that runs out THROWs text-full. The words
\ run inside command-read alone, whose stack floor they count from. No recursion.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./piece.fs
require ../lib/decimal.fs
require ../lib/name-table.fs
require ../core/lean-chars.fs
require ../author/source.fs

text-open
lf-text set-current
\ The words of a LeanForth text; case counts.
name-table: lf-spellings
0 constant text-ended  1 constant text-command  2 constant text-refused
-1 constant takes-unknown      \ no constant has the name
-2 constant takes-two          \ two opened namespaces have it, with other counts
\ What a library name takes: a count, or one of the two above.
defer takes-of ( c-addr u -- n )
:noname ( c-addr u -- n ) 2drop takes-unknown ; is takes-of
\ How a sign between two values binds: its own level, and the least its sides may have.
defer sign-of ( c-addr u -- level left right true | false )
:noname ( c-addr u -- false ) 2drop false ; is sign-of

lf-text-private set-current
-4461 constant refused-throw
0 constant between   1 constant in-header   2 constant in-body
begin-structure /reading
  2 cells +field rd-text
  field: rd-at                  \ the text is read up to here
  field: rd-from  field: rd-to  \ the last token
  field: rd-floor               \ the stack's depth without values
  field: rd-phase
  field: rd-command             \ the command so far, a piece
  field: rd-done                \ true: it is whole
  field: rd-closing             \ true: its `end` was read
  field: rd-doc                 \ the doc comment before it, or 0
  2 cells +field rd-name        \ the name it declares
  field: rd-explicit            \ how many explicit variables its header has
  /slab +field rd-locals        \ its variables in order, texts
  field: rd-lean                \ how many Lean texts the command has
  field: rd-lean-header         \ true: one of them in its header
  /slab +field rd-why           \ the refusal's text, and its place
  field: rd-why-from
end-structure
/reading context-record: rd
: between? ( -- flag ) rd rd-phase @ between = ;   \ no command is open
: in-header? ( -- flag ) rd rd-phase @ in-header = ;

\ ---- Refusals.
: why+ ( c-addr u -- ) rd rd-why slab-append ?room ;
: refuse-at ( from -- ) rd rd-why-from ! refused-throw throw ;
: refuse ( c-addr u -- ) why+ rd rd-from @ refuse-at ;   \ at the last token
: ?refuse ( flag c-addr u -- ) rot if refuse else 2drop then ;

\ ---- Tokens.
: read-to! ( offset -- ) rd rd-at ! ;
: rest ( -- c-addr u ) rd rd-text 2@ rd rd-at @ /string ;
: offset ( c-addr -- n ) rd rd-text 2@ drop - ;
: read-to-here ( c-addr u -- ) drop offset read-to! ;   \ what is before it is read
: span ( from to -- c-addr u ) over - rd rd-text 2@ drop rot + swap ;
: here-place ( -- from to ) rd rd-from cell-pair@ ;   \ of the last token
: the-token ( -- c-addr u ) here-place span ;
\ A name between « and » may hold blanks: the token goes on to the last ».
: quote-open? ( c-addr u -- flag )
  begin s" «" search while 2 /string s" »" search 0= if 2drop true exit then 2 /string
  repeat 2drop false ;
: quote-ended ( c-addr u -- c-addr u' )   \ to the end of the token that has the next »
  drop rest s" »" search 0= s" no » ends this name" ?refuse
  2 /string 2dup lfa-word-end nip + over - ;
: token! ( c-addr u -- ) over offset rd rd-from ! + offset dup rd rd-to ! read-to! ;
: ?shown ( c-addr u -- )
  lfa-bad-offset 0< 0=
  s" this word holds a character that does not show, or bytes that are not UTF-8"
  ?refuse ;
: next-token ( -- c-addr u )
  rest lfa-token-of 2dup token!
  begin 2dup quote-open? while quote-ended 2dup token! repeat
  2dup ?shown ;
\ Whether a token begins as Lean's names do; what does not is a sign.
: name? ( c-addr u -- flag )
  dup 0= if nip exit then  2dup s" «" string-prefix? if 2drop true exit then
  lean-char drop lean-id-first? ;
\ Whether all of a token is one name: letters, digits and dots, anything between « and ».
$ab constant quote-opens   $bb constant quote-closes
: name-step ( quoted? code -- quoted?' flag )
  dup quote-opens = if 2drop true true exit then
  dup quote-closes = if 2drop false true exit then
  over if drop true else dup [char] . = swap lean-id-rest? or then ;
: all-name? ( c-addr u -- flag )
  false begin over while >r 2dup lean-char swap r> swap name-step 0= if
    2drop 2drop false exit then >r /string r> repeat 2drop drop true ;
: ?all-name ( c-addr u -- )
  all-name? if exit then
  s" this is not one name: put blanks between names and signs," why+
  s"  or write Lean text in lean[ and ]lean" refuse ;
: here-token ( -- p ) the-token here-place token ;
\ A token of Lean's that a word of the text stands for, at that word's place.
: stands-for ( c-addr u -- p ) here-place token ;

\ ---- Values: pieces on the data stack, above the floor.
: values ( -- n ) depth rd rd-floor @ - ;
: count+ ( n -- ) n>decimal why+ ;
: refuse-few ( needed there -- )
  s" a value is missing: '" why+ the-token why+ s" ' takes " why+ swap count+
  s" , and " why+ count+ s"  stand before it" refuse ;
: ?values ( n -- ) values 1- 2dup > if refuse-few then 2drop ;
: ?open ( -- )
  between? s" a command begins with theorem, def or lean[" ?refuse ;
\ A function's argument, and a command's term or type.
: argument ( p -- p' ) level-max nothing placed ;
: alone ( p -- p' ) 0 nothing placed ;
: applied ( f arg -- p )
  level-lead closed whole rot level-lead nothing placed part+ swap argument part+ ;
\ f with the n values below it as its arguments, the first the deepest.
: applied-to ( v1 .. vn f n -- p )
  dup 0= if drop exit then
  level-lead closed whole swap 0 ?do rot argument +part loop swap +part ;
: signed ( a b level left right -- p )
  {: a b level left right :}  b right nothing placed {: b' :}
  level right b' piece-end min whole
  a left level placed part+ here-token part+ b' part+ ;

\ ---- Names: which are the command's own, and how many values one takes.
: named-at? ( c-addr u slab k -- c-addr u slab flag )
  {: a u slab k :}  a u slab  k slab slab-at 2@ a u lfa-token= ;
: name-in? ( c-addr u slab -- flag ) dup slab-count ['] named-at? any? nip nip nip ;
: ?one-count ( n -- n )
  dup takes-two <> if exit then
  s" two opened namespaces have this name, with other numbers of values:" why+
  s"  write its full name" refuse ;
: own-name? ( c-addr u -- flag ) rd rd-name 2@ lfa-token= ;
\ (h.symm of a variable h is Lean's to read: it takes nothing either.)
: variable? ( c-addr u -- flag ) dotted-first rd rd-locals name-in? ;
: takes ( c-addr u -- n )
  2dup variable? if 2drop 0 exit then
  2dup own-name? if 2drop rd rd-explicit @ exit then
  takes-of ?one-count 0 max ;   \ (one that nobody knows takes none)
: name-value ( v1 .. vn c-addr u -- v )
  ?open takes >r r@ ?values here-token r> applied-to ;
: refuse-sign ( c-addr u -- )
  s" '" why+ why+
  s" ' is no word of a LeanForth text, no name, and no sign between two values" refuse ;
: sign-value ( a b c-addr u -- v )
  ?open 2dup sign-of 0= if refuse-sign then
  {: level left right :} 2drop  2 ?values level left right signed ;
\ A token that is a value as it stands: a number, _, Prop, Type.
: itself ( -- v ) ?open here-token ;
: name-token ( "name" -- c-addr u )
  next-token 2dup name? 0= s" a name must stand here" ?refuse  2dup ?all-name ;

\ ---- Declarations.
: command+ ( p -- ) rd rd-command @ swap part+ rd rd-command ! ;
: none-taken ( -- ) 0 0 rd rd-name 2! 0 rd rd-explicit !
  rd rd-locals slab-clear ;
\ (The next command is then read from this word on.)
: ?closed ( -- )
  between? if exit then
  rd rd-from @ read-to!
  s" '" why+ rd rd-name 2@ why+ s" ' is not closed: 'end " why+ rd rd-name 2@ why+
  s" ' is missing before this word" refuse ;
: command-new ( -- )
  0 closed whole rd rd-command !  rd rd-doc cell-take ?dup if command+ then ;
\ theorem and def ( "name" -- )
: declaration ( "name" -- )
  ?closed none-taken command-new here-token command+
  name-token rd rd-name 2! here-token command+  in-header rd rd-phase ! ;
: ?header ( -- )
  ?open in-header? 0= s" a variable of the declaration stands before its ':='" ?refuse ;
: binder-new ( T -- T binder ) level-max closed whole s" (" stands-for part+ ;
: binder-name ( binder c-addr u -- binder )
  rd rd-locals slab-2push ?room  1 rd rd-explicit +!  here-token part+ ;
: untyped? ( T -- flag ) piece-text s" _" lfa-token= ;
\ (Nothing stands for the colon: it has the place of the type.)
: typed ( p T -- p ) >r s" :" r@ piece-place drop dup token part+ r> alone part+ ;
: binder-done ( T binder -- )
  over untyped? if nip else swap typed then  s" )" stands-for part+ command+ ;
: binder ( T "name" -- ) ?header 1 ?values binder-new name-token binder-name binder-done ;
: ?names ( n -- ) rd rd-explicit @ = s" a name must stand between the brackets" ?refuse ;
: binder-names ( binder "names ]" -- binder )
  begin next-token 2dup s" ]" lfa-token= 0= while
    2dup name? 0= s" only names stand here, up to ']'" ?refuse 2dup ?all-name binder-name
  repeat 2drop ;
: binders ( T "names ]" -- )
  ?header 1 ?values rd rd-explicit @ >r binder-new binder-names r> ?names binder-done ;
\ One value or none is on the stack, else the first is one too many: its place is told.
: ?at-most-one ( v1 .. vn c-addr u -- v1 .. vn )
  2>r values 2 < if 2r> 2drop exit then
  s" this value is left over: " why+ 2r> why+ values 1- pick piece-place drop refuse-at ;
: assigned ( | T -- )   \ :=
  ?header s" one statement at most stands before ':='" ?at-most-one
  values if rd rd-command @ swap typed drop then
  here-token command+ in-body rd rd-phase ! ;
: ?in-body ( -- )
  between? s" no command is open that this could end" ?refuse
  in-header? s" ':=' and a value are missing before 'end'" ?refuse ;
: ?own-end ( c-addr u -- )
  own-name? if exit then  s" this must be '" why+ rd rd-name 2@ why+
  s" ', the name of the command that is open" refuse ;
: ended ( v "name" -- )   \ end
  true rd rd-closing !  ?in-body
  s" one value stands before 'end'" ?at-most-one 1 ?values alone command+
  name-token ?own-end  true rd rd-done ! ;

\ ---- Lean text, and comments.
\ From the place `from`, blanks at both ends left out.
: lean-span ( from to -- p )
  over - >r rd rd-text 2@ drop + r> lfa-trim
  dup 0= s" no Lean text stands between these two words" ?refuse
  over offset 2dup + lean-token ;
\ Reads on over the word c-addr u: where it stands.
: found-ahead ( "text" c-addr u -- from true | false )
  {: a u :} begin rest lfa-token-of dup while
    2dup + offset read-to! 2dup a u lfa-token= 0= while 2drop repeat
    drop offset true exit then  2drop false ;
\ The Lean text up to that word, a piece.
: lean-to ( "text" c-addr u -- p )
  2dup here-place {: a u from to :}
  found-ahead if to swap lean-span exit then
  s" no " why+ a u why+ s"  ends this Lean text" why+ from refuse-at ;
: whole-command ( p -- ) command-new command+ true rd rd-done ! ;
\ A command of Lean's where none is open, else a value.
: lean-text ( "text" c-addr u -- | v )
  1 rd rd-lean +!  in-header? if true rd rd-lean-header ! then
  between? if none-taken lean-to whole-command else lean-to then ;
: line-skipped ( -- ) rest text-line-end drop rd rd-at +! ;
\ A comment's end, the comments inside it passed over: the text after it.
: comment-sign ( c-addr u -- n )   \ 1 where one begins, -1 where one ends, else 0
  2dup s" /-" string-prefix? if 2drop 1 exit then s" -/" string-prefix? ;
: comment-step ( n c-addr u -- n' c-addr' u' )
  2dup comment-sign {: a u sign :}  sign +  a u sign 0<> 1 and 1+ /string ;
: comment-rest ( c-addr u -- c-addr' u' flag )   \ false: it does not end
  1 -rot begin 2 pick over 0<> and while comment-step repeat rot 0= ;
: comment-skipped ( -- )
  rest comment-rest 0= if 2drop s" no -/ ends this comment" refuse then
  read-to-here ;
: comment-piece ( -- p )
  here-place comment-skipped drop rd rd-at @ lean-span ;
: doc-comment ( -- )
  ?closed comment-piece rd rd-doc ! ;
: module-comment ( -- ) ?closed none-taken comment-piece whole-command ;

\ ---- One command.
: spelling ( c-addr u -- xt | 0 ) lf-spellings name-table-value ;
: token-run ( i*v c-addr u -- j*v )
  2dup spelling ?dup if nip nip execute exit then
  2dup decimal-digits? if 2drop itself exit then
  2dup name? if 2dup ?all-name name-value else sign-value then ;
: ?finished ( -- )
  between? rd rd-doc @ 0= and if exit then
  s" the text ends inside '" why+ rd rd-name 2@ why+ s" '" refuse ;
: command-made ( -- flag )   \ false: the text has ended
  begin rd rd-done @ 0= while
    next-token dup 0= if 2drop ?finished false exit then token-run
  repeat true ;
\ After a refusal: behind the command's `end NAME`, or at the next word that begins a
\ command. Comments, and in an open declaration Lean text, are passed over; one that does
\ not end takes all.
defer command-begins? ( c-addr u -- flag )     \ both in rows.fs
defer passed-over? ( "text" c-addr u -- flag )
: end-passed? ( c-addr u -- flag )
  s" end" lfa-token= dup if rest lfa-token-of + offset read-to! then ;
: recovering ( -- )
  begin rest lfa-token-of dup while
    2dup command-begins? if read-to-here exit then
    2dup token! 2dup passed-over? if 2drop else end-passed? if exit then then
  repeat 2drop ;
\ (A second refusal on the way is not told: the first one's text and place stay.)
: recovered ( -- )
  rd rd-closing @ if the-token end-passed? drop exit then
  rd rd-why slab-count rd rd-why-from @ 2>r  ['] recovering catch
  2r> rd rd-why-from ! rd rd-why slab-cut
  dup refused-throw = if drop rd rd-text 2@ nip read-to! else throw then ;
: slabs-ready ( -- )
  2 cells rd rd-locals slab-ready  1 chars rd rd-why slab-ready  rd rd-why slab-clear ;
: reading-new ( c-addr u from -- )
  slabs-ready pieces-clear read-to! 2dup rd rd-text 2! pieces-text!
  0 rd rd-lean !  false rd rd-lean-header !
  between rd rd-phase !  false rd rd-done !  false rd rd-closing !  0 rd rd-doc !
  none-taken ;
: refused ( code -- ) dup refused-throw <> if throw then drop recovered ;
\ ---- The bytes of a whole text.
\ (Lean's reader of files puts U+FFFD for each byte that is not UTF-8.)
: replaced-byte ( c-addr u -- n | -1 )
  over >r s\" \xef\xbf\xbd" search nip r> swap if - else 2drop -1 then ;
: line-bad ( c-addr u -- n | -1 )   \ the first of either
  2dup text-line-end >r nip r> if text-cr-drop then
  2dup lfa-bad-offset -rot replaced-byte  2dup or 0< if max else min then ;
: line-behind ( c-addr u from -- from' )
  dup >r /string text-line-end drop 1+ r> + ;
lf-text set-current
: bad-place ( c-addr u -- from | -1 )
  {: a u :} 0 begin dup u < while
    a u 2 pick /string line-bad dup 0< 0= if + exit then
    drop a u rot line-behind repeat drop -1 ;
: command-read ( c-addr u from -- n )
  reading-new depth rd rd-floor !
  ['] command-made catch ?dup if refused text-refused exit then
  if text-command else text-ended then ;
: command-text ( -- c-addr u ) rd rd-command @ made-text ;
: command-name ( -- c-addr u ) rd rd-name 2@ ;
: read-to ( -- offset ) rd rd-at @ ;
: refusal ( -- c-addr u from ) rd rd-why slab-data rd rd-why-from @ ;
: command-place ( -- from ) rd rd-name 2@ drop offset ;
: variables-each ( i*x xt -- j*x ) rd rd-locals slab-each ;
: lean-parts ( -- n ) rd rd-lean @ ;
: header-lean? ( -- flag ) rd rd-lean-header @ ;
text-close
base !   \ the BASE this file was loaded with
