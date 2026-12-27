\ Unit tests of src/lib/macro.fs, short words compiled in place: the word defined and its
\ uses (compiled, interpreted, ticked, postponed, nested, over several lines, in another
\ search order), the word of the same name defined before, each name a body may not hold,
\ malformed definitions, and the entries a table of such words is made of. The refusals were
\ tests/rt/inline.fs's and forms.fs's before the word moved to the library (2026-12-26);
\ those keep the runtime's own table.
include ../support/tester.fs
hex require ../../src/lib/macro.fs base @ decimal constant base-after-load
T{ base-after-load -> 16 }T
\ A THROW's code, interpreting again (a definition cut short leaves the host compiling, and
\ the rest of this file, its tests too, would be compiled and never run).
: refused ( i*x xt -- code ) catch >r postpone [ depth 0 ?do drop loop r> ;

\ ---- A word and its uses: compiled, interpreted, by its xt, postponed.
macro: twice ( n -- 2n ) 2* ;macro
: quad ( n -- 4n ) twice twice ;
: ticked ( n -- 2n ) ['] twice execute ;
: twice, ( -- ) postpone twice ; immediate
: later ( n -- 2n ) twice, ;
T{ 5 quad 5 twice 5 ' twice execute 5 ticked 5 later -> 20 10 10 10 10 }T
\ An IF, a literal and another such word in a body; both of its ways.
macro: by-sign ( n a b -- a|b ) rot 0< if drop else nip then ;macro
macro: sign-10 ( n -- 10|20 ) twice 10 10 twice by-sign ;macro
: signs ( -- x y ) -1 sign-10 1 sign-10 ;
T{ signs -7 sign-10 7 sign-10 -> 10 20 10 20 }T
\ Over several lines, with a comment in the body that holds the end and a refused name.
macro: over-lines ( x -- y )  \ skipped: 7 + ;macro exit
  1+

  2* ;macro 3 over-lines constant eight   \ the rest of the last line is read as usual
T{ eight 4 over-lines -> 8 10 }T
\ A body's loop that is its own.
macro: halvings ( u -- n ) 0 swap begin dup while 2/ swap 1+ swap repeat drop ;macro
: halved ( -- n n ) 8 halvings 0 halvings ;
T{ halved -> 4 0 }T

\ ---- What a body's names mean: the words found where NAME is defined.
wordlist constant hostile
: other ( n -- n' ) 1+ ;
macro: through-other ( n -- n' ) other ;macro
get-current hostile set-current : other ( n -- n' ) 100 + ; : 2* ( n -- 0 ) drop 0 ; set-current
: in-hostile ( -- a b ) [ hostile order+ ] 5 through-other 5 twice [ order- ] ;
T{ in-hostile -> 6 10 }T
\ NAME in its own body is the word defined before.
: grow ( n -- n' ) 1+ ;
macro: grow ( n -- n' ) grow grow ;macro
: grown ( n -- n' ) grow ;
T{ 5 grown 5 grow -> 7 7 }T

\ ---- In place where in-place? says so: the word met is not entered. The compilation word
\ list and BASE stay.
macro: my-depth ( -- addr ) rp@ ;macro
: around ( -- flag ) rp@ my-depth = ;
T{ around -> in-place? }T
hex macro: ten ( -- n ) 10 ;macro decimal
: ten-used ( -- n ) ten ;
T{ get-current macro: in-current ( -- 1 ) 1 ;macro get-current = ten ten-used -> true 16 16 }T

\ ---- Refused, each with macro-unsafe and nothing defined: what belongs to the word around
\ the body, and what reads the source after it.
: refused-text ( c-addr u -- code ) ['] evaluate refused ;
: refused-body ( c-addr u -- code )
  s" macro: zz-no ( -- ) dup " pad place pad +place s"  1 ;macro" pad +place pad count refused-text ;
variable wrongly   \ the bodies not refused so
variable tried
: bodies-of ( "name1 .. namen" -- )
  begin parse-name dup while refused-body macro-unsafe <> 1 and wrongly +! 1 tried +! repeat 2drop ;
s" bodies-of ; exit ?exit ;s recurse EXIT Recurse >r r> r@ rdrop 2>r 2r> 2r@ 2rdrop" evaluate
s\" bodies-of n>r nr> i i' j k R> unloop leave ?leave {: { >l lp@ lp! ] ,\"" evaluate
T{ tried @ -> 32 }T
\ And every immediate word but the control flow, where a use compiles the body: the host's
\ own and one of a program's.
[defined] set-optimizer [if]
: reads-on ( "name" -- ) parse-name 2drop ; immediate
s" bodies-of ( .( [char] ['] postpone [compile] to is [is] [ [defined] does> [:" evaluate
s\" bodies-of ;] assert( literal action-of s\" .\" c\" abort\" s\\\" reads-on READS-ON" evaluate
T{ tried @ -> 56 }T
\ A name longer than a counted string holds, 300 characters.
: long-body ( -- addr u )
  here s" macro: zz-no ( -- ) " bytes, 300 0 do [char] a c, loop s"  ;macro" bytes, here over - ;
T{ long-body refused-text -> macro-unsafe }T
[then]
T{ wrongly @ -> 0 }T
T{ s" zz-no" get-current search-wordlist -> 0 }T
\ Malformed: no stack comment, one never closed, no ;macro (each an abort), an unknown word.
T{ s" macro: zz-no 1 + ;macro" refused-text -> -2 }T
T{ s" macro: zz-no ( a -- b" refused-text -> -2 }T
T{ s" macro: zz-no ( a -- b ) 1 +" refused-text -> -2 }T
T{ s" macro: zz-no" refused-text -> -2 }T
T{ s" macro: zz-no ( -- ) no-such-word ;macro" refused-text -> -13 }T
T{ s" zz-no" get-current search-wordlist -> 0 }T
\ The word still works after a refusal, from a text too, the text's rest read after it.
T{ 4 s" macro: plus-3 ( n -- n' ) 3 + ;macro plus-3 1+" evaluate -> 8 }T

\ ---- An entry alone, for a table: its parts, fields laid down after it, its definition.
: entry: ( x "macro" -- x-addr entry ) macro-read here rot , swap ;
77 entry: zz-add ( a b -- c ) 2* \ twice b
  + ;macro constant an-entry constant its-field
T{ an-entry macro-name s" zz-add" compare an-entry macro-body s"  2* +" compare -> 0 0 }T
T{ an-entry macro-source s" : zz-add 2* + ;" compare an-entry macro-arity -> 0 2 1 }T
T{ its-field @ its-field an-entry - -> 77 /macro }T
T{ s" zz-add" get-current search-wordlist -> 0 }T
an-entry macro-define
: added ( -- n ) 3 4 zz-add ;
T{ added 3 4 zz-add -> 11 11 }T
\ An empty body and an empty stack comment.
macro: nothing ( -- ) ;macro
: idle ( -- ) nothing nothing ;
T{ idle nothing -> }T
\ A name of the table's own in macro-words, run while a body is read and not laid down.
variable seen   : counted-here ( -- more? ) 1 seen +! true ;
s" : ?seen counted-here ;" macro-words evaluate-in
macro-read marked ( n -- n' ) ?seen 1+ ?seen ;macro macro-define
T{ 4 marked seen @ -> 5 2 }T
\ The library's trial word called, as an engine without optimizers calls it: false.
[defined] set-optimizer [if]
T{ s" macro-trial" lf-lib-private search-wordlist swap execute -> -1 false }T
[then]
\ A source that does not go back to an earlier line (as a terminal's; here a text whose line
\ number, Gforth's loadline, changes while a body is read): an abort, nothing defined.
\ Gforth 0.7.3 does not compare the line of a text.
[defined] set-optimizer [if]
s" : ?next-line 1 loadline +! true ;" macro-words evaluate-in
T{ s" macro: zz-no ( -- ) ?next-line ;macro" refused-text -> -2 }T
[then]
T{ s" zz-no" get-current search-wordlist -> 0 }T
cr .( macro.fs: all tests passed) cr
bye
