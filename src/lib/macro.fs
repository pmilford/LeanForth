\ Short words compiled in place: a colon definition whose body every later definition
\ holds instead of a call. For the words a program runs most, whose work is less than a
\ call's. A general tool with no Lean knowledge; untrusted.
\
\ macro: NAME ( in -- out ) BODY ;macro defines NAME as : NAME BODY ; does, from the
\ same source text (so a coverage count or an error names the body's own line). On
\ Gforth 1.0 COMPILE, and the text interpreter then compile BODY wherever they meet NAME
\ (its optimizer, Gforth's set-optimizer), with what lies before it, so a literal folds
\ into it. ' NAME, ['] NAME and a NAME interpreted are an ordinary word's, and POSTPONE
\ NAME compiles the body later. in-place? is false, and every use a call, on Gforth
\ 0.7.3, which has no optimizers, on the engine gforth-itc, which does not run them, and
\ while Gforth counts coverage, so that the counts are those of the source as written.
\
\ BODY's words are found when NAME is defined, in the search order there: a use compiles
\ the same code whatever the search order where it stands, and a word of NAME's own name
\ in BODY is the one defined before. The body lands inside another word, so one that
\ uses what belongs to the word around it (EXIT, RECURSE, the return stack, a loop's
\ index, locals) is refused, and so is every immediate word (S" ['] TO [DEFINED], a (
\ comment: it reads its user's source or acts on its user) but those of the control
\ flow: THROW macro-unsafe (-4104), nothing defined (Gforth 0.7.3 refuses only the words
\ named below). Not seen: such a word under another
\ name that is not immediate (an alias of >R). The stack comment is required; a body may
\ run over several lines and may hold \ comments, except at a terminal, which does not
\ give a line twice. A stack comment or a ;macro missing, or a source that does not go
\ back, aborts.
\
\ When it pays: a body of up to about six cells, on a path run very often. A longer one
\ makes every user longer and slower to compile (docs/development/RUNTIME.md, "Inline
\ forms"). What to keep a call: a word that a test or a plug-in replaces while the
\ program runs (its users hold the old body), and one whose place on the return stack
\ matters.
\
\ macro-read is the reading alone, for a table of such words (src/rt/words.fs): it lays
\ an entry down, a record ( macro-name macro-arity macro-source macro-body ) that ends
\ at HERE, so that a user may lay fields of its own after it; macro-define defines the
\ entry's NAME, in place, from the entry's text. macro-words is the word list of the
\ names a body's reader runs ( -- more? ) instead of laying them down: a table adds its
\ own, for its macro-define.
\
\ Cost: a definition reads its text twice; the entry's text stays in the dictionary (the
\ body's length and some 60 bytes); a use compiles in the time its words take.
\ State: the word lists macro-words and flow-words, filled while loading.
\ Requires portability.fs, module.fs and texts.fs (bytes, and parse-name-across).
\ Example: a word, and two uses compiled in place.
\   macro: twice ( n -- 2n ) 2* ;macro
\   : quad ( n -- 4n ) twice twice ;
\   5 quad .   \ prints: 20
\
\ Interface: macro: ;macro in-place? macro-unsafe macro-read macro-define
\ macro-name macro-arity macro-source macro-body macro-words /macro

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./portability.fs
require ./module.fs
require ./texts.fs

lf-lib-private module-open

lf-lib set-current
begin-structure /macro   \ laid down from the first field to the last, by macro-record
lf-lib-private set-current
  field: macro-end       \ the end of its text
  field: macro-outs      \ outputs of the stack comment
  field: macro-ins       \ inputs of the stack comment
  field: macro-name#     \ NAME's length
  field: macro-text      \ ": NAME BODY ;" laid down in the dictionary
end-structure

lf-lib set-current
-4104 constant macro-unsafe   \ THROW code: a body that would act on the word around it
wordlist constant macro-words
\ Whether a use compiles the body (header).
[defined] set-optimizer [if]
lf-lib-private set-current
\ A trial, for the engine that keeps an optimizer and calls the word all the same
\ (gforth-itc): MACRO-TRIAL gives false, and its optimizer compiles true.
:noname ( xt -- ) drop postpone true ;
: macro-trial ( -- flag ) false ; set-optimizer
: macro-trial-used ( -- flag ) macro-trial ;
lf-lib set-current
macro-trial-used [defined] coverage? [if] coverage? 0= and [then] constant in-place?
[else] false constant in-place? [then]
lf-lib-private set-current

\ ---- Reading: the words of a stack comment up to ")", counted before and after "--".
: comment-word ( ins outs after? addr u -- ins outs after? )
  s" --" compare 0= if drop true exit then
  if 1+ true else swap 1+ swap false then ;
: stack-counts ( "comment" -- ins outs )
  parse-name s" (" compare abort" macro: needs a stack comment"
  0 0 false begin parse-name-across dup 0= abort" ) missing"
  2dup s" )" compare while comment-word repeat 2drop drop ;
\ What the reader runs: a \ skips its line, ;macro ends the body, and a refused name
\ throws.
: line-skipped ( "comment" -- true ) source nip >in ! true ;
: body-refused ( -- ) macro-unsafe throw ;
s" : \ line-skipped ;" macro-words evaluate-in
s" : ;macro false ;" macro-words evaluate-in
: refuse-name ( c-addr u -- )
  here -rot s" : " bytes, bytes, s"  body-refused ;" bytes, here over -
  macro-words evaluate-in ;
: refuse: ( "name1 .. namen" -- ) begin parse-name dup while refuse-name repeat 2drop ;
\ The words, not all immediate, that end the word around a body, use its return stack,
\ loop or locals, read the source after them or leave compiling.
s" refuse: ; exit ?exit ;s recurse >r r> r@ rdrop 2>r 2r> 2r@ 2rdrop n>r nr>" evaluate
s\" refuse: i i' j k unloop leave ?leave {: { >l lp@ lp! ] ,\"" evaluate
\ An immediate word acts on the word around the body or reads the source, so each is
\ refused but those of the control flow, which a body opens and closes itself, and CHARS
\ (it does nothing, and is immediate on Gforth 1.0). Not on Gforth 0.7.3, where a use is
\ a call and FIND calls the words of a structure's fields immediate.
wordlist constant flow-words
: flow: ( "name1 .. namen" -- )
  begin parse-name dup while flow-words ['] create named-in repeat 2drop ;
s" flow: if else then ahead begin while repeat until again chars" evaluate
s" flow: case of endof endcase do ?do loop +loop" evaluate
\ The name, of at most 255 characters, is a counted string at HERE while FIND reads it.
: immediate-name? ( addr u -- flag )
  here dup 2swap text, find nip 1 = swap here - allot ;
: flow-word? ( addr u -- flag ) flow-words search-wordlist dup if nip then 0<> ;
[defined] set-optimizer [if]
: laid-word? ( addr u -- flag )
  dup 255 > if 2drop false exit then
  2dup immediate-name? if flow-word? else 2drop true then ;
[else] : laid-word? ( addr u -- true ) 2drop true ; [then]
: word, ( addr u -- ) s"  " bytes, bytes, ;
: body-word? ( addr u -- more? )
  2dup macro-words search-wordlist if nip nip execute exit then
  2dup laid-word? 0= if body-refused then word, true ;
: body, ( "body ;macro" -- )
  begin parse-name-across dup 0= abort" ;macro missing" body-word? 0= until ;
: name, ( addr u -- ) s" : " bytes, bytes, ;
: macro-record ( start name# ins outs -- entry )
  here align here >r , , , , , r> ;

lf-lib set-current
\ Lay down the entry of the definition that follows in the source (header).
: macro-read ( "name" "comment" "body ;macro" -- entry )
  align here parse-name tuck name, stack-counts body, s"  ;" bytes, macro-record ;
\ An entry's parts: its text ": NAME BODY ;", NAME, BODY and the stack comment's counts.
: macro-source ( entry -- addr u ) dup macro-text @ swap macro-end @ over - ;
: macro-name ( entry -- addr u ) dup macro-text @ 2 chars + swap macro-name# @ ;
: macro-body ( entry -- addr u ) dup macro-source rot macro-name# @ 2 + /string 2 - ;
: macro-arity ( entry -- ins outs ) dup macro-ins @ swap macro-outs @ ;

\ ---- Defining: the optimizer of an entry's body, made before NAME exists, and given to
\ the word defined last. 0 and nothing where a use is a call.
lf-lib-private set-current
in-place? [if]
: macro-optimizer ( entry -- xt )
  here swap s" :noname drop ]]" bytes, macro-body bytes, s"  [[ ;" bytes, here over -
  evaluate ;
: in-place ( xt -- ) set-optimizer ;
[else]
: macro-optimizer ( entry -- 0 ) drop 0 ;
: in-place ( 0 -- ) drop ;
[then]
lf-lib set-current
: macro-define ( entry -- ) dup macro-optimizer >r macro-source evaluate r> in-place ;
\ Read the definition, then go back and compile it from the source.
: macro: ( "name" "comment" "body" -- xt colon-sys )
  save-input macro-read macro-optimizer >r
  restore-input abort" macro: the source cannot be read again" r> : ;
: ;macro ( xt colon-sys -- ) postpone ; in-place ; immediate

module-close
base !   \ the BASE this file was loaded with
