\ The words of a LeanForth text: they read one command and make Lean's text of it (docs/
\ design/LEANFORTH_TEXT.md, sections 3 to 5; docs/user/LF_TEXT.md for who writes such a
\ text). Untrusted: Lean's parser and elaborator read what they make, and LeanForth's
\ kernel checks the result. The words for variables and brackets are in open.fs, those of
\ whole commands in command.fs; rows.fs loads all.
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
\   acts-each ( i*x xt -- j*x )  the words that can change what later ones mean
\   picture-parts ( -- n )  how many quotations in Lean's order, `[[ ]], without a program
\   lean-parts ( -- n )  how many lean[ ]lean the command has; header-lean? ( -- flag )
\       whether one stands before its `:=`
\   bad-place ( c-addr u -- from | -1 )  of a whole text: the first character that does
\       not show or turns the text round, a CR that ends no line, or bytes that are not
\       UTF-8
\
\ Example, with sign-of and takes-of as tests/text/read.fs has them:
\   s" theorem t  Nat explicit: a  a a =  :=  a rfl'  end t" 0 command-read .
\   command-text type     \ prints 1 theorem t ( a : Nat ) : a = a := rfl' a
\
\ State: one record in the task's context, rd, of the command being read. Of it only the
\ names that the file made signs (rd-own-signs) are asked for by later commands. Memory
\ that runs out THROWs text-full. The words run inside command-read alone, whose stack
\ floor they count from. No recursion.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./piece.fs
require ./scopes.fs
require ../lib/decimal.fs
require ../lib/find.fs
require ../lib/name-table.fs
require ../lib/sort.fs
require ../core/lean-chars.fs
require ../author/source.fs

text-open
lf-text set-current
\ The words of a LeanForth text; case counts.
name-table: lf-spellings
: spelling ( c-addr u -- xt | 0 ) lf-spellings name-table-value ;
\ A row of that table: a word of the text, and the word here that it runs.
: spelled ( xt "spelling" -- ) parse-name lf-spellings name-entry , ;
0 constant text-ended  1 constant text-command  2 constant text-refused
-1 constant takes-unknown      \ no constant has the name
-2 constant takes-two          \ two opened namespaces have it, with other counts
\ What a library name takes: a count, or one of the two above.
defer takes-of ( c-addr u -- n )
:noname ( c-addr u -- n ) 2drop takes-unknown ; is takes-of
\ A name in a pattern is a variable of what stands behind it, whatever else the library
\ calls so, but for those that Lean keeps in patterns: constructors, and @[match_pattern].
defer pattern-variable? ( c-addr u -- flag )   \ of a name of one part
:noname ( c-addr u -- false ) 2drop false ; is pattern-variable?
\ How a notation binds that is no sign between two values: its level is left, and in
\ rd-levels the least of each of its operands, in order (level+); in rd-signs its signs
\ (sign+), with a mark for each operand. c-addr u is the last
\ part of the name of its kind, without `term` before it; without `term_` when no other _
\ is in it: ‖_‖ ⁻¹.
defer levels-of ( c-addr u -- level true | false )
:noname ( c-addr u -- false ) 2drop false ; is levels-of
\ How a sign between two values binds: its own level, and the least its sides may have.
defer sign-of ( c-addr u -- level left right true | false )
:noname ( c-addr u -- false ) 2drop false ; is sign-of

lf-text-private set-current
-4461 constant refused-throw
0 constant between   1 constant in-header   2 constant in-body   3 constant in-variables
4 constant in-end   \ only `end NAME` is missing
1 constant of-pattern   2 constant of-actions   \ simproc_decl, initialize
begin-structure /binding
  field: binding-by             \ where the word begins that binds it, -1: nobody says so
  field: binding-from           \ where the name begins in the text
  field: binding-home           \ where the variable was given: there too, but for the x
                                \ of x do-to:= where do-mut:= gave it
  field: binding-some           \ true: of p | q, and not in each of them
end-structure
begin-structure /reading
  2 cells +field rd-text
  field: rd-begun               \ where the reading of the command began
  field: rd-at                  \ the text is read up to here
  field: rd-from  field: rd-to  \ the last token
  field: rd-running             \ where the word that runs begins; it can read tokens
  field: rd-floor               \ the stack's depth without values
  field: rd-phase
  field: rd-command             \ the command so far, a piece
  field: rd-done                \ true: it is whole
  field: rd-closing             \ true: its `end` was read
  field: rd-before              \ what stands before its first word, `protected`; or 0
  2 cells +field rd-name        \ the name that its `end` repeats
  field: rd-declares            \ true: it declares a constant of that name
  field: rd-record              \ not 0: a structure, or an inductive type (arms.fs)
  field: rd-valueless           \ true: it can end behind its type
  field: rd-form                \ what its header has: a type, of-pattern, of-actions
  field: rd-explicit            \ how many explicit variables its header has
  field: rd-optional            \ true: another one has a value of its own
  /slab +field rd-locals        \ the variables that can be named here in order, texts
  /slab +field rd-bound         \ the names that words of the text bind, /binding each
  field: rd-outer               \ how many of them, the oldest, stand before the command
  field: rd-hidden              \ how many of them, the oldest, cannot be named here
  field: rd-patterned           \ true: in a pattern, whose own names take no values
  /slab +field rd-opened        \ the variables and brackets still open (open.fs)
  /slab +field rd-openings      \ the namespaces that `open A in` before it opens
  field: rd-lean                \ how many Lean texts the command has
  field: rd-pictures            \ how many quotations in Lean's order
  field: rd-lean-header         \ true: one of them in its header
  /slab +field rd-acts          \ what in it can change what later words mean (act+)
  /sorter +field rd-act-sorter  \ puts them in the text's order
  /slab +field rd-attributes    \ where each attribute in words begins
  /slab +field rd-levels        \ what the operands of a notation need at least
  /slab +field rd-signs         \ its signs in a row, a mark for each operand
  /slab +field rd-own-signs     \ names that a notation of the file made signs: from, to
  /slab +field rd-word          \ the word of one that binds a variable (binding.fs)
  /slab +field rd-why           \ the refusal's text, and its place
  field: rd-why-from
end-structure
/reading context-record: rd
\ A namespace that `open A in` or `open-scoped[ A ] in` opens for this command.
begin-structure /opening
  2 cells +field og-name   \ as the text has it
  field: og-names          \ true: its names are open too, and not its signs alone
end-structure
\ A variable or a bracket that is open: the values above it alone can be taken.
begin-structure /opened
  field: op-piece      \ the variable, or some of one type; 0: a bracket
  field: op-floor      \ the stack's floor before it
  field: op-locals     \ how many names there were before its own
  field: op-hidden     \ how many of them could not be named before
  field: op-patterned  \ whether it stands in a pattern
  field: op-takes      \ how many values it adds to those of a declaration
  field: op-style      \ the signs around it; 0 for none: var: x
  field: op-within     \ true: opened in a set, or below something: ∀ x ∈ s
  field: op-at         \ where the word that opened it begins
  field: op-head       \ what stands before a block of steps, or a list; steps.fs
  field: op-steps      \ the block itself, or 0
  field: op-only       \ true: the block takes alternatives or fields, and no steps
  field: op-typed      \ true: a fact or a field has its type
  field: op-noted      \ true: <;> waits for a step; a list has a setting; a fact its :=
  field: op-fitting    \ true: if:[ opened it, whose names are the first value's only
  2 cells +field op-word   \ the fact's name, for its `end`; the pattern of do-let[
  field: op-acts       \ true: the block takes actions of a program; actions.fs
  field: op-names      \ how many names of conditions hold in it, up to `then`
  field: op-first      \ the first line of the action whose part this block is
  2 cells +field op-compound   \ first and last line of the newest one that is closed
end-structure
: between? ( -- flag ) rd rd-phase @ between = ;   \ no command is open
: in-header? ( -- flag ) rd rd-phase @ in-header = ;

\ ---- Refusals.
: why+ ( c-addr u -- ) rd rd-why slab-append ?room ;
: refuse-at ( from -- ) rd rd-why-from ! refused-throw throw ;
: refuse ( c-addr u -- ) why+ rd rd-from @ refuse-at ;   \ at the last token
: ?refuse ( flag c-addr u -- ) rot if refuse else 2drop then ;
: dot-open+ ( -- )
  s" a sign or an argument goes around this, which has a · that no parentheses close:"
  why+  s"  write parens where its function ends" why+ ;
:noname ( p -- )
  dup piece piece-member @
  if s" 'for:' or 'for:[' stands behind this list" why+ else dot-open+ then
  piece-place drop refuse-at ; is unfinished

\ ---- What can change the meaning of the words after it: pairs, its place and how it can.
\ That is as a word, or as an attribute; one that is named-only does not say by itself
\ that one of Lean's tables changes: if one did, that is told beside it (cli/text.fs).
lf-text set-current
0 constant by-word   -1 constant by-attribute   1 constant named-only
lf-text-private set-current
: act-at ( from how -- ) rd rd-acts slab-2push ?room ;
: noted-there ( flag from a-addr -- flag' from )
  {: flag from a :}  a 2@ drop from = flag or  from ;
: act-noted? ( from -- flag )   \ the word at that place is named already
  false swap ['] noted-there rd rd-acts slab-each drop ;
: act+ ( -- ) rd rd-from @ by-word act-at ;     \ the last token can
: attribute-read ( -- ) rd rd-from @ rd rd-attributes slab-push ?room ;
: lean-counted ( -- ) 1 rd rd-lean +! ;
: lean-begun ( -- ) lean-counted act+ ;         \ it opens a Lean text

\ ---- Tokens.
: read-to! ( offset -- ) rd rd-at ! ;
: rest ( -- c-addr u ) rd rd-text 2@ rd rd-at @ /string ;
: offset ( c-addr -- n ) rd rd-text 2@ drop - ;
: read-to-here ( c-addr u -- ) drop offset read-to! ;   \ what is before it is read
: span ( from to -- c-addr u ) over - rd rd-text 2@ drop rot + swap ;
: here-place ( -- from to ) rd rd-from cell-pair@ ;   \ of the last token
: the-token ( -- c-addr u ) here-place span ;
\ A token that is not closed goes on over blanks: a name between « and » to the last »,
\ and NAME.{u, v} to its }. (In '«' the sign is a character.)
: unclosed? ( c-addr u -- flag )
  begin s" «" search while 2 /string s" »" search 0= if 2drop true exit then 2 /string
  repeat 2drop false ;
: quote-open? ( c-addr u -- flag )
  2dup s" '" string-prefix? if 2drop false else unclosed? then ;
: universes-open? ( c-addr u -- flag )
  s" .{" search if s" }" search nip nip 0= else 2drop false then ;
\ To the end of the token behind it that has c-addr2 u2 in it; false: there is none.
: to-next ( c-addr u c-addr2 u2 -- c-addr u' flag )
  {: a u b v :}  rest b v search 0= if 2drop a u false exit then
  v /string 2dup lfa-word-end nip + a - a swap true ;
: quote-ended ( c-addr u -- c-addr u' )
  s" »" to-next 0= s" no » ends this name" ?refuse ;
: universes-ended ( c-addr u -- c-addr u' )
  s" }" to-next 0= s" no } ends these universes" ?refuse ;
: token! ( c-addr u -- ) over offset rd rd-from ! + offset dup rd rd-to ! read-to! ;
: ?shown ( c-addr u -- )
  lfa-bad-offset 0< 0=
  s" this word holds a character that does not show, or bytes that are not UTF-8"
  ?refuse ;
: all-of-token ( c-addr u -- c-addr u' )
  begin 2dup quote-open? while quote-ended 2dup token! repeat
  2dup universes-open? if universes-ended 2dup token! then ;
: next-token ( -- c-addr u ) rest lfa-token-of 2dup token! all-of-token 2dup ?shown ;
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
: name-size ( c-addr u -- n )   \ how much of its front can stand in a name
  0 false {: a u n quoted? :}  begin n u < while
    a u n /string lean-char {: code size :}
    quoted? code name-step swap to quoted?  0= if n exit then  n size + to n
  repeat n ;
: all-name? ( c-addr u -- flag ) tuck name-size = ;
: one-name? ( c-addr u -- flag ) 2dup name? if all-name? else 2drop false then ;
\ xt ( i*x c-addr u -- j*x ) gets each name in a Lean text; .succ and 1x are none.
: name-or-char ( c-addr u -- n )   \ how long the name, .succ, 1x or the sign in front is
  {: a u :}  a u lean-char nip 1 max  a u name-size max ;
: names-in ( i*x c-addr u xt -- j*x )
  {: a u xt :}  begin u while
    a u name? if a  a u name-size  xt execute then
    a u 2dup name-or-char /string to u to a  repeat ;
\ The name of a step or an attribute, which can end with ! or ?.
: tactic-char? ( code -- flag )
  dup lean-id-rest? over [char] - = or over [char] ? = or swap [char] ! = or ;
: tactic-name? ( c-addr u -- flag )
  2dup name? 0= if 2drop false exit then
  begin dup while 2dup lean-char swap tactic-char? 0= if drop 2drop false exit then
    /string repeat 2drop true ;
: ?all-name ( c-addr u -- )
  all-name? if exit then
  s" this is not one name: put blanks between names and signs," why+
  s"  or write Lean text in lean[ and ]lean" refuse ;
defer variable-at ( c-addr u -- c-addr' | 0 )   \ the newest that has this name and can
                                                \ be named here: where it was bound
: variable? ( c-addr u -- flag ) variable-at 0<> ;
: as-variable? ( p -- p ) the-token variable-at over piece piece-local ! ;
: label-token ( -- p ) the-token here-place token ;   \ a name that stands for no variable
: here-token ( -- p ) label-token as-variable? ;
\ A token of Lean's that a word of the text stands for, at that word's place.
: stands-for ( c-addr u -- p ) here-place lean-sign ;

\ ---- Values: pieces on the data stack, above the floor.
: values ( -- n ) depth rd rd-floor @ - ;
: count+ ( n -- ) n>decimal why+ ;
: ?named-alone ( c-addr u -- )   \ a name of no word of the text
  2dup one-name? 0= if 2drop exit then  2dup spelling if 2drop exit then
  s" ; the name alone is ' " why+ why+ ;
: refuse-few ( needed there -- )
  s" a value is missing: '" why+ the-token why+ s" ' takes " why+ swap count+
  s" , and " why+ count+ s"  stand before it" why+
  the-token ?named-alone s" " refuse ;
: ?values ( n -- ) values 1- 2dup > if refuse-few then 2drop ;
\ No more values than n are on the stack, else the first is told as one too many.
: ?at-most ( v1 .. vm c-addr u n -- v1 .. vm )
  {: a u n :}  values n > 0= if exit then
  s" this value is left over: " why+ a u why+
  values 1- pick piece-place drop refuse-at ;
: ?older ( -- )   \ the first word of the older reader's texts (src/front/)
  the-token s" kernel-form" lfa-token=
  s" this begins an older text, which check --old-text FILE.lf reads" ?refuse ;
: ?open ( -- )
  between? if ?older then
  between? s" a command begins with a word like theorem, def, section or lean[" ?refuse ;
: next-if ( p | 0 -- p' | 0 ) dup if next-part then ;
\ A function's last argument, one with more behind it, and a command's term or type.
: argument ( p -- p' ) level-arg nothing placed ;
: argument-before ( p -- p' ) level-arg level-lead placed ;
\ (What is applied binds as a name does, but f x applied to y is f x y.)
: head ( f -- f' )
  dup piece piece-applied @ if level-lead else level-max then level-lead placed ;
: alone ( p -- p' ) 0 nothing placed ;
\ (1 f, where f has another argument with a value of its own, is all of f 1: what $ gives
\ it goes to that value. An argument by its name is one of f's.)
defer leaves-out? ( c-addr u -- flag )   \ ask.fs: whether a name has such an argument
:noname ( c-addr u -- false ) 2drop false ; is leaves-out?
: optional-left? ( c-addr u -- flag )
  2dup rd rd-name 2@ lfa-token= if 2drop rd rd-optional @ else leaves-out? then ;
: called-name ( p -- c-addr u )
  begin dup first-part ?dup while nip repeat piece-text ;
: whole-value? ( f -- flag )
  dup piece piece-called @ if called-name optional-left? else drop false then ;
: by-name? ( p | 0 -- flag )   \ its parts: ( n := ..
  dup if first-part then next-if next-if dup if piece-text s" :=" lfa-token= then ;
: applied ( f arg -- p )
  over whole-value? over by-name? 0= and if swap put-in swap then
  level-lead closed whole application
  rot head part+ swap argument part+ ;
\ f with the n values below it as its arguments, the first the deepest.
: applied-to ( v1 .. vn f n -- p )
  dup 0= if drop exit then
  level-lead closed whole application
  swap 0 ?do rot i if argument-before else argument then +part loop swap +part ;
: signed ( a b level left right -- p )
  {: a b level left right :}  b right nothing placed {: b' :}
  level right whole
  a left level placed part+ here-token as-notation part+ b' part+ operands-marked ;

\ ---- Names: which are the command's own, and how many values one takes.
\ «E» and E are one name, whatever sign E is.
: unquoted ( c-addr u -- c-addr' u' )
  2dup s" «" string-prefix? 0= if exit then
  2dup 2 /string s" »" search swap 2 = and nip if 4 - swap 2 + swap then ;
: ?one-count ( n -- n )
  dup takes-two <> if exit then
  s" two opened namespaces have this name, with other numbers of values:" why+
  s"  write its full name" refuse ;
: own-name? ( c-addr u -- flag ) rd rd-name 2@ lfa-token= ;
\ (h.symm of a variable h is Lean's to read: it takes nothing either.)
\ The marks: an operand, and a variable that the notation binds. No sign holds them, nor
\ the byte before a sign that no blank may stand before.
0 constant hole   1 constant slot   2 constant tight
: mark? ( char -- flag ) tight u< ;
: sign+ ( c-addr u -- ) rd rd-signs slab-append ?room ;
: level+ ( n -- ) rd rd-levels slab-push ?room  s\" \z" sign+ ;
: slot+ ( -- ) 0 rd rd-levels slab-push ?room  s\" \x01" sign+ ;
: levels-none ( -- ) rd rd-levels rd rd-signs 2 slabs-clear ;
: local-at ( k -- a-addr ) rd rd-locals slab-at ;
: named-at? ( c-addr u k -- c-addr u flag )
  local-at 2@ unquoted 2over lfa-token= ;
: named-below ( c-addr u n -- k true | false )   \ the newest of the first n, if it can be
  ['] named-at? find-last-index
  if nip dup rd rd-hidden @ < if drop false else true then else drop false then ;
: newest-named ( c-addr u -- k true | false ) rd rd-locals slab-count named-below ;
\ (A _ names nothing.)
: variable-below ( c-addr u n -- c-addr' | 0 )
  >r dotted-first unquoted  2dup s" _" lfa-token= if 2drop rdrop 0 exit then
  r> named-below if local-at 2@ drop else 0 then ;
:noname ( c-addr u -- c-addr' | 0 )
  rd rd-locals slab-count variable-below ; is variable-at
\ A name that the words of the text bind: cli/text.fs asks of each whether Lean bound it
\ too (recorded.fs). name-known: one that only Lean's text, or a command before this one,
\ may have bound.
: name-known ( c-addr u -- ) rd rd-locals slab-2push ?room ;
: text-offset ( c-addr -- from | -1 )   \ of a byte of this text
  rd rd-text 2@ drop -  dup rd rd-text @ u< 0= if drop -1 then ;
: bound-by ( from word -- )   \ both places in the text
  rd rd-bound slab-claim-one ?room
  tuck binding-by !  2dup binding-home !  tuck binding-from !  binding-some off ;
: local+ ( c-addr u -- )
  over text-offset dup 0< if drop else rd rd-running @ bound-by then  name-known ;
: nth-bound ( k -- a-addr ) rd rd-bound slab-at ;
: bound# ( -- n ) rd rd-bound slab-count ;
: from-there? ( from k -- from flag ) nth-bound binding-from @ over = ;
\ (Some names are bound twice at one byte, as g of where-def g. recorded.fs takes the
\ first.)
: binding-at ( from -- a-addr | 0 )   \ the first of the name at that byte
  bound# ['] from-there? find-index if nth-bound else 0 then ;
\ The names bound since there were n: the word at that byte gives them.
: given-at ( word n -- ) bound# swap ?do dup i nth-bound binding-by ! loop drop ;
\ One of p | q that not all of them give: a goal of another one can have an older x.
: given-in-some ( c-addr -- )
  text-offset bound# 0 ?do
    dup i nth-bound binding-from @ = if i nth-bound binding-some on then loop drop ;
\ Each of them can be the older variable of that name itself.
: may-be-older ( n -- ) -1 swap given-at ;
\ What is bound so far belongs to the commands behind this one.
: locals-outer ( -- ) rd rd-locals slab-count rd rd-outer ! ;
\ NAME.{u}: a name with its universes, one token. The name takes what it takes alone.
: name-part ( c-addr u -- c-addr u' )   \ without the universes
  2dup s" .{" search if nip - else 2drop then ;
: with-universes? ( c-addr u -- flag )
  2dup name-part nip {: a u n :}
  u n = if false exit then
  a u s" }" text-ends? 0= if false exit then
  a n one-name? ;
: pattern-name? ( c-addr u -- flag )
  2dup [char] . byte-scan nip if 2drop false else pattern-variable? then ;
: taken-by-pattern? ( c-addr u -- flag )
  rd rd-patterned @ if pattern-name? else 2drop false then ;
\ (One that nobody knows takes none; takes-two when it is not one count.)
: takes-here ( c-addr u -- n )
  name-part  2dup variable? if 2drop 0 exit then
  2dup taken-by-pattern? if 2drop 0 exit then
  2dup own-name? if 2drop rd rd-explicit @ exit then
  takes-of dup takes-unknown = if drop 0 then ;
: takes ( c-addr u -- n ) takes-here ?one-count ;
: name-value ( v1 .. vn c-addr u -- v )
  ?open takes >r r@ ?values here-token r> applied-to
  dup piece piece-called on ;
: refuse-sign ( c-addr u -- )
  2dup name? if 2dup ?all-name then  s" '" why+ why+
  s" ' is no word of a LeanForth text, no name, and no sign between two values" refuse ;
defer notation-value ( v1 .. vn c-addr u -- v )   \ notation.fs
\ Behind one value alone some signs close the variable that is open: (a : A) → B a.
defer binding-sign? ( c-addr u -- flag )   \ rows.fs
: closes-one? ( c-addr u -- c-addr u flag )
  values 3 = rd rd-opened slab-count 0<> and 0= if false exit then
  2dup binding-sign?
  rd rd-opened slab-last dup op-piece @ 0<> swap op-style @ 0<> and and ;
defer variable-taken ( -- p )   \ open.fs: the newest one, no more open
: binding ( b level right -- p )
  {: b level right :}  variable-taken  b right nothing placed {: v b' :}
  level right whole  v part+ here-token part+ b' part+
  dup operand-marked  b' operand-marked ;   \ (a : A) is no value
: sign-value ( a b c-addr u -- v )
  ?open 2dup sign-of 0= if notation-value exit then
  {: level left right :}  closes-one? nip nip if level right binding exit then
  2 ?values level left right signed ;
\ A field of the value before it, or what its type's names hold: .1, .symm. A name with
\ .symm behind it would be one longer name, so it goes in parentheses; not x.{u}.
: field? ( c-addr u -- flag )
  2dup s" ." string-prefix? 0= if 2drop false exit then  1 /string
  2dup decimal-digits? if 2drop true else name? then ;
\ Behind these a dot goes on with no token: "abc".length, 'a'.toNat, 0xFF.succ,
\ decl_name%.toString.
: quoted-or-hex? ( c-addr u -- flag )
  2dup s" 0x" string-prefix? if 2drop true exit then
  2dup s\" \"" string-prefix? if 2drop true else s" '" string-prefix? then ;
: ends-itself? ( c-addr u -- flag )
  2dup s" %" text-ends? if 2drop true else quoted-or-hex? then ;
: ends-in-field? ( p -- flag )   \ a .fst, behind which .snd would be read .fst.snd
  last-part dup first-part if drop false exit then
  piece-text 2dup s" ." string-prefix? if 1 /string name? else 2drop false then ;
: ends-in-lean? ( p -- flag )   \ whose last blank would part it from .1
  dup last-part ?dup if nip then  piece piece-raw @ 0<> ;
: joins-field? ( p c-addr u -- flag )
  1 /string decimal-digits? if ends-in-lean? exit then
  dup first-part if ends-in-field? exit then
  piece-text 2dup with-universes? if 2drop false exit then
  2dup ends-itself? if 2drop false else s" ·" lfa-token= 0= then ;
\ f (n := x).g is a field of all of f (n := x): no argument by name has one.
: field-of ( v c-addr u -- p )   \ what the field stands behind, in parentheses or not
  {: a u :}  dup last-part by-name? if exit then
  dup a u joins-field? if parenthesized else level-max level-max placed then ;
: field-value ( v c-addr u -- v )
  ?open {: a u :}  1 ?values  a u field-of
  level-max closed whole swap part+ here-token glued part+ ;
\ A token that is a value as it stands: a number, _, Prop, Type.
: itself ( -- v ) ?open here-token ;
: ?name ( c-addr u -- )
  2dup name? 0= s" a name must stand here" ?refuse  ?all-name ;
: name-token ( "name" -- c-addr u ) next-token 2dup ?name ;
\ What may stand behind a tick: a name, one with its universes, or .NAME, whose first part
\ Lean finds from the type.
: name-behind? ( c-addr u c-addr2 u2 -- flag )   \ one name behind that sign
  behind if one-name? else false then ;
: dot-name? ( c-addr u -- flag ) s" ." name-behind? ;
: ?tickable ( c-addr u -- )
  2dup with-universes? if 2drop exit then  2dup dot-name? if 2drop else ?name then ;

\ foo.{u, v} declares foo.
: declared-name ( "name" -- c-addr u )   \ without its universes
  next-token 2dup with-universes? if name-part then 2dup ?name ;

\ ---- Declarations.
: command+ ( p -- ) rd rd-command @ swap part+ rd rd-command ! ;
: header-none ( -- )
  0 0 rd rd-name 2!  rd rd-declares off  0 rd rd-explicit !  rd rd-optional off
  false rd rd-record !  rd rd-valueless off  rd rd-form off ;
: none-taken ( -- ) header-none
  0 rd rd-hidden !  rd rd-patterned off
  rd rd-outer @ rd rd-locals slab-cut  rd rd-opened slab-clear ;
\ (The next command is then read from this word on.)
: ?closed ( -- )
  between? if exit then
  rd rd-from @ read-to!
  s" '" why+ rd rd-name 2@ why+ s" ' is not closed: 'end " why+ rd rd-name 2@ why+
  s" ' is missing before this word" refuse ;
: command-new ( -- )
  0 closed whole rd rd-command !  rd rd-before cell-take ?dup if command+ then ;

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
: command-done ( -- ) true rd rd-done ! ;
: whole-command ( p -- ) command-new command+ command-done ;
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
\ ---- A name that a notation of the file has made a sign: const, σ. Lean reads it as that
\ sign alone, while the notation is open. (Places in the text: those behind the place
\ where the reading begins are of a text that was taken back.)
: sign-noted ( from to -- ) rd rd-own-signs slab-2push ?room ;
: newest-sign ( -- from to ) rd rd-own-signs slab-last 2@ ;
: stale-sign? ( from -- from flag )
  rd rd-own-signs slab-count dup if drop newest-sign drop over < 0= then ;
: signs-from ( from -- )
  begin stale-sign? while rd rd-own-signs slab-drop repeat drop ;
: noted-at? ( c-addr u slab k -- c-addr u slab flag )
  {: a u slab k :}  a u slab
  k slab slab-at 2@ rd rd-text 2@ nip min span a u lfa-token= ;
: noted-sign? ( c-addr u -- flag )
  rd rd-own-signs dup slab-count ['] noted-at? any? nip nip nip ;

\ What stands before a command's first word.
: before+ ( p -- )
  rd rd-before @ ?dup 0= if 0 closed whole then swap part+ rd rd-before ! ;
: doc-comment ( -- )
  ?closed comment-piece before+ ;
: module-comment ( -- ) ?closed none-taken comment-piece whole-command ;

\ ---- One command.
\ Whether a row of notation.fs has the word, and whether it would be read as a name.
defer row-word? ( c-addr u -- flag )
\ Whether Lean's grammar has that text for a sign now: no more behind the section of a
\ local notation. ask.fs
defer token-now? ( c-addr u -- flag )
:noname ( c-addr u -- true ) 2drop true ; is token-now?
\ Whether a notation of Lean's has that name alone for its sign, now: ℕ. notation.fs
defer sign-name? ( c-addr u -- flag )
\ MDiff_ is a sign, where Lean has a notation MDiff x and nothing has that name.
defer holed-sign? ( c-addr u -- flag )
: sign-word? ( c-addr u -- flag ) 2dup row-word? if 2drop true else holed-sign? then ;
: name-like? ( c-addr u -- flag )
  2dup sign-word? if 2drop false else one-name? then ;
\ _≡_[MOD_] and ℕ+ begin as names do.
: odd-name? ( c-addr u -- flag ) 2dup name? if all-name? 0= else 2drop false then ;
\ @NAME and @NAME.{u}: Lean's name with all its arguments, which `$` gives.
: all-explicit? ( c-addr u -- flag )
  2dup s" @" string-prefix? if
    1 /string  2dup with-universes? if name-part then  one-name? else 2drop false then ;
\ $NAME, a proof that congr( ) takes in: Lean's own token. In a quotation it can have its
\ category behind it, and the sign of a row: $e:term, $es,* and $es:term,* .
: past-name ( c-addr u -- c-addr' u' ) 2dup name-size /string ;
: past-category ( c-addr u -- c-addr' u' )
  2dup s" :" string-prefix? if 1 /string 2dup name? if past-name then then ;
name-table: row-signs  row-signs these-names * ,*
: of-row? ( c-addr u -- flag ) row-signs name-table-find 0<> ;
: names-there? ( c-addr u -- flag )   \ x, x:term, and a row of either
  past-name past-category  dup if of-row? else 2drop true then ;
: taken-in? ( c-addr u -- flag )
  2dup s" $" string-prefix? 0= if 2drop false exit then  1 /string
  2dup name? if names-there? else 2drop false then ;
\ by-NAME, and a setting in the list of a step: +contextual.
defer step-token ( i*v c-addr u -- j*v true | c-addr u false )   \ steps.fs
\ e |>.f
defer term-token ( i*v c-addr u -- j*v true | c-addr u false )   \ terms.fs
\ What a token is that no row of the table spells.
\ 2, 0x1F and 2.5
: digits-end ( c-addr u -- u' )   \ how many are none
  {: a u :}  0 0 a u >number nip nip nip ;
: hexadecimal? ( c-addr u -- flag )
  2dup s" 0x" string-prefix? 0= over 3 < or if 2drop false exit then
  2 /string ['] digits-end 16 in-base 0= ;
: numeral? ( c-addr u -- flag )
  2dup hexadecimal? if 2drop true exit then
  2dup [char] . byte-scan {: a u b n :}  n 0= if a u decimal-digits? exit then
  a u n - decimal-digits?  b n 1 /string decimal-digits? and ;
: stands-alone? ( c-addr u -- flag )
  {: a u :}  a u numeral?  a u all-explicit? or  a u taken-in? or ;
: notation? ( c-addr u -- flag )
  2dup with-universes? if 2drop false exit then
  2dup sign-word? if 2drop true else odd-name? then ;
\ COMMAND[[ .. ]], where no command is open.
defer general-command ( "tokens ]]" c-addr u -- true | c-addr u false )   \ signs.fs
: shaped-token ( i*v c-addr u -- j*v true | c-addr u false )
  between? if general-command exit then  step-token if true else term-token then ;
\ a.1 and .1.symm are two words without a blank: the second is then the next to be read.
\ (Not f.1 where f takes values: it could be (x f).1.)
: numbered-field? ( c-addr u -- flag )   \ it begins with .1
  2dup s" ." string-prefix? if 1 /string 1 min decimal-digits? else 2drop false then ;
: field-begins? ( c-addr u i -- flag )   \ there, or .symm behind .1
  {: a u i :}  a u i /string numbered-field?
  a u i /string s" ." string-prefix? a u numbered-field? and or ;
: in-quotes? ( c-addr u i -- flag ) nip quote-open? ;   \ in «a.1»
: first-word# ( c-addr u -- u' )   \ how long it is up to such a field
  {: a u :}  u 1 ?do
    a u i in-quotes? 0= if a u i field-begins? if i unloop exit then then loop  u ;
: takes-some? ( c-addr u -- flag ) 2dup name? if takes-here 0<> else 2drop false then ;
: apart-from-field ( c-addr u -- c-addr u' )
  2dup first-word# {: a u n :}
  n u = a n takes-some? or if a u else a n 2dup token! then ;
: or-its-name ( c-addr u -- c-addr u' )   \ a.1: a, and .1 is read next
  2dup name? if apart-from-field exit then
  2dup s" ." string-prefix? if apart-from-field then ;
: other-value ( i*v c-addr u -- j*v )
  shaped-token if exit then  or-its-name
  2dup stands-alone? if 2drop itself exit then
  2dup notation? if notation-value exit then  2dup name? if name-value exit then
  2dup field? if field-value else sign-value then ;
: token-run ( i*v c-addr u -- j*v )
  rd rd-from @ rd rd-running !
  2dup spelling ?dup if nip nip execute else other-value then ;
: ?finished ( -- )
  between? rd rd-before @ 0= and if exit then
  s" the text ends inside '" why+ rd rd-name 2@ why+ s" '" refuse ;
\ `in` behind a finished command: it stands before the next, which is still to be read.
: ahead? ( c-addr u -- flag )   \ whether this word comes next; then it is read
  rest lfa-token-of lfa-token= dup if next-token 2drop then ;
\ The names of `variable .. in`, and those that a Lean text there may give.
: names-behind-in ( -- )
  rd rd-phase @ in-variables =  rd rd-lean @ 0<> or if locals-outer then ;
: before-next? ( -- flag )
  s" in" ahead? 0= if false exit then  names-behind-in
  rd rd-command @ here-token part+ before+
  between rd rd-phase !  rd rd-done off  rd rd-closing off  true ;
: command-made ( -- flag )   \ false: the text has ended
  begin rd rd-done @ if before-next? else true then while
    next-token dup 0= if 2drop ?finished false exit then token-run
  repeat true ;
\ After a refusal: behind the command's `end NAME`, or at the next word that begins a
\ command. Comments, and in an open declaration Lean text, are passed over; one that does
\ not end takes all.
name-table: openers
: opener ( "word" -- ) parse-name openers name-entry ;
defer command-begins? ( c-addr u -- flag )     \ both in rows.fs
defer passed-over? ( "text" c-addr u -- flag )
: end-passed? ( c-addr u -- flag )
  s" end" lfa-token= 0= if false exit then
  rest lfa-token-of 2dup + offset read-to!
  rd rd-name 2@ nip 0= if 2drop true else own-name? then ;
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
: act-from ( a-addr -- from ) 2@ drop ;
: act-sorter-ready ( -- )
  2 cells ['] sort-signed rd rd-act-sorter sorter-init ?room
  ['] act-from rd rd-act-sorter sorter-key! ;
: openings-ready ( -- )
  /opening rd rd-openings slab-ready  rd rd-openings slab-clear ;
: opening-noted ( c-addr u names? -- )
  rd rd-openings slab-claim-one ?room  tuck og-names !  og-name 2! ;
: open-noted ( c-addr u -- ) true opening-noted ;
: scoped-noted ( c-addr u -- ) false opening-noted ;
: signs-ready ( -- )
  cell rd rd-levels slab-ready
  1 chars rd rd-signs slab-ready  1 chars rd rd-word slab-ready ;
\ The names that the file has in scope come first, then the command's own.
: locals-ready ( -- )
  2 cells rd rd-locals slab-ready  /binding rd rd-bound slab-ready
  rd rd-locals rd rd-bound 2 slabs-clear
  ['] name-known scope-names-each  locals-outer ;
: slabs-ready ( -- )
  act-sorter-ready  cell rd rd-attributes slab-ready
  locals-ready  2 cells rd rd-acts slab-ready
  2 cells rd rd-own-signs slab-ready  /opened rd rd-opened slab-ready  signs-ready
  openings-ready  1 chars rd rd-why slab-ready  rd rd-why slab-clear ;
: command-none ( -- )
  between rd rd-phase !  rd rd-done off  rd rd-closing off  0 rd rd-before ! ;
: lean-none ( -- ) 0 rd rd-lean !  0 rd rd-pictures !  rd rd-lean-header off ;
: reading-new ( c-addr u from -- )
  slabs-ready pieces-clear dup signs-from read-to! 2dup rd rd-text 2! pieces-text!
  lean-none command-none none-taken  rd rd-acts rd rd-attributes 2 slabs-clear ;
: refused ( code -- ) dup refused-throw <> if throw then drop recovered ;
\ ---- The bytes of a whole text.
\ (Lean's reader of files puts U+FFFD for each byte that is not UTF-8.)
: replaced-byte ( c-addr u -- n | -1 )
  over >r s\" \xef\xbf\xbd" search nip r> swap if - else 2drop -1 then ;
: line-bad-offset ( c-addr u -- n | -1 )   \ the first of either
  2dup lfa-bad-offset -rot replaced-byte  2dup or 0< if max else min then ;
: line-bad ( at|0 c-addr u -- at'|0 )   \ a CR at the line's end is none
  rot ?dup if nip nip exit then  text-cr-drop over -rot
  line-bad-offset dup 0< if 2drop 0 else + then ;
lf-text set-current
: bad-place ( c-addr u -- from | -1 )
  over >r 0 -rot ['] line-bad lines-each  dup if r> - else r> 2drop -1 then ;
: command-read ( c-addr u from -- n )
  dup rd rd-begun !  reading-new depth rd rd-floor !
  ['] command-made catch ?dup if refused text-refused exit then
  if text-command else text-ended then ;
: command-text ( -- c-addr u ) rd rd-command @ made-text ;
: command-name ( -- c-addr u ) rd rd-declares @ if rd rd-name 2@ else s" " then ;
: read-to ( -- offset ) rd rd-at @ ;
: refusal ( -- c-addr u from ) rd rd-why slab-data rd rd-why-from @ ;
: command-place ( -- from ) rd rd-name 2@ drop offset ;
: variables-each ( i*x xt -- j*x )   \ on each that the command itself has bound
  dup 1+ swap ?do  rd rd-locals slab-count rd rd-outer @ ?do
    i local-at j execute loop loop ;
: lean-parts ( -- n ) rd rd-lean @ ;
: picture-parts ( -- n ) rd rd-pictures @ ;
: header-lean? ( -- flag ) rd rd-lean-header @ ;
\ Where the k-th attribute in words begins, -1 behind the last one.
: attribute-from ( k -- from | -1 )
  rd rd-attributes 2dup slab-count u< if slab-at @ else 2drop -1 then ;
\ xt ( a-addr -- ) on each word that can change what those after it mean, in the text's
\ order: its place and how it can (by-word and so on), by 2@.
: acts-each ( i*x xt -- j*x )
  rd rd-acts slab-data rd rd-act-sorter sort-records ?room  rd rd-acts slab-each ;
text-close
base !   \ the BASE this file was loaded with
