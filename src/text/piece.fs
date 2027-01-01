\ Pieces of Lean text, put together by the words of a LeanForth text (docs/design/
\ LEANFORTH_TEXT.md, section 5). Untrusted: a fault here makes a wrong command for Lean's
\ parser, never a theorem accepted.
\
\ A piece is what a word leaves on the stack: a token, or parts in Lean's order, each with
\ its place in the LeanForth text (the bytes from its first to its last token there), how
\ tightly it binds (piece-level) and, when its right end is open, the level at which that
\ end would read on (piece-right; `closed` when it would not): its own, or that of its
\ last part, whichever is lower. A piece is used once: it
\ goes into one other, or it is the command. piece-place ( p -- from to ), piece-text
\ ( p -- c-addr u ) and piece-end ( p -- level ) read one.
\
\   token ( c-addr u from to -- p )      a word of Lean's from the place from .. to
\   lean-sign ( c-addr u from to -- p )  a sign or keyword of Lean's that a word of the
\                                        text stands for: Lean may not read it as a name
\   picture-token ( c-addr u from to -- p )  Lean text, with `( before it and ) behind it
\   kept-token ( c-addr u from to -- p ) the same, for a text that will not stay: a copy
\   lean-token ( c-addr u from to -- p ) Lean text kept as it stands, of several lines too
\   whole ( level right -- p )           an empty piece, for part+ ( p part -- p ) at its
\                                        right end and +part ( p part -- p ) at its left
\   placed ( p least after -- p' )       p where Lean reads a term of level least or more
\                                        and a sign of level after may follow (`nothing`
\                                        when none does): in parentheses if needed, or
\                                        its last argument in parentheses
\   with-dot, dots-closed ( p -- p )     a `·` makes a function of the next parentheses
\                                        around it, so none are put in between;
\                                        `unfinished` is then asked; and those have come
\   application ( p -- p )               a function with its arguments behind it
\   made-text ( p -- c-addr u )          Lean's text of p, and the table of its places
\   place-at ( offset -- place )         the token of that text at an offset, a record:
\                                        place-made, place-size, place-from, place-to,
\                                        place-raw; places-each ( xt -- )
\   text-place ( offset -- from )        its place in the LeanForth text; text-end
\                                        ( offset -- to ) of the end of a token of Lean's
\
\ Parentheses are Lean's own two rules (PrettyPrinter/Parenthesizer.lean, 35-55): the
\ piece binds less tightly than its place asks, or its open right end would read on over
\ the sign that follows it: a + b in (a + b) * c, and a :: b in (a :: b) :: c. No others
\ are put in. Where the end that reads on is that of a function's last argument, that one
\ gets the parentheses: f fun x => x stays so as a whole term, and before a further
\ argument or a sign it is f (fun x => x). Lean text as it stands gets none: a tree in
\ which it is not one part is refused.
\ Layout: one blank between tokens. Lean text begins on a line of its own at the column it
\ has in the LeanForth text, since its lines may be read by their columns, and a new line
\ follows it, since it may end with a comment.
\ Steps of a proof stand on lines of their own, all of one block at one column, by which
\ Lean tells where a block ends:
\   lines-new ( -- p )   a block, and as-line ( p -- p ) a part of it that begins a line
\   steps-on ( p -- p ), ends-in-steps? ( p -- flag )   whether p's end is that of a block
\                        of steps: what Lean reads behind it belongs to the last of them
\   rule-on ( p -- p ), marked? ( p -- flag )   a rule with a mark, of a step's list
\   has-mark? ( p -- flag )    it is one, or has one in it
\   mark-inside? ( p -- flag )   its marks taken off: has it another one in it?
\ A block stands one column further than what it is in; but one that has a Lean text of
\ several lines as a line stands where that text stands in the LeanForth text.
\
\ Example: (a + b) * c, from three tokens of a text (tests/text/piece.fs).
\   pieces-clear  s" a + b" pieces-text!
\   s" a" 0 1 token  s" + b" 2 5 token  65 66 whole rot part+ swap part+
\   70 nothing placed made-text type     \ prints ( a + b )
\
\ State: one record in the task's context, pc: the pieces of the command being read, its
\ Lean text and the table of places, valid until pieces-clear. Memory that runs out
\ THROWs text-full.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/module.fs
require ../lib/outcome.fs
require ../lib/bounds.fs
require ../lib/bits.fs
require ../lib/bytes.fs
require ../lib/slab.fs
require ../lib/name-table.fs
require ../lib/context.fs
require ../author/source.fs

[undefined] lf-text [if]
wordlist constant lf-text
wordlist constant lf-text-private
\ Open a file of src/text: lf-text searched, helpers by default; and close it.
: text-open ( -- previous ) lf-text order+ lf-text-private module-open ;
: text-close ( previous -- ) module-close order- ;
[then]

text-open
lf-text set-current
-4460 constant text-full       \ THROW: no memory for a command's pieces
2 constant of-notation         \ piece-sign of a sign that stands in the text by itself
max-n constant closed          \ piece-right of a piece whose right end is not open
-1 constant nothing            \ the level of the sign that follows, when none does
1024 constant level-max        \ Lean's `max`: what binds as a name does
1023 constant level-arg        \ `arg`: what each argument of a function asks
1022 constant level-lead       \ `lead`: a function applied to its arguments

begin-structure /place
  field: place-made   \ the token's first byte in Lean's text
  field: place-size   \ its length there
  field: place-from   \ its place in the LeanForth text: the first byte
  field: place-to     \ and the one after its last
  field: place-raw    \ true: Lean text kept as it stood; the four marks as in a piece
  field: place-sign   \ true: a sign, no name
  field: place-local  \ true: the name of a variable
  field: place-unsaid \ true: a ( that no word of the text wrote
  field: place-met    \ true: Lean's tree has a token that begins here, as it should
  field: place-first  \ of Lean text, in made bytes: the first token of the tree in it,
  field: place-last   \ the end of its last,
  field: place-one    \ and the end of the largest node in it from the first on
end-structure

lf-text-private set-current
\ A table of names alone, each with the cell 1 behind it.
: names-worth ( n table "names" -- )   \ the rest of the line
  {: n table :}  begin parse-name dup while table name-entry n , repeat 2drop ;
: these-names ( table "names" -- ) 1 swap names-worth ;
\ Pieces are numbered from 1; 0 is none.
begin-structure /piece
  2 cells +field piece-word   \ a token's text; no text for a piece with parts
  field: piece-from
  field: piece-to
  field: piece-level
  field: piece-right          \ the lower of its own (piece-own) and its last part's
  field: piece-own
  field: piece-kept           \ true: piece-word is a place in pc-kept and a length
  field: piece-applied        \ true: a function and its arguments
  field: piece-dotted         \ true: a `·` in it waits for the parentheses around it
  field: piece-raw            \ Lean text: true, raw-step, raw-picture. It and 3 more are
                              \ marks, which its place gets (place+)
  field: piece-sign           \ true: a sign or keyword of Lean's; or of-notation
  field: piece-local          \ true: the name of a variable that is in scope
  field: piece-unsaid         \ true: a ( that the reader put in
  field: piece-called         \ true: a name behind all the values that it takes
  field: piece-inline         \ true: a Lean text that begins in the line before it
  field: piece-steps          \ true: a block of steps
  field: piece-rule           \ true: a rule with a mark; it has parts
  field: piece-glued          \ true: no blank stands before it in Lean's text
  field: piece-under          \ true: a - in it is a _ of Lean's
  field: piece-lines          \ true: a block; its parts may begin lines
  field: piece-line           \ true: a part that begins a line of its block
  field: piece-operand        \ true: a value that a sign makes, or one that it takes
  field: piece-variable       \ true: a variable with a condition behind it
  field: piece-member         \ true: h : xs, taken apart by a loop, by no other
  field: piece-made           \ of a token: its number in the table of places
  field: piece-first          \ the first part, the last, and the one after this one
  field: piece-last
  field: piece-next
end-structure
begin-structure /pieces
  2 cells +field pc-text      \ the LeanForth text
  /slab +field pc-pieces
  /slab +field pc-kept        \ the texts of the tokens that kept-token made
  /slab +field pc-made        \ the bytes of Lean's text
  /slab +field pc-places      \ a /place for each token of it, in order
  field: pc-column            \ where the lines of the block being written begin, or -1
  field: pc-fresh             \ true: only blanks stand in the last line of Lean's text
  field: pc-closed            \ true: each piece-operand is written in parentheses
end-structure
/pieces context-record: pc
: ?room ( outcome -- ) ok? 0= if text-full throw then ;
: slab-ready ( unit slab -- )
  dup slab-live? if 2drop exit then  slab-open ?room ;
: piece ( p -- a-addr ) 1- pc pc-pieces slab-at ;
: piece-new ( -- p )
  pc pc-pieces slab-claim-one ?room /piece erase  pc pc-pieces slab-count ;

lf-text set-current
: pieces-clear ( -- )
  /piece pc pc-pieces slab-ready  1 chars pc pc-made slab-ready
  1 chars pc pc-kept slab-ready  pc pc-kept slab-clear
  /place pc pc-places slab-ready
  pc pc-pieces slab-clear  pc pc-made slab-clear  pc pc-places slab-clear ;
: pieces-text! ( c-addr u -- ) pc pc-text 2! ;
: pieces-free ( -- )
  pc pc-pieces slab-free  pc pc-kept slab-free
  pc pc-made slab-free  pc pc-places slab-free ;
: piece-place ( p -- from to ) piece piece-from cell-pair@ ;
: whole ( level right -- p )
  piece-new dup >r piece  2dup piece-own !  tuck piece-right !  tuck piece-level !
  max-n swap piece-from !  r> ;
: token ( c-addr u from to -- p )
  level-max closed whole dup >r piece tuck piece-to ! tuck piece-from ! piece-word 2! r> ;
: lean-sign ( c-addr u from to -- p ) token  dup piece piece-sign on ;
: as-notation ( p -- p ) of-notation over piece piece-sign ! ;
: lean-token ( c-addr u from to -- p )
  token dup piece piece-raw on ;
\ One that is a step or an action; as a value it can mean something else: do return x.
8 constant raw-step
: as-step ( p -- ) raw-step swap piece piece-raw ! ;
\ A token whose text will not stay where it is: it is copied.
: kept+ ( c-addr u -- ) pc pc-kept slab-append ?room ;
: kept# ( -- n ) pc pc-kept slab-count ;
: token-kept ( at from to -- p )   \ its text is what is kept from at on
  {: at from to :}  at kept# at - from to token  dup piece piece-kept on ;
: kept-token ( c-addr u from to -- p )
  {: a u from to :}  kept# a u kept+ from to token-kept ;
\ Lean text of the quotation `( ), whose signs are put around it: its columns stay.
16 constant raw-picture
: picture-token ( c-addr u from to -- p )
  {: a u from to :}  kept#  s" `(" kept+ a u kept+ s" )" kept+
  from 2 - to token-kept  raw-picture over piece piece-raw ! ;
: piece-text ( p -- c-addr u )   \ valid until the next kept-token
  piece dup piece-word 2@ {: a at u :}
  a piece-kept @ if at pc pc-kept slab-at else at then u ;
\ More can go into its last part: only what binds more loosely than that level ends it.
: open-to ( p level -- p )
  over piece 2dup piece-own min!  piece-right min! ;
: application ( p -- p ) dup piece piece-applied on ;
: with-dot ( p -- p ) dup piece piece-dotted on ;
: dots-closed ( p -- p ) dup piece piece-dotted off ;
defer unfinished ( p -- )   \ read.fs: refused, what waits for a word of the text
: piece-end ( p -- level ) piece piece-right @ ;

lf-text-private set-current
\ The place of a piece grows over its part's, and it waits for what that waits for.
: widen ( p part -- )
  dup piece piece-member @ if dup unfinished then
  2dup piece piece-dotted @ if dup piece piece-dotted on then drop
  piece-place rot piece tuck piece-to max! piece-from min! ;
: after-last ( p part -- )
  over piece piece-last @ ?dup if piece piece-next ! drop
  else swap piece piece-first ! then ;
: ?last! ( p part -- )
  over piece piece-last @ if 2drop else swap piece piece-last ! then ;
\ Its right end is its own, or its last part's.
: ending-renewed ( p -- )
  piece dup piece-own @  over piece-last @ ?dup if piece-end min then
  swap piece-right ! ;
lf-text set-current
: part+ ( p part -- p )
  2dup widen 2dup after-last over piece piece-last !  dup ending-renewed ;
: +part ( p part -- p )
  2dup widen 2dup ?last!  over ending-renewed
  over piece piece-first @ over piece piece-next !
  over piece piece-first ! ;

lf-text-private set-current
\ In parentheses, whose places are the piece's two ends, no byte long.
: opening ( p -- p' )
  s" (" rot piece-place drop dup token  dup piece piece-unsaid on ;
: closing ( p -- p' ) s" )" rot piece-place nip dup token ;
lf-text set-current
\ A piece of its own around p, which binds as p does: nothing is put into p after it.
: apart ( p -- p' )
  dup piece dup piece-level @ swap piece-own @ whole swap part+ ;
\ The parts of a piece, 0 where there is none.
: first-part ( p -- p' | 0 ) piece piece-first @ ;
: next-part ( p -- p' | 0 ) piece piece-next @ ;
\ The first part for which xt ( p x -- flag ) is true, or xt ( p -- flag ); and whether it
\ is true of p or of what is in it, at any depth.
: part-with ( p x xt -- p' | 0 )
  {: x xt :}  first-part begin dup while dup x xt execute if exit then next-part repeat ;
: part-that ( p xt -- p' | 0 ) ['] execute part-with ;
: anywhere? ( p xt -- flag ) recursive
  2dup execute if 2drop true exit then  ['] anywhere? part-with 0<> ;
\ A piece of what stands between the first part and the last: x : T of ( x : T ).
: inside ( p -- p' )
  level-max closed whole swap first-part next-part
  begin dup next-part dup while >r part+ r> repeat 2drop
  0 over piece piece-last @ piece piece-next ! ;
: glued ( p -- p ) dup piece piece-glued on ;
: last-part ( p -- p' | 0 ) piece piece-last @ ;
: lines-on ( p -- ) piece piece-lines on ;
\ Its lines are then those of the block around it.
: lines-off ( p -- ) piece piece-lines off ;
: lines-new ( -- p ) 0 closed whole  dup lines-on ;
: lines? ( p -- flag ) piece piece-lines @ ;
: steps-on ( p -- p ) dup piece piece-steps on ;
: rule-on ( p -- p ) dup piece piece-rule on ;
: marked? ( p -- flag ) piece piece-rule @ ;
: has-mark? ( p -- flag ) ['] marked? anywhere? ;
: mark-inside? ( p -- flag )
  begin dup marked? while dup piece piece-rule off last-part repeat has-mark? ;
: ends-in-steps? ( p -- flag ) recursive
  dup piece piece-steps @ if drop true exit then
  last-part dup if ends-in-steps? then ;
: as-line ( p -- p ) dup piece piece-line on ;
\ Its text with _ where the LeanForth text has a -: simp-all.
: with-under ( p -- p ) dup piece piece-under on ;
\ Down to the first token of a piece, or its last: xt is first-part or last-part.
: outermost ( p xt -- p' ) {: xt :} begin dup xt execute ?dup while nip repeat ;
lf-text-private set-current
\ A step alone in its block, without lines of its own, stands behind its `by`, as in
\ ( by simp ) x. (On a line of its own, what follows the parenthesis could be left
\ of a `let` before it.)
: spread? ( p -- flag ) piece dup piece-lines @ swap piece-raw @ or ;
: broken? ( p -- flag ) dup spread? swap piece piece-line @ or ;
: flat? ( p -- flag )   \ all its parts stand in one line
  ['] broken? ['] anywhere? part-with 0= ;
: lone-part ( p -- p' | 0 ) first-part dup if dup next-part if drop 0 then then ;
: lone-step ( p -- p' | 0 )   \ of the block that p ends with
  last-part dup if dup lines? if lone-part else drop 0 then then
  dup if dup spread? over flat? 0= or if drop 0 then then ;
: step-behind ( p -- p )
  dup lone-step ?dup if piece piece-line off  dup last-part lines-off then ;
lf-text set-current
: parenthesized ( p -- p' )
  step-behind
  >r level-max closed whole r@ opening part+ r@ part+ r> closing part+ dots-closed ;
\ The same by a word of the text: what is in them ends there, as a function of a ·.
: by-parens ( p -- p' ) parenthesized dup first-part piece piece-unsaid off ;
lf-text-private set-current
\ The part before the last one, 0 for none.
: before-last ( p -- p' | 0 )
  0 swap first-part begin dup next-part ?dup while rot drop repeat drop ;
\ Parentheses that nobody wrote.
: put-in ( p -- p' ) dup piece piece-dotted @ if dup unfinished then parenthesized ;
\ The last argument in parentheses, in its place.
: argument-closed ( p -- )
  dup before-last over last-part put-in {: p q r :}
  r q piece piece-next !  r p piece piece-last !  p ending-renewed ;
\ Whether nothing of p reads on over a sign of level after: as it is, or once the last
\ argument at its end is in parentheses.
: shut ( p after -- flag )
  over piece-end over > if 2drop true exit then
  over piece piece-own @ over > 0= if 2drop false exit then
  over piece piece-applied @ if drop argument-closed true exit then
  over last-part swap recurse  dup if swap ending-renewed else nip then ;
: binds-enough? ( p least -- flag ) swap piece piece-level @ > 0= ;
lf-text set-current
: placed ( p least after -- p' )
  >r over swap binds-enough? if dup r@ shut else false then rdrop
  0= if put-in then ;

\ How tightly a sign binds is a guess, for Lean's grammar can hold several of one look: so
\ Lean's tree is held against the words (round.fs), and a text that it reads otherwise is
\ read once more, with parentheses around these values.
: variable-marked ( p -- p ) dup piece piece-variable on ;
: operand-marked ( p -- ) dup first-part if piece piece-operand on else drop then ;
: operands-marked ( p -- p )   \ p is whole
  dup operand-marked  dup first-part
  begin dup while dup operand-marked next-part repeat drop ;
: operands-closed ( flag -- ) pc pc-closed ! ;   \ true: ( ) around each in made-text
: operands-closed? ( -- flag ) pc pc-closed @ ;

lf-text-private set-current
\ ---- Lean's text.
: made# ( -- u ) pc pc-made slab-count ;
: made+ ( c-addr u -- ) pc pc-made slab-append ?room ;
: blanks+ ( n -- ) 0 ?do s"  " made+ loop ;
: newline+ ( -- ) s\" \n" made+ ;
\ The column of a place, in characters from the start of its line.
lf-text set-current
: column-in ( from c-addr -- n )   \ in the text that begins at c-addr
  swap 2dup lfa-line-begin tuck - >r + r> utf8-count ;
lf-text-private set-current
: column ( from -- n ) pc pc-text 2@ drop column-in ;
: place-new ( place -- )   \ nothing of the tree seen in it
  dup place-met off  max-n over place-first !  0 over place-last !  place-one off ;
4 constant token-marks
: place+ ( p -- )   \ of a token whose text comes next
  piece pc pc-places slab-claim-one ?room {: token place :}
  made# place place-made !  token piece-word 2@ nip place place-size !  place place-new
  token piece-from @ place place-from !  token piece-to @ place place-to !
  token piece-raw place place-raw token-marks cells move ;
: last-made ( u -- c-addr u ) >r pc pc-made slab-data + r@ - r> ;
: byte-changed ( c-addr u from to -- )   \ each byte `from` to a byte `to`
  2swap bounds ?do over i c@ = if dup i c! then loop 2drop ;
: placed+ ( p -- )
  pc pc-fresh off  dup place+  dup piece-text made+
  dup piece piece-under @ if piece-text nip last-made [char] - [char] _ byte-changed else
  drop then ;
: line-begun ( n -- ) newline+ blanks+ pc pc-fresh on ;
: past-block ( -- n ) pc pc-column @ 1+ ;   \ a column that ends no line of the block
: own-column ( p -- n ) piece-place drop column ;
\ (The blank before the next token stands behind those of the last line.)
: raw-begun ( p -- )
  dup piece piece-inline @ if drop 1 blanks+ exit then
  pc pc-fresh @ if drop else own-column past-block max line-begun then ;
: raw-ended ( -- ) newline+ past-block blanks+ ;
: lean+ ( p -- ) dup raw-begun placed+ raw-ended ;
: plain+ ( p -- )
  made# 0<> over piece piece-glued @ 0= and pc pc-fresh @ 0= and 1 and blanks+ placed+ ;
: token+ ( p -- ) dup piece piece-raw @ if lean+ else plain+ then ;
\ Where the lines of a block begin.
: leftmost ( p -- p' ) ['] first-part outermost ;
: spans-lines? ( p -- flag )
  dup piece piece-raw @ if piece-text text-line-end nip 0<> else drop false then ;
: line-column ( n p -- n' )   \ (each part of a block begins a line)
  leftmost dup spans-lines? if own-column max else drop then ;
: block-column ( p -- n )
  past-block 1 max swap first-part
  begin dup while tuck line-column swap next-part repeat drop ;
defer piece+ ( p -- )
: parts+ ( p -- ) first-part begin dup while dup piece+ next-part repeat drop ;
: block+ ( p -- )
  pc pc-column @ >r  dup block-column pc pc-column !  parts+  r> pc pc-column ! ;
: laid+ ( p -- ) dup piece piece-lines @ if block+ exit then  parts+ ;   \ one with parts
\ (Parentheses within a function of a · would make another function.)
: closes-now? ( p -- flag )
  piece dup piece-operand @ swap piece-dotted @ 0= and operands-closed? and ;
: tight? ( p -- flag ) leftmost piece piece-glued @ ;
: closed+ ( p -- )   \ ( p )
  {: p :}  p opening  p tight? if glued then token+  p laid+  p closing token+ ;
: lone+ ( p -- ) pc pc-places slab-count over piece piece-made !  token+ ;
:noname ( p -- )
  \ (outside any block a line begins at the left edge)
  dup piece piece-line @ if pc pc-column @ 0 max line-begun then
  dup first-part 0= if dup piece-text nip if lone+ else drop then exit then
  dup closes-now? if closed+ else laid+ then ; is piece+
: made-by? ( offset k -- offset flag ) pc pc-places slab-at place-made @ over > 0= ;
lf-text set-current
: made-text ( p -- c-addr u )
  pc pc-made slab-clear pc pc-places slab-clear  -1 pc pc-column !  pc pc-fresh off
  piece+ pc pc-made slab-data ;
: place-nth ( n -- place ) pc pc-places slab-at ;
: place-at ( offset -- place )
  0 pc pc-places slab-count ['] made-by? lower-bound nip 1- 0 max pc pc-places slab-at ;
\ The text that a token has in Lean's: what it was made from can be gone by then.
: place-text ( place -- c-addr u )
  pc pc-made slab-data drop over place-made @ + swap place-size @ ;
: made-token ( p -- c-addr u )
  piece piece-made @ place-nth place-text ;
: text-place ( offset -- from )
  dup place-at tuck place-made @ - over place-to @ 2 pick place-from @ - min
  swap place-from @ + ;
\ The same for the end of a token of Lean's, the offset after its last byte.
: text-end ( offset -- to )
  1- dup place-at dup place-raw @ if drop text-place 1+ else nip place-to @ then ;
\ xt ( i*x place -- j*x ) on each token of the text, in order.
: places-each ( i*x xt -- j*x )
  pc pc-places slab-count 0 ?do
    i pc pc-places slab-at swap dup >r execute r> loop drop ;

\ ---- What Lean's parser made of the text. A tree over all of it has each word of the
\ text as a token, and each Lean text as one node: so nothing in a Lean text (an open
\ comment, a string, a bracket of its own) changes what the words around it are.
\ token-met ( from to name? -- ), node-met ( from to -- ): the tree has such a token, a
\ name or not, or a node over those bytes (a node after its tokens); a name does not meet
\ a sign, nor a sign the name of a variable. dot-closed ( from -- ): the ( there makes a
\ function of a ·, and must be a word's.
\ unmet ( -- place | 0 ): the first place that is not met as it should be.
: sort-meets? ( place name? -- flag ) if place-sign else place-local then @ 0= ;
: token-met ( from to name? -- )
  {: from to name? :}  from place-at {: place :}
  from place place-made @ =  place name? sort-meets? and
  if place place-met on then
  from place place-first min!  to place place-last max! ;
: node-met ( from to -- )
  over place-at {: from to place :}
  from place place-first @ =  to place place-made @ place place-size @ + > 0= and
  if to place place-one max! then ;
: dot-closed ( from -- )
  place-at dup place-unsaid @ if place-met off else drop then ;
lf-text-private set-current
: whole-node? ( place -- flag ) dup place-last @ dup 0<> rot place-one @ rot = and ;
: met? ( place -- flag ) dup place-raw @ if whole-node? else place-met @ then ;
: unmet-one ( place|0 place -- place'|0 )
  over if drop exit then  dup met? if drop else nip then ;
lf-text set-current
: unmet ( -- place | 0 ) 0 ['] unmet-one places-each ;

text-close
base !   \ the BASE this file was loaded with
