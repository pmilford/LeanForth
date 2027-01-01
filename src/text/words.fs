\ A command of a Lean file as words of a LeanForth text, from Lean's tree of it (docs/
\ design/LEANFORTH_TEXT.md, sections 3 to 5; docs/user/LF_TEXT.md, "From Lean to
\ LeanForth"). Untrusted: cli/text-out.fs reads each command back and compares the trees.
\
\ Each kind of node that has words stands in a table with the word that writes it: the
\ operands first, then the word itself, whose spelling is asked of rows.fs. A term whose
\ kind is not there, or that has a part no word can say, is written as Lean text between
\ lean[ and ]lean: the smallest such term. A command without words is not written at all.
\ How many values a name takes is asked as the reader asks it, with the same record of
\ variables; so what is written is what the reader will count.
\ The reader puts in the parentheses that Lean needs; where the Lean file has others, the
\ word for them must stand in the text. Which these are the comparison of the trees finds:
\ the command is written without them first, and pairs-kept says which to write next time.
\ A term that stays in its line is written as it comes. One that does not, or that ends
\ with a row of closing words, has its parts on lines of their own: two columns further in
\ within words that open and close, the closing word below its opener as `then` below
\ `if`; a name stands before its arguments there, each with its `$`. So it reads from top
\ to bottom. A comment inside the command goes on a line of its own, before the line whose
\ text it stood in or before `end`; one inside a Lean text stays where it is.
\
\   command-words ( stx c-addr u -- flag )  the command stx of the Lean file c-addr u is
\       written with write.fs's words; false: it has no words, and what was begun is the
\       caller's to take back
\   fault-taken ( -- n )  the THROW of a fault in the writer itself since this was last
\       asked, or 0: such a command has no words either, and its caller says so
\   in-pictures ( i*x xt -- j*x )  run xt, where each quotation stands in Lean's order
\   pairs-forgotten ( -- )  no parentheses are to be written, but those around a `·`
\   pairs-kept ( -- flag )  those that same-tree? missed are from now on; false: none that
\       are not already
\
\ Example, inside `asking`:  tree file$ command-words .     \ prints -1
\
\ State: one record in the task's context, ww, during a command, and the reader's. No
\ words THROWs no-words, which command-words catches, and any THROW but ends-run?'s.
\ Recursion as deep as the tree.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./ask.fs
require ./same.fs
require ./strange.fs
require ./write.fs

bridge-open
text-open
begin-structure /wording
  2 cells +field ww-text     \ the Lean file
  /slab +field ww-comments   \ the comments in the command: from, to; 0 0: written
  field: ww-again            \ true: the words of a text are written again
  field: ww-pictures         \ true: every quotation stands in Lean's order
  field: ww-no-lean          \ true: a part without words is no Lean text of its own
  field: ww-lines            \ true: parts have lines of their own, where they do not fit
  field: ww-split            \ true: the last operand written took several lines
  field: ww-row              \ how many closing words stand behind each other,
  field: ww-longest-row      \ and at most in the term
  field: ww-closed           \ the length of the text when a closing word was the last,
  field: ww-closed-in        \ and the column of its line
  field: ww-fault            \ the THROW of a fault in the writer itself, or 0
  /slab +field ww-pairs      \ the places of `(` in the file that the text must have too
end-structure
/wording context-record: ww

\ ---- Places in the Lean file.
: leaf-joined ( from to leaf -- from' to' ) leaf-place rot max >r min r> ;
: span-of ( stx -- from to ) >r max-n 0 ['] leaf-joined r> leaves-each ;
: count-leaf ( n leaf -- n' ) drop 1+ ;
: leaves# ( stx -- n ) 0 swap ['] count-leaf swap leaves-each ;
: ?both-empty ( stx i j -- stx )   \ those two parts of it
  {: t i j :}  t i child-of leaves# t j child-of leaves# or ?words  t ;
\ (A part that stands nowhere in the file has no text.)
: lean-between ( from to -- c-addr u )
  2dup > ?words  over - swap ww ww-text 2@ drop + swap ;
: stx-text ( stx -- c-addr u ) span-of lean-between ;

\ ---- Parentheses that the reader would not put in.
: pair-at? ( offset k -- offset flag ) ww ww-pairs slab-at @ over = ;
: pair-kept? ( offset -- flag ) ww ww-pairs slab-count ['] pair-at? any? nip ;
: kept? ( stx -- flag )   \ of a term in parentheses
  dup 1 child-of cdot-in? if drop true exit then
  pair-place dup 0< if drop false else pair-kept? then ;
: bare ( stx -- stx' ) begin dup pair? if dup kept? 0= else false then while 1 child-of
  repeat ;
: pair-added ( flag offset -- flag' )
  dup pair-kept? if drop else ww ww-pairs slab-push ?room drop true then ;
lf-text set-current
: in-pictures ( i*x xt -- j*x ) true ww ww-pictures cell-with ;
: pairs-forgotten ( -- ) 1 cells ww ww-pairs slab-ready  ww ww-pairs slab-clear ;
: pairs-kept ( -- flag ) false pairs-missing cells bounds ?do i @ pair-added cell +loop ;
lf-text-private set-current

\ ---- Comments inside the command.
: comment+ ( from to -- )
  2dup lean-between lfa-trim nip if ww ww-comments slab-2push ?room else 2drop then ;
\ (Where Lean keeps two readings of a text, its tokens come twice.)
: gap-noted ( to leaf -- to' )
  leaf-place {: before from to :}  before to < 0= if before exit then
  before from < if before from comment+ then  to ;
: comments-noted ( stx -- )
  ww ww-comments slab-clear  dup span-of drop ['] gap-noted rot leaves-each drop ;
: comments-each ( i*x xt -- j*x ) ww ww-comments slab-each ;
: comment-done ( a-addr -- ) 0 0 rot 2! ;
\ Those inside a Lean text are written with it.
: ?in-lean ( from to a-addr -- from to )
  {: a :}  over a 2@ drop > over a 2@ nip < or 0= if a comment-done then ;
: comments-in-lean ( from to -- ) ['] ?in-lean comments-each 2drop ;
: ?comment-out ( offset a-addr -- offset )
  dup 2@ dup 0= if 2drop drop exit then {: a from to :}
  dup to < if exit then
  wr wr-indent @ fresh-line  from to lean-between lfa-trim comments-out
  wr wr-indent @ fresh-line  a comment-done ;
\ On lines of their own: those before that place of the file.
: comments-before ( offset -- ) ['] ?comment-out comments-each drop ;
: line-for ( stx n -- ) fresh-line span-of drop comments-before ;

\ The variables named since locals# was n can be named no more.
: names-back ( n -- ) rd rd-locals slab-cut ;

\ ---- Patterns, whose names are variables of what stands behind them (read.fs).
\ xt ( stx -- ) writes one; pattern-known names what is in it.
: as-pattern ( stx xt -- ) true rd rd-patterned cell-with ;
\ As open.fs's pattern-bound: a type binds none, and ~q( ) only what $ takes in.
\ `( ), `(tactic| ), `(kind| ), and ~q( ).
: syntax-quote? ( stx -- flag )
  dup kept-as-data kind-value quote-kind =  swap s" matcher" kind-is? or ;
name-table: binding-parts   \ of a node, the part in it that binds: xt ( stx -- stx' )
:noname ( structInstField -- stx' )   \ p of a := p, a of a
  dup 1 child-of dup children# if nip else drop 0 child-of then ;
binding-parts swap has-words structInstField
:noname ( stx -- stx' ) 1 child-of ; binding-parts swap has-words typeAscription
:noname ( stx -- stx' ) 3 child-of ; binding-parts swap has-words namedArgument
:noname ( stx -- stx' ) 0 child-of ;   \ none: ``f is a value
binding-parts swap has-words doubleQuotedName
: pattern-leaf ( stx -- )
  dup ident? if leaf-text pattern-names+ else stx-text dollar-named then ;
: pattern-known ( stx -- ) recursive
  dup ident? over syntax-quote? or if pattern-leaf exit then
  dup binding-parts kind-value ?dup
  if execute pattern-known else ['] pattern-known children-each then ;

\ ---- Lines for a term's parts.
: indent ( -- n ) wr wr-indent @ ;
: lines? ( -- flag ) ww ww-lines @ ;
: line-again ( -- ) indent fresh-line ;
\ A closing word goes behind another one of the same column, else on a line of its own.
: behind-closed? ( -- flag )
  text-made nip ww ww-closed @ = indent ww ww-closed-in @ = and ;
: closing-line ( -- ) lines? if behind-closed? 0= if line-again then then ;
: row-noted ( -- ) text-made nip ww ww-closed !  indent ww ww-closed-in ! ;
: row-longer ( -- )
  behind-closed? if ww ww-row @ 1+ else 1 then  dup ww ww-row !  ww ww-longest-row max! ;
: closing-word-out ( c-addr u -- ) closing-line row-longer word-out row-noted ;
\ A sign stands in the line of its last operand, unless that took several.
: signing ( -- ) ww ww-split @ if closing-line then row-longer ;
: sign-word-out ( c-addr u -- ) signing word-out row-noted ;
: lines-since? ( n -- flag ) text-made rot /string text-line-end nip 0<> ;

\ ---- Words, by their own names here: rows.fs says how they are spelled.
: spelled-as? ( xt entry -- xt flag ) name-entry-data @ over = ;
: say ( xt -- )
  lf-spellings ['] spelled-as? name-table-seek nip name-entry-name word-out ;
: closing-say ( xt -- ) closing-line row-longer say row-noted ;
: sign-say ( xt -- ) signing say row-noted ;
\ A name behind its tick, both in one line.
: ?fits ( n -- ) room-for? line-begun? or 0= if line-again then ;
: ticked-out ( c-addr u -- ) 2dup utf8-count 2 + ?fits  ['] next-name say word-out ;
: words-for? ( c-addr u xt -- flag ) >r spelling r> = ;

\ ---- Lean text.
\ (`by` alone in its line: where it stood says nothing about the lines below it.)
: by-line? ( c-addr u -- flag ) 2dup text-line-end drop nip s" by" compare 0= ;
: column-of ( from c-addr u -- n )
  by-line? if drop 0 else ww ww-text 2@ drop column-in then ;
: lean-of ( stx -- c-addr u column )
  span-of 2dup comments-in-lean  over >r lean-between  2dup r> -rot column-of ;
: lean-behind ( stx opener-addr opener-u -- )
  ww ww-no-lean @ ?words  2>r lean-of 2r> lean-words-out ;
: lean-out ( stx -- ) lean-opener lean-behind ;
\ Where the words of a text are written again from Lean's tree (round.fs), what stood in
\ them as Lean text stands so again, if it is one node of the tree. The file is then
\ the text that the reader made, and the places of its tokens are piece.fs's. (Lean's
\ parentheses around the text do not matter: `parens`, or those that the reader put in.)
: whole-place ( stx -- place | 0 )
  span-of {: from to :}  from to > if 0 exit then  from place-at {: place :}
  from place place-first @ =  to place place-last @ = and  place place-raw @ and
  if place else 0 then ;
: lean-place ( stx -- place | 0 )
  begin dup whole-place ?dup if nip exit then
    dup pair? while 1 child-of repeat  drop 0 ;
\ (What stood as a step or an action is no value, though Lean's node has all the text.)
: opened-as? ( place|0 opener-addr opener-u -- flag )
  lean-opener compare if raw-step else true then
  swap dup if place-raw @ = else 2drop false then ;
: lean-again ( stx opener-addr opener-u -- flag )
  ww ww-again @ 0= if 2drop drop false exit then
  {: a u :}  dup lean-place {: stx place :}  place a u opened-as? 0= if false exit then
  place stx all-said
  a u word-out s"  " out+  place-text out+  s"  " out+ closer-out  true ;

: from-lean? ( stx -- flag )   \ its words will be the text's lean[ ]lean
  ww ww-again @ if lean-place 0<> else drop false then ;

\ ---- A term: its words, or Lean's.
name-table: term-forms
name-table: binder-forms
name-table: command-forms
: form-in ( stx table -- xt ) kind-value dup 0= ?words ;   \ no words: it has none
defer sign-form? ( stx -- flag )
defer sign-out ( stx -- )
defer ident-out ( stx -- )
defer term-out ( stx -- )
: itself? ( stx -- flag )   \ Prop, _, ?_, Type*
  dup children# 1 3 within 0= if drop false exit then
  dup 1 ctor-get own-form? if stx-text ['] itself words-for? else drop false then ;
: itself-out ( stx -- ) stx-text word-out ;
\ A part of a term: from the column where the term begins, or two further in; and one that
\ a word stands behind, in its line or, if it took several, below it.
: line-from ( stx n -- )
  indent >r  2dup line-for drop term-out  r> wr wr-indent ! ;
: operand-out ( stx -- )
  lines? if dup indent line-for then
  text-made nip swap term-out  lines-since? ww ww-split ! ;
: inner-out ( stx -- ) lines? if indent 2 + line-from else term-out then ;
: above-out ( stx -- )
  text-made nip swap term-out  lines-since? if closing-line then ;
\ Another notation: each part a sign or a term, and the word one that the reader knows.
\ (A group is a sign with what the printer or a blank before it needs: |x|, l[0]!.)
: operand? ( stx -- flag )
  dup node? if s" group" kind-is? 0= else ident? then ;
: list? ( stx -- flag ) s" null" kind-is? ;
: operand-count ( stx -- n | -1 )   \ -1: a part is a list
  {: stx :}  0 stx children# 0 ?do stx i child-of
    dup list? if 2drop -1 unloop exit then  operand? if 1+ then loop ;
: other-word? ( c-addr u -- flag )   \ a word that the reader takes for something else
  2dup spelling 0<> -rot field? or ;
: known-notation? ( c-addr u n -- flag )
  >r 2dup other-word? if rdrop 2drop false exit then
  2dup name-like? if r> if 2drop false else takes-here 0= then exit then
  kind-of levels-of if drop levels# r> = else rdrop false then ;
\ termConst_1 is the second notation with the sign of termConst: one word for both. (Or
\ the first with the sign const_1: its signs, where Lean tells them, decide.)
: numbered-word ( kind-addr kind-u -- c-addr u true | kind-addr kind-u false )
  2dup without-number nip over = if false exit then
  2dup levels-of if drop 2drop binding-word shortest true else false then ;
: kind-word ( kind-addr kind-u -- c-addr u )
  numbered-word 0= if word-of without-number then ;
\ A kind that a file gave a name of its own, notation (name := k) .., has the word of its
\ signs. (`convert` leaves it in Lean's words: it may be a form that has none here yet.)
: signs-fit? ( stx -- flag )
  dup kind-text levels-of if drop else drop false exit then
  operand-count levels# =  binding-word other-word? 0= and ;
: notation-form? ( stx -- flag )
  dup kind-text kind-word dup if rot operand-count known-notation? exit then
  2drop  ww ww-again @ if signs-fit? else drop false then ;
: ?term-out ( stx -- ) dup operand? if operand-out else drop then ;
\ The word that the reader takes for a kind: _mod_ for term_Mod_, as its signs are.
: in-its-signs ( c-addr u -- c-addr' u' )
  {: a u :}  a u kind-of levels-of if drop else a u exit then
  binding-word 2dup a u kinds-alike? 0= if 2drop a u then ;
: signs-of ( kind-addr kind-u -- c-addr u ) levels-of if drop then binding-word ;
: notation-word ( kind-addr kind-u -- c-addr u )
  {: a u :}  a u kind-word dup if in-its-signs else 2drop a u signs-of then ;
\ A word of rows.fs stands for one kind of node. If it is a sign, ∘ₗ, or Lean named the
\ kind by its signs, term_On_, it is these signs, whoever made them; else if_then_else_ is
\ a form of Lean's or a library.
: named-by-signs? ( kind-addr kind-u -- flag )
  2dup s" term" string-prefix? if [char] _ byte-scan nip 0<> else 2drop false then ;
: sign-first? ( c-addr u -- flag )
  2dup s" _" string-prefix? if 1 /string then  name? 0= ;
: ?signs-hold ( stx signs? -- )   \ the word is of signs, or the form is the file's own
  if drop else 1 ctor-get own-form? 0= ?words then ;
\ The row k n of a word is of another kind than stx, and holds here; or of its own.
: row-fits? ( stx kind-addr kind-u -- stx kind-addr kind-u flag )
  2 pick kind-text 2over compare 0= ;
: ?kind-row ( stx kind-addr kind-u -- )
  row-fits? if named-by-signs? ?signs-hold else here? ?words drop then ;
: ?sign-row ( stx kind-addr kind-u -- ) row-fits? if 3drop else here? ?words drop then ;
: own-row? ( c-addr u -- flag )   \ it has no row, or is its own
  2dup kind-by-row compare 0= ;
: ?own-row ( stx c-addr u -- )
  2dup own-row? if 3drop exit then
  2dup sign-first? if kind-by-row ?sign-row else kind-by-row ?kind-row then ;
: ?own-word ( stx c-addr u -- c-addr u )   \ a word without a row names its kind
  2dup 2>r ?own-row 2r> ;
: notation-out ( stx -- )
  dup node-said
  dup 2 ctor-get ['] ?term-out array-each
  dup kind-text notation-word ?own-word sign-word-out ;
term-forms ' itself-out has-words sorry
\ (Of eval_prio.)
term-forms ' itself-out has-words prioDefault   term-forms ' itself-out has-words prioLow
term-forms ' itself-out has-words prioMid       term-forms ' itself-out has-words prioHigh
\ A node of Lean's around one part, as the steps of a `do` with one term alone.
: full-child ( stx i -- i' )   \ the next child with a token, else children#
  begin 2dup swap children# < while 2dup child-of leaves# 0= while 1+ repeat then nip ;
: sole-part ( stx -- stx' | 0 )   \ the only child with a token
  dup 0 full-child 2dup 1+ full-child {: s i j :}
  i s children# <  j s children# = and if s i child-of else 0 then ;
: wrapper? ( stx -- flag )
  dup s" doSeqIndent" kind-is? over s" doSeqItem" kind-is? or
  swap s" doExpr" kind-is? or ;
: wrapped-part ( stx -- stx' | 0 )   \ (a row of one between the two says nothing)
  sole-part dup if dup s" null" kind-is? if recurse then then ;
: wraps-one? ( stx -- flag )
  ww ww-again @ 0= if drop false exit then
  dup wrapper? if wrapped-part 0<> else drop false then ;
: wrapped-out ( stx -- ) wrapped-part term-out ;
defer binding-form? ( stx -- flag )   \ of a notation that binds a variable, ⨆ i, f i
defer bound-out ( stx -- )
: signs-form ( stx -- xt | 0 )
  dup notation-form? if drop ['] notation-out exit then
  wraps-one? if ['] wrapped-out else 0 then ;
: shaped-form ( stx -- xt | 0 )   \ of a kind that no table has
  dup itself? if drop ['] itself-out exit then
  dup sign-form? if drop ['] sign-out exit then
  dup binding-form? if drop ['] bound-out exit then
  signs-form ;
: term-form ( stx -- xt | 0 )
  dup ident? if drop ['] ident-out exit then  dup node? 0= if drop 0 exit then
  dup term-forms kind-value ?dup if nip else shaped-form then ;
\ (In words without the parentheses that the reader puts in, as Lean text with them.)
: form-out ( stx -- ) bare dup term-form dup 0= ?words execute ;
\ xt ( stx -- ), and where it has no words lean-xt ( stx -- ).
: tried ( stx xt -- true | stx false )   \ false: it has no words
  over >r catch dup no-words = if 2drop r> false exit then  throw rdrop true ;
: in-words-or ( stx xt lean-xt -- )
  locals# text-made nip indent lines? strange-told# {: lean-xt names at n in-lines told :}
  tried if exit then
  n wr wr-indent !  in-lines ww ww-lines !  told strange-told!
  names names-back  at text-back  lean-xt execute ;
: in-words-or-lean ( stx xt -- ) ['] lean-out in-words-or ;
: term-as ( stx lines? -- )
  lines? {: before :}  ww ww-lines !  ['] form-out in-words-or-lean
  before ww ww-lines ! ;
\ Whether a term stays in the line, with room for a sign behind it; one with a row of
\ closing words must be short too.
40 constant short-term   2 constant short-row   4 constant sign-room
: tried-alone ( stx -- stx )
  text-made nip >r  dup false term-as  text-made nip r> - short-term >
  ww ww-longest-row @ short-row > and  sign-room room-for? 0= or if no-line throw then ;
: in-one-line? ( stx -- flag )
  ww ww-longest-row off  locals# >r  ['] tried-alone line-alone nip
  r> names-back  ww ww-lines on ;
:noname ( stx -- )
  dup lean-opener lean-again if drop exit then
  dup lines? if in-one-line? else drop true then
  if false term-as exit then  dup bare term-form if line-again then  true term-as ;
is term-out
: pair-out ( stx -- ) 1 child-of operand-out ['] in-parentheses sign-say ;
term-forms ' pair-out has-words paren
\ The items of a list with commas between them.
: items-each ( stx xt -- )   \ xt ( item -- )
  {: items xt :} items children# 0 ?do items i child-of xt execute 2 +loop ;

\ The word is the sign that Lean read: it must be one of that form's, not of a parser made
\ by hand that gives this form's node to another sign.
: ?form-sign ( stx c-addr u -- c-addr u )
  {: stx a u :}  nothing-to-ask? 0= if a u stx 1 ctor-get form-sign? 0= ?words then  a u ;

\ ---- Signs between two terms.
: between-operands ( stx -- sign | missing )
  dup children# 3 = over 0 child-of operand? and over 2 child-of operand? and
  if 1 child-of dup operand? 0= if exit then then  drop 0 box ;
:noname ( stx -- flag )
  between-operands dup scalar? if drop false exit then
  leaf-text 2dup spelling if 2drop false exit then
  sign-of dup if >r 2drop drop r> then ; is sign-form?
\ (a : A) → B a: the sign closes the variable.
defer variable-before? ( stx -- flag )
defer binding-out ( stx -- )
:noname ( stx -- )
  dup node-said  dup 0 child-of variable-before? if binding-out exit then
  dup 0 child-of operand-out  dup 2 child-of operand-out
  dup 1 child-of leaf-text ?form-sign sign-word-out ; is sign-out

\ ---- Names, and what they are applied to.
: ?one-name ( c-addr u -- c-addr u )
  2dup one-name? 0= ?words ;
\ Whether a name written alone takes just those n values.
: takes-just? ( c-addr u n -- flag )
  {: n :}  2dup spelling if 2drop false else takes-here n = then ;
\ A name, or one with its universes: Small.{u, v}, one word as long as it is in one line.
: named? ( stx -- flag ) dup ident? swap s" explicitUniv" kind-is? or ;
: name-text ( stx -- c-addr u ) dup ident? if leaf-text else stx-text then ;
: ?name-word ( c-addr u -- c-addr u )
  2dup with-universes? if 2dup 10 byte-scan nip ?words else ?one-name then ;
: name-out ( c-addr u n -- )   \ behind n values that it takes
  >r ?name-word 2dup r> takes-just? if word-out else ticked-out then ;
:noname ( stx -- ) name-text 0 name-out ; is ident-out
term-forms ' ident-out has-words explicitUniv
: named-argument? ( stx -- flag ) s" namedArgument" kind-is? ;
: positional ( args -- n )   \ how many stand before the first with a name
  {: args :}  args children# 0 ?do
    args i child-of named-argument? if i unloop exit then loop
  args children# ;
\ -1: the name has a tick, and all stand behind it. That is where it would leave out an
\ argument that has a value of its own, and more is given: 1 f 2 $ is (f 1) 2.
: goes-on? ( f args n -- flag )   \ behind n of them stands one without a name
  over positional < if drop name-text optional-left? else 2drop false then ;
: beside-name# ( f args -- n )   \ all that it takes, or none
  positional {: given :}  name-text 2dup spelling if 2drop 0 exit then
  takes-here dup given > over 0< or if drop 0 then ;
: taken-by ( f args -- n | -1 )   \ how many of its arguments stand before it
  over named? 0= if 2drop 0 exit then  over from-lean? if 2drop 0 exit then
  2dup beside-name# dup {: n :}  goes-on? if -1 else n then ;
\ (An application as the function always has parentheses: the reader would go on with it.)
: function-out ( f n -- )
  over lean-opener lean-again if 2drop exit then
  over named? if swap name-text rot name-out exit then
  drop dup term-out
  bare s" app" kind-is? if ['] in-parentheses say then ;
: argument-out ( stx -- )
  dup named-argument? 0= if term-out exit then
  dup 3 child-of above-out ['] named-argument say 1 child-of leaf-text word-out ;
\ On lines: the name, and in its line the arguments that fit there; the others below it.
: argument-line ( stx -- )
  indent dup 2 + {: stx n in :}  stx in line-for
  text-made nip stx argument-out drop
  ['] argument-given say  n wr wr-indent ! ;
: applied-lines ( f args -- )
  2dup taken-by 0 min  true {: f args n beside? :}  f n function-out
  args children# 0 ?do args i child-of
    beside? if dup in-one-line? to beside? then
    beside? if argument-out ['] argument-given say else argument-line then loop ;
: applied-out ( stx -- )
  two-children  lines? if applied-lines exit then
  2dup taken-by {: f args n :}
  n 0 max 0 ?do args i child-of term-out loop  f n function-out
  args children# n 0 max ?do args i child-of argument-out ['] argument-given say loop ;
term-forms ' applied-out has-words app

\ ---- Other terms.
: dot-out ( stx -- ) 0 child-of operand? ?words ['] function-dot say ;
term-forms ' dot-out has-words cdot
: number-out ( stx -- )   \ 2, 2.5
  stx-text 2dup numeral? 0= ?words word-out ;
term-forms ' number-out has-words num
term-forms ' number-out has-words scientific
: angles-out ( stx -- )
  ['] angle-opened say  1 child-of ['] inner-out items-each
  ['] angle-closed closing-say ;
term-forms ' angles-out has-words anonymousCtor
name-table: item-openers   \ [a, b], {a, b}, #[a, b] and ![a, b]
item-openers ' list-opened has-words term[_]
item-openers ' set-opened has-words term{_}
item-openers ' vector-opened has-words vecNotation
item-openers ' array-opened has-words term#[_,]
: items-out ( stx -- )
  dup item-openers kind-value say
  1 child-of ['] inner-out items-each  ['] list-closed closing-say ;
term-forms ' items-out has-words term[_]
term-forms ' items-out has-words term{_}
term-forms ' items-out has-words term#[_,]
: vector-out ( stx -- )   \ (!₂[a, b], of a kind with that name too, has no word)
  dup 0 child-of leaf-text s" ![" compare ?words  items-out ;
term-forms ' vector-out has-words vecNotation
\ Lean's tree keeps every reading of a text: {a, b} is also a structure's, and a sign can
\ have two notations. One is written, and is read back as all of them: the first
\ that has words and whose kind Lean has not numbered, term_ᗮ and not term_ᗮ_1.
: numbered? ( stx -- flag )
  kind-text [char] _ after-last-char decimal-digits? ;
: worded? ( stx -- flag ) dup numbered? if drop false else term-form 0<> then ;
: first-worded ( stx -- stx' )
  dup children# 0 ?do dup i child-of worded? if i child-of unloop exit then loop
  0 child-of ;
: record-pair? ( stx -- flag ) s" structInst" kind-is? ;
\ {a, b} is a set for Lean too; where names stand it is a structure's.
: record-reading ( stx -- stx' )
  dup s" choice" kind-is? 0= if exit then
  dup children# 0 ?do dup i child-of record-pair? if i child-of unloop exit then loop ;
: chosen-reading ( stx -- stx' )
  rd rd-patterned @ if record-reading then
  dup s" choice" kind-is? if first-worded then ;
\ Which of them Lean takes is known only when it has the types. So where the words of a
\ text are written again, all must have the same tokens in the same groups; and where the
\ words tell of a form of Lean's own, none may be a form that a file made.
: ungrouped ( stx -- stx' ) ['] sole-part outermost ;
defer grouped-alike? ( stx1 stx2 -- flag )
: alike-from? ( stx1 i stx2 j -- flag )   \ their children from i and j on
  recursive  {: s i t j :}  s i full-child t j full-child {: k m :}
  k s children# = m t children# = and if true exit then
  s k child-of t m child-of grouped-alike? 0= if false exit then
  s k 1+ t m 1+ alike-from? ;
:noname ( stx1 stx2 -- flag )
  ungrouped swap ungrouped {: s t :}
  s span-of t span-of d= if s 0 t 0 alike-from? else false then ; is grouped-alike?
: fits-reading? ( chosen stx -- flag )
  2dup grouped-alike? 0= if 2drop false exit then
  swap dup itself? swap term-forms kind-value or
  if 1 ctor-get library-kind? else drop true then ;
: ?readings-alike ( stx chosen -- )
  {: stx chosen :}  stx children# 0 ?do
    chosen stx i child-of fits-reading? 0= ?words loop
  stx chosen others-said ;
: choice-out ( stx -- )
  dup chosen-reading  ww ww-again @ if 2dup ?readings-alike then  nip form-out ;
term-forms ' choice-out has-words choice
: tuple-out ( stx -- )   \ (a, b, c): the first, and the list of the others
  1 child-of  ['] tuple-opened say
  dup children# if
    dup 0 child-of inner-out  2 child-of ['] inner-out items-each else drop then
  ['] list-closed closing-say ;
term-forms ' tuple-out has-words tuple
\ x[i], and μ[X] of Mathlib, which has one more child before its bracket.
: indexed-out ( stx -- )
  dup 0 child-of operand-out  dup children# 2 - child-of operand-out
  ['] indexed sign-say ;
term-forms ' indexed-out has-words term__[_]
: adjoined-out ( stx -- )   \ K⟮x, y⟯
  dup 0 child-of operand-out  ['] adjoined-begun say
  2 child-of ['] term-out items-each  ['] adjoined say ;
term-forms ' adjoined-out has-words term_⟮_,,⟯
: dot-name-out ( stx -- )
  stx-text 2dup dot-name? 0= ?words  ticked-out ;
term-forms ' dot-name-out has-words dotIdent
: ascribed-out ( stx -- )
  dup 1 child-of operand-out  3 child-of
  dup children# if 0 child-of operand-out ['] ascribed-here
  else drop ['] ascribed-to-none then
  sign-say ;
term-forms ' ascribed-out has-words typeAscription
\ (Behind Lean text the reader does put them, where a field follows.)
: field-base ( stx -- )
  dup lean-opener lean-again if drop exit then
  dup bare term-form if above-out else bare lean-out then ;
: field-out ( stx -- )
  dup 0 child-of field-base  s" ." word-out  2 child-of stx-text out+ ;
term-forms ' field-out has-words proj
\ In a universe: max u v, of two, and u + 1.
: largest-out ( stx -- )
  1 child-of dup children# 2 <> ?words  two-children swap operand-out operand-out
  s" max" word-out ;
term-forms ' largest-out has-words max
: raised-out ( stx -- )
  dup 0 child-of operand-out  2 child-of itself-out  s" +" word-out ;
term-forms ' raised-out has-words addLit
: sort-out ( stx -- )
  dup 1 child-of dup children# if
    dup children# 1 > ?words  0 child-of operand-out
  else drop then
  0 child-of leaf-text word-out ;
: all-explicit-out ( stx -- ) stx-text 2dup all-explicit? 0= ?words word-out ;
term-forms ' sort-out has-words type
term-forms ' sort-out has-words sort

\ ---- Variables. one, all: the words for a variable and for some of one type.
: variable-out ( leaf -- ) leaf-text ?one-name 2dup local+ word-out ;
: names-out ( names one all -- )
  {: names one all :}
  names leaves# 1 = if one say ['] variable-out names leaves-each exit then
  all say  ['] variable-out names leaves-each  ['] list-closed say ;
\ (Lean's own _ for a type is '_ : a _ here says that there is none.)
: type-above-out ( T -- )
  dup bare s" hole" kind-is? if drop ['] hole-type say else above-out then ;
: type-out ( type -- )   \ of `: T`; _ for none
  dup children# if 1 child-of type-above-out else drop s" _" word-out then ;
: signed-out ( stx one all -- )   \ ( x y : T )
  2>r  dup 3 child-of children# ?words
  dup 2 child-of type-out  1 child-of 2r> names-out ;
defer default-value-out ( stx -- )   \ step-words.fs
: defaulted-out ( stx -- )   \ ( x : T := v )
  rd rd-optional on
  dup 2 child-of type-out  dup 3 child-of 0 child-of default-value-out
  1 child-of ['] defaulted ['] defaulted-all names-out ;
: explicit-out ( stx -- )
  dup 3 child-of children# if defaulted-out else ['] explicit ['] explicit-all signed-out
  then ;
: implicit-out ( stx -- ) ['] implicit ['] implicit-all signed-out ;
: strict-implicit-out ( stx -- ) ['] strict-implicit ['] strict-implicit-all signed-out ;
binder-forms ' explicit-out has-words explicitBinder
binder-forms ' implicit-out has-words implicitBinder
binder-forms ' strict-implicit-out has-words strictImplicitBinder
: instance-out ( stx -- )
  dup 2 child-of above-out  ['] instance say
  1 child-of dup children# if 0 child-of variable-out else drop s" _" word-out then ;
binder-forms ' instance-out has-words instBinder
: of-fun-out ( stx -- )   \ (x : T) behind fun
  dup 3 child-of 0 child-of type-above-out
  1 child-of ['] explicit ['] explicit-all names-out ;
binder-forms ' of-fun-out has-words typeAscription
: of-exists-out ( stx -- )
  dup 3 child-of type-above-out  1 child-of ['] explicit ['] explicit-all names-out ;
binder-forms ' of-exists-out has-words bracketedExplicitBinders
\ Variables without a type: names, and pairs of them, << a b >> or tuple[ a b ].
: ctor-pair? ( stx -- flag ) s" anonymousCtor" kind-is? ;
: tuple-pair? ( stx -- flag ) s" tuple" kind-is? ;
: record-taken ( stx -- stx' )   \ to be written, for all the readings
  dup record-reading  2dup <> ww ww-again @ and if 2dup ?readings-alike then  nip ;
: named-parts? ( stx -- flag )   \ what has names for its parts
  dup ctor-pair? if drop true exit then  dup tuple-pair? swap record-pair? or ;
defer untyped-part ( stx -- )
: type-in-brackets ( T -- ) s" of[" word-out  above-out  s" ]" word-out ;
: ascribed-part? ( stx -- flag )   \ (hx : T), a part of a pair
  dup s" typeAscription" kind-is? if 3 child-of children# 0<> else drop false then ;
: ascribed-part-out ( stx -- )
  dup 1 child-of untyped-part  3 child-of 0 child-of type-in-brackets ;
\ (a, b, c) is the first and the list of the others; () has neither.
: tuple-parts-out ( stx -- )
  dup children# if dup 0 child-of untyped-part  2 child-of ['] untyped-part items-each
  else drop then ;
: tuple-names-out ( stx -- )
  ['] tuple-opened say  1 child-of tuple-parts-out  ['] list-closed say ;
: pattern-angles-out ( stx -- )
  ['] angle-opened say  1 child-of ['] untyped-part items-each  ['] angle-closed say ;
\ { a , b := p , .. } is struct[ field a field b := p .. ].
: field-own-name ( structInstField -- leaf ) 0 child-of 0 child-of ;
: field-assigned ( structInstField -- null | 0 )   \ what stands behind its name
  1 child-of dup children# 0= if drop 0 then ;
: assigned-part-out ( structInstField null -- )   \ a := p
  swap field-own-name leaf-text ?one-name word-out  s" :=" word-out
  2 child-of 2 child-of untyped-part ;
: ?binds ( structInstField -- )   \ a field alone: for Lean its name must be no constant
  ww ww-again @ if drop exit then   \ of a text that is read, recorded.fs asks Lean
  field-own-name leaf-text pattern-name? 0= ?words ;
: field-part-out ( structInstField -- )
  s" field" word-out  dup field-assigned ?dup if assigned-part-out exit then
  dup ?binds field-own-name variable-out ;
: record-names-out ( stx -- )
  s" struct[" word-out  dup 2 child-of 0 child-of ['] field-part-out items-each
  3 child-of dup leaves# if stx-text word-out else drop then  ['] list-closed say ;
:noname ( stx -- )
  record-taken  dup tuple-pair? if tuple-names-out exit then
  dup record-pair? if record-names-out exit then
  dup ascribed-part? if ascribed-part-out exit then
  dup ctor-pair? if pattern-angles-out else ['] variable-out swap leaves-each then ;
is untyped-part
: untyped-each ( names -- )
  dup list? if 2 ctor-get ['] untyped-part array-each else untyped-part then ;
: untyped# ( names -- n ) dup list? if children# else drop 1 then ;
: untyped-out ( names -- )
  dup untyped# 1 = if ['] untyped say untyped-each exit then
  ['] untyped-all say untyped-each ['] list-closed say ;
defer odd-part? ( stx -- flag )   \ no name, _, pair of such or one with its type
: odd-angles? ( stx -- flag ) 1 child-of ['] odd-part? any-child? ;
: odd-tuple? ( stx -- flag )
  1 child-of dup children# 0= if drop false exit then
  dup 0 child-of odd-part? swap 2 child-of ['] odd-part? any-child? or ;
: signs-at? ( stx i -- flag ) child-of leaves# 0<> ;
\ A field with variables, a type or alternatives of its own, and sources, are odd.
: odd-field-name? ( structInstLVal -- flag )
  dup 1 signs-at? swap 0 child-of ident? 0= or ;
: odd-definition? ( stx -- flag )
  dup s" structInstFieldDef" kind-is? 0= if drop true exit then
  dup 1 signs-at? if drop true else 2 child-of odd-part? then ;
: odd-assigned? ( null -- flag )   \ of what stands behind the name
  dup 0 signs-at? over 1 signs-at? or if drop true else 2 child-of odd-definition? then ;
: odd-field? ( structInstField -- flag )
  dup node? 0= if drop false exit then   \ a comma
  dup 0 child-of odd-field-name? if drop true exit then
  field-assigned dup if odd-assigned? then ;
: odd-record? ( stx -- flag )
  dup 1 signs-at? over 4 signs-at? or if drop true exit then
  2 child-of 0 child-of ['] odd-field? any-child? ;
:noname ( stx -- flag )
  record-reading  dup tuple-pair? if odd-tuple? exit then
  dup record-pair? if odd-record? exit then
  dup ctor-pair? if odd-angles? exit then  dup ascribed-part? if drop false exit then
  dup node? if s" hole" kind-is? 0= else drop false then ; is odd-part?
: without-type? ( stx -- flag )
  record-reading  dup ident? if drop true exit then
  dup named-parts? if odd-part? 0= exit then
  dup s" hole" kind-is? swap s" binderIdent" kind-is? or ;
: with-type? ( stx -- flag ) without-type? 0= ;
: binder-out ( stx -- )
  dup without-type? if untyped-out exit then
  dup binder-forms form-in execute ;
: all-untyped? ( binders -- flag )
  ['] with-type? any-child? 0= ;
: binders-out ( binders -- n )   \ n: how many words close them
  dup all-untyped? if untyped-out 1 exit then
  2 ctor-get dup ['] binder-out array-each array-size ;
: binders+type-out ( binders type -- n )
  dup children# if
    type-behind type-above-out  ['] explicit ['] explicit-all names-out 1
  else drop binders-out then ;

\ ---- fun, ∀, ∃, and a sign behind a variable.
: at-fun? ( stx -- flag )   \ @fun x => e
  dup s" explicit" kind-is? if 1 child-of s" fun" kind-is? else drop false then ;
: begins-with? ( stx c-addr u -- flag )
  {: a u :}  bare  dup at-fun? if drop a u s" @fun" compare 0= exit then
  ['] any-leaf first-leaf dup if a u atom-is? then ;
\ The body, and n times the word that closes one variable.
: closed-out ( n body c-addr u -- )
  {: n body a u :}  a u spelling 0= ?words  body inner-out
  body a u begins-with? if ['] kept-apart closing-say then
  n 0 ?do a u closing-word-out loop ;
: head-text ( stx -- c-addr u ) 0 child-of leaf-text ;
: scoped-out ( i*x xt -- )   \ xt ( i*x -- ) names variables, which end with it
  locals# >r execute r> names-back ;
: binding-words ( stx -- )
  dup 0 child-of binder-out  dup 2 child-of inner-out
  1 child-of leaf-text closing-word-out ;
:noname ( stx -- ) ['] binding-words scoped-out ; is binding-out
name-table: arrow-binders
arrow-binders these-names explicitBinder implicitBinder instBinder strictImplicitBinder
arrow-binders these-names bracketedExplicitBinders
:noname ( stx -- flag ) arrow-binders kind-value 0<> ; is variable-before?
: basic-fun-as ( basicFun c-addr u -- )   \ the word that closes its variables
  {: f a u :}  f 0 child-of f 1 child-of binders+type-out  f 3 child-of a u closed-out ;
: basic-fun-out ( stx basicFun -- ) swap head-text basic-fun-as ;
name-table: fun-forms   \ xt ( stx part -- ), the part behind `fun`
fun-forms ' basic-fun-out has-words basicFun
: fun-words ( stx -- ) dup 1 child-of dup fun-forms form-in execute ;
: fun-out ( stx -- ) ['] fun-words scoped-out ;
term-forms ' fun-out has-words fun
: at-fun-words ( stx -- )   \ @fun; alternatives behind it have no words
  1 child-of 1 child-of dup s" basicFun" kind-is? 0= ?words  s" @fun" basic-fun-as ;
: at-sign-out ( stx -- )
  dup at-fun? if ['] at-fun-words scoped-out else all-explicit-out then ;
term-forms ' at-sign-out has-words explicit
: forall-words ( stx -- )
  {: f :}  f 1 child-of f 2 child-of binders+type-out
  f 4 child-of f head-text closed-out ;
: forall-out ( stx -- ) ['] forall-words scoped-out ;
term-forms ' forall-out has-words forall
term-forms ' forall-out has-words piNotation
: exists-binders ( stx -- n )   \ of an explicitBinders
  0 child-of dup s" unbracketedExplicitBinders" kind-is? if
    two-children binders+type-out else binders-out then ;
: exists-words ( stx -- )
  {: f :}  f 1 child-of s" explicitBinders" kind-is? 0= ?words
  f 1 child-of exists-binders  f 3 child-of f head-text closed-out ;
: exists-out ( stx -- ) ['] exists-words scoped-out ;
term-forms ' exists-out has-words term∃_,_
term-forms ' exists-out has-words term∃!_,_
term-forms ' exists-out has-words termΣ_,_
term-forms ' exists-out has-words termΣ'_,_
: ?said ( xt -- )   \ what was written last must be a spelling of that word
  {: xt :}  text-made bl after-last-char xt words-for? 0= ?words ;
: within-word ( sign -- ) leaf-text word-out s" :" out+ ['] bounded ?said ;
: within-before ( binder pred -- )
  dup 1 ctor-get own-form? 0= ?words
  dup 1 child-of above-out  0 child-of within-word  ['] variable-out swap leaves-each ;
: within-words ( stx -- )   \ ∀ x ∈ s, p
  {: f :}  f 2 child-of children# 2 <> ?words
  f 1 child-of f 2 child-of within-before  1 f 4 child-of f head-text closed-out ;
\ {x : A // p} and {x : A | p}
: named-before ( binder type -- ) type-above-out ['] explicit ['] explicit-all names-out ;
: subtype-words ( stx -- )
  {: f :}  f 2 child-of children# if f 1 child-of f 2 child-of 1 child-of named-before
  else f 1 child-of untyped-out then
  f 4 child-of inner-out ['] subtype-closed closing-say ;
: subtype-out ( stx -- ) ['] subtype-words scoped-out ;
term-forms ' subtype-out has-words term{_:_//_}
: ext-binder-out ( stx -- )   \ x, x : A or x ∈ s
  two-children  dup children# 0= if drop untyped-out exit then
  0 child-of dup s" group" kind-is? if 1 child-of named-before else within-before then ;
: set-words ( stx -- )
  dup 1 child-of ext-binder-out  3 child-of inner-out ['] set-closed closing-say ;
: set-builder-out ( stx -- ) ['] set-words scoped-out ;
term-forms ' set-builder-out has-words setBuilder
: pair-set-words ( stx -- )   \ {(a, b) : T | p}
  dup 1 child-of dup tuple-pair? 0= swap odd-part? or ?words
  dup 3 child-of type-above-out  ['] explicit say  dup 1 child-of tuple-names-out
  5 child-of inner-out ['] set-closed closing-say ;
: pair-set-out ( stx -- ) ['] pair-set-words scoped-out ;
term-forms ' pair-set-out has-words macroPattSetBuilder
: within-out ( stx -- ) ['] within-words scoped-out ;
term-forms ' within-out has-words term∀__,_
term-forms ' within-out has-words termΠ__,_
term-forms ' within-out has-words term∃__,_
term-forms ' within-out has-words term∃!__,_   \ Mathlib's

\ ---- What stands before a declaration.
: raw-out ( c-addr u -- ) 0 fresh-line out+ 0 fresh-line ;
: ?one-token ( c-addr u -- c-addr u )   \ (a string can hold a blank)
  2dup lfa-token-of 2over lfa-token= 0= ?words ;
: ?argument ( c-addr u -- c-addr u )   \ one token; a string and «a b» can hold blanks
  2dup string-token? if exit then  2dup one-name? 0= if ?one-token then ;
\ An attribute of one word; one with arguments, simp[[ high ]], with blanks where the file
\ has them, simps[[ +simpRhs ]]. (to: where the leaf before ends; -1 for the first, which
\ is the name and written already.)
: argument-word ( to leaf -- to' )
  dup scalar? ?words   \ Lean's missing, a part that is no tree
  over 0< if 2drop 0 exit then
  dup leaf-place {: to leaf from to' :}
  leaf leaf-text ?argument  from to = if out+ else word-out then  to' ;
\ (Where Lean reads a text in two ways, a choice, one of them is written.)
: comment-argument ( to stx -- to' ) nip dup stx-text raw-out span-of nip ;
: first-reading ( stx -- stx' ) dup 0 child-of tuck others-said ;
: argument-part ( to stx -- to' )  dup node-said
  dup s" docComment" kind-is? if comment-argument exit then
  dup node? 0= if argument-word exit then
  dup s" choice" kind-is? if first-reading recurse exit then
  {: stx :}  stx children# 0 ?do stx i child-of recurse loop ;
: argument-words ( stx -- ) -1 swap argument-part drop ;
: with-arguments-out ( stx -- )
  dup ['] any-leaf first-leaf leaf-text 2dup tactic-name? 0= ?words
  word-out s" [[" out+  argument-words s" ]]" word-out ;
: attribute-out ( stx -- )
  dup lean-opener lean-again if drop exit then
  dup stx-text 2dup one-name? >r  s" -" string-prefix? r> or if
    dup all-said stx-text word-out exit then
  ['] with-arguments-out ['] lean-out in-words-or ;
: leaf-out ( leaf -- ) leaf-text word-out ;
: attributes-out ( stx -- )
  s" @[" word-out  1 child-of ['] attribute-out items-each  s" ]" word-out ;
: given-names ( names -- ) [: leaf-text ?one-name word-out ;] swap leaves-each ;
: marked-out ( leaf -- ) leaf-text 2dup ['] mark-here words-for? 0= ?words word-out ;
: modifier-out ( stx i -- )   \ the comment, the attributes, a word
  over children# 0= if 2drop exit then
  dup 0= if drop stx-text raw-out exit then
  1 = if 0 child-of attributes-out else ['] marked-out swap leaves-each then ;
: modifiers-out ( stx -- ) dup children# 0 ?do dup i child-of i modifier-out loop drop ;

\ ---- Declarations.
: named-out ( stx -- )   \ a declId
  dup stx-text ?name-word word-out  0 child-of leaf-text ?one-name own-name! ;
\ The parts of a signature: its variables, and its type or a missing one.
: signature-type ( signature -- T )
  1 child-of dup s" null" kind-is? if 0 child-of then 1 child-of ;
: explicit# ( binder -- n )
  dup without-type? if drop 1 exit then
  dup s" explicitBinder" kind-is? if 1 child-of leaves# else drop 0 then ;
: with-value? ( binder -- flag )   \ ( x : T := v )
  dup s" explicitBinder" kind-is? if 3 child-of children# 0<> else drop false then ;
: variable-line ( stx -- ) dup 2 line-for binder-out ;
: variables-out ( binders -- )
  dup children# if 2 ctor-get ['] variable-line array-each else drop then ;
: explicit-in ( binders -- n )   \ up to the first that has a value
  {: binders :}  0  binders children# 0 ?do
    binders i child-of dup with-value? if drop leave then  explicit# + loop ;
: signature-out ( stx -- )
  dup 0 child-of variables-out
  dup signature-type dup scalar? if drop else dup 2 line-for term-out then
  0 child-of explicit-in rd rd-explicit ! ;
\ `:= value`, and how Lean sees that it ends. A proof by steps ends with the declaration.
defer proof-out ( stx -- )   \ step-words.fs
defer suffix-out ( stx n -- )   \ arm-words.fs; n: where its lines begin
defer helpers-out ( null -- )   \ there: the functions behind the value
: given-out ( value -- )   \ behind := ; a program begins its lines in the first column
  dup lean-opener lean-again if drop exit then
  dup s" byTactic" kind-is? if ['] proof-out in-words-or-lean exit then
  dup s" do" kind-is? if 0 wr wr-indent !  false term-as else term-out then ;
: simple-value-out ( stx -- )
  dup 3 child-of swap  dup 2 child-of swap
  dup 1 child-of 0 line-for  ['] any-assigned say  2 wr wr-indent !
  1 child-of given-out  0 suffix-out helpers-out ;
name-table: value-forms   \ xt ( stx -- )
value-forms ' simple-value-out has-words declValSimple
: value-out ( stx -- ) dup value-forms form-in execute ;
: end-word-out ( c-addr u -- )
  0 fresh-line max-n comments-before  ['] any-ended say word-out ;
defer derived-out ( stx -- )   \ structure-words.fs
: signature+value-out ( stx n -- )   \ its parts from the n-th on
  {: d at :}  d at child-of signature-out  d at 1+ child-of value-out
  d children# at 2 + ?do d i child-of derived-out loop ;
: definition-out ( stx -- )
  dup 0 child-of leaf-text word-out  dup 1 child-of named-out  dup 2 signature+value-out
  1 child-of 0 child-of leaf-text end-word-out ;
: instance-named-out ( stx -- c-addr u )   \ the name, or the word itself: what `end` says
  dup 3 child-of children# if
    3 child-of 0 child-of dup named-out 0 child-of leaf-text
  else 1 child-of leaf-text s" _" word-out then ;
: priority-out ( null -- )   \ of ( priority := 100 )
  dup children# 0= if drop exit then
  0 child-of 3 child-of dup leaves# 1 <> ?words
  s" priority:" word-out stx-text word-out ;
: instance-command ( stx -- )
  ['] marked-out over 0 child-of leaves-each  dup 2 child-of priority-out
  dup 1 child-of leaf-text word-out  dup instance-named-out 2>r
  4 signature+value-out 2r> end-word-out ;
: example-command ( stx -- )
  dup 0 child-of leaf-text 2dup word-out 2>r  1 signature+value-out 2r> end-word-out ;
name-table: declaration-forms
declaration-forms ' definition-out has-words theorem
declaration-forms ' definition-out has-words definition
declaration-forms ' definition-out has-words abbrev
: opaque-out ( stx -- )   \ its value can be missing
  dup 0 child-of leaf-text word-out  dup 1 child-of named-out
  dup 2 child-of signature-out  dup 3 child-of ['] value-out children-each
  1 child-of 0 child-of leaf-text end-word-out ;
declaration-forms ' opaque-out has-words opaque
declaration-forms ' instance-command has-words instance
declaration-forms ' example-command has-words example
: declaration-out ( stx -- )
  dup 0 child-of modifiers-out  1 child-of dup declaration-forms form-in execute ;
command-forms ' declaration-out has-words declaration
: lemma-out ( stx -- ) dup 0 child-of modifiers-out  1 child-of definition-out ;
command-forms ' lemma-out has-words lemma

\ ---- A whole command.
defer general-out ( stx -- )   \ sign-words.fs: of a command that no row here has
: general? ( stx -- flag ) command-forms kind-value 0= ;
: command-form ( stx -- )
  dup lean-opener lean-again if drop exit then
  dup command-forms kind-value ?dup if execute else general-out then ;
: command-written ( stx -- )
  0 fresh-line  command-form  max-n comments-before ;
: wording-ready ( c-addr u -- )
  ww ww-text 2!  ww ww-again @ 0= ww ww-lines !  -1 ww ww-closed !  slabs-ready none-taken
  2 cells ww ww-comments slab-ready  0 strange-told! ;
-524 constant ior-no-memory   \ ENOMEM, as Gforth's ALLOCATE gives it
\ A THROW that is no fault: Ctrl-C, and no memory, or the text would hang on what is free.
: ends-run? ( n -- flag )
  case user-interrupt of true endof  text-full of true endof
    rt-internal-panic of true endof  -59 of true endof  ior-no-memory of true endof
    false swap endcase ;
: fault-noted ( n -- )   \ n: of a THROW; no-words is no fault
  dup ends-run? if throw then
  dup no-words = if drop else ww ww-fault ! then ;
lf-text set-current
: command-words ( stx c-addr u -- flag )
  wording-ready  dup comments-noted
  ['] command-written catch dup 0= if 0= exit then
  fault-noted drop false ;
: fault-taken ( -- n ) ww ww-fault @  0 ww ww-fault ! ;
text-close
bridge-close
base !   \ the BASE this file was loaded with
