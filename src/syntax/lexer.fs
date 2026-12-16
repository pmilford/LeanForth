\ The lexer of the Lean-source parser (converter slice 1a): Lean's
\ whitespace, comments, identifiers, literals and tokens
\ (Lean/Parser/Basic.lean, whitespace to peekToken), each pushing what
\ Lean pushes on the syntax stack with the same positions and errors.
\ The tokens are the grammar's (syntax/grammar.fs gr-token, the longest
\ active one). Untrusted; LeanForth-specific.
\
\ ws ( -- ) Lean's whitespace. token ( -- ) Lean's tokenFn: the next
\ token, from the one-token cache when it starts at the position. peek
\ ( -- stx true | false ) Lean's peekToken: the next token with the state
\ unchanged, or false with the error state. expect-token ( kind msg -- )
\ Lean's expectTokenFn. lx-ident ( start n id -- ) Lean's identFnAux, the
\ token n id (or 0 0) the longest one at start. lx-block ( missing? -- )
\ Lean's finishCommentBlock. lx-lit ( start kind -- ) Lean's
\ mkNodeToken. Recursion: none; every loop is a loop.
\ State: syntax/state.fs. Loads in decimal whatever BASE is, then
\ restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../core/lean-chars.fs
require ./stx.fs
require ./grammar.fs
require ./state.fs

: dec? ( code -- flag ) [char] 0 [char] 9 1+ within ;
: hex? ( code -- flag )
  dup dec? over [char] a [char] g within or swap [char] A [char] G within or ;
: id-start? ( code -- flag ) dup lean-id-first? swap $ab = or ;   \ a letter or «
: lx-white? ( code -- flag ) dup bl = over 9 = or over 10 = or swap 13 = or ;
: eoi-error ( -- ) c" unexpected end of input" raise ;
: lx-while ( xt -- ) begin pos@ ps-end? 0= while cur over execute while adv repeat then drop ;

\ ---- Whitespace and comments.
: lx-eoc ( missing? -- ) c" unterminated comment" swap if raise else fail then ;
: lx-dash ( n -- n' ) cur [char] / = if adv 1- then ;
: lx-slash ( n -- n' ) cur [char] - = if adv 1+ then ;
: lx-step ( n code -- n' ) dup [char] - = if drop lx-dash else [char] / = if lx-slash then then ;
: lx-block ( missing? -- )
  1 begin pos@ ps-end? if drop lx-eoc exit then cur adv lx-step dup 0= until 2drop ;
: lx-line ( -- ) begin pos@ ps-end? 0= cur 10 <> and while adv repeat ;
: ws-bad? ( code -- flag )
  dup 9 = if drop c" tabs are not allowed; please configure your editor to expand them" fail true exit then
  13 = dup if c" isolated carriage returns are not allowed" fail then ;
: after ( n -- code ) pos@ swap 0 ?do ps-next loop ps-get ;
: ws-comment? ( -- flag ) cur [char] - = 1 after [char] - = and ;
: ws-block? ( -- flag )
  cur [char] / = 1 after [char] - = and 2 after dup [char] - <> swap [char] ! <> and and ;
: ws-step ( -- more? )
  pos@ ps-end? if false exit then cur dup ws-bad? if drop false exit then
  dup bl = swap 10 = or if adv true exit then ws-comment? if adv adv lx-line true exit then
  ws-block? dup if adv adv false lx-block drop err? 0= then ;
: ws ( -- ) begin ws-step 0= until ;

\ ---- Tokens: an atom or ident from start to end, its trailing
\ whitespace read; a literal, a node of its kind over one atom.
: lx-tok ( start end kind -- ) >r dup pos! ws pos@ r> stx-token push? ;
: lx-lit ( start kind -- )
  err? if 2drop exit then size 2>r pos@ stx-atom lx-tok 2r> node-of ;

\ ---- Numbers: Lean's numberFnAux, takeDigitsFn and the scientific forms.
: lx-need ( -- ) pos@ ps-end? if eoi-error else c" unexpected character" raise then ;
: lx-digit ( xt need -- xt need' more? )
  pos@ ps-end? if false exit then cur [char] _ = if drop true adv true exit then
  cur 2 pick execute if drop false adv true exit then false ;
: lx-digits ( xt need -- ) begin lx-digit 0= until nip if lx-need then ;
: bin? ( code -- flag ) [char] 0 [char] 2 within ;
: oct? ( code -- flag ) [char] 0 [char] 8 within ;
: lx-radix ( code -- xt | 0 )
  $20 or dup [char] b = if drop ['] bin? exit then
  dup [char] o = if drop ['] oct? exit then [char] x = if ['] hex? else 0 then ;
: lx-sign ( pos -- pos' ) dup ps-get dup [char] - = swap [char] + = or if ps-next then ;
: lx-exponent ( -- )
  pos@ ps-next lx-sign dup ps-get dec? if pos! ['] dec? false lx-digits exit then
  drop c" missing exponent digits in scientific literal" raise ;
: lx-dot ( -- bare? )
  cur [char] . <> if false exit then adv cur dec? dup if ['] dec? false lx-digits then 0= ;
: lx-exp ( start bare? -- start )
  pos@ ps-end? if drop exit then cur $20 or [char] e = if drop lx-exponent exit then
  cur id-start? and if dup pos!
    c" unexpected identifier after decimal point; consider parenthesizing the number" raise then ;
: lx-decimal ( start -- )
  cur [char] . = 1 after [char] . = and if sk-num lx-lit exit then
  cur dup [char] . = swap $20 or [char] e = or 0= if sk-num lx-lit exit then
  lx-dot lx-exp sk-scientific lx-lit ;
: lx-number ( start -- )
  cur adv [char] 0 = if cur lx-radix ?dup if adv true lx-digits sk-num lx-lit exit then then
  ['] dec? false lx-digits lx-decimal ;

\ ---- Strings and characters: Lean's quotedCharCoreFn, stringGapFn,
\ strLitFnAux, charLitFnAux and the raw strings.
: lx-hex ( n -- )
  0 ?do pos@ ps-end? if eoi-error unloop exit then
    cur hex? 0= if c" invalid hexadecimal numeral" raise unloop exit then adv loop ;
: lx-gap-line ( seen -- seen' more? )
  if c" unexpected additional newline in string gap" raise true false else adv true true then ;
: lx-gap-step ( seen -- seen' more? )
  pos@ ps-end? if false exit then cur 10 = if lx-gap-line exit then
  cur lx-white? if adv true exit then false ;
\ Begun on the newline, so Lean's "expecting newline in string gap" never occurs.
: lx-gap ( -- ) false begin lx-gap-step 0= until drop ;
: quotable? ( code -- flag )
  dup [char] \ = over [char] " = or over [char] ' = or over [char] r = or
  over [char] n = or swap [char] t = or ;
: lx-quoted ( string? -- )
  pos@ ps-end? if drop eoi-error exit then cur quotable? if drop adv exit then
  cur [char] x = if drop adv 2 lx-hex exit then cur [char] u = if drop adv 4 lx-hex exit then
  cur 10 = and if lx-gap else c" invalid escape sequence" raise then ;
: lx-string ( start -- )
  begin pos@ ps-end? if pos! c" unterminated string literal" raise exit then
    cur adv dup [char] " = if drop sk-str lx-lit exit then
    [char] \ = if true lx-quoted err? if drop exit then then
  again ;
: lx-char ( start -- )
  pos@ ps-end? if drop eoi-error exit then cur adv [char] \ = if false lx-quoted then
  err? if drop exit then cur adv [char] ' = if sk-char lx-lit exit then
  drop c" missing end of character literal" raise ;
: lx-raw-step ( n k -- n k' done? )
  cur adv dup [char] " = if 2drop 0 over 0= exit then
  [char] # = over 0< 0= and if 1+ 2dup = exit then drop -1 false ;
: lx-hashes ( -- n ) 0 begin cur [char] # = while 1+ adv repeat adv ;
: lx-raw ( start -- )
  lx-hashes -1 begin pos@ ps-end? if 2drop pos! c" unterminated raw string literal" raise exit then
    lx-raw-step until 2drop sk-str lx-lit ;

\ ---- Identifiers and tokens: Lean's identFnAux, mkIdResult and
\ mkTokenAndFixPos. A token wins over an identifier as long or longer.
: lx-token ( start n id -- )
  over 0= if 2drop pos! c" token expected" raise exit then
  forbidden? if drop pos! c" forbidden token" raise exit then over + stx-atom lx-tok ;
: lx-escaped ( -- ok? )
  adv pos@ begin pos@ ps-end? 0= cur $bb <> and while adv repeat
  pos@ ps-end? if pos! c" unterminated identifier escape" raise false else drop adv true then ;
: lx-part ( -- n ) \ 1 a part read, 0 no identifier here, -1 an error
  cur $ab = if lx-escaped if 1 else -1 then exit then
  cur lean-id-first? if adv ['] lean-id-rest? lx-while 1 else 0 then ;
: lx-cont? ( -- flag ) cur [char] . = 1 after id-start? and pos@ ps-next ps-end? 0= and ;
: lx-id-result ( start n id -- )
  over 0> if 2 pick pos@ swap - 2 pick > 0= if lx-token exit then then
  2drop pos@ stx-ident lx-tok ;
: lx-ident ( start n id -- )
  begin pos@ ps-end? if 2drop drop eoi-error exit then lx-part
    dup 0< if drop 2drop drop exit then 0= if lx-token exit then lx-cont? while adv repeat
  lx-id-result ;
: lx-name ( start -- )
  dup ps-next pos! 0 0 lx-ident err? if exit then
  back dup stx-range rot stx-trail stx-atom stx-token pop size >r push? sk-name r> node-of ;

\ ---- Lean's tokenFnAux: a literal by its first character, else the
\ longest token or an identifier.
: lx-str? ( start -- flag ) ps-get [char] " = ;
: lx-chr? ( start -- flag ) dup ps-get [char] ' = swap ps-next ps-get [char] ' <> and ;
: lx-num? ( start -- flag ) ps-get dec? ;
: lx-nam? ( start -- flag ) dup ps-get [char] ` = swap ps-next ps-get id-start? and ;
: lx-raw? ( start -- flag )
  dup ps-get [char] r <> if drop false exit then
  ps-next begin dup ps-end? 0= over ps-get [char] # = and while ps-next repeat ps-get [char] " = ;
: lx-after ( start xt -- ) over ps-next pos! execute ;
: lx-str ( start -- ) ['] lx-string lx-after ;
: lx-chr ( start -- ) ['] lx-char lx-after ;
: lx-rawstr ( start -- ) ['] lx-raw lx-after ;
create lx-kinds
  ' lx-str? , ' lx-str , ' lx-chr? , ' lx-chr , ' lx-num? , ' lx-number ,
  ' lx-nam? , ' lx-name , ' lx-raw? , ' lx-rawstr , 0 ,
: lx-word ( start -- ) dup ps ps-len @ ps-text gr-token lx-ident ;
: lx-any ( -- )
  pos@ lx-kinds begin dup @ while
    2dup @ execute if cell+ @ execute exit then 2 cells +
  repeat drop lx-word ;
: lx-cache ( start -- )
  err? if drop exit then ps ps-tc-start ! pos@ ps ps-tc-stop ! back ps ps-tc-stx ! ;
: token ( -- )
  pos@ ps-end? if eoi-error exit then
  ps ps-tc-start @ pos@ = if ps ps-tc-stx @ push ps ps-tc-stop @ pos! exit then
  pos@ lx-any lx-cache ;
: peek ( -- stx true | false )
  ps ps-tc-start @ pos@ = if ps ps-tc-stx @ true exit then
  size pos@ token err? if 2drop false exit then back -rot ps-restore true ;
: expect-token ( kind msg -- )
  token err? if 2drop exit then swap back stx-kind = if drop else 0 unexpected-token then ;

base !   \ the BASE this file was loaded with
