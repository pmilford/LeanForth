\ The state of the Lean-source parser (converter slice 1a): Lean's
\ ParserState and the parts of its ParserContext a parser changes
\ (Lean/Parser/Types.lean), kept in the current context, with the words
\ every step uses on them: the position, the error, the syntax stack and
\ its floor (Lean's withStackDrop), the one-token cache, the forbidden
\ tokens. Untrusted; LeanForth-specific.
\
\ ps-open ( c-addr u -- outcome ) starts a source text (its line starts
\ found); ps-command ( -- outcome ) starts a command (empty stack and
\ store, no error, no cache). pos@ pos! the byte offset; ps-get ( pos --
\ code ) and ps-next ( pos -- pos' ) read one character, Lean's
\ String.get and next: 'A' and one byte on at the end. err? the error
\ flag; raise ( msg -- ) Lean's mkError (the error and a missing node);
\ fail ( msg -- ) the error alone; ps-restore ( sz pos -- ). push pop back
\ size shrink the stack; node ( kind sz -- ) Lean's mkNode, node-of
\ ( kind sz -- ) without its error case. ps-stop! ( outcome -- ) stops the
\ parse for a reason other than the text (full, unsupported): the error
\ flag is set so that every parser returns, and the reason is kept.
\ State: the current context's record and slabs (lib/context.fs); a
\ context is single-threaded. Loads in decimal whatever BASE is, then
\ restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/slab.fs
require ../lib/text-run.fs
require ../lib/memo.fs
require ../core/lean-chars.fs
require ./stx.fs
require ./grammar.fs

begin-structure /ps
  field: ps-in       field: ps-len      \ the source text
  field: ps-pos                         \ Lean's s.pos, a byte offset
  field: ps-err                         \ true: s.errorMsg is set
  field: ps-msg                         \ its message, a counted string
  field: ps-tk                          \ the unexpected token's start, or -1
  field: ps-lhs                         \ s.lhsPrec
  field: ps-prec                        \ c.prec
  field: ps-saved                       \ c.savedPos?, or -1
  field: ps-forbid                      \ c.forbiddenTks: a list in ps-forbids, or -1
  field: ps-floor                       \ the stack below it is out of sight
  field: ps-tc-start  field: ps-tc-stop  field: ps-tc-stx   \ s.cache.tokenCache
  field: ps-stop                        \ ok, or why the parse stopped
  field: ps-stop-at                     \ where it stopped
  field: ps-gen  field: ps-gens         \ the parser cache's generation, the last one
  field: ps-depth                       \ the categories nested now
  6 cells +field ps-key                 \ a cache key being made
end-structure
/ps context-record: ps
/memo context-record: ps-memo          \ Lean's s.cache.parserCache
:noname ( -- ) ps-memo memo-free ; context-teardown
1 cells context-slab: ps-stack
1 cells context-slab: ps-lines
2 cells context-slab: ps-forbids         \ ( token next ) pairs

\ ---- The text.
: pos@ ( -- pos ) ps ps-pos @ ;
: pos! ( pos -- ) ps ps-pos ! ;
: ps-end? ( pos -- flag ) ps ps-len @ < 0= ;
: ps-text ( pos end -- c-addr u ) over - swap ps ps-in @ + swap ;
: ps-char ( pos -- code n )
  dup ps-end? if drop [char] A 0 exit then ps ps-in @ ps ps-len @ rot /string lean-char ;
: ps-get ( pos -- code ) ps-char drop ;
: ps-next ( pos -- pos' ) dup ps-char nip 1 max + ;
: cur ( -- code ) pos@ ps-get ;
: adv ( -- ) pos@ ps-next pos! ;
: ps-line-col ( pos -- line col ) ps ps-len @ min ps ps-in @ ps-lines line-col ;

\ ---- The error, and a stop for another reason.
: err? ( -- flag ) ps ps-err @ ;
: fail ( msg -- ) ps ps-msg ! -1 ps ps-tk ! true ps ps-err ! ;
: ps-stop! ( outcome -- )
  ps ps-stop dup @ if 2drop else ! pos@ ps ps-stop-at ! then c" parse stopped" fail ;
: ?stop ( outcome -- ) dup ok? if drop else ps-stop! then ;

\ ---- The syntax stack.
: size ( -- n ) ps-stack slab-count ;
: push ( stx -- ) ps-stack slab-push ?stop ;
: push? ( stx outcome -- ) dup ok? if drop push else nip ps-stop! then ;
: shrink ( n -- ) size min ps-stack slab-cut ;
: pop ( -- ) size 1- shrink ;
: back ( -- stx ) size dup ps ps-floor @ > if 1- ps-stack slab-at @ else drop 0 then ;
: missing ( -- ) 0 push ;
: raise ( msg -- ) fail missing ;
: error-at ( msg pos sz -- ) shrink pos! raise ;
: ps-restore ( sz pos -- ) pos! shrink false ps ps-err ! ;
: node-of ( kind sz -- )
  dup >r ps-stack slab-at size r@ - rot stx-node r> shrink push? ;
: node ( kind sz -- ) err? over size = and if 2drop missing else node-of then ;
\ Lean's mkUnexpectedTokenErrors: the token on top replaced by a missing
\ node, the position its start (iniPos when that is not 0).
: tok-pos ( stx -- pos ) stx-head dup 0< if drop pos@ else stx-range drop then ;
: unexpected-token ( msg pos -- )
  ?dup 0= if back tok-pos then pos! fail back tok-pos ps ps-tk ! pop missing ;

\ ---- The forbidden tokens: a list of name numbers, given back with
\ forbid-back when the parser that set them returns. A list is kept until
\ the command ends, so that its number names it in the cache's keys.
: forbid@ ( i -- token next ) ps-forbids slab-at 2@ ;
: forbidden? ( id -- flag )
  ps ps-forbid @ begin dup 0< 0= while forbid@ >r over = if r> 2drop true exit then r> repeat
  2drop false ;
: forbid ( id -- )
  dup forbidden? if drop exit then ps ps-forbid @ ps-forbids slab-2push
  dup ok? if drop ps-forbids slab-count 1- ps ps-forbid ! else ps-stop! then ;
: forbid-mark ( -- list ) ps ps-forbid @ ;
: forbid-back ( list -- ) ps ps-forbid ! ;

\ ---- Starting a text and a command.
: ps-command ( -- outcome )
  0 ps-stack slab-cut 0 ps-forbids slab-cut false ps ps-err ! 0 ps ps-msg ! -1 ps ps-tk !
  0 ps ps-lhs ! 0 ps ps-prec ! -1 ps ps-saved ! -1 ps ps-forbid ! 0 ps ps-floor !
  -1 ps ps-tc-start ! 0 ps ps-gen ! 0 ps ps-gens ! 0 ps ps-depth ! 6 6 ps-memo memo-ready stx-reset outcome-and ;
: ps-open ( c-addr u -- outcome )
  2dup ps ps-len ! ps ps-in ! 0 pos! 0 ps ps-stop ! ps-lines line-starts ;

base !   \ the BASE this file was loaded with
