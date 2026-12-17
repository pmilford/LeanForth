\ The grammar of the Lean-source parser (converter slice 1a): the syntax
\ data scripts/export-syntax.sh writes with pinned Lean
\ (docs/programming/SYNTAX_DATA.md), read by front/data-file.fs's
\ dfile-read and kept in the current context. The data is Lean's own
\ grammar, built-in parsers included: its tokens, its categories with
\ their leading identifier behaviour, the leading and trailing parsers of
\ each category with their priorities and first tokens, and every parser
\ as a tree of Lean's combinators. There is no Forth word per Lean
\ construct: a tree is compiled into cells, each node the runner of its
\ combinator (a row of the primitives' table that syntax/parse.fs fills
\ while it loads) and its arguments. Untrusted and fail-closed;
\ LeanForth-specific.
\
\ grammar-read ( c-addr u -- outcome ) reads the file: ok, invalid for a
\ malformed or damaged file (grammar-error says where and why: the codes
\ of data-file.fs, 10 a malformed record or tree among them, then
\ gr-e-combinator 12 a combinator the parser lacks, gr-e-category 14 an
\ unknown category, gr-e-twice 15 a parser given twice), unsupported for
\ another format version or Lean, full when the heap has no room. A read
\ that is not ok keeps nothing. Every name, kind and token is a number
\ (gr-name finds it, gr-text gives its text back); gr-root ( id -- ip |
\ -1 ) a parser's compiled tree, gr-code@ ( ip -- x ) its cells; gr-cat
\ ( id -- cat | -1 ) a category and gr-behavior ( cat -- 0|1|2 ) its
\ behaviour (default, symbol, both); gr-first ( tb key -- e | -1 ) the
\ parsers of table tb (a category's number twice, plus one for its
\ trailing parsers) indexed by key, gr-unindexed ( tb -- e | -1 ) the
\ others, newest first as Lean keeps them, each entry e read by gr-entry
\ ( e -- next id prio scope ). gr-syntax? ( kind -- flag ) a command kind
\ whose elaboration declares syntax (the data's declares_syntax);
\ gr-module? ( c-addr u -- flag ) a module the data's header names or one
\ below it (Init.Core under Init). Scoped syntax (Lean's `scoped`):
\ gr-scope-open ( id -- outcome ) makes a namespace's tokens and parsers
\ active, gr-scope-mark ( -- n ) and gr-scope-cut ( n -- outcome ) close
\ those opened after a mark; gr-active? ( scope -- flag ); gr-token
\ ( c-addr u -- n id | 0 0 ) the
\ longest active token the text starts with.
\ State: the current context's record and slabs; built while a read runs
\ and read-only after it. The primitives' table is filled while loading
\ (gr-primitive refuses to run after context-new). Loads in decimal
\ whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/slab.fs
require ../lib/json.fs
require ../lib/name-table.fs
require ../lib/prefix-table.fs
require ../core/resolve-name.fs
require ../import/manifest.fs
require ../front/data-file.fs

5 constant gr-kinds#   \ category leading parser token trailing
12 constant gr-e-combinator   14 constant gr-e-category   15 constant gr-e-twice
begin-structure /gr-row            \ the members of the record being read (dfile-fields)
  field: gw-name                   \ its name or text, a registration's table
  field: gw-value                  \ a behaviour, a registration's parser, a tree
  field: gw-prio                   \ a registration's priority, a parser's declares_syntax
  field: gw-scope                  \ a token's or a registration's scope, or -1
end-structure
begin-structure /gr
  /dfile +field gr-file            \ first: grammar is the file's reader and its JSON view
  field: gr-names                  \ every name and token text, numbered as added
  field: gr-tokens                 \ the active tokens, for the lexer
  gr-kinds# cells +field gr-counts
  gr-kinds# cells +field gr-expected
  /gr-row +field gr-row
  33 cells +field gr-fixed         \ the numbers of the names the parser itself uses
end-structure
/gr context-record: grammar
begin-structure /gr-info           \ per name
  field: gi-root                   \ the parser's compiled tree, or -1
  field: gi-cat                    \ the category's number, or -1
  field: gi-heads                  \ the tables it is a key of: a head, or -1
  field: gi-scoped                 \ true: tokens or parsers are scoped to it
  field: gi-syntax                 \ true: a command kind that declares syntax
  field: gi-module                 \ true: a module the data covers
end-structure
begin-structure /gr-head           \ the parsers of one key in one table
  field: gh-next   field: gh-table   field: gh-first
end-structure
begin-structure /gr-entry          \ one parser of a table
  field: ge-next   field: ge-id   field: ge-prio   field: ge-scope
end-structure
begin-structure /gr-cat
  field: gc-name   field: gc-behavior   2 cells +field gc-unindexed
end-structure
1 cells context-slab: gr-code
/gr-info context-slab: gr-info
/gr-head context-slab: gr-heads
/gr-entry context-slab: gr-entries
/gr-cat context-slab: gr-cats
2 cells context-slab: gr-toks      \ ( text scope ) per token
1 cells context-slab: gr-active    \ the scopes opened

\ ---- Names, and failing at the current line.
: gr-name ( c-addr u -- id true | false ) grammar gr-names @ prefix-find ;
: gr-text ( id -- c-addr u ) dup 0< if drop 0 0 else grammar gr-names @ prefix-text then ;
: gr-info@ ( id -- addr ) gr-info slab-at ;
: gr-info-new ( -- outcome )
  gr-info slab-claim-one ok-then?
  if dup /gr-info 255 fill gi-scoped 3 cells erase outcome-ok then ;
: gr-intern ( c-addr u -- id outcome )
  2dup gr-name if nip nip outcome-ok exit then
  grammar gr-names @ dup prefix-count dup >r swap prefix-add
  dup ok? if drop gr-info-new then r> swap ;
: gr-bad ( code -- outcome ) grammar dfile-bad ;
: gr-malformed ( -- -1 outcome ) dfile-e-malformed gr-bad no-result ;
: gr-code@ ( ip -- x ) gr-code slab-at @ ;
: gr-code! ( x ip -- ) gr-code slab-at ! ;
: gr-root ( id -- ip | -1 ) gr-info@ gi-root @ ;
: gr-cat ( id -- cat | -1 ) gr-info@ gi-cat @ ;
: gr-syntax? ( kind -- flag ) gr-info@ gi-syntax @ ;
\ A module name's text before its last part.
: gr-parent ( c-addr u -- c-addr u' true | false )
  dotted-parent dup if true else 2drop false then ;
: gr-module? ( c-addr u -- flag )
  begin 2dup gr-name if gr-info@ gi-module @ if 2drop true exit then then
    gr-parent 0= until false ;
: gr-behavior ( cat -- b ) gr-cats slab-at gc-behavior @ ;
: gr-entry ( e -- next id prio scope )
  gr-entries slab-at dup ge-next @ over ge-id @ rot dup ge-prio @ swap ge-scope @ ;
: ge-id@ ( e -- id ) gr-entries slab-at ge-id @ ;
: ge-prio@ ( e -- prio ) gr-entries slab-at ge-prio @ ;

\ ---- Values: each reader ( index -- x outcome ) takes index -1 for a
\ member the record lacks (dfile-fields), an optional one alone ok.
: gr-array ( index -- n first true | false )
  dup json-array grammar json-items-of if swap grammar json-contents nip true
  else drop false then ;
: gr-arg-string ( index -- id outcome ) \ the empty text is name -2
  grammar json-string-of 0= if gr-malformed exit then
  dup if gr-intern else 2drop -2 outcome-ok then ;
: gr-a-name ( index -- id outcome )
  gr-arg-string over 0< over ok? and if 2drop gr-malformed then ;
: gr-arg-nat ( index -- u outcome )
  dup 0< if drop gr-malformed exit then grammar json-u
  if outcome-ok else gr-malformed then ;
: gr-arg-bool ( index -- flag outcome )
  grammar json-bool if outcome-ok else gr-malformed then ;
: gr-a-flag ( index -- flag outcome )
  dup 0< if drop false outcome-ok else gr-arg-bool then ;
: gr-a-scope ( index -- id outcome )
  dup 0< if outcome-ok exit then gr-a-name dup ok?
  if over gr-info@ true swap gi-scoped ! then ;
: gr-items ( xt first n -- outcome ) \ xt ( item -- outcome ) on each, while ok
  0 ?do 2dup swap execute ok-then? 0= if nip unloop exit then grammar json-next loop
  2drop outcome-ok ;
: gr-each ( index xt -- outcome )
  swap gr-array if swap gr-items else drop gr-malformed nip then ;

\ ---- Compiling a tree: a node's cells claimed first (its runner, then
\ one per argument), then its arguments compiled after them.
defer gr-tree ( index -- ip outcome )
\ The value xt reads of the argument at index, stored in cell cur.
: gr-put ( cur index xt -- cur' index' outcome )
  over swap execute ok-then? 0= if exit then
  rot tuck gr-code! 1+ swap grammar json-next outcome-ok ;
: gr-strings ( cur index n -- outcome )
  0 ?do ['] gr-arg-string gr-put dup ok? 0=
  if nip nip unloop exit then drop loop 2drop outcome-ok ;
: gr-arg-strings ( index -- ip outcome ) \ a count, then the names
  gr-array 0= if gr-malformed exit then over 1+ gr-code
  slab-claim ok-then? 0= if nip nip no-result exit then
  >r over r@ gr-code! r@ 1+ swap rot gr-strings r> swap ;
\ The argument kinds of a primitive's spec: p a parser, s a string (its
\ name number), n a natural number, b a boolean, S strings (the cells of
\ a count and the numbers).
create gr-arg-kinds
  char p , ' gr-tree , char s , ' gr-arg-string , char n , ' gr-arg-nat ,
  char b , ' gr-arg-bool , char S , ' gr-arg-strings , 0 ,
: gr-arg-of ( char -- xt | 0 )
  gr-arg-kinds begin dup @ while 2dup @ =
  if nip cell+ @ exit then 2 cells + repeat 2drop 0 ;
\ The primitives' table: each entry's data the runner's xt, then the
\ arguments' kinds as a counted string, every letter one of gr-arg-kinds'
\ (checked while loading, so that compiling finds each).
name-table: gr-prims
: gr-spec? ( c-addr u -- flag )
  bounds ?do i c@ gr-arg-of 0= if unloop false exit then loop true ;
: gr-primitive ( xt c-addr u spec-addr spec-u -- )
  context-sealed? abort" grammar: a primitive after context-new"
  2dup gr-spec? 0= abort" grammar: a primitive's argument kind unknown"
  2swap gr-prims name-entry align rot , counted, ;
: gr-prim ( entry -- xt c-addr u ) name-entry-data dup @ swap cell+ count ;
: gr-args ( cur index c-addr u -- outcome )
  bounds ?do i c@ gr-arg-of gr-put dup ok? 0= if nip nip unloop exit then drop loop
  2drop outcome-ok ;
: gr-node-cells ( xt u -- ip outcome )
  1+ gr-code slab-claim ok-then? if tuck gr-code! outcome-ok else nip no-result then ;
: gr-node ( n first entry -- ip outcome )
  gr-prim 2>r rot r@ 1+ <> if 2drop 2r> 2drop gr-malformed exit then
  r@ gr-node-cells ok-then? 0= if nip no-result 2r> 2drop exit then
  tuck 1+ swap grammar json-next 2r> gr-args ;
:noname ( index -- ip outcome )
  gr-array 0= if gr-malformed exit then
  dup grammar json-string-of 0= if 2drop gr-malformed exit then
  gr-prims name-table-find ?dup 0=
  if 2drop gr-e-combinator gr-bad no-result exit then gr-node ;
is gr-tree

\ ---- Records, their members read into gr-row by rows (data-file.fs).
: gr-fields ( object rows -- outcome ) \ into gr-row
  grammar gr-row grammar dfile-into ! swap grammar dfile-fields ;
: gr-row@ ( -- row ) grammar gr-row ;
: gr-a-parser ( index -- id outcome ) \ a parser's name, given once
  gr-a-name ok-then? 0= if no-result exit then
  dup gr-root 0< if outcome-ok else drop gr-e-twice gr-bad no-result then ;
create gr-parser-rows
  ' gr-a-parser , 0 gw-name , s" name" counted,
  ' gr-tree , 0 gw-value , s" tree" counted,
  ' gr-a-flag , 0 gw-prio , s" declares_syntax" counted,  0 ,
: gr-parser-add ( -- outcome )
  gr-row@ dup gw-value @ over gw-name @ gr-info@
  tuck gi-root ! swap gw-prio @ swap gi-syntax !
  outcome-ok ;
: gr-on-parser ( object -- outcome ) gr-parser-rows gr-fields ['] gr-parser-add ok-and ;
create gr-token-rows
  ' gr-a-name , 0 gw-name , s" text" counted,
  ' gr-a-scope , 0 gw-scope , s" scope" counted,  0 ,
: gr-token-add ( -- outcome ) gr-row@ dup gw-name @ swap gw-scope @ gr-toks slab-2push ;
: gr-on-token ( object -- outcome ) gr-token-rows gr-fields ['] gr-token-add ok-and ;
create gr-behaviors s" default" counted,
  s" symbol" counted, s" both" counted, 0 0 counted,
: gr-a-behavior ( index -- b outcome )
  grammar json-string-of if gr-behaviors counted-index
  if outcome-ok exit then then gr-malformed ;
create gr-cat-rows
  ' gr-a-name , 0 gw-name , s" name" counted,
  ' gr-a-behavior , 0 gw-value , s" behavior" counted,  0 ,
: gr-cat-new ( name b -- outcome )
  gr-cats slab-claim-one dup ok? 0= if nip nip nip exit then drop
  tuck gc-behavior ! 2dup gc-name ! gc-unindexed -1 over ! -1 swap cell+ !
  gr-cats slab-count 1- swap gr-info@ gi-cat ! outcome-ok ;
: gr-cat-add ( -- outcome ) gr-row@ gw-name cell-pair@ gr-cat-new ;
: gr-on-category ( object -- outcome ) gr-cat-rows gr-fields ['] gr-cat-add ok-and ;

\ ---- Tables: a key's head in table tb (a category's number twice, plus
\ one for its trailing parsers), and an entry put in front of a list, as
\ Lean's TokenMap.insert does.
: gr-head-find ( tb key -- head | -1 )
  gr-info@ gi-heads @ begin dup 0< 0= while
    2dup gr-heads slab-at gh-table @ = if nip exit then gr-heads slab-at gh-next @
  repeat nip ;
: gr-first ( tb key -- e | -1 )
  gr-head-find dup 0< if exit then gr-heads slab-at gh-first @ ;
: gr-unindexed-at ( tb -- addr ) dup 2/ gr-cats slab-at gc-unindexed swap 1 and cells + ;
: gr-unindexed ( tb -- e | -1 ) gr-unindexed-at @ ;
: gr-head-fill ( tb key addr -- )
  rot over gh-table ! -1 over gh-first ! swap gr-info@ gi-heads @ swap gh-next ! ;
: gr-head-new ( tb key -- head outcome )
  2dup gr-heads slab-claim-one dup ok? 0= if >r 2drop 2drop drop -1 r> exit then drop
  gr-head-fill nip gr-heads slab-count 1- tuck swap gr-info@ gi-heads ! outcome-ok ;
: gr-head ( tb key -- head outcome )
  2dup gr-head-find dup 0< if drop gr-head-new else nip nip outcome-ok then ;
: gr-entry-new ( next id prio scope -- e outcome )
  gr-entries slab-claim-one dup ok? 0= if >r 2drop 2drop drop -1 r> exit then drop
  tuck ge-scope ! tuck ge-prio ! tuck ge-id !
  ge-next ! gr-entries slab-count 1- outcome-ok ;

\ ---- A registration: its category, parser, priority, scope, then its
\ first tokens (each once) or, without them, the category's other list.
: gr-a-table ( index -- tb outcome ) \ a category's leading table
  gr-a-name ok-then? 0= if no-result exit then
  gr-cat dup 0< if drop gr-e-category gr-bad no-result else 2* outcome-ok then ;
create gr-reg-rows
  ' gr-a-table , 0 gw-name , s" category" counted,
  ' gr-a-name , 0 gw-value , s" parser" counted,
  ' gr-arg-nat , 0 gw-prio , s" prio" counted,
  ' gr-a-scope , 0 gw-scope , s" scope" counted,  0 ,
: gr-add ( addr -- outcome )
  dup @ gr-row@ dup gw-value @ over gw-prio @ rot gw-scope @ gr-entry-new
  ok-then? if swap ! outcome-ok else nip then ;
: gr-dup? ( addr -- flag ) @ dup 0< if drop false else ge-id@ gr-row@ gw-value @ = then ;
: gr-add-key ( index -- outcome )
  gr-a-name ok-then? 0= if exit then
  gr-row@ gw-name @ swap gr-head ok-then? 0= if exit then
  gr-heads slab-at gh-first dup gr-dup? if drop outcome-ok else gr-add then ;
: gr-reg-first ( object -- outcome )
  c" first" grammar dfile-index dup grammar json-null json-kind-at?
  if drop gr-row@ gw-name @ gr-unindexed-at gr-add else ['] gr-add-key gr-each then ;
: gr-on-reg ( object trailing -- outcome )
  over gr-reg-rows gr-fields ok-then? if gr-row@ gw-name +! gr-reg-first else nip then ;
: gr-on-leading ( object -- outcome ) 0 gr-on-reg ;
: gr-on-trailing ( object -- outcome ) 1 gr-on-reg ;

\ ---- The file: the header's own members (its Lean, the records'
\ SHA-256, their numbers by kind, the modules), and each record by kind.
create gr-kind-names
  s" category" counted, s" leading" counted, s" parser" counted, s" token" counted,
  s" trailing" counted, 0 0 counted,
create gr-handlers
  ' gr-on-category , ' gr-on-leading , ' gr-on-parser , ' gr-on-token , ' gr-on-trailing ,
: gr-expect ( records k -- records outcome )
  2dup gr-kind-names swap counted-nth grammar dfile-index gr-arg-nat
  ok-then? if swap cells grammar gr-expected + ! outcome-ok else nip then ;
: gr-numbers ( object -- outcome )
  c" records" grammar dfile-index dup grammar json-object json-kind-at?
  if gr-kinds# ['] gr-expect ok-each else drop gr-malformed then nip ;
: gr-module ( index -- outcome )
  gr-a-name ok-then? if gr-info@ true swap gi-module ! outcome-ok then ;
: gr-modules ( object -- outcome ) c" modules" grammar dfile-index ['] gr-module gr-each ;
: gr-lean ( object -- outcome ) grammar dfile-lean ;
: gr-hash ( object -- outcome ) grammar dfile-hash ;
create gr-head-steps  ' gr-lean , ' gr-hash , ' gr-numbers , ' gr-modules , 0 ,
: gr-kind ( c-addr u -- k true | false ) gr-kind-names counted-index ;
: gr-record ( object k -- outcome ) cells gr-handlers + @ execute ;
: gr-tallies ( -- counts expected n ) grammar gr-counts grammar gr-expected gr-kinds# ;
here s" syntax_data" counted,
  here s" leanforth-syntax-data" counted,  here s" 1" counted,
: gr-header ( object -- outcome ) gr-head-steps outcome-steps ;
create gr-spec  rot , swap , ,  ' gr-header , ' gr-kind , ' gr-record , ' gr-tallies ,

\ ---- The names the parser itself uses, numbered first.
create gr-fixed-names
  s" null" counted, s" choice" counted, s" hygieneInfo" counted, s" num" counted,
  s" str" counted, s" char" counted, s" name" counted, s" scientific" counted,
  s" fieldIdx" counted, s" hexnum" counted, s" ident" counted, s" syntax" counted,
  s" stx" counted, s" command" counted, s" Lean.Parser.Term.isIdent" counted,
  s" Lean.Parser.Term.isIdentOrDotIdentOrProj" counted,
  s" Lean.Parser.Term.dotIdent" counted,
  s" Lean.Parser.Term.proj" counted, s" Lean.Parser.Module.header" counted,
  s" Lean.Parser.Command.declaration" counted, s" Lean.Parser.Command.theorem" counted,
  s" Lean.Parser.Command.open" counted, s" Lean.Parser.Command.namespace" counted,
  s" Lean.Parser.Command.section" counted, s" Lean.Parser.Command.end" counted,
  s" Lean.Parser.Command.openSimple" counted, s" Lean.Parser.Command.openScoped" counted,
  s" Lean.Parser.Command.in" counted,
  s" Lean.Parser.Command.openHiding" counted, s" Lean.Parser.Term.open" counted,
  s" Lean.Parser.Tactic.open" counted, s" Lean.Parser.Command.openOnly" counted,
  s" Lean.Parser.Command.openRenaming" counted, 0 0 counted,
: gr-fixed@ ( n -- id ) cells grammar gr-fixed + @ ;
: gr-fix ( k c-addr -- k outcome )
  count gr-intern ok-then? if over cells grammar gr-fixed + ! outcome-ok then ;
: gr-fix-all ( -- outcome )
  0 gr-fixed-names begin dup count nip while
    tuck gr-fix ok-then? 0= if nip exit then 1+ swap counted-next
  repeat 2drop outcome-ok ;
: fixed: ( n "name" -- ) create , does> @ gr-fixed@ ;
0 fixed: sk-null   1 fixed: sk-choice   2 fixed: sk-hygiene   3 fixed: sk-num
4 fixed: sk-str   5 fixed: sk-char   6 fixed: sk-name   7 fixed: sk-scientific
8 fixed: sk-field   9 fixed: sk-hexnum   10 fixed: sk-ident   11 fixed: sk-syntax
12 fixed: sk-stx   13 fixed: sk-command   14 fixed: sk-is-ident
15 fixed: sk-is-ident-or   16 fixed: sk-dot-ident   17 fixed: sk-proj
18 fixed: sk-header   19 fixed: sk-declaration   20 fixed: sk-theorem
21 fixed: sk-open   22 fixed: sk-namespace   23 fixed: sk-section   24 fixed: sk-end
25 fixed: sk-open-simple   26 fixed: sk-open-scoped
  27 fixed: sk-in   28 fixed: sk-open-hiding   29 fixed: sk-term-open
  30 fixed: sk-tactic-open   31 fixed: sk-open-only   32 fixed: sk-open-renaming

\ ---- Tokens and scopes: the lexer's table holds the tokens of no scope
\ and those of the scopes opened.
: gr-active? ( scope -- flag )
  gr-active slab-data cells bounds ?do dup i @ =
  if drop true unloop exit then cell +loop drop false ;
: gr-tok-on? ( i -- flag )
  gr-toks slab-at 2@ nip dup 0< if drop true else gr-active? then ;
: gr-tok-add ( t i -- t outcome )
  gr-toks slab-at 2@ drop dup gr-text rot 3 pick prefix-add ;
: gr-toks-fill ( t -- outcome )
  gr-toks slab-count 0 ?do i gr-tok-on?
  if i gr-tok-add ok-then? 0= if unloop exit then then
  loop drop outcome-ok ;
: gr-tokens-free ( -- ) grammar gr-tokens dup @ ?dup if prefix-free then 0 swap ! ;
\ The new table built before the old one is freed: kept when refused.
: gr-tokens-build ( -- outcome )
  prefix-new ok-then? 0= if exit then dup gr-toks-fill dup ok?
  if drop gr-tokens-free grammar gr-tokens ! outcome-ok else swap prefix-free then ;
: gr-token ( c-addr u -- n id | 0 0 ) grammar gr-tokens @ prefix-longest ;
: gr-scope-open ( id -- outcome )
  dup gr-info@ gi-scoped @ 0= over gr-active? or if drop outcome-ok exit then
  gr-active slab-push dup ok? if drop gr-tokens-build then ;
: gr-scope-mark ( -- n ) gr-active slab-count ;
: gr-scope-cut ( n -- outcome )
  dup gr-active slab-count <
  if gr-active slab-cut gr-tokens-build else drop outcome-ok then ;

\ ---- Reading the file.
: gr-clear ( -- )
  gr-code slab-clear gr-info slab-clear gr-heads slab-clear gr-entries slab-clear
  gr-cats slab-clear gr-toks slab-clear gr-active slab-clear
  grammar gr-counts gr-kinds# 2* cells erase ;
: grammar-free ( -- )
  gr-tokens-free grammar gr-names dup @ ?dup if prefix-free then 0 swap ! gr-clear ;
: gr-start ( -- outcome )
  grammar-free prefix-new dup ok? 0= if nip exit then drop grammar gr-names !
  65536 256 8192 grammar dfile-views dup ok? if drop gr-fix-all then ;
: grammar-read ( c-addr u -- outcome )
  gr-start dup ok?
  if drop gr-spec grammar dfile-read ['] gr-tokens-build ok-and else nip nip then
  grammar dfile-close dup ok? 0= if grammar-free then ;
: grammar-error ( -- line code ) grammar dup dfile-at @ swap dfile-code @ ;

base !   \ the BASE this file was loaded with
