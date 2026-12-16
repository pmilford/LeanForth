\ The grammar of the Lean-source parser (converter slice 1a): the syntax
\ data scripts/export-syntax.sh writes with pinned Lean
\ (docs/programming/SYNTAX_DATA.md), read through front/data-file.fs and
\ kept in the current context. The data is Lean's own grammar, built-in
\ parsers included: its tokens, its categories with their leading
\ identifier behaviour, the leading and trailing parsers of each category
\ with their priorities and first tokens, and every parser as a tree of
\ Lean's combinators. There is no Forth word per Lean construct: a tree is
\ compiled into cells, each node the runner of its combinator (a row of
\ the primitives' table that syntax/parse.fs fills while it loads) and its
\ arguments. Untrusted and fail-closed; LeanForth-specific.
\
\ grammar-read ( c-addr u -- outcome ) reads the file: ok, invalid for a
\ malformed or damaged file (grammar-error says where and why: the codes
\ of data-file.fs, 10 a malformed record or tree among them, then 12 a
\ combinator the parser lacks, 14 an unknown category, 15 a parser given
\ twice), unsupported for
\ another format version or Lean, full when the heap has no room. A read
\ that is not ok keeps nothing. Every name, kind and token is a number
\ (gr-name finds it, gr-text gives its text back); gr-root ( id -- ip |
\ -1 ) a parser's compiled tree, gr-code@ ( ip -- x ) its cells; gr-cat
\ ( id -- cat | -1 ) a category and gr-behavior ( cat -- 0|1|2 ) its
\ behaviour (default, symbol, both); gr-first ( cat trailing? key -- e |
\ -1 ) the parsers indexed by key, gr-unindexed ( cat trailing? -- e | -1 )
\ the others, newest first as Lean keeps them, each entry e read by
\ gr-entry ( e -- next id prio scope ). Scoped syntax (Lean's `scoped`):
\ gr-scope-open ( id -- outcome ) makes a namespace's tokens and parsers
\ active, gr-scope-mark ( -- n ) and gr-scope-cut ( n -- ) close those
\ opened after a mark; gr-active? ( scope -- flag ); gr-token ( c-addr u --
\ n id | 0 0 ) the longest active token the text starts with.
\ State: the current context's record and slabs; built while a read runs
\ and read-only after it. Loads in decimal whatever BASE is, then
\ restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/slab.fs
require ../lib/json.fs
require ../lib/name-table.fs
require ../lib/prefix-table.fs
require ../import/manifest.fs
require ../front/data-file.fs

5 constant gr-kinds#   \ category leading parser token trailing
begin-structure /gr
  /dfile +field gr-file
  field: gr-names                  \ every name and token text, numbered as added
  field: gr-tokens                 \ the active tokens, for the lexer
  gr-kinds# cells +field gr-counts
  gr-kinds# cells +field gr-expected
  4 cells +field gr-reg            \ the registration being read: table, parser, prio, scope
  32 cells +field gr-fixed         \ the numbers of the names the parser itself uses
end-structure
/gr context-record: grammar
begin-structure /gr-info           \ per name
  field: gi-root                   \ the parser's compiled tree, or -1
  field: gi-cat                    \ the category's number, or -1
  field: gi-heads                  \ the tables it is a key of: a head, or -1
  field: gi-scoped                 \ true: tokens or parsers are scoped to it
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
: gr-df ( -- df ) grammar gr-file ;
: gr-view ( -- view ) gr-df dfile-json ;
: gr-name ( c-addr u -- id true | false ) grammar gr-names @ prefix-find ;
: gr-text ( id -- c-addr u ) dup 0< if drop 0 0 else grammar gr-names @ prefix-text then ;
: gr-info@ ( id -- addr ) gr-info slab-at ;
: gr-info-new ( -- outcome )
  gr-info slab-claim-one dup ok? if drop /gr-info 255 fill outcome-ok else nip then ;
: gr-intern ( c-addr u -- id outcome )
  2dup gr-name if nip nip outcome-ok exit then
  grammar gr-names @ dup prefix-count dup >r swap prefix-add
  dup ok? if drop gr-info-new then r> swap ;
: gr-fail ( code outcome -- outcome ) gr-df dfile-fail ;
: gr-bad ( code -- outcome ) outcome-invalid gr-fail ;
: gr-malformed ( -- -1 outcome ) dfile-e-malformed gr-bad no-result ;
: gr-string ( index -- c-addr u true | false ) gr-view json-string-of ;
: gr-member ( object key -- index true | false ) gr-df dfile-member ;
: gr-code@ ( ip -- x ) gr-code slab-at @ ;
: gr-code! ( x ip -- ) gr-code slab-at ! ;
: gr-root ( id -- ip | -1 ) gr-info@ gi-root @ ;
: gr-cat ( id -- cat | -1 ) gr-info@ gi-cat @ ;
: gr-behavior ( cat -- b ) gr-cats slab-at gc-behavior @ ;
: gr-entry ( e -- next id prio scope )
  gr-entries slab-at dup ge-next @ over ge-id @ rot dup ge-prio @ swap ge-scope @ ;
: ge-id@ ( e -- id ) gr-entries slab-at ge-id @ ;
: ge-prio@ ( e -- prio ) gr-entries slab-at ge-prio @ ;

\ ---- The primitives' table: each entry's data the runner's xt, then the
\ arguments' kinds as a counted string: p a parser, s a string (its name
\ number), n a natural number, b a boolean, S strings (the cells of a
\ count and the numbers).
name-table: gr-prims
: gr-primitive ( xt c-addr u spec-addr spec-u -- )
  2swap gr-prims name-entry align rot , counted, ;
: gr-xt ( entry -- xt ) name-entry-data @ ;
: gr-spec ( entry -- c-addr u ) name-entry-data cell+ count ;

\ ---- Compiling a tree: a node's cells claimed first (its runner, then
\ one per argument), then its arguments compiled after them.
: gr-array ( index -- n first true | false )
  dup json-array gr-view json-items-of if swap gr-view json-contents nip true
  else drop false then ;
defer gr-tree ( index -- ip outcome )
: gr-arg-string ( index -- id outcome ) \ the empty text is name -2
  gr-string 0= if gr-malformed exit then dup if gr-intern else 2drop -2 outcome-ok then ;
: gr-arg-nat ( index -- u outcome ) gr-view json-u if outcome-ok else gr-malformed then ;
: gr-arg-bool ( index -- flag outcome ) gr-view json-bool if outcome-ok else gr-malformed then ;
: gr-strings, ( ip index n -- outcome )
  0 ?do dup gr-arg-string dup ok? 0= if nip nip nip unloop exit then drop
    2 pick i 1+ + gr-code! gr-view json-next loop 2drop outcome-ok ;
: gr-arg-strings ( index -- ip outcome )
  gr-array 0= if gr-malformed exit then
  over 1+ gr-code slab-claim dup ok? 0= if 2swap 2drop exit then drop
  rot 2dup swap gr-code! >r swap r> 2 pick >r gr-strings, r> swap ;
create gr-arg-kinds
  char p , ' gr-tree , char s , ' gr-arg-string , char n , ' gr-arg-nat ,
  char b , ' gr-arg-bool , char S , ' gr-arg-strings , 0 ,
: gr-arg ( char index -- value outcome )
  swap gr-arg-kinds begin dup @ while
    2dup @ = if nip cell+ @ execute exit then 2 cells +
  repeat 2drop drop gr-malformed ;
: gr-args ( entry ip index -- outcome )
  2 pick gr-spec nip 0 ?do
    2 pick gr-spec drop i chars + c@ over gr-arg dup ok? 0= if nip nip nip nip unloop exit then
    drop 2 pick i 1+ + gr-code! gr-view json-next
  loop drop 2drop outcome-ok ;
: gr-arity? ( n entry -- flag ) gr-spec nip 1+ = ;
: gr-node ( n first entry -- ip outcome )
  rot over gr-arity? 0= if 2drop gr-malformed exit then
  dup gr-spec nip 1+ gr-code slab-claim dup ok? 0= if 2swap 2drop exit then drop
  over gr-xt over gr-code! rot gr-view json-next over >r gr-args r> swap ;
:noname ( index -- ip outcome )
  gr-array 0= if gr-malformed exit then
  dup gr-string 0= if 2drop gr-malformed exit then
  gr-prims name-table-find ?dup 0= if 2drop 12 gr-bad no-result exit then gr-node ;
is gr-tree

\ ---- Records. A name member's number (interned), a key's optional scope.
: gr-name-of ( object key -- id outcome )
  gr-member if gr-arg-string else gr-malformed then over 0< over ok? and if 2drop gr-malformed then ;
: gr-scope-of ( object -- id outcome )
  c" scope" gr-member 0= if -1 outcome-ok exit then
  gr-arg-string dup ok? if over gr-info@ true swap gi-scoped ! then ;
: gr-on-parser ( object -- outcome )
  dup c" name" gr-name-of dup ok? 0= if nip nip exit then drop
  dup gr-root 0< 0= if 2drop 15 gr-bad exit then
  swap c" tree" gr-member 0= if drop gr-malformed nip exit then
  gr-tree dup ok? if drop swap gr-info@ gi-root ! outcome-ok else nip nip then ;
: gr-on-token ( object -- outcome )
  dup c" text" gr-name-of dup ok? 0= if nip nip exit then drop
  swap gr-scope-of dup ok? 0= if nip nip exit then drop gr-toks slab-2push ;
create gr-behaviors s" default" counted, s" symbol" counted, s" both" counted, 0 0 counted,
: gr-behavior-of ( object -- b outcome )
  c" behavior" gr-member 0= if gr-malformed exit then gr-string 0= if gr-malformed exit then
  gr-behaviors counted-index if outcome-ok else gr-malformed then ;
: gr-cat-new ( name b -- outcome )
  gr-cats slab-claim-one dup ok? 0= if nip nip nip exit then drop
  tuck gc-behavior ! 2dup gc-name ! gc-unindexed -1 over ! -1 swap cell+ !
  gr-cats slab-count 1- swap gr-info@ gi-cat ! outcome-ok ;
: gr-on-category ( o -- outcome )
  dup c" name" gr-name-of dup ok? 0= if nip nip exit then drop
  swap gr-behavior-of dup ok? 0= if nip nip exit then drop gr-cat-new ;

\ ---- Tables: a key's head in table tb (a category's number twice, plus
\ one for its trailing parsers), and an entry put in front of a list, as
\ Lean's TokenMap.insert does.
: gr-head-find ( tb key -- head | -1 )
  gr-info@ gi-heads @ begin dup 0< 0= while
    2dup gr-heads slab-at gh-table @ = if nip exit then gr-heads slab-at gh-next @
  repeat nip ;
: gr-first ( tb key -- e | -1 ) gr-head-find dup 0< if exit then gr-heads slab-at gh-first @ ;
: gr-unindexed ( tb -- e | -1 ) dup 2/ gr-cats slab-at gc-unindexed swap 1 and cells + @ ;
: gr-head-fill ( tb key addr -- )
  rot over gh-table ! -1 over gh-first ! swap gr-info@ gi-heads @ swap gh-next ! ;
: gr-head-new ( tb key -- head outcome )
  2dup gr-heads slab-claim-one dup ok? 0= if >r 2drop 2drop drop -1 r> exit then drop
  gr-head-fill nip gr-heads slab-count 1- tuck swap gr-info@ gi-heads ! outcome-ok ;
: gr-head ( tb key -- head outcome )
  2dup gr-head-find dup 0< if drop gr-head-new else nip nip outcome-ok then ;
: gr-entry-new ( next id prio scope -- e outcome )
  gr-entries slab-claim-one dup ok? 0= if >r 2drop 2drop drop -1 r> exit then drop
  tuck ge-scope ! tuck ge-prio ! tuck ge-id ! ge-next ! gr-entries slab-count 1- outcome-ok ;
: gr-reg@ ( n -- x ) cells grammar gr-reg + @ ;
: gr-reg! ( x n -- ) cells grammar gr-reg + ! ;
: gr-add ( addr -- outcome )
  dup @ 1 gr-reg@ 2 gr-reg@ 3 gr-reg@ gr-entry-new dup ok? if drop swap ! outcome-ok else nip nip then ;

\ ---- A registration: its category, parser, priority, scope, then its
\ first tokens (each once) or, without them, the category's other list.
: gr-keep ( x outcome n -- outcome ) over ok? if >r over r> gr-reg! nip else drop nip then ;
: gr-reg-cat ( o -- outcome )
  c" category" gr-name-of dup ok? 0= if nip exit then drop
  gr-cat dup 0< if drop 14 gr-bad exit then 2* 0 gr-reg@ + 0 gr-reg! outcome-ok ;
: gr-reg-parser ( o -- outcome ) c" parser" gr-name-of 1 gr-keep ;
: gr-reg-prio ( o -- outcome ) c" prio" gr-member if gr-arg-nat else gr-malformed then 2 gr-keep ;
: gr-reg-scope ( o -- outcome ) gr-scope-of 3 gr-keep ;
: gr-dup? ( addr -- flag ) @ dup 0< if drop false else ge-id@ 1 gr-reg@ = then ;
: gr-add-key ( key -- outcome )
  0 gr-reg@ swap gr-head dup ok? 0= if nip exit then drop
  gr-heads slab-at gh-first dup gr-dup? if drop outcome-ok else gr-add then ;
: gr-key-item ( index -- outcome ) gr-arg-string dup ok? if drop gr-add-key else nip then ;
: gr-add-keys ( index -- outcome )
  gr-array 0= if gr-malformed nip exit then swap 0 ?do
    dup gr-key-item dup ok? 0= if nip unloop exit then drop gr-view json-next
  loop drop outcome-ok ;
: gr-add-unindexed ( -- outcome ) 0 gr-reg@ dup 2/ gr-cats slab-at gc-unindexed swap 1 and cells + gr-add ;
: gr-reg-first ( o -- outcome )
  c" first" gr-member 0= if gr-malformed nip exit then
  dup gr-view json-null json-kind-at? if drop gr-add-unindexed else gr-add-keys then ;
create gr-reg-steps
  ' gr-reg-cat , ' gr-reg-parser , ' gr-reg-prio , ' gr-reg-scope , ' gr-reg-first , 0 ,
: gr-on-reg ( o trailing -- outcome ) 0 gr-reg! gr-reg-steps outcome-steps ;
: gr-on-leading ( o -- outcome ) 0 gr-on-reg ;
: gr-on-trailing ( o -- outcome ) 1 gr-on-reg ;

\ ---- The records, one a line, each counted by kind.
create gr-kind-names
  s" category" counted, s" leading" counted, s" parser" counted, s" token" counted,
  s" trailing" counted, 0 0 counted,
create gr-handlers
  ' gr-on-category , ' gr-on-leading , ' gr-on-parser , ' gr-on-token , ' gr-on-trailing ,
: gr-tally ( k -- ) cells grammar gr-counts + 1 swap +! ;
: gr-record ( -- outcome )
  gr-df dfile-wrapped? 0= if gr-malformed nip exit then
  1 gr-view json-text@ gr-kind-names counted-index 0= if dfile-e-kind gr-bad exit then
  dup gr-tally 2 swap cells gr-handlers + @ execute ;
: gr-records ( -- outcome )
  begin gr-df dfile-reader reader-more? while
    gr-df dfile-next-line ok-then2? 0= if exit then gr-df dfile-record-line
    dup ok? if drop gr-record then dup ok? 0= if exit then drop
  repeat outcome-ok ;

\ ---- The header: the format, then its version and Lean, the records'
\ SHA-256 and their numbers by kind.
: gr-or ( flag code outcome -- outcome ) rot if 2drop outcome-ok else gr-fail then ;
: gr-h-format ( o -- outcome )
  c" format" gr-df s" leanforth-syntax-data" dfile-text= dfile-e-format outcome-invalid gr-or ;
: gr-h-version ( o -- outcome )
  c" format_version" gr-df s" 1" dfile-text= dfile-e-version outcome-unsupported gr-or ;
: gr-h-lean ( o -- outcome ) gr-df dfile-lean? dfile-e-lean outcome-unsupported gr-or ;
: gr-h-hash ( o -- outcome )
  gr-df dfile-hash-text if gr-df dfile-hash-keep outcome-ok else gr-malformed nip then ;
: gr-expect ( ro k -- outcome )
  dup >r gr-kind-names swap counted-nth gr-member if gr-arg-nat else gr-malformed then
  dup ok? if swap r> cells grammar gr-expected + ! else nip r> drop then ;
: gr-h-counts ( o -- outcome )
  c" records" gr-member 0= if gr-malformed nip exit then gr-kinds# 0 do
    dup i gr-expect dup ok? 0= if nip unloop exit then drop
  loop drop outcome-ok ;
create gr-head-steps
  ' gr-h-format , ' gr-h-version , ' gr-h-lean , ' gr-h-hash , ' gr-h-counts , 0 ,
: gr-syntax-data? ( -- flag )
  gr-df dfile-wrapped? dup if drop 1 gr-view json-text@ s" syntax_data" compare 0= then ;
: gr-header ( -- outcome )
  gr-df dfile-next-line ok-then2? 0= if exit then gr-df dfile-parse dup ok? 0= if exit then drop
  gr-syntax-data? 0= if dfile-e-header gr-bad exit then 2 gr-head-steps outcome-steps ;
: gr-tail ( -- outcome )
  grammar gr-counts gr-kinds# cells grammar gr-expected over compare
  if dfile-e-count gr-bad exit then
  gr-df dfile-hash-same? if outcome-ok else dfile-e-sha gr-bad then ;

\ ---- The names the parser itself uses, numbered first.
create gr-fixed-names
  s" null" counted, s" choice" counted, s" hygieneInfo" counted, s" num" counted,
  s" str" counted, s" char" counted, s" name" counted, s" scientific" counted,
  s" fieldIdx" counted, s" hexnum" counted, s" ident" counted, s" syntax" counted,
  s" stx" counted, s" command" counted, s" Lean.Parser.Term.isIdent" counted,
  s" Lean.Parser.Term.isIdentOrDotIdentOrProj" counted, s" Lean.Parser.Term.dotIdent" counted,
  s" Lean.Parser.Term.proj" counted, s" Lean.Parser.Module.header" counted,
  s" Lean.Parser.Command.declaration" counted, s" Lean.Parser.Command.theorem" counted,
  s" Lean.Parser.Command.open" counted, s" Lean.Parser.Command.namespace" counted,
  s" Lean.Parser.Command.section" counted, s" Lean.Parser.Command.end" counted,
  s" Lean.Parser.Command.openSimple" counted, s" Lean.Parser.Command.openScoped" counted,
  s" Lean.Parser.Command.in" counted, 0 0 counted,
: gr-fixed@ ( n -- id ) cells grammar gr-fixed + @ ;
: gr-fix-all ( -- outcome )
  gr-fixed-names 0 begin over count nip while
    over count gr-intern ok-then? 0= if nip nip exit then over cells grammar gr-fixed + !
    1+ swap counted-next swap
  repeat 2drop outcome-ok ;
: fixed: ( n "name" -- ) create , does> @ gr-fixed@ ;
0 fixed: sk-null   1 fixed: sk-choice   2 fixed: sk-hygiene   3 fixed: sk-num
4 fixed: sk-str   5 fixed: sk-char   6 fixed: sk-name   7 fixed: sk-scientific
8 fixed: sk-field   9 fixed: sk-hexnum   10 fixed: sk-ident   11 fixed: sk-syntax
12 fixed: sk-stx   13 fixed: sk-command   14 fixed: sk-is-ident
15 fixed: sk-is-ident-or   16 fixed: sk-dot-ident   17 fixed: sk-proj
18 fixed: sk-header   19 fixed: sk-declaration   20 fixed: sk-theorem
21 fixed: sk-open   22 fixed: sk-namespace   23 fixed: sk-section   24 fixed: sk-end
25 fixed: sk-open-simple   26 fixed: sk-open-scoped   27 fixed: sk-in

\ ---- Tokens and scopes: the lexer's table holds the tokens of no scope
\ and those of the scopes opened.
: gr-active? ( scope -- flag )
  gr-active slab-data cells bounds ?do dup i @ = if drop true unloop exit then cell +loop drop false ;
: gr-tok-on? ( i -- flag ) gr-toks slab-at 2@ nip dup 0< if drop true else gr-active? then ;
: gr-tok-add ( t i -- t outcome ) gr-toks slab-at 2@ drop dup gr-text rot 3 pick prefix-add ;
: gr-toks-fill ( t -- outcome )
  gr-toks slab-count 0 ?do i gr-tok-on? if i gr-tok-add ok-then? 0= if unloop exit then then
  loop drop outcome-ok ;
: gr-tokens-free ( -- ) grammar gr-tokens dup @ ?dup if prefix-free then 0 swap ! ;
: gr-tokens-build ( -- outcome )
  gr-tokens-free prefix-new ok-then? 0= if exit then
  dup gr-toks-fill dup ok? if drop grammar gr-tokens ! outcome-ok else swap prefix-free then ;
: gr-token ( c-addr u -- n id | 0 0 ) grammar gr-tokens @ prefix-longest ;
: gr-scope-open ( id -- outcome )
  dup gr-info@ gi-scoped @ 0= over gr-active? or if drop outcome-ok exit then
  gr-active slab-push dup ok? if drop gr-tokens-build then ;
: gr-scope-mark ( -- n ) gr-active slab-count ;
: gr-scope-cut ( n -- outcome )
  dup gr-active slab-count < if gr-active slab-cut gr-tokens-build else drop outcome-ok then ;

\ ---- Reading the file.
: gr-clear ( -- )
  gr-code slab-clear gr-info slab-clear gr-heads slab-clear gr-entries slab-clear
  gr-cats slab-clear gr-toks slab-clear gr-active slab-clear
  grammar gr-counts gr-kinds# 2* cells erase ;
: grammar-free ( -- )
  gr-tokens-free grammar gr-names dup @ ?dup if prefix-free then 0 swap ! gr-clear ;
: gr-start ( -- outcome )
  grammar-free 0 gr-df dfile-code ! 0 gr-df dfile-at !
  prefix-new dup ok? 0= if nip exit then drop grammar gr-names !
  65536 256 8192 gr-df dfile-views dup ok? if drop gr-fix-all then ;
: gr-load ( c-addr u -- outcome )
  gr-df dfile-open dup ok? 0= if exit then drop
  gr-header ['] gr-records ok-and ['] gr-tail ok-and ['] gr-tokens-build ok-and ;
: grammar-read ( c-addr u -- outcome )
  gr-start dup ok? if drop gr-load else nip nip then
  gr-df dfile-close dup ok? 0= if grammar-free then ;
: grammar-error ( -- line code ) gr-df dup dfile-at @ swap dfile-code @ ;

base !   \ the BASE this file was loaded with
