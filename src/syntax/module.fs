\ The commands of a Lean source file (converter slice 1a): Lean's
\ parseHeader and parseCommand loop (Lean/Parser/Module.lean) with its
\ error recovery and message position, the scopes `open`, `namespace`,
\ `section` and `end` open and close (Lean's scoped syntax), and the
\ printed tree of each command (docs/user/PARSE.md). Untrusted;
\ LeanForth-specific.
\
\ parse-text ( c-addr u all? -- outcome ) parses a text and prints every
\ command (all? true) or its theorems: `command LINE:COL` and the tree, or
\ `error LINE:COL message` for a command that has a parse error. The text
\ is first rewritten in place with LF for each CRLF, as Lean's
\ mkInputContext does. ok when every command parsed; invalid when one had
\ an error (parse-errors counts them); unsupported or full when the parse
\ stopped (parse-stop): unsupported also at an import the syntax data
\ does not cover, at a command that declares syntax (the data marks its
\ kind), and at an `open` whose namespace the data cannot resolve.
\ State: the current context's record, slabs and walk. Loads in decimal
\ whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/slab.fs
require ../lib/outcome.fs
require ../lib/walk.fs
require ../lib/json-write.fs
require ../lib/text-run.fs
require ./stx.fs
require ./grammar.fs
require ./state.fs
require ./lexer.fs
require ./parse.fs

begin-structure /md
  field: md-recovering   field: md-msgs   field: md-errors   field: md-all
  field: md-at   field: md-msg   \ the first message of the command: where, what
  field: md-why                  \ why the parse stopped, a counted string, or 0
  field: md-opened               \ true: an `open` came before
  2 cells +field md-x  field: md-exact   \ the namespace an `open` names, md-scoped?'s
end-structure
/md context-record: md
2 cells context-slab: md-scopes   \ per scope open: gr-scope-mark, md-ns's length
1 chars context-slab: md-ns       \ the current namespace's text (Lean's currNamespace)
64 context-walk2: md-walker        \ a tree, each node with its depth
0 0 jw-size context-record: md-jw  \ atoms and identifiers as Lean's Json strings

\ ---- Stopping at a form LeanForth does not support, at pos, for why.
: md-refuse ( why pos -- outcome ) pos! md md-why ! outcome-unsupported dup ps-stop! ;

\ ---- Walking a tree: xt ( stx depth -- outcome ) on each node, first
\ to last, depth first, while ok (lib/walk.fs: a stack on the heap, so
\ a tree of any height; full when the heap refuses).
: md-push ( stx depth -- outcome ) md-walker walk-pair-outcome ;
: md-child ( stx depth k -- stx depth outcome ) \ the k-th from the last, one deeper
  invert 2 pick stx-args# + 2 pick swap stx-arg over 1+ md-push ;
: md-children ( stx depth -- outcome ) \ pushed last first, so visited first to last
  over stx-args# ['] md-child ok-each nip nip ;
: md-visit ( walk -- outcome )
  dup walk-node @ swap walk-context @ 2dup md-walker walk-arg @ execute
  ok-then2? if md-children then ;
: md-walk ( stx xt -- outcome )
  md-walker walk-arg ! max-n md-walker walk-budget drop
  0 ['] md-visit md-walker walk-run-pair ;

\ ---- Printing (as tests/syntax/lean-trees.lean does).
: md-quoted ( c-addr u -- ) ['] type md-jw jw-start md-jw jw-string md-jw jw-end ?stop ;
: md-token ( stx c-addr u -- )
  type space dup stx-range ps-text md-quoted ."  @" stx-range drop 0 .r ;
: md-leaf-name ( kind -- c-addr u )
  dup stx-atom = if drop s" atom" exit then stx-ident = if s" ident" else 0 0 then ;
: md-leaf? ( stx -- flag ) \ printed when a token or missing
  dup stx-kind stx-missing = if drop ." missing" cr true exit then
  dup stx-kind md-leaf-name dup if md-token cr true else 2drop drop false then ;
: md-line ( stx depth -- outcome )
  2* spaces dup md-leaf? if drop else ." node " stx-kind gr-text type cr then outcome-ok ;
: md-pos ( pos -- ) ps-line-col swap 0 .r [char] : emit 0 .r ;
: md-command ( stx -- ) dup tok-pos ." command " md-pos cr ['] md-line md-walk ?stop ;

\ ---- Scopes: `namespace A.B` opens a scope for A and one for A.B in the
\ current namespace, each active; `section` opens one scope a part of
\ its name, `end` closes as many as its name has parts. `open X` makes X's
\ scoped syntax active, as Lean's resolveNamespace finds X: at the root
\ with no `open` before, X itself; otherwise the data, which knows only
\ the scoped namespaces, cannot tell which of N.X (N the current
\ namespace or one opened) Lean finds, and the parse stops when a scoped
\ name is X or ends with .X.
: md-name ( stx -- c-addr u ) stx-range ps-text ;
: md-activate ( c-addr u -- ) gr-name if gr-scope-open ?stop then ;
: md-open-scope ( -- ) gr-scope-mark md-ns slab-count md-scopes slab-2push ?stop ;
: md-close-scope ( -- ) md-scopes slab-2pop md-ns slab-cut gr-scope-cut ?stop ;
: md-append ( c-addr u -- )
  dup md-ns slab-claim ok-then? if md-ns slab-at swap move else nip nip ps-stop! then ;
: md-part ( c-addr u -- )
  md-open-scope md-ns slab-count if s" ." md-append then
  md-append md-ns slab-data md-activate ;
: md-namespace ( cmd -- )
  1 stx-arg md-name begin 2dup [char] . byte-scan 2swap drop 2 pick over - md-part
    dup while 1 /string repeat 2drop ;
: md-hit-text? ( c-addr u -- flag ) \ the name is X (when exact) or ends with .X
  2dup md md-x 2@ text-ends? 0= if 2drop false exit then
  md md-x @ - dup 0= if 2drop md md-exact @ exit then 1- chars + c@ [char] . = ;
: md-hit? ( id -- flag )
  dup gr-info@ gi-scoped @ if gr-text md-hit-text? else drop false then ;
: md-scoped? ( c-addr u exact? -- flag )
  md md-exact ! md md-x 2!
  gr-info slab-count 0 ?do i md-hit? if unloop true exit then loop false ;
: md-unresolved? ( c-addr u -- c-addr u flag )
  md-ns slab-count if 2dup true md-scoped? exit then
  md md-opened @ if 2dup false md-scoped? else false then ;
: md-open-ns ( ident -- )
  dup md-name md-unresolved? if 2drop c" an open the syntax data cannot resolve" swap
    tok-pos md-refuse drop else rot drop md-activate then true md md-opened ! ;
: md-idents ( stx -- ) \ each an identifier (the open parsers' many1 ident)
  dup stx-args# 0 ?do dup i stx-arg md-open-ns loop drop ;
: md-ident-in ( stx -- ident | 0 ) \ the first argument that starts with an identifier
  dup stx-args# 0 ?do dup i stx-arg stx-head dup 0< 0= if dup stx-kind stx-ident =
  if nip unloop exit then then drop loop drop 0 ;
: md-parts ( stx -- n )
  md-ident-in ?dup if md-name 1 -rot bounds ?do i c@ [char] . = - loop else 1 then ;
: md-section ( cmd -- ) md-parts 0 ?do md-open-scope loop ;
: md-end ( cmd -- ) md-parts 0 ?do md-scopes slab-count if md-close-scope then loop ;
\ A table of the kinds (fixed: words of grammar.fs) and their actions ( stx -- ).
: md-dispatch ( stx table -- )
  begin dup @ while 2dup @ execute swap stx-kind = if cell+ @ execute exit then 2 cells +
  repeat 2drop ;
: md-open-simple ( decl -- ) 0 stx-arg md-idents ;
: md-open-scoped ( decl -- ) 1 stx-arg md-idents ;
: md-open-hiding ( decl -- ) 0 stx-arg md-open-ns ;
create md-opens
  ' sk-open-simple , ' md-open-simple , ' sk-open-scoped , ' md-open-scoped ,
  ' sk-open-hiding , ' md-open-hiding , 0 ,
: md-open ( cmd -- ) 1 stx-arg md-opens md-dispatch ;
create md-scopers  ' sk-open , ' md-open , ' sk-namespace , ' md-namespace ,
  ' sk-section , ' md-section , ' sk-end , ' md-end , 0 ,

\ ---- Lean's parseCommand: whitespace, then the command category with the
\ position saved; after an error, the first message kept (where the parse
\ stopped, or at an unexpected token, moved back over the whitespace
\ before it as Lean's mkErrorMessage does), at least one token skipped,
\ and the next try made unless the partial command has a place.
: last-tail ( -- tok | -1 )
  size begin dup while 1- dup ps-stack slab-at @ stx-tail dup 0< 0= if nip exit then drop
  repeat drop -1 ;
: msg-pos ( -- pos )
  ps ps-tk @ dup 0< if drop pos@ exit then last-tail dup 0< if drop exit then
  dup stx-trail 2 pick = if stx-range nip nip else drop then ;
: md-message ( -- )
  md md-msgs @ 0= if msg-pos md md-at ! ps ps-msg @ md md-msg ! then 1 md md-msgs +! ;
: md-attempt ( -- )
  ps-command ?stop ws err? if exit then pos@ ps ps-saved ! sk-command category ;
: md-ignore? ( -- flag ) size 0= back stx-head 0< or ;
\ Lean's consumeInput: past the next token (and its whitespace), or one
\ byte on when none is there; the failed command's stack is kept.
: md-consume ( pos -- )
  size >r dup pos! false ps ps-err ! -1 ps ps-tc-start ! token err? r> shrink
  if 1+ pos! else drop then false ps ps-err ! ;
: md-failed ( start -- done? )
  md-ignore? dup md md-recovering @ and 0= if md-message then
  swap pos@ = if pos@ md-consume then true md md-recovering ! 0= ;
: md-next ( -- stx true | false )
  0 md md-msgs ! begin pos@ ps-end? if false exit then
    pos@ md-attempt ps ps-stop @ if drop false exit then
    err? if md-failed else drop false md md-recovering ! true then
  until back true ;

\ ---- The file: its header and its imports, then each command shown and
\ its scope kept.
: md-error-line ( -- )
  1 md md-errors +! ." error " md md-at @ md-pos
  space md md-msg @ ?dup if count type then cr ;
: md-stopped ( -- )
  ." error " ps ps-stop-at @ md-pos ."  stopped: " ps ps-stop @ outcome-text type
  md md-why @ ?dup if ." : " count type then cr ;
: theorem? ( stx -- flag )
  dup stx-kind sk-declaration = if 1 stx-arg stx-kind sk-theorem = else drop false then ;
: declares? ( stx -- flag )
  begin dup stx-kind sk-in = while 2 stx-arg repeat stx-kind 0 max gr-syntax? ;
: md-show ( stx -- )
  md md-msgs @ if drop md-error-line exit then
  dup declares? if c" the file declares syntax" swap tok-pos md-refuse drop exit then
  dup theorem? md md-all @ or if md-command else drop then ;
: md-covered ( ident -- outcome )
  dup md-name gr-module? if drop outcome-ok exit then
  c" an import the syntax data does not cover" swap tok-pos md-refuse ;
: md-import ( stx depth -- outcome )
  drop dup stx-kind stx-ident = if md-covered else drop outcome-ok then ;
: md-imports ( -- ) err? 0= if back ['] md-import md-walk ?stop then ;
: md-header ( -- )
  0 md md-msgs ! ps-command ?stop ws err? 0= if sk-header run-parser then md-imports
  err? dup md md-recovering ! ps ps-stop @ 0= and if md-message md-error-line then ;
: md-reset ( all? -- )
  md md-all ! 0 md md-errors ! false md md-recovering ! 0 md md-why ! false md md-opened !
  0 md-scopes slab-cut 0 md-ns slab-cut 0 gr-scope-cut ?stop
  0 0 md-jw jw-init drop true md-jw jw-lean ! ;
: md-outcome ( -- outcome )
  md md-msgs @ if md-error-line then ps ps-stop @ ?dup if md-stopped exit then
  md md-errors @ if outcome-invalid else outcome-ok then ;
: parse-text ( c-addr u all? -- outcome )
  md-reset crlf>lf ps-open dup ok? 0= if exit then drop md-header
  begin md-next while dup md-show md-scopers md-dispatch repeat md-outcome ;
: parse-errors ( -- n ) md md-errors @ ;
: parse-stop ( -- outcome ) ps ps-stop @ ;

base !   \ the BASE this file was loaded with
