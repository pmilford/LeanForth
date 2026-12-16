\ The commands of a Lean source file (converter slice 1a): Lean's
\ parseHeader and parseCommand loop (Lean/Parser/Module.lean) with its
\ error recovery and message position, the scopes `open`, `namespace`,
\ `section` and `end` open and close (Lean's scoped syntax), and the
\ printed tree of each command (docs/user/PARSE.md). Untrusted;
\ LeanForth-specific.
\
\ parse-text ( c-addr u all? -- outcome ) parses a text and prints every
\ command (all? true) or its theorems: `command LINE:COL` and the tree, or
\ `error LINE:COL message` for a command that has a parse error. ok when
\ every command parsed; invalid when one had an error (parse-errors
\ counts them); unsupported or full when the parse stopped (parse-stop).
\ State: the current context's record and slabs. Loads in decimal
\ whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/slab.fs
require ../lib/outcome.fs
require ./stx.fs
require ./grammar.fs
require ./state.fs
require ./lexer.fs
require ./parse.fs

begin-structure /md
  field: md-recovering   field: md-msgs   field: md-errors   field: md-all
  field: md-at   field: md-msg   \ the first message of the command: where, what
end-structure
/md context-record: md
1 cells context-slab: md-scopes   \ the scope marks of the sections and namespaces open

\ ---- Printing (as tests/syntax/lean-trees.lean does).
: md-esc ( char -- c-addr u | 0 )
  dup [char] \ = if drop s" \\" exit then dup [char] " = if drop s\" \\\"" exit then
  dup 10 = if drop s" \n" exit then dup 9 = if drop s" \t" exit then
  13 = if s" \r" else 0 then ;
: md-type ( c-addr u -- ) bounds ?do i c@ dup md-esc ?dup if type drop else emit then loop ;
: md-quoted ( c-addr u -- ) [char] " emit md-type [char] " emit ;
: md-token ( stx c-addr u -- ) type space dup stx-range ps-text md-quoted ."  @" stx-range drop 0 .r ;
: md-leaf-name ( kind -- c-addr u )
  dup stx-atom = if drop s" atom" exit then stx-ident = if s" ident" else 0 0 then ;
: md-leaf? ( stx -- flag ) \ printed when a token or missing
  dup stx-kind stx-missing = if drop ." missing" cr true exit then
  dup stx-kind md-leaf-name dup if md-token cr true else 2drop drop false then ;
: md-tree ( stx d -- )
  dup 2* spaces over md-leaf? if 2drop exit then ." node " over stx-kind gr-text type cr
  1+ over stx-args# 0 ?do over i stx-arg over recurse loop 2drop ;
: md-pos ( pos -- ) ps-line-col swap 0 .r [char] : emit 0 .r ;
: md-command ( stx -- ) dup stx-head dup 0< if drop 0 else stx-range drop then
  ." command " md-pos cr 0 md-tree ;

\ ---- Scopes: `open N` makes N's scoped syntax active (N by its name as
\ written), `namespace A.B` opens a scope for A and one for A.B, each
\ active; `section` opens one scope a part of its name, `end` closes as
\ many as its name has parts.
: md-name ( stx -- c-addr u ) stx-range ps-text ;
: md-activate ( c-addr u -- ) gr-name if gr-scope-open ?stop then ;
: md-push ( -- ) gr-scope-mark md-scopes slab-push ?stop ;
: md-idents ( stx -- )
  dup stx-args# 0 ?do dup i stx-arg dup stx-kind stx-ident = if md-name md-activate else drop then
  loop drop ;
: md-open ( cmd -- )
  1 stx-arg dup stx-kind sk-open-simple = if 0 stx-arg md-idents exit then
  dup stx-kind sk-open-scoped = if 1 stx-arg md-idents else drop then ;
: md-ident-in ( stx -- ident | 0 )
  dup stx-kind stx-ident = if exit then
  dup stx-args# 0 ?do dup i stx-arg recurse ?dup if nip unloop exit then loop drop 0 ;
: md-parts ( stx -- n )
  md-ident-in ?dup if md-name 1 -rot bounds ?do i c@ [char] . = - loop else 1 then ;
: md-namespace ( cmd -- )
  1 stx-arg md-name 2dup bounds ?do
    i c@ [char] . = if md-push over i over - md-activate then
  loop md-push md-activate ;
: md-section ( cmd -- ) md-parts 0 ?do md-push loop ;
: md-end ( cmd -- )
  md-parts 0 ?do md-scopes slab-count if md-scopes slab-pop gr-scope-cut ?stop then loop ;
: md-scope ( cmd -- )
  dup stx-kind sk-open = if md-open exit then dup stx-kind sk-namespace = if md-namespace exit then
  dup stx-kind sk-section = if md-section exit then dup stx-kind sk-end = if md-end exit then drop ;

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
: md-attempt ( -- ) ps-command ?stop ws err? if exit then pos@ ps ps-saved ! sk-command category ;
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

\ ---- The file: its header, then each command shown and its scope kept.
: md-error-line ( -- )
  1 md md-errors +! ." error " md md-at @ md-pos space md md-msg @ ?dup if count type then cr ;
: md-stopped ( -- )
  ." error " ps ps-stop-at @ md-pos ."  stopped: " ps ps-stop @ outcome-text type cr ;
: theorem? ( stx -- flag )
  dup stx-kind sk-declaration = if 1 stx-arg stx-kind sk-theorem = else drop false then ;
: md-show ( stx -- )
  md md-msgs @ if drop md-error-line exit then
  dup theorem? md md-all @ or if md-command else drop then ;
: md-header ( -- )
  0 md md-msgs ! ps-command ?stop ws err? 0= if sk-header run-parser then
  err? dup md md-recovering ! if md-message md-error-line then ;
: md-reset ( all? -- )
  md md-all ! 0 md md-errors ! false md md-recovering ! 0 md-scopes slab-cut 0 gr-scope-cut ?stop ;
: parse-text ( c-addr u all? -- outcome )
  md-reset ps-open dup ok? 0= if exit then drop md-header
  begin md-next while dup md-show md-scope repeat md md-msgs @ if md-error-line then
  ps ps-stop @ ?dup if md-stopped exit then md md-errors @ if outcome-invalid else outcome-ok then ;
: parse-errors ( -- n ) md md-errors @ ;
: parse-stop ( -- outcome ) ps ps-stop @ ;

base !   \ the BASE this file was loaded with
