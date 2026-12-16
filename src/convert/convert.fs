\ The Lean-to-LeanForth converter's engine (converter slice 1b;
\ docs/user/CONVERT.md): a theorem's syntax tree (syntax/module.fs) written
\ as LeanForth text in the style of tests/front/hand/*.lf. Each Lean form
\ has one row of convert/forms.fs, laid down with form: KIND TEXTS, which
\ cv-write interprets on a node of that kind, text by text:
\   N      child N written as a term      N!  child N as a tactic's term
\   N,     each part of child N (a list)  N?  child N must be absent
\   N-     child N not written            N#  child N's names, as names
\   N=W    the word W when child N is there, nothing else
\   N/M..  child N's child M (a list on the way must have one part)
\   {x}    the local a binder predicate is about
\   @NAME  the writer NAME (writer: NAME), for a form that needs logic
\   other  a LeanForth word, written as it is
\ A child a row does not name must be a token or absent, and a form with no
\ row stops: the theorem is not converted (why, the form's kind and where
\ go in the report), nothing guessed. The logic shared by the writers is
\ here: names (Lean's resolveGlobalName over the namespace and the opens
\ the parser kept), applications (front/reader.fs's argument counts), dot
\ notation on a local (Lean's addLValArg) and the locals.
\ The library answers through deferred words the command line sets
\ (cli/leanforth-convert.fs; the tests set their own): cv-arity ( c-addr u
\ -- n true | false ), whether the full name is a constant and how many
\ explicit arguments it takes (-1 not known); cv-arity-all the same for
\ every binder (after @); cv-self ( f-addr f-u t-addr t-u -- k true |
\ false ), the place among f's explicit binders of the first whose type is
\ headed by the constant t; cv-default? ( c-addr u k -- flag ), whether an
\ explicit binder from the k-th on has a default value or tactic;
\ cv-result ( c-addr u -- c-addr' u' true | false ), the constant heading
\ the conclusion of the constant's type (its text in cv-names, not kept).
\ A refusal THROWs cv-throw; convert/forms.fs's convert-text catches it
\ around each theorem. Untrusted: only the kernel accepts a proof; a text
\ it accepts with another term than Lean's is a bug here. Recursion: the
\ host's, over the tree, which the parser's depth limit bounds. State: the
\ context's record and slabs, one conversion at a time per context.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/decimal.fs
require ../lib/slab.fs
require ../lib/texts.fs
require ../lib/name-table.fs
require ../syntax/module.fs
require ../present/print-forth.fs

defer cv-arity ( c-addr u -- n true | false )
defer cv-arity-all ( c-addr u -- n true | false )
defer cv-self ( f-addr f-u t-addr t-u -- k true | false )
defer cv-default? ( c-addr u k -- flag )
defer cv-result ( c-addr u -- c-addr' u' true | false )
defer cv-write ( stx -- )
name-table: cv-forms     \ a row per Lean form: its texts (convert/forms.fs)
name-table: cv-writers   \ the writers rows name: an xt ( stx -- ) each
name-table: cv-heads     \ a notation's kind: the constant heading its type
4096 constant cv-names-most
begin-structure /cv
  field: cv-sink   field: cv-tell   2 cells +field cv-decl
  field: cv-done   field: cv-refused   field: cv-found
  field: cv-why    field: cv-at        \ why and where the theorem stopped
  field: cv-here                       \ the node being written
  field: cv-indent field: cv-bound     \ the indentation; a binder predicate's local
  field: cv-seen                       \ the children the row in progress wrote, as bits
  2 cells +field cv-cand  field: cv-cand?   \ a name's one candidate
  field: cv-names-used  cv-names-most +field cv-names   \ names built while written
end-structure
/cv context-record: cv
1 chars context-slab: cv-out      \ the theorem's text until it is whole
4 cells context-slab: cv-locals   \ c-addr u type value: each local, the newest last
1 cells context-slab: cv-argv     \ an application's arguments: trees, or a local inverted

\ ---- Stopping the theorem, at stx, for why (a counted text).
4711 constant cv-throw
: cv-stop ( stx why -- ) cv cv-why ! cv cv-at ! cv-throw throw ;
: cv-stop-here ( why -- ) cv cv-here @ swap cv-stop ;
: cv-room ( outcome -- ) ok? 0= if c" the memory ran out" cv-stop-here then ;

\ ---- Text: words through print-forth.fs's layout (one space between, a
\ line wrapped at 90 columns), its sink cv-put; a pair stays on one line.
: cv-put ( c-addr u -- ) dup cv-out slab-claim cv-room cv-out slab-at swap move ;
: cv-word ( c-addr u -- ) lf-pf-text ;
: cv-emit ( c-addr u -- ) dup lf-pf-column +! lf-pp-emit ;
: cv-pair ( c1 u1 c2 u2 -- )
  2over nip over + 1+ lf-pf-gap 2swap cv-emit s"  " cv-emit cv-emit ;
: cv-tick ( c-addr u -- ) s" '" 2swap cv-pair ;
: cv-line ( -- ) cv cv-indent @ lf-pf-open ;
: cv-deeper ( n -- ) 2* cv cv-indent +! ;

\ ---- Trees: 0 is a part not there.
: cv-text ( tok -- c-addr u ) md-name ;
: cv-kind ( stx -- c-addr u ) stx-kind gr-text ;
: cv-node? ( stx -- flag ) dup if stx-kind 0< 0= then ;
: cv-atom? ( stx -- flag ) stx-kind stx-atom = ;
: cv-ident? ( stx -- flag ) dup if stx-kind stx-ident = then ;
: cv-null? ( stx -- flag ) dup if stx-kind sk-null = then ;
: cv-kind? ( stx c-addr u -- flag ) \ 0, an atom or an identifier: no kind's text
  rot ?dup if stx-kind gr-text else 0 0 then compare 0= ;
: cv-absent? ( stx -- flag ) \ missing, or a node of absent parts only
  dup 0= if drop true exit then dup stx-kind stx-missing = if drop true exit then
  dup cv-node? 0= if drop false exit then
  true swap dup stx-args# 0 ?do dup i stx-arg recurse rot and swap loop drop ;
: cv-opt ( stx -- stx'|0 ) dup stx-args# if 0 stx-arg else drop 0 then ;
: cv-must-absent ( stx -- ) \ the option's own form, where it stops
  dup cv-absent? if drop exit then dup cv-null? if cv-opt then c" an option" cv-stop ;
: cv-parts ( stx -- n ) \ its children that are no token
  0 swap dup stx-args# 0 ?do dup i stx-arg cv-atom? 0= rot swap - swap loop drop ;
\ xt ( i*x child -- i*x ) on each child of stx that is no token (the
\ outer loop, run once, keeps xt as its index, as lib/outcome.fs's ok-each).
: cv-each ( i*x stx xt -- i*x )
  over 0= if 2drop exit then
  dup 1+ swap ?do dup stx-args# 0 ?do dup i stx-arg dup cv-atom?
    if drop else j rot >r execute r> then loop loop drop ;
: cv-write? ( stx -- ) ?dup if cv-write then ;

\ ---- Locals: a name as the text writes it, its type as written and, for
\ an untyped have, its value (0 when not known); the newest is found first.
: cv-local ( i -- addr ) cv-locals slab-at ;
: cv-local-name ( i -- c-addr u ) cv-local 2@ ;
: cv-local-type ( i -- stx ) cv-local 2 cells + @ ;
: cv-local-value ( i -- stx ) cv-local 3 cells + @ ;
: cv-find-local ( c-addr u -- i true | false )
  cv-locals slab-count begin dup while 1- >r 2dup r@ cv-local-name compare 0=
    if 2drop r> true exit then r> repeat drop 2drop false ;
: cv-mark ( -- n ) cv-locals slab-count ;
: cv-unmark ( n -- ) cv-locals slab-cut ;
: cv-name ( stx -- c-addr u ) \ a name LeanForth can take
  dup s" Lean.binderIdent" cv-kind? if 0 stx-arg then
  dup cv-ident? 0= if c" a name that is no identifier" cv-stop then
  dup cv-text 2dup s" «" search nip nip if 2drop c" a name in guillemets" cv-stop then
  2dup lf-pf-token? 0= if 2drop c" a name LeanForth cannot write" cv-stop then rot drop ;
: cv-bind-text ( c-addr u type value -- )
  2>r 1 cv-locals slab-claim cv-room cv-local dup >r 2! r> 2 cells + 2r> swap rot 2! ;
: cv-bind ( stx type -- ) >r cv-name r> 0 cv-bind-text ;
\ A local that takes no argument by its type as written: plain, else '
\ (also for a local with no type written, which the reader then reads
\ as Lean elaborates it: the hand twin findidx_lt_length's ∃ x ∈ xs, p x).
: cv-plain? ( type -- flag )
  dup 0= if drop false exit then
  dup s" Lean.Parser.Term.arrow" cv-kind? over s" Lean.Parser.Term.forall" cv-kind? or
  swap s" Lean.Parser.Term.depArrow" cv-kind? or 0= ;
: cv-local-ref ( i -- )
  dup cv-local-name rot cv-local-type cv-plain? if cv-word else cv-tick then ;

\ ---- Names, built at the top of cv-names: kept (cv-keep) until the
\ writer that built them sets cv-names-used back.
: cv-names-at ( -- n ) cv cv-names-used @ ;
: cv-names-back ( n -- ) cv cv-names-used ! ;
: cv-top ( -- addr ) cv cv-names cv-names-at + ;
: cv-keep ( c-addr u -- c-addr u ) dup cv cv-names-used +! ;
: cv-join ( p-addr p-u t-addr t-u -- c-addr u ) \ P.T (T alone for an empty P)
  2over nip over + 1+ cv-names-at + cv-names-most >
    if c" a name too long" cv-stop-here then
  2swap dup >r cv-top swap move r@ if [char] . cv-top r@ + c! r> 1+ else r> then
  >r cv-top r@ + swap dup >r move r> r> + cv-top swap ;
: cv-const? ( c-addr u -- flag ) cv-arity dup if nip then ;
: cv-dotted? ( c-addr u -- flag ) [char] . byte-scan nip 0<> ;
\ Lean's resolveGlobalName: P.T for the current namespace P and each one
\ around it, innermost first; else T and O.T for each namespace O open.
\ Every candidate that is a constant must be the same name. Lean takes
\ the innermost namespace's for a dotted T at once; for a short T a
\ protected mark, which the data lacks, can hide one, so several distinct
\ candidates stop the theorem. Aliases (export) are not in the data either.
: cv-offer ( t-addr t-u p-addr p-u -- t-addr t-u )
  2over cv-join 2dup cv-const? 0= if 2drop exit then
  cv cv-cand? @ if cv cv-cand 2@ compare
    if c" a name with several meanings" cv-stop-here then
    exit then
  cv-keep cv cv-cand 2! true cv cv-cand? ! ;
: cv-namespaces ( t-addr t-u -- t-addr t-u )
  parse-namespace begin dup while 2dup 2>r cv-offer 2r> gr-parent 0= if 0 0 then
    2over cv-dotted? cv cv-cand? @ and if 2drop exit then repeat 2drop ;
: cv-opens ( t-addr t-u -- t-addr t-u )
  0 0 cv-offer parse-opens 2* cells bounds ?do i 2@ cv-offer 2 cells +loop ;
: cv-rooted? ( c-addr u -- flag ) 7 min s" _root_." compare 0= ;
: cv-resolve ( t-addr t-u -- c-addr u true | false )
  false cv cv-cand? ! 2dup cv-rooted? if 7 /string 0 0 cv-offer else
    cv-namespaces 2dup cv-dotted? cv cv-cand? @ and 0= if cv-opens then then
  2drop cv cv-cand? @ dup if cv cv-cand 2@ rot then ;
: cv-global ( t-addr t-u -- c-addr u )
  cv-resolve 0= if c" a name that is no local and no constant" cv-stop-here then ;

\ ---- Applications: the arguments from mark in cv-argv. A constant with
\ n explicit arguments and m given: the first n before its name and the
\ rest each with $ when m >= n; else ' NAME and each with $, unless an
\ argument left out has a default (Lean fills it; refused).
: cv-arg ( v -- ) dup 0< if invert cv-local-ref exit then cv-write ;
: cv-args ( from to -- ) swap ?do i cv-argv slab-at @ cv-arg loop ;
: cv-args$ ( from to -- ) swap ?do i cv-argv slab-at @ cv-arg s" $" cv-word loop ;
: cv-push-arg ( v -- ) cv-argv slab-push cv-room ;
: cv-count ( mark -- m ) cv-argv slab-count swap - ;
: cv-insert ( v at -- ) \ v at index at, the later arguments one on
  dup cv-argv slab-count >
    if c" dot notation placing past the arguments" cv-stop-here then
  0 cv-push-arg dup cv-argv slab-at dup cell+ cv-argv slab-count 1- 3 pick - cells move
  cv-argv slab-at ! ;
: cv-unapplied ( mark c-addr u -- ) cv-tick cv-argv slab-count cv-args$ ;
: cv-short ( mark c-addr u n -- )
  drop 2dup 4 pick cv-count cv-default?
  if c" an argument left out that has a default" cv-stop-here then cv-unapplied ;
: cv-apply ( mark c-addr u n -- )
  dup 0< if drop cv-unapplied exit then 3 pick cv-count over < if cv-short exit then
  >r rot dup r> + 2dup cv-args nip -rot cv-word cv-argv slab-count cv-args$ ;
: cv-call ( mark c-addr u -- )
  2dup cv-arity 0= if c" a name that is no constant" cv-stop-here then cv-apply ;
\ @NAME: every binder given, as Lean's explicit application.
: cv-explicit-call ( mark c-addr u -- )
  2dup cv-arity-all 0= if c" a name that is no constant" cv-stop-here then
  3 pick cv-count <>
    if c" @ with another count of arguments than binders" cv-stop-here then
  rot cv-argv slab-count cv-args s" @" 2swap cv-pair ;
\ The constant heading a type as written: a name, an application, a
\ parenthesis or a notation of cv-heads; a local type variable has none.
: cv-type-head ( stx -- c-addr u true | false )
  dup cv-ident? if cv-text 2dup cv-find-local if drop 2drop false else cv-resolve then
    exit then
  dup s" Lean.Parser.Term.app" cv-kind? if 0 stx-arg recurse exit then
  dup s" Lean.Parser.Term.paren" cv-kind? if 1 stx-arg recurse exit then
  dup cv-node? 0= if drop false exit then
  cv-kind cv-heads name-table-find dup if name-entry-data count true then ;
: cv-split ( c-addr u -- c-addr u' r-addr r-u ) \ the first part, the rest after its dot
  2dup [char] . byte-scan dup 0= if 2drop 0 0 exit then rot over - -rot 1 /string ;
\ An untyped have's value applied to as many arguments as it takes
\ explicitly: the head of the constant's conclusion (cv-global's name is
\ a constant, so its count is known).
: cv-value-head ( i -- c-addr u true | false )
  cv-local-value dup s" Lean.Parser.Term.app" cv-kind?
  if dup 1 stx-get cv-parts swap 0 stx-get else 0 swap then
  dup cv-ident? 0= if 2drop false exit then
  cv-text 2dup cv-split 2drop cv-find-local if drop 2drop drop false exit then
  cv-global 2dup cv-arity drop 3 roll = if cv-result else 2drop false then ;
: cv-dot-head ( i -- c-addr u ) \ kept
  dup cv-local-type ?dup if nip cv-type-head else cv-value-head then
  0= if c" dot notation on a local whose type the text does not show" cv-stop-here then
    cv-keep ;
\ x.f with x local i and the arguments from mark: C.f for x's type's head
\ C, x at the place of C.f's first explicit binder of type C.
: cv-dot ( mark f-addr f-u i -- )
  >r 2dup cv-dotted? if c" dot notation with several fields" cv-stop-here then
  r@ cv-dot-head 2swap 2over 2swap cv-join cv-keep 2swap 2over 2swap cv-self
  0= if c" dot notation Lean's rule places nowhere" cv-stop-here then
  3 pick + r> invert swap cv-insert cv-call ;
: cv-local-call ( mark i -- )
  over cv-count if cv-local-name cv-tick cv-argv slab-count cv-args$ else nip cv-local-ref
    then ;
: cv-ident-call ( mark ident -- )
  dup cv cv-here ! cv-text cv-split 2swap cv-find-local
  if over if cv-dot else nip nip cv-local-call then exit then
  2drop cv cv-here @ cv-text cv-global cv-keep cv-call ;
\ A name as a term; as a tactic's whole term, a name alone is ticked.
: cv-ident ( ident -- )
  cv-names-at >r cv-argv slab-count dup >r swap cv-ident-call r> cv-argv slab-cut r>
    cv-names-back ;
: cv-whole ( stx -- )
  dup cv-ident? 0= if cv-write exit then
  dup cv-text cv-split 2swap cv-find-local
  if >r nip if r> drop cv-write else drop r> cv-local-name cv-tick then exit then
  2drop dup cv cv-here ! cv-names-at >r cv-text cv-global cv-tick r> cv-names-back ;
\ Lean.Parser.Term.app: the function, then its arguments.
: cv-app-head ( mark head -- )
  dup cv-ident? if cv-ident-call exit then
  dup s" Lean.Parser.Term.explicit" cv-kind?
  if 1 stx-arg dup cv cv-here ! cv-text cv-global cv-keep cv-explicit-call exit then
  cv-write cv-argv slab-count cv-args$ ;
: cv-app ( stx -- )
  cv-names-at >r cv-argv slab-count tuck swap dup 1 stx-get ['] cv-push-arg cv-each
  0 stx-arg cv-app-head cv-argv slab-cut r> cv-names-back ;

\ ---- The rows' interpreter.
: cv-seen! ( n -- ) 1 swap lshift cv cv-seen @ or cv cv-seen ! ;
: cv-number ( c-addr u -- n c-addr' u' ) decimal>number 2swap drop -rot ;
: cv-hyp ( stx -- ) cv-name cv-word ;
: cv-step ( node m -- node' ) \ a list on the way must have one part
  over 0= if drop exit then
  over cv-null? if over cv-parts 1 > if 2drop c" several parts where one is taken"
    cv-stop-here then
  then stx-get ;
: cv-bad-text ( -- ) true abort" convert: a row's text it cannot read" ;
: cv-suffix ( stx child c-addr u -- stx )
  dup 0= if 2drop cv-write exit then
  over c@ case
    [char] ! of 2drop cv-whole endof
    [char] , of 2drop ['] cv-write cv-each endof
    [char] ? of 2drop cv-must-absent endof
    [char] - of 2drop drop endof
    [char] # of 2drop ['] cv-hyp cv-each endof
    [char] = of 1 /string rot cv-absent? if 2drop else cv-word then endof
    [char] / of 1 /string cv-number 2>r cv-step 2r> recurse endof
    cv-bad-text
  endcase ;
: cv-child-op ( stx c-addr u -- stx )
  cv-number rot dup cv-seen! >r 2 pick r> stx-get -rot cv-suffix ;
: cv-writer-op ( stx c-addr u -- stx )
  cv-writers name-table-find dup 0= abort" convert: a row names no writer"
  -1 cv cv-seen ! over swap name-entry-data @ execute ;
: cv-op ( stx c-addr u -- stx )
  over c@ decimal-digit? if cv-child-op exit then
  2dup s" {x}" compare 0= if 2drop cv cv-bound @ cv-local-ref exit then
  over c@ [char] @ = over 1 > and if 1 /string cv-writer-op exit then cv-word ;
: cv-unwritten ( stx -- ) \ each child no text named: a token, or absent
  dup stx-args# 0 ?do cv cv-seen @ i rshift 1 and 0= if dup i stx-arg dup cv-atom?
      over cv-absent? or if drop else c" a part the row does not write" cv-stop then
    then loop drop ;
: cv-row ( stx entry -- )
  cv cv-seen @ >r 0 cv cv-seen ! name-entry-data
  begin dup c@ while dup >r count cv-op r> text-next repeat drop cv-unwritten
  r> cv cv-seen ! ;
:noname ( stx -- )
  dup 0= if drop c" a part missing" cv-stop-here then dup cv cv-here !
  dup stx-kind stx-missing = if c" a parse error" cv-stop then
  dup cv-ident? if cv-ident exit then
  dup cv-atom? if c" a token where a term is expected" cv-stop then
  dup cv-null? if ['] cv-write cv-each exit then
  dup cv-kind cv-forms name-table-find ?dup 0= if c" a form with no row" cv-stop then
    cv-row ;
is cv-write

\ ---- Rows and writers: form: KIND TEXTS (to the end of the line),
\ writer: NAME ( xt -- ) and head: KIND NAME.
: form: ( "kind" "texts" -- ) parse-name cv-forms name-entry align texts+ texts-end ;
: writer: ( xt "name" -- ) parse-name cv-writers name-entry align , ;
: head: ( "kind" "name" -- ) parse-name cv-heads name-entry align parse-name counted,
  align ;

base !   \ the BASE this file was loaded with
