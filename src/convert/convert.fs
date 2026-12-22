\ The Lean-to-LeanForth converter's engine (converter slice 1b;
\ docs/user/CONVERT.md): a theorem's syntax tree (syntax/module.fs) written
\ as LeanForth text in the style of tests/front/hand/*.lf. Each Lean form
\ has one row of convert/forms.fs, laid down with form: KIND TEXTS (or,
\ over lines, form-open: KIND TEXTS, texts+ TEXTS.., texts-end), which
\ cv-write interprets on a node of that kind, text by text:
\   N      child N written as a term      N!  child N as a tactic's term
\   N,     each part of child N (a list)  N?  child N must be absent
\   N-     child N not written            N#  child N's names, as names
\   N=W    the word W when child N is there, nothing else
\   N~W    the word W when child N is absent      N>  child N indented, a line
\   N/M..  child N's child M (a list on the way must have one part)
\   {x}    the local a binder predicate is about
\   *W     the word W once per local the row bound, which go then
\   %N     the step reads Lean's simp set unless child N is there (%-: always)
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
\ the conclusion of the constant's type (its text in cv-names, not kept);
\ cv-name-kind ( c-addr u -- kind ), what the full name is for the
\ resolver (core/resolve-name.fs): rn-none, or a constant's protection,
\ rn-unknown where the library's data does not give it (the default:
\ every constant rn-unknown); cv-aliases ( c-addr u -- ), each alias of
\ the name given to rn-alias (the default: none).
\ A refusal THROWs cv-throw; convert/forms.fs's convert-text catches it
\ around each theorem. Untrusted: only the kernel accepts a proof; a text
\ it accepts with another term than Lean's is a bug here. Recursion: the
\ host's, over the tree, which the parser's depth limit bounds. State: the
\ context's record and slabs, one conversion at a time per context.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/bits.fs
require ../lib/decimal.fs
require ../lib/slab.fs
require ../lib/texts.fs
require ../lib/name-table.fs
require ../lib/bounds.fs
require ../core/resolve-name.fs
require ../syntax/module.fs
require ../present/print-forth.fs

defer cv-arity ( c-addr u -- n true | false )
defer cv-arity-all ( c-addr u -- n true | false )
defer cv-self ( f-addr f-u t-addr t-u -- k true | false )
defer cv-default? ( c-addr u k -- flag )
defer cv-result ( c-addr u -- c-addr' u' true | false )
defer cv-name-kind ( c-addr u -- kind )
defer cv-aliases ( c-addr u -- )
defer cv-write ( stx -- )
\ Dot notation's rule and writer, set by convert/dot.fs: the function x.f
\ calls for x of a type headed by C (kept), and an application whose
\ function is (e).f written.
defer cv-member ( c-addr u f-addr f-u -- n-addr n-u )
defer cv-proj-call ( proj -- )
name-table: cv-forms     \ a row per Lean form: its texts (convert/forms.fs)
\ The rows' named actions: a writer (@NAME), an xt ( stx -- ), and a
\ child's suffix (its one character), an xt ( stx child c-addr u -- stx ).
name-table: cv-actions
name-table: cv-heads     \ a notation's kind: the constant heading its type
4096 constant cv-names-most
begin-structure /cv
  field: cv-sink   field: cv-tell   2 cells +field cv-decl
  field: cv-done   field: cv-refused   field: cv-found
  field: cv-why    field: cv-at        \ why and where the theorem stopped
  field: cv-here                       \ the node being written
  field: cv-indent field: cv-bound     \ the indentation; a binder predicate's local
  field: cv-from                       \ the application's first argument in cv-argv
  field: cv-seen   field: cv-opened    \ the row's children written (bits); its locals
  2 cells +field cv-ns                      \ the namespace the theorem's names resolve in
  /rn-env +field cv-hooks                   \ the resolver's hooks
  2 cells +field cv-full   \ the theorem's full name
  2 cells +field cv-dot-type   field: cv-dot-v   \ dot notation's type head and term
  field: cv-stating         \ true while its statement is written
  field: cv-filed-lost      \ true: a declaration of the file not kept (cv-filed)
  field: cv-exited          \ true past an #exit (command.fs)
  field: cv-set-why         \ why a step reading the simp set stops (module.fs), or 0
  field: cv-spaces          \ xt ( c-addr u -- flag ): a namespace? 0: opens as written
  field: cv-names-used  cv-names-most +field cv-names   \ names built while written
end-structure
/cv context-record: cv
begin-structure /cv-local              \ a local: its name, its type as written, a value
  2 cells +field cv-l-name   field: cv-l-type   field: cv-l-value
  field: cv-l-maybe   \ true: bound in a try (Lean keeps it if its tactic succeeds)
end-structure
1 chars context-slab: cv-out      \ the theorem's text until it is whole
/cv-local context-slab: cv-locals \ each local, the newest last
1 chars context-slab: cv-filed  \ the file's declarations, counted (cv-in?)
1 chars context-slab: cv-filed-prot \ those protected
1 chars context-slab: cv-spans  \ those whose every D.x Lean may hold
1 chars context-slab: cv-held   \ the theorems converted, which the text holds
1 cells context-slab: cv-argv     \ an application's arguments: trees, or a local inverted

\ ---- Stopping the theorem, at stx, for why (a counted text).
4711 constant cv-throw
: cv-stop ( stx why -- ) cv cv-why ! cv cv-at ! cv-throw throw ;
: cv-stop-here ( why -- ) cv cv-here @ swap cv-stop ;
: cv-room ( outcome -- ) ok? 0= if c" the memory ran out" cv-stop-here then ;
\ stx, unless flag is false: then the theorem stops at stx for why.
: cv-must ( stx flag why -- stx ) swap if drop else over swap cv-stop then ;

\ ---- Text: words through print-forth.fs's layout (one space between, a
\ line wrapped at 90 columns), its sink cv-put; a pair stays on one line.
: cv-put ( c-addr u -- ) dup cv-out slab-claim cv-room cv-out slab-at swap move ;
: cv-word ( c-addr u -- ) lf-pf-text ;
: cv-words ( c-addr u n -- ) 0 ?do 2dup cv-word loop 2drop ; \ the word n times
: cv-emit ( c-addr u -- ) dup lf-pf-column +! lf-pp-emit ;
\ WORD NAME, a word and the name it reads, on one line.
: cv-pair ( n-addr n-u w-addr w-u -- )
  2over nip over + 1+ lf-pf-gap cv-emit s"  " cv-emit cv-emit ;
: cv-tick ( c-addr u -- ) s" '" cv-pair ;
: cv-line ( -- ) cv cv-indent @ lf-pf-open ;
: cv-deeper ( n -- ) 2* cv cv-indent +! ;

\ ---- Trees: 0 is a part not there.
: cv-text ( tok -- c-addr u ) md-name ;
: cv-kind ( stx -- c-addr u ) stx-kind gr-text ;
: cv-node? ( stx -- flag ) dup if stx-node? then ;
: cv-atom? ( stx -- flag ) stx-kind stx-atom = ;
: cv-ident? ( stx -- flag ) dup if stx-kind stx-ident = then ;
: cv-null? ( stx -- flag ) dup if stx-kind sk-null = then ;
: cv-kind-text ( stx -- c-addr u ) ?dup if cv-kind else 0 0 then ; \ a token's: empty
: cv-kind? ( stx c-addr u -- flag ) rot cv-kind-text compare 0= ;
: cv-must-be ( stx why c-addr u -- stx ) \ stx of that kind, else a stop at it
  2>r over 2r> cv-kind? swap cv-must ;
: cv-hole? ( stx -- flag ) s" Lean.Parser.Term.hole" cv-kind? ; \ _
\ Not there, or a node with no token under it (the parser hands over no
\ command with a missing part: syntax/module.fs parse-each).
: cv-absent? ( stx -- flag )
  ?dup 0= if true exit then dup cv-node? if stx-head 0< else drop false then ;
: cv-opt ( stx -- stx'|0 ) 0 stx-get ;
: cv-must-absent ( stx -- ) \ the option's own form, where it stops
  dup cv-absent? if drop exit then dup cv-null? if cv-opt then c" an option" cv-stop ;
\ xt ( i*x child -- i*x ) on each child of stx that is no token (the
\ outer loop, run once, keeps xt as its index, as lib/outcome.fs's ok-each).
: cv-each ( i*x stx xt -- i*x )
  over 0= if 2drop exit then
  dup 1+ swap ?do dup stx-args# 0 ?do dup i stx-arg dup cv-atom?
    if drop else j rot >r execute r> then loop loop drop ;
: cv-one+ ( n child -- n' ) drop 1+ ;
: cv-parts ( stx -- n ) 0 swap ['] cv-one+ cv-each ; \ its children that are no token
: cv-write? ( stx -- ) ?dup if cv-write then ;

\ ---- Locals: a name as the text writes it, its type as written and, for
\ an untyped have, its value (0 when not known); the newest is found first.
: cv-local ( i -- addr ) cv-locals slab-at ;
: cv-local-name ( i -- c-addr u ) cv-local cv-l-name 2@ ;
: cv-local-type ( i -- stx ) cv-local cv-l-type @ ;
: cv-local-value ( i -- stx ) cv-local cv-l-value @ ;
: cv-sure ( i -- i ) \ a local Lean surely has, else a stop
  dup cv-local cv-l-maybe @ if c" a name a try may have bound" cv-stop-here then ;
: cv-find-local ( c-addr u -- i true | false )
  cv-locals slab-count begin dup while 1- >r 2dup r@ cv-local-name compare 0=
    if 2drop r> cv-sure true exit then r> repeat drop 2drop false ;
: cv-mark ( -- n ) cv-locals slab-count ;
: cv-unmark ( n -- ) cv-locals slab-cut ;
\ xt ( i*x -- j*x ) run, the locals it binds unbound after it.
: cv-scoped ( i*x xt -- j*x ) cv-mark >r execute r> cv-unmark ;
: cv-maybe ( n -- ) cv-mark swap ?do true i cv-local cv-l-maybe ! loop ; \ those from n on
: cv-binder-id ( stx -- ident ) dup s" Lean.binderIdent" cv-kind? if 0 stx-arg then ;
: cv-name-why ( c-addr u -- why | 0 ) \ a name LeanForth cannot take, and why
  2dup md-quoted? if 2drop c" a name in guillemets" exit then
  lf-pf-token? if 0 else c" a name LeanForth cannot write" then ;
: cv-name ( stx -- c-addr u ) \ a name LeanForth can take
  cv-binder-id dup cv-ident? c" a name that is no identifier" cv-must
  dup cv-text cv-name-why ?dup if cv-stop then cv-text ;
: cv-bind-text ( c-addr u type value -- )
  1 cv-locals slab-claim cv-room cv-local false over cv-l-maybe !
  tuck cv-l-value ! tuck cv-l-type ! cv-l-name 2! ;
: cv-bind ( stx type -- ) >r cv-name r> 0 cv-bind-text ;
: cv-newest ( -- c-addr u ) cv-mark 1- cv-local-name ;
\ Whether a slab of texts (two cells each: address, length) holds c-addr u.
: cv-listed? ( c-addr u slab -- flag ) slab-data text-among? ;
\ A local that takes no argument by its type as written: plain, else '
\ (also for a local with no type written, which the reader then reads
\ as Lean elaborates it: the hand twin findidx_lt_length's ∃ x ∈ xs, p x).
: cv-plain? ( type -- flag )
  dup 0= if drop false exit then
  dup s" Lean.Parser.Term.arrow" cv-kind? over s" Lean.Parser.Term.forall" cv-kind? or
  swap s" Lean.Parser.Term.depArrow" cv-kind? or 0= ;
: cv-local-ref ( i -- )
  dup cv-local-type cv-plain? if cv-local-name cv-word else cv-local-name cv-tick then ;

\ ---- Names, built at the top of cv-names: kept (cv-keep) until the
\ writer that built them sets cv-names-used back.
: cv-names-at ( -- n ) cv cv-names-used @ ;
: cv-names-back ( n -- ) cv cv-names-used ! ;
: cv-top ( -- addr ) cv cv-names cv-names-at + ;
: cv-keep ( c-addr u -- c-addr u ) dup cv cv-names-used +! ;
: cv-names-room ( n -- ) cv-names-at + cv-names-most > if c" a name too long"
  cv-stop-here then ;
\ The text at offset n above the top, n' after it.
: cv-put-at ( c-addr u n -- n' ) 2dup + dup cv-names-room >r cv-top + swap move r> ;
: cv-dot-at ( n -- n' ) dup if >r s" ." r> cv-put-at then ;
: cv-join ( p-addr p-u t-addr t-u -- c-addr u ) \ P.T (T alone for an empty P)
  2swap 0 cv-put-at cv-dot-at cv-put-at cv-top swap ;
: cv-const? ( c-addr u -- flag ) cv-arity dup if nip then ;
: cv-dotted? ( c-addr u -- flag ) [char] . byte-scan nip 0<> ;
\ Lean's resolveGlobalName (core/resolve-name.fs, the authoring words'
\ too) in the theorem's namespace (cv-ns, set by convert/command.fs) with
\ its file's opens; every constant is the library's, so where its data
\ does not say which are protected (cv-name-kind's rn-unknown), a short
\ name that reaches one through a namespace or an open stops (review H1).
\ The answer kept in cv-names.
:noname ( c-addr u -- kind ) cv-const? if rn-unknown else rn-none then ; is cv-name-kind
\ The file's own declarations (re-check H1, re-check 2 H1 and M1), each
\ that the library does not hold, kept by convert/command.fs as it goes:
\ its full name D, in cv-filed (and cv-filed-prot if protected), as Lean's
\ environment holds it; D in cv-spans, as Lean may hold any D.x it makes
\ (a constructor, a field, a recursor, an equation, a where's or a
\ termination's own); a theorem converted in cv-held, the one kind the
\ text's reader holds. Each a table of slab.fs's counted-slab+; no room,
\ or a name over 255 bytes, loses them (cv-filed-lost; command.fs).
: cv-in? ( c-addr u slab -- flag )
  dup slab-count 0= if drop 2drop false exit then
  slab-base counted-has? ;
: cv-filed-lose ( -- ) true cv cv-filed-lost ! ;
: cv-keep-in ( c-addr u slab -- ) counted-slab+ ok? 0= if cv-filed-lose then ;
: cv-spanned? ( c-addr u -- flag ) \ D.x of a D in cv-spans
  begin dotted-parent dup while 2dup cv-spans cv-in? if 2drop true exit then repeat
  2drop false ;
: cv-file-kind ( c-addr u -- kind ) \ known protection, D.x's unknown
  2dup cv-filed-prot cv-in? if 2drop rn-protected exit then
  2dup cv-filed cv-in? if 2drop rn-plain exit then
  cv-spanned? if rn-unknown else rn-none then ;
\ What a full name is for Lean here: the library's, else the file's.
: cv-lean-kind ( c-addr u -- kind )
  2dup cv-name-kind ?dup if nip nip else cv-file-kind then ;
\ The theorem's own full name is no constant in its statement, as in
\ Lean, whose environment does not hold it yet (the library read may, as
\ Init's does); in its proof it is a local, and stops (cv-recursive?).
: cv-itself? ( c-addr u -- flag ) cv cv-full 2@ compare 0= ;
: cv-kind-before ( c-addr u -- kind )
  2dup cv-itself? if 2drop rn-none else cv-lean-kind then ;
' 2drop is cv-aliases
\ The opens the parser kept (syntax/module.fs's parse-opens), each given
\ to the resolver: a pair (kind m), then its m texts.
: cv-open ( a-addr -- )
  dup 2 cells + swap 2@ swap md-only = if drop rn-open-explicit else rn-open-hiding then ;
: cv-opens-each ( -- ) ['] cv-open parse-opens-each ;
: cv-env-with ( kind-xt -- env )
  ['] cv-opens-each ['] cv-aliases cv cv-hooks rn-env! cv cv-hooks ;
: cv-env ( -- env ) ['] cv-kind-before cv-env-with ;
: cv-prefixed ( t-addr t-u p-addr p-u -- c-addr u ) \ PT, in cv-names' top
  0 cv-put-at cv-put-at cv-top swap ;
\ A name of `attribute [local simp] a` (syntax/module.fs's names-xt),
\ resolved where the command stands, as Lean fixes the constant there
\ (no theorem's own name left out), and written _root_.FULL, which no
\ local and no namespace of a later theorem captures; none: false.
: cv-local-simp-name ( c-addr u -- c-addr' u' true | false )
  parse-namespace ['] cv-lean-kind cv-env-with rn-resolve
  if false else s" _root_." cv-prefixed true then ;
\ Why the resolver stopped, from rn-ambiguous on (core/resolve-name.fs's
\ numbers): rn-short is a one-part name that reaches a library constant
\ around it, rn-bad-open an open Lean refuses.
create cv-unresolved-whys
  s" a name with several meanings" counted,
  s" a short name found through a namespace (protection unknown)" counted,
  s" a name too long" counted,  s" an open naming no constant of its namespace" counted,
: cv-unresolved ( why -- false )
  dup rn-absent = if drop false exit then
  rn-ambiguous - cv-unresolved-whys swap counted-nth cv-stop-here ;
: cv-kept ( c-addr u -- c-addr' u' ) tuck 0 cv-put-at drop cv-top swap cv-keep ;
: cv-resolve-in ( t-addr t-u p-addr p-u -- c-addr u true | false ) \ in namespace P
  cv-env rn-resolve ?dup if cv-unresolved else cv-kept true then ;
\ In the proof Lean binds the theorem's short name as a local of its own
\ (MutualDef.lean:366, withAuxDecl), which matchAuxRecDecl? (ResolveName.
\ lean:497-550) finds for every name the full name ends with by whole
\ parts (trivial and Foo.trivial for Foo.trivial): a recursive call,
\ which stops; a binder of the name, a later local, shadows it (the
\ callers look for locals first). In the statement, the rule above.
: cv-recursive? ( t-addr t-u -- flag )
  cv cv-stating @ if 2drop false else cv cv-full 2@ dotted-suffix-of? then ;
: cv-resolve ( t-addr t-u -- c-addr u true | false )
  2dup cv-recursive? if c" a name of the theorem itself (a recursive call)"
  cv-stop-here then cv cv-ns 2@ cv-resolve-in ;
: cv-unknown ( -- why ) c" a name that is no local and no constant" ;
: cv-global ( t-addr t-u -- c-addr u ) cv-resolve 0= if cv-unknown cv-stop-here then ;
\ The text's reader (author/namespaces.fs's lfa-resolve) reads a name in
\ the namespace around the theorem (its full name's parent: `namespace`
\ and the declaration's prefix) with no opens, a library constant's
\ protection unknown, a theorem of the text plain (re-check H1; a
\ protected one as plain roots more names, never fewer).
: cv-held? ( c-addr u -- flag ) 2dup cv-const? if 2drop true else cv-held cv-in? then ;
: cv-read-kind ( c-addr u -- kind )
  2dup cv-held? if cv-const? if rn-unknown else rn-plain then else 2drop rn-none then ;
: cv-reader-env ( -- env )
  ['] cv-read-kind ['] noop ['] 2drop cv cv-hooks rn-env! cv cv-hooks ;
: cv-read-as ( c-addr u -- c-addr' u' 0 | why ) \ the constant the reader takes
  cv cv-full 2@ dotted-parent cv-reader-env rn-resolve ;
: cv-reads-back? ( c-addr u -- flag ) \ the reader takes the full name for itself
  2dup cv-read-as if 2drop false else compare 0= then ;
: cv-reads-other? ( c-addr u -- flag ) \ the reader takes another constant
  2dup cv-read-as if 2drop false else compare 0<> then ;
: cv-rooted ( c-addr u -- c-addr' u' ) s" _root_." cv-prefixed ;
\ A full name as the text writes it: _root_.F where the reader would take
\ F for another constant (P.F of a namespace around, the library's or the
\ file's: Lean's _root_.trivial beside P4.trivial) or for none (a short
\ name reaching a library constant through a namespace); else F. A
\ declaration of the file the text does not hold (a theorem stopped, a
\ definition's, a constructor) stops the theorem (re-check 2 M1).
: cv-as-read ( c-addr u -- c-addr' u' )
  2dup cv-held? 0= if c" a declaration of the file the text does not hold"
    cv-stop-here then
  2dup cv-reads-back? 0= if cv-rooted then ;
\ A constant a notation writes (Prod.mk of (a, b), Lean's hygienic name):
\ _root_.F where the reader would take F for another (re-check 2 L1).
: cv-fixed ( c-addr u -- c-addr' u' ) 2dup cv-reads-other? if cv-rooted then ;
: cv-fixed-word ( c-addr u -- ) cv-fixed cv-word ;

\ ---- Applications: the arguments of the frame from cv-from in cv-argv. A
\ constant with n explicit arguments and m given: the first n before its
\ name and the rest each with $ when m >= n; else ' NAME and each with $,
\ unless an argument left out has a default (Lean fills it; refused).
0 invert 1 rshift invert constant cv-hole   \ an argument written _ (convert/named.fs)
: cv-arg ( v -- )
  dup cv-hole = if drop s" _" cv-word exit then dup 0< if invert cv-local-ref exit then
  cv-write ;
: cv-args ( from to -- ) swap ?do i cv-argv slab-at @ cv-arg loop ;
: cv-args$ ( from to -- ) swap ?do i cv-argv slab-at @ cv-arg s" $" cv-word loop ;
: cv-push-arg ( v -- ) cv-argv slab-push cv-room ;
: cv-given ( -- m ) cv-argv slab-count cv cv-from @ - ;
: cv-rest$ ( from -- ) cv-argv slab-count cv-args$ ;
: cv-unapplied ( c-addr u -- ) cv-tick cv cv-from @ cv-rest$ ;
\ xt ( x -- ) writes an application in a frame of its own: the arguments
\ and names it adds go after it.
: cv-framed ( x xt -- )
  cv-names-at >r cv cv-from @ >r cv-argv slab-count cv cv-from ! execute
  cv cv-from @ cv-argv slab-cut r> cv cv-from ! r> cv-names-back ;
: cv-past? ( at -- at )
  dup cv-argv slab-count >
    if c" dot notation placing past the arguments" cv-stop-here then ;
: cv-tail ( at -- u ) cv-argv slab-count 1- swap - cells ; \ the bytes from at on
: cv-insert ( v at -- ) \ v at index at, the later arguments one on
  cv-past? 0 cv-push-arg dup cv-tail >r cv-argv slab-at dup dup cell+ r> move ! ;
: cv-short ( c-addr u -- )
  2dup cv-given cv-default?
    if c" an argument left out that has a default" cv-stop-here then
  cv-as-read cv-unapplied ;
: cv-saturated ( c-addr u n -- )
  cv cv-from @ + cv cv-from @ over cv-args >r cv-as-read cv-word r> cv-rest$ ;
: cv-apply ( c-addr u n -- ) \ a constant's application
  dup 0< if drop cv-as-read cv-unapplied exit then
  dup cv-given > if drop cv-short exit then cv-saturated ;
: cv-taken ( c-addr u xt -- c-addr u n ) \ a constant's binders xt counts
  >r 2dup r> execute 0= if c" a name that is no constant" cv-stop-here then ;
: cv-call ( c-addr u -- ) ['] cv-arity cv-taken cv-apply ;
\ @NAME: every binder given, as Lean's explicit application.
: cv-explicit-call ( c-addr u -- )
  ['] cv-arity-all cv-taken cv-given <>
    if c" @ with another count of arguments than binders" cv-stop-here then
  cv cv-from @ cv-argv slab-count cv-args cv-as-read s" @" cv-pair ;
\ The constant heading a type as written: a name, an application, a
\ parenthesis or a notation of cv-heads; a local type variable has none.
: cv-ident-head ( ident -- c-addr u true | false )
  cv-text 2dup cv-find-local if drop 2drop false else cv-resolve then ;
: cv-head-child ( stx -- stx' | 0 ) \ an application's function, a parenthesis' term
  dup s" Lean.Parser.Term.app" cv-kind? if 0 stx-get exit then
  dup s" Lean.Parser.Term.paren" cv-kind? if 1 stx-get exit then drop 0 ;
: cv-notation-head ( stx -- c-addr u true | false )
  cv-kind-text cv-heads name-table-find dup if name-entry-data count true then ;
: cv-type-head ( stx -- c-addr u true | false )
  dup cv-ident? if cv-ident-head exit then
  dup cv-head-child ?dup if nip recurse exit then cv-notation-head ;
: cv-head-local ( stx -- r-addr r-u i true | false ) \ an identifier x.f.. with x a local
  cv-text 2dup dotted-rest 2swap dotted-first cv-find-local dup 0= if nip nip then ;
\ An untyped have's value applied to as many arguments as it takes
\ explicitly: the head of the constant's conclusion (cv-global's name is
\ a constant, so its count is known).
: cv-applied ( stx -- f n ) \ an application's function and argument count; else 0
  dup s" Lean.Parser.Term.app" cv-kind?
  if dup 0 stx-get swap 1 stx-get cv-parts else 0 then ;
: cv-constant-ident ( stx -- c-addr u true | false ) \ an identifier that names no local
  dup cv-ident? 0= if drop false exit then
  dup cv-head-local if 2drop 2drop false exit then cv-text cv-global true ;
: cv-value-head ( i -- c-addr u true | false )
  cv-local-value cv-applied >r cv-constant-ident 0= if r> drop false exit then
  2dup cv-arity drop r> = if cv-result else 2drop false then ;
: cv-local-head ( i -- c-addr u true | false ) \ as written, or by its value
  dup cv-local-type ?dup if nip cv-type-head else cv-value-head then ;
: cv-dot-head ( i -- c-addr u ) \ kept
  cv-local-head 0= if c" dot notation on a local whose type the text does not show"
  cv-stop-here then cv-keep ;
\ v.f with v (a tree, or a local inverted) of a type headed by C, in the
\ frame: the function F f names for C (cv-member), v at the place of F's
\ first explicit binder of type C (Lean's addLValArg).
: cv-one-field ( f-addr f-u -- f-addr f-u )
  2dup cv-dotted? if c" dot notation with several fields" cv-stop-here then ;
: cv-placed ( k true | false -- at )
  0= if c" dot notation Lean's rule places nowhere" cv-stop-here then cv cv-from @ + ;
: cv-member-call ( f-addr f-u v c-addr u -- )
  cv cv-dot-type 2! cv cv-dot-v ! cv cv-dot-type 2@ 2swap cv-member
  2dup cv cv-dot-type 2@ cv-self cv-placed cv cv-dot-v @ swap cv-insert cv-call ;
: cv-dot ( f-addr f-u i -- ) >r cv-one-field r@ invert r> cv-dot-head cv-member-call ;
: cv-local-call ( i -- ) cv-given if cv-local-name cv-unapplied else cv-local-ref then ;
: cv-ident-call ( ident -- )
  dup cv cv-here ! cv-head-local
  if over if cv-dot else nip nip cv-local-call then exit then
  cv cv-here @ cv-text cv-global cv-keep cv-call ;
\ A name as a term; as a tactic's whole term, a name alone is ticked.
: cv-ident ( ident -- ) ['] cv-ident-call cv-framed ;
: cv-tick-global ( ident -- ) dup cv cv-here ! cv-text cv-global cv-as-read cv-tick ;
: cv-whole-name ( ident -- )
  dup cv-head-local 0= if ['] cv-tick-global cv-framed exit then
  over if 2drop drop cv-write else nip nip nip cv-local-name cv-tick then ;
: cv-whole ( stx -- ) dup cv-ident? if cv-whole-name else cv-write then ;
\ Tables of words by a node's kind: kind: KIND lays down xt in table (as
\ the rows, while modules load), cv-kind-row finds the word for a kind (an
\ identifier is a token: no kind of the grammar's).
: cv-rows-open ( -- ) context-sealed? abort" convert: a row added after context-new" ;
: kind: ( xt table "kind" -- ) cv-rows-open >r parse-name r> name-entry align , ;
: cv-kind-row ( c-addr u table -- xt | 0 ) name-table-find dup if name-entry-data @ then ;
\ Lean.Parser.Term.app: the function, by its kind, then its arguments.
: cv-explicit-head ( explicit -- )
  1 stx-arg dup cv cv-here ! cv-text cv-global cv-keep cv-explicit-call ;
name-table: cv-app-heads
name-table: cv-term-heads   \ a term's type head, by its kind (convert/dot.fs)
\ An application's named arguments (x := e), each kept apart from the
\ positional ones for convert/named.fs's cv-named-call ( head -- ), which
\ writes the application and takes them all (0 once taken).
1 cells context-slab: cv-nameds
defer cv-named-call ( head -- )
' cv-explicit-head cv-app-heads kind: Lean.Parser.Term.explicit
' cv-proj-call cv-app-heads kind: Lean.Parser.Term.proj
: cv-app-head ( head -- )
  dup cv-ident? if cv-ident-call exit then
  dup cv-kind-text cv-app-heads cv-kind-row ?dup if execute exit then
  cv-write cv cv-from @ cv-rest$ ;
: cv-push-any ( arg -- )
  dup s" Lean.Parser.Term.namedArgument" cv-kind? 0= if cv-push-arg exit then
  cv-nameds slab-push cv-room ;
: cv-app-in ( stx -- )
  dup 1 stx-get ['] cv-push-any cv-each 0 stx-arg
  cv-nameds slab-count if cv-named-call else cv-app-head then ;
: cv-app ( stx -- ) ['] cv-app-in cv-framed ;

\ ---- The rows' interpreter: a row's children written as cv-seen's bits,
\ the locals from cv-opened on bound by the row.
: cv-seen! ( n -- ) 1 swap lshift cv cv-seen @ or cv cv-seen ! ;
: cv-number ( c-addr u -- n c-addr' u' ) decimal>number rot drop ;
: cv-hyp ( stx -- ) cv-name cv-word ;
: cv-one-part ( node -- node ) \ a list on the way must have one part
  dup cv-null? 0= if exit then
  dup cv-parts 1 > if c" several parts where one is taken" cv-stop-here then ;
: cv-step ( node m -- node' ) over if swap cv-one-part swap stx-get else drop then ;
: cv-suffix-xt ( c-addr u -- xt )
  drop 1 cv-actions name-table-find dup 0= abort" convert: a row's text it cannot read"
  name-entry-data @ ;
: cv-suffix ( stx child c-addr u -- stx )
  dup 0= if 2drop cv-write exit then 2dup cv-suffix-xt execute ;
: cv-child-op ( stx c-addr u -- stx )
  cv-number 2>r dup cv-seen! over swap stx-get 2r> cv-suffix ;
: cv-writer-op ( stx c-addr u -- stx )
  1 /string cv-actions name-table-find dup 0= abort" convert: a row names no writer"
  -1 cv cv-seen ! over swap name-entry-data @ execute ;
: cv-close ( c-addr u from -- ) \ the word once per local bound since from, which go then
  cv-mark over - swap cv-unmark cv-words ;
: cv-closer-op ( stx c-addr u -- stx ) 1 /string cv cv-opened @ cv-close ;
: cv-bound-op ( stx c-addr u -- stx ) 2drop cv cv-bound @ cv-local-ref ;
: cv-marked? ( c-addr u char -- c-addr u flag ) >r over c@ r> = over 1 > and ;
\ %N: a step that reads Lean's simp set stops in a scope that changes it
\ (cv-set-why), unless its child N (only) is there; %- has no such child.
: cv-child# ( c-addr u -- n ) over c@ [char] - = if 2drop -1 else cv-number 2drop then ;
: cv-names-only? ( stx n -- flag ) dup 0< if 2drop false else stx-get cv-absent? 0= then ;
: cv-reads-op ( stx c-addr u -- stx )
  1 /string cv-child# cv cv-set-why @ 0= if drop exit then
  over swap cv-names-only? if exit then dup cv cv-set-why @ cv-stop ;
: cv-marked-op ( stx c-addr u -- stx true | stx c-addr u false ) \ @NAME *W {x} %N
  [char] @ cv-marked? if cv-writer-op true exit then
  [char] % cv-marked? if cv-reads-op true exit then
  [char] * cv-marked? if cv-closer-op true exit then
  [char] { cv-marked? if cv-bound-op true exit then false ;
: cv-op ( stx c-addr u -- stx )
  over c@ decimal-digit? if cv-child-op exit then cv-marked-op 0= if cv-word then ;
: cv-written? ( i -- flag ) cv cv-seen @ swap mask-bit? ;
: cv-left ( child -- ) \ a child no text named: a token, or absent
  dup cv-atom? over cv-absent? or
  if drop else c" a part the row does not write" cv-stop then ;
: cv-unwritten ( stx -- )
  dup stx-args# 0 ?do i cv-written? 0= if dup i stx-arg cv-left then loop drop ;
: cv-op? ( stx c-addr u -- false ) cv-op drop false ;
: cv-texts ( stx entry -- ) name-entry-data ['] cv-op? swap texts-find drop ;
: cv-row ( stx entry -- )
  cv cv-seen 2@ 2>r cv-mark 0 cv cv-seen 2!
  over swap cv-texts cv-unwritten 2r> cv cv-seen 2! ;
: cv-form ( stx -- )
  dup cv-kind cv-forms name-table-find ?dup 0= if c" a form with no row" cv-stop then
  cv-row ;
:noname ( stx -- )
  dup 0= if drop c" a part missing" cv-stop-here then dup cv cv-here !
  dup cv-ident? if cv-ident exit then
  dup cv-node? c" a token where a term is expected" cv-must
  dup cv-null? if ['] cv-write cv-each exit then cv-form ;
is cv-write

\ ---- The suffixes, and the words that lay down rows and writers: form:
\ KIND TEXTS (to the end of the line), writer: NAME ( xt -- ) and head:
\ KIND NAME.
\ The tables are made while modules load; a row added once a context is
\ made would be missing from it (review L4), as elab-data.fs's kinds
\ (cv-rows-open, with kind: above).
: cv-action: ( xt "name" -- ) cv-rows-open parse-name cv-actions name-entry align , ;
:noname ( stx child c-addr u -- stx ) 2drop cv-whole ; cv-action: !
:noname ( stx child c-addr u -- stx ) 2drop ['] cv-write cv-each ; cv-action: ,
:noname ( stx child c-addr u -- stx ) 2drop cv-must-absent ; cv-action: ?
:noname ( stx child c-addr u -- stx ) 2drop drop ; cv-action: -
:noname ( stx child c-addr u -- stx ) 2drop ['] cv-hyp cv-each ; cv-action: #
:noname ( stx child c-addr u -- stx )
  1 /string rot cv-absent? if 2drop else cv-word then ;
cv-action: =
:noname ( stx child c-addr u -- stx )
  1 /string rot cv-absent? if cv-word else 2drop then ;
cv-action: ~
:noname ( stx child c-addr u -- stx ) 1 /string cv-number 2>r cv-step 2r> cv-suffix ;
cv-action: /
: form-open: ( "kind" "texts" -- ) \ a row more lines of texts+ go on, texts-end ends
  cv-rows-open parse-name cv-forms name-entry align texts+ ;
: form: ( "kind" "texts" -- ) form-open: texts-end ;
: writer: ( xt "name" -- ) cv-action: ;
: head: ( "kind" "name" -- )
  cv-rows-open parse-name cv-heads name-entry align parse-name counted, align ;


base !   \ the BASE this file was loaded with
