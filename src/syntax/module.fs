\ The commands of a Lean source file (converter slice 1a): Lean's
\ parseHeader and parseCommand loop (Lean/Parser/Module.lean) with its
\ error recovery and message position, the scopes `open`, `namespace`,
\ `section` and `end` open and close (Lean's scoped syntax), and the
\ printed tree of each command (docs/user/PARSE.md). Untrusted;
\ LeanForth-specific.
\
\ parse-text ( c-addr u all? -- outcome ) parses a text and prints every
\ command (all? true) or its theorems: `command LINE:COL` and the tree, or
\ `error LINE:COL message` for a command that has a parse error;
\ parse-each ( c-addr u xt -- outcome ) runs xt ( stx -- ) on each command
\ instead (the converter, convert/command.fs), and parse-each-in ( c-addr
\ u xt spaces-xt -- outcome ) the same with the caller's spaces-xt (
\ c-addr u -- flag ), whether a name is a namespace, by which each open's
\ namespace is resolved as Lean resolves it (below, md-resolve),
\ parse-each-with ( c-addr u xt spaces-xt names-xt -- outcome ) also
\ with names-xt ( c-addr u -- c-addr' u' true | false ), the text a
\ local simp attribute's name is kept as (resolved where it stands), with
\ parse-namespace ( -- c-addr u ), the current namespace, parse-universes
\ ( -- addr n ), the `universe` names in scope, parse-variables ( -- addr
\ n ), the names `variable` binders bind in scope (Lean's varDecls; an
\ instance binder as "[", no name), parse-scope-why ( -- why | 0 ), why no theorem
\ in scope converts, a counted string: a command in scope sets an
\ attribute for the scope alone (`local instance`, `attribute
\ [local irreducible] a`: Lean's attrKind local or scoped and eraseAttr,
\ scoped entries that the scope's end drops; parse-simp-why ( -- why ),
\ for a simp or grind one, `attribute [local simp] a`, `attribute [-simp]
\ a`, `@[scoped simp] theorem`, stops only the steps that read the simp
\ set; parse-simp-each ( i*x xt -- i*x ) runs xt ( i*x c-addr u erased?
\ -- i*x ) instead on each name of a plain `attribute [local simp] a b`
\ or `attribute [-simp] a` in scope, oldest first, as names-xt resolved
\ it at the attribute (parse-each-with), parse-simp-count ( -- n ) their
\ number), or an open in scope failed
\ (Lean's unknown or ambiguous namespace, an error: Lean rejects the
\ file), parse-opens ( -- addr n ),
\ the opens in scope as n pairs (two cells each), and parse-opens-each (
\ i*x xt -- i*x ), xt ( i*x a-addr -- i*x ) on each, during the call: per open declaration
\ (Lean's OpenDecl, Elab/Open.lean), a pair (kind m) then m texts (c-addr u,
\ as written): kind md-plain, the namespace and the names it hides (`open
\ X`, `open X hiding a b`), or md-only, the namespace, the name in it and
\ the name it is opened as (`open X (a)`: a and a; `open X renaming a ->
\ b`: a and b; Lean's openOnly and openRenaming activate no scoped
\ syntax and leave the namespaces later opens resolve to as they are),
\ each namespace as resolved (without spaces-xt: as written). The text
\ is first rewritten in place with LF for each CRLF, as Lean's
\ mkInputContext does. ok when every command parsed; invalid when one had
\ an error (parse-errors counts them); unsupported or full when the parse
\ stopped (parse-stop): unsupported also at an import the syntax data
\ does not cover, at a command that declares syntax (the data marks its
\ kind), at an `open` whose namespace the data cannot resolve, and at an
\ `open X in` whose X may have scoped syntax.
\ State: the current context's record, slabs and walk. Loads in decimal
\ whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/slab.fs
require ../lib/outcome.fs
require ../lib/walk.fs
require ../lib/json-write.fs
require ../lib/text-run.fs
require ../lib/texts.fs
require ./stx.fs
require ./grammar.fs
require ./state.fs
require ./lexer.fs
require ./parse.fs
require ../core/resolve-name.fs

begin-structure /md
  field: md-recovering   field: md-msgs   field: md-errors   field: md-all
  field: md-at   field: md-msg   \ the first message of the command: where, what
  field: md-why                  \ why the parse stopped, a counted string, or 0
  field: md-opened               \ true: an `open` came before
  2 cells +field md-x  field: md-exact   \ the namespace an `open` names, md-scoped?'s
  field: md-each                 \ xt ( stx -- ) run on each theorem
  field: md-spaces-xt   \ xt ( c-addr u -- flag ): a namespace? or 0 (parse-each-in)
  field: md-open-from   \ the open command's first text in md-open-texts
  field: md-open-failed \ true: the open command fails
  \ The X md-resolve resolves (address and length), the argument of the
  \ steps parse-opens-each runs for it, which get only the open.
  2 cells +field md-sought
  field: md-scope-why   \ why no theorem in scope converts (counted), or 0
  field: md-names-xt    \ xt ( c-addr u -- c-addr' u' true | false ): a simp name, or 0
end-structure
begin-structure /md-simp   \ a simp change kept: the name, and whether it erases
  2 cells +field md-simp-name   field: md-simp-erased
end-structure
/md context-record: md
4096 constant md-names-most
1 chars context-slab: md-names    \ the namespaces opens resolve to (never moved)
2 cells context-slab: md-found    \ the namespaces of the open being read
2 cells context-slab: md-scopes   \ per scope open: gr-scope-mark, md-ns's length
1 chars context-slab: md-ns       \ the current namespace's text (Lean's currNamespace)
2 cells context-slab: md-open-texts  \ the opens: per open, (kind m) and its m texts
2 cells context-slab: md-univ-texts  \ the `universe` names in scope, in their order
2 cells context-slab: md-open-marks  \ per scope: md-open-texts', md-univ-texts' counts
2 cells context-slab: md-var-texts   \ the names `variable` binds in scope, in their order
2 cells context-slab: md-var-marks   \ per scope: md-var-texts' count, md-scope-why
2 cells context-slab: md-in-marks    \ per `open X in` parsed: md-opened, md-names' count
/md-simp context-slab: md-simp-texts  \ the simp set's changes in scope (parse-simp-each)
1 cells context-slab: md-simp-marks  \ per scope: md-simp-texts' count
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
: md-open-scope ( -- )
  gr-scope-mark md-ns slab-count md-scopes slab-2push ?stop md-open-texts slab-count
  md-univ-texts slab-count md-open-marks slab-2push ?stop
  md-var-texts slab-count md md-scope-why @ md-var-marks slab-2push ?stop
  md-simp-texts slab-count md-simp-marks slab-push ?stop ;
: md-close-scope ( -- )
  md-scopes slab-2pop md-ns slab-cut gr-scope-cut ?stop
  md-open-marks slab-2pop md-univ-texts slab-cut md-open-texts slab-cut
  md-var-marks slab-2pop md md-scope-why ! md-var-texts slab-cut
  md-simp-marks slab-pop md-simp-texts slab-cut ;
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
: md-quoted? ( c-addr u -- flag ) s" «" search nip nip ; \ the text is not the name
: md-unresolved? ( c-addr u -- c-addr u flag )
  2dup md-quoted? if true exit then md-ns slab-count if 2dup true md-scoped? exit then
  md md-opened @ if 2dup false md-scoped? else false then ;
: md-stop ( stx why -- ) swap tok-pos md-refuse drop ;
0 constant md-plain   1 constant md-only   \ the kinds of the opens kept
: md-keep ( x1 x2 -- ) md-open-texts slab-2push ?stop ;
: md-keep-name ( stx -- ) md-name md-keep ;
\ xt ( i*x a-addr -- i*x ) on each open kept, oldest first: a-addr its
\ pair (kind m), its m texts after (the outer loop, run once, keeps xt
\ as its index, as lib/outcome.fs's ok-each); xt must keep no open.
: parse-opens-each ( i*x xt -- i*x )
  dup 1+ swap ?do md-open-texts slab-data 2* cells bounds
    ?do i j execute i 2@ nip 1+ 2* cells +loop loop ;

\ ---- The namespaces an open names. With the caller's word for what is
\ a namespace (parse-each-in): Lean's resolveNamespace (ResolveName.lean:
\ 252-255), the scope's one (core/resolve-name.fs's rn-namespace), then
\ O.X for each plain open O kept that does not hide X; the current
\ namespace and those around it are namespaces too (Lean's namespace
\ command registers them). Without it: X as written, unless the data
\ cannot tell (md-unresolved?). Each copied into md-names, which never
\ grows past md-names-most (its addresses stay: the opens and the simp
\ changes, md-added+ and md-erased+, keep them; Init's most, Grind/AC.lean, about 1200),
\ and listed in md-found. None (Lean's "unknown namespace"), or several
\ where Lean takes one (hiding, renaming: "ambiguous namespace"), and
\ the open command fails: it keeps no open (md-open), the scoped syntax
\ it made active stays, as Lean's.
: md-names-ready ( -- ) md-names-most md-names slab-reserve ?stop ;
: md-room ( -- u ) md-names slab-capacity md-names slab-count - ;
: md-fits? ( u -- flag ) md-room u> 0= dup 0= if outcome-full ps-stop! then ;
: md-kept ( u -- c-addr u ) md-names slab-top swap dup md-names slab-commit ;
: md-copy ( c-addr u -- c-addr' u' ) \ kept in md-names; 0 0 when it is full
  dup md-fits? if tuck md-names slab-top swap move md-kept else 2drop 0 0 then ;
: md-sought@ ( -- c-addr u ) md md-sought 2@ ;
: md-sought-to ( addr -- ) md-sought@ drop swap md-sought@ nip move ;
: md-dotted-u ( o-u -- u ) md-sought@ nip + 1+ ;
: md-dot-at ( o-u -- addr ) md-names slab-top + [char] . over c! 1+ ;
: md-dotted-at ( o-addr o-u -- c-addr u ) \ O.X written at md-names' top
  tuck md-names slab-top swap move dup md-dot-at md-sought-to md-dotted-u
  md-names slab-top swap ;
: md-dotted ( o-addr o-u -- c-addr u ) \ O.X at the top, not kept; 0 0: full
  dup md-dotted-u md-fits? if md-dotted-at else 2drop 0 0 then ;
: md-found+ ( c-addr u -- ) md-found slab-2push ?stop ;
: md-found-at ( i -- c-addr u ) md-found slab-at 2@ ;
: md-founds ( -- a-addr n ) md-found slab-data ; \ the namespaces found, for pairs-each
: md-part-end? ( u -- flag ) \ md-ns's text from u on: empty, or a "." first
  md-ns slab-data drop over + swap md-ns slab-count swap - rn-part-end? ;
: md-around? ( c-addr u -- flag ) \ the current namespace or one around it
  dup md-ns slab-count > if 2drop false exit then
  tuck md-ns slab-data drop over compare if drop false else md-part-end? then ;
: md-space? ( c-addr u -- flag )
  dup 0= if nip exit then
  2dup md-around? if 2drop true else md md-spaces-xt @ execute then ;
: md-plain? ( a-addr -- flag ) 2@ drop md-plain = ;
: md-hidden ( a-addr -- addr n ) dup 4 cells + swap 2@ nip 1- ; \ the names it hides
: md-hides? ( a-addr -- flag ) md-sought@ rot md-hidden text-among? ;
: md-opened-in ( texts -- ) \ O.X, when a namespace
  2@ md-dotted 2dup md-space? if nip md-kept md-found+ else 2drop then ;
: md-plain-hit ( a-addr -- ) \ a plain open O: O.X, unless it hides X
  dup md-plain? 0= if drop exit then dup md-hides? if drop exit then
  2 cells + md-opened-in ;
: md-resolve ( x-addr x-u -- n )
  2dup md md-sought 2! md-ns slab-data ['] md-space? rn-namespace
  if md-copy md-found+ then ['] md-plain-hit parse-opens-each md-found slab-count ;
: md-written ( ident -- n ) \ X as written, unless the data cannot tell which Lean finds
  dup md-name md-unresolved? if 2drop c" an open the syntax data cannot resolve" md-stop 0
  exit then md-found+ drop 1 ;
: md-spaces-of ( ident -- n ) \ the namespaces the open's X names, in md-found
  0 md-found slab-cut md md-spaces-xt @
  if dup md-name md-quoted? 0= if md-name md-resolve exit then then md-written ;
: md-fail ( -- ) true md md-open-failed ! ;
\ The first reason in scope stays, but one for every theorem replaces
\ parse-simp-why (a local simp attribute, below), which stops fewer.
: parse-simp-why ( -- why )
  c" a simp attribute set for the scope alone (attribute [local simp] ..)" ;
: md-scope-stop ( why -- )
  md md-scope-why @ dup 0= swap parse-simp-why = or if md md-scope-why ! else drop then ;
: md-unique? ( ident -- flag ) \ one namespace (md-found's first); else the open fails
  md-spaces-of 1 = dup 0= if md-fail then ;
: md-plain-open ( c-addr u -- ) md-plain 1 md-keep 2dup md-keep md-activate ;
: md-open-ns ( ident -- ) \ open X: each namespace it names
  md-spaces-of if md-founds ['] md-plain-open pairs-each true md md-opened !
  else md-fail then ;

: md-args-each ( stx xt -- ) \ xt ( stx' -- ) on each argument of stx
  over stx-args# 0 ?do over i stx-arg over execute loop 2drop ;
: md-idents ( stx -- ) ['] md-open-ns md-args-each ; \ each an identifier (many1 ident)
\ open X (a b) and open X renaming a -> b: per name, X (in md-x), a, b.
: md-only-name ( from to -- )
  md-only 3 md-keep md md-x 2@ md-keep swap md-keep-name md-keep-name ;
: md-only-one ( ident -- ) dup md-only-name ;
: md-renamed ( item -- ) \ an openRenamingItem; the commas between them skipped
  dup stx-kind stx-atom = if drop exit then dup 0 stx-arg swap 2 stx-arg md-only-name ;
: md-explicit-in ( decl xt c-addr u -- decl xt ) \ the names, in namespace c-addr u
  md md-x 2! 2dup swap 2 stx-arg swap md-args-each ;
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
\ open scoped X: the scoped syntax of each namespace X names, no open
\ kept (Lean's elabOpenDecl adds no OpenDecl for it).
: md-scoped-one ( ident -- )
  md-spaces-of if md-founds ['] md-activate pairs-each else md-fail then ;
: md-open-scoped ( decl -- ) 1 stx-arg ['] md-scoped-one md-args-each ;
\ open X hiding a b: the one namespace X names (resolved before it is
\ kept), then the names it hides.
: md-hides ( decl -- n ) 2 stx-arg stx-args# ;
: md-hiding-kept ( decl -- decl )
  md-plain over md-hides 1+ md-keep 0 md-found-at 2dup md-keep md-activate
  true md md-opened ! ;
: md-open-hiding ( decl -- )
  dup 0 stx-arg md-unique? if md-hiding-kept 2 stx-arg ['] md-keep-name md-args-each
  else drop then ;
: md-open-only ( decl -- ) \ the names in each namespace X names
  ['] md-only-one over 0 stx-arg md-spaces-of 0= if md-fail then
  md-found slab-count 0 ?do i md-found-at md-explicit-in loop 2drop ;
: md-open-renaming ( decl -- ) \ in the one namespace X names
  ['] md-renamed over 0 stx-arg md-unique? if 0 md-found-at md-explicit-in then 2drop ;
create md-opens
  ' sk-open-simple , ' md-open-simple , ' sk-open-scoped , ' md-open-scoped ,
  ' sk-open-hiding , ' md-open-hiding , ' sk-open-only , ' md-open-only ,
  ' sk-open-renaming , ' md-open-renaming , 0 ,
\ A failed open (Lean's error: the file does not compile) keeps none of
\ its texts, and the theorems in scope after it stop.
: md-open-cut ( -- )
  md md-open-failed @ 0= if exit then md md-open-from @ md-open-texts slab-cut
  c" an open Lean refuses (no namespace, or several where it takes one)" md-scope-stop ;
: md-open ( cmd -- ) \ an open that fails keeps none
  md-open-texts slab-count md md-open-from ! false md md-open-failed !
  1 stx-arg md-opens md-dispatch md-open-cut ;
\ `universe u v`: its names, in scope until the scope's `end` (Lean's
\ scope levelNames, which sortDeclLevelParams puts first).
: md-univ+ ( ident -- ) md-name md-univ-texts slab-2push ?stop ;
: md-universe ( cmd -- ) 1 stx-arg ['] md-univ+ md-args-each ;
: md-kind-of ( c-addr u -- kind ) gr-name 0= if -2 then ; \ -2: the grammar has none
: md-universe-kind ( -- kind ) s" Lean.Parser.Command.universe" md-kind-of ;
: md-kind? ( stx c-addr u -- flag ) \ stx is a node of the kind so named
  gr-name if swap stx-kind = else drop false then ;
: md-among? ( stx table -- flag ) ['] md-kind? swap texts-find 0<> ;
\ Whether xt's walk of stx answered unsupported, its sign of a hit (the
\ walk's full stops the parse).
: md-found? ( stx xt -- flag )
  md-walk dup outcome-unsupported = if drop true else ?stop false then ;
\ `variable {α β : Type u} (n : Nat) [C α]`: the names of its binders
\ but an instance binder's, in scope until the scope's `end`.
texts-begin texts+ Lean.Parser.Term.explicitBinder Lean.Parser.Term.implicitBinder
texts+ Lean.Parser.Term.strictImplicitBinder
texts-end constant md-var-binders
: md-var+ ( stx -- ) \ an identifier (a hole binds none)
  dup stx-kind stx-ident = if md-name md-var-texts slab-2push ?stop else drop then ;
\ An instance binder, which Lean includes in a theorem that its own do.
: md-var-inst ( -- ) s" [" md-var-texts slab-2push ?stop ;
: md-var-group ( binder -- )
  dup md-var-binders md-among? if 1 stx-arg ['] md-var+ md-args-each exit then
  s" Lean.Parser.Term.instBinder" md-kind? if md-var-inst then ;
: md-variable ( cmd -- ) 1 stx-arg ['] md-var-group md-args-each ;
: md-variable-kind ( -- kind ) s" Lean.Parser.Command.variable" md-kind-of ;
\ An attribute set for the scope alone: an `attribute` command's or a
\ declaration's modifiers' attribute of attrKind local or scoped, or an
\ erased one (eraseAttr), and an instance's own attrKind (`local
\ instance`). Lean's simp set (simpExtension) is read only by
\ mkSimpContext's tactics (simp, simp_all, dsimp, simpa; Elab/Tactic/
\ Simp.lean:555) and by MVarId.acyclic, which Cases.unifyEqs? calls
\ (Meta/Tactic/Cases.lean:236: cases, induction, rcases, contradiction,
\ split, match), and a grind attribute only by grind: such an attribute
\ stops only a step convert/forms.fs's reads: rows name (parse-simp-why);
\ any other, an instance or a transparency above all, every theorem in
\ its scope.
texts-begin texts+ Lean.Parser.Attr.simp Lean.Parser.Attr.grind
texts-end constant md-set-attrs   \ the attributes only those steps read
: md-erase? ( stx -- flag ) s" Lean.Parser.Command.eraseAttr" md-kind? ;
: md-kind-local? ( kind -- flag ) stx-head 0< 0= ; \ an attrKind: local or scoped
: md-scoped-attr? ( stx -- flag ) \ an attribute instance set for the scope, an erasure
  dup md-erase? if drop true exit then
  dup s" Lean.Parser.Term.attrInstance" md-kind? if 0 stx-arg md-kind-local? exit then
  drop false ;
: md-of-set? ( attr -- flag ) \ of the simp set (an erased simp) or of grind's
  dup md-erase? if 1 stx-arg md-name s" simp" compare 0= exit then
  1 stx-arg md-set-attrs md-among? ;
\ An attribute node's class: 0 none set for the scope, 1 of the simp set
\ (or grind's), 2 another.
: md-attr-class ( stx -- 0|1|2 )
  dup md-scoped-attr? if md-of-set? 2 + else drop 0 then ;
: md-set-node ( stx depth -- outcome ) drop md-attr-class 1 = unsupported-if ;
: md-other-node ( stx depth -- outcome ) drop md-attr-class 2 = unsupported-if ;
: md-local-why ( -- why )
  c" an attribute set for the scope alone (attribute [local ..])" ;
: md-local+ ( stx -- )
  dup ['] md-other-node md-found? if drop md-local-why md-scope-stop exit then
  ['] md-set-node md-found? if parse-simp-why md-scope-stop then ;
: md-attribute-kind ( -- kind ) s" Lean.Parser.Command.attribute" md-kind-of ;
\ `attribute [local simp] a b` and `attribute [-simp] a`, one attribute
\ each, a plain simp (no ↓ or ↑, no ←, no priority): each name kept in
\ md-simp-texts for the scope with whether it erases (parse-simp-each),
\ which convert/forms.fs's simp words take as arguments. Lean fixes the
\ constant when the attribute runs: names-xt (parse-each-with) resolves
\ the name here, in this namespace with these opens, to the text kept
\ (none: as written); a name it cannot resolve, and any other simp
\ change, stops the steps that read the set.
: md-empty? ( stx -- flag ) stx-args# 0= ;
: md-bare-simp? ( attr -- flag )
  dup s" Lean.Parser.Attr.simp" md-kind? 0= if drop false exit then
  dup 1 stx-arg md-empty? over 2 stx-arg md-empty? and swap 3 stx-arg md-empty? and ;
: md-local-kind? ( attrKind -- flag ) \ local, not scoped
  0 stx-arg dup md-empty? if drop false exit then
  0 stx-arg s" Lean.Parser.Term.local" md-kind? ;
: md-local-simp? ( inst -- flag )
  dup s" Lean.Parser.Term.attrInstance" md-kind? 0= if drop false exit then
  dup 0 stx-arg md-local-kind? if 1 stx-arg md-bare-simp? else drop false then ;
: md-erase-simp? ( inst -- flag )
  dup md-erase? if 1 stx-arg md-name s" simp" compare 0= else drop false then ;
: md-resolved ( c-addr u -- c-addr' u' true | false ) \ by names-xt, or as written
  md md-names-xt @ ?dup if execute else true then ;
: md-simp-kept ( ident -- c-addr u true | false ) \ resolved, copied into md-names
  md-name md-resolved if md-copy dup 0<> else false then ;
: md-simp-entry ( c-addr u erased? -- )
  md-simp-texts slab-claim-one ?stop tuck md-simp-erased ! md-simp-name 2! ;
: md-simp-lost ( -- ) parse-simp-why md-scope-stop ; \ a name not resolved
: md-added+ ( ident -- ) md-simp-kept if false md-simp-entry else md-simp-lost then ;
: md-erased+ ( ident -- ) md-simp-kept if true md-simp-entry else md-simp-lost then ;
: md-simp-xt ( cmd -- xt | 0 ) \ the keeper of a plain simp change's names
  2 stx-arg dup stx-args# 1 <> if drop 0 exit then 0 stx-arg
  dup md-erase-simp? if drop ['] md-erased+ exit then
  md-local-simp? if ['] md-added+ else 0 then ;
: md-attribute ( cmd -- )
  dup md-simp-xt ?dup if swap 4 stx-arg swap md-args-each else md-local+ then ;
: md-instance? ( stx -- flag ) s" Lean.Parser.Command.instance" md-kind? ;
: md-declaration ( cmd -- ) \ its modifiers, an instance's attrKind
  dup 0 stx-arg md-local+ 1 stx-arg dup md-instance? 0= if drop exit then
  0 stx-arg md-kind-local? if md-local-why md-scope-stop then ;
create md-scopers  ' sk-open , ' md-open , ' sk-namespace , ' md-namespace ,
  ' sk-section , ' md-section , ' sk-end , ' md-end ,
  ' md-universe-kind , ' md-universe , ' md-variable-kind , ' md-variable ,
  ' md-attribute-kind , ' md-attribute , ' sk-declaration , ' md-declaration , 0 ,
\ Lean's withOpenDeclFnCore (Parser/Extension.lean:605-629), for the
\ parser (parse.fs's parse-open-in, given a simple or scoped open decl:
\ hiding, only and renaming activate nothing): after `open X in` the rest
\ of the node (Command.in, Term.open, Tactic.open) is parsed with the
\ scoped syntax of each namespace X names active, as an `open` command
\ makes it, a simple open's also opened for the X after it
\ (withNamespaces). Then the scopes, the opens and the names kept are as
\ before (parse-open-out), in md-in-marks.
: md-in-decl ( decl -- )
  dup stx-kind sk-open-simple = if md-open-simple else md-open-scoped then ;
:noname ( decl -- )
  md-open-scope md md-opened @ md-names slab-count md-in-marks slab-2push ?stop
  md-in-decl ;
is parse-open-in
:noname ( -- ) md-in-marks slab-2pop md-names slab-cut md md-opened ! md-close-scope ;
is parse-open-out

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
  dup declares? if c" the file declares syntax" md-stop exit then
  dup theorem? md md-all @ or if md md-each @ execute else drop then ;
: md-covered ( ident -- outcome )
  dup md-name gr-module? if drop outcome-ok exit then
  c" an import the syntax data does not cover" swap tok-pos md-refuse ;
: md-import ( stx depth -- outcome )
  drop dup stx-kind stx-ident = if md-covered else drop outcome-ok then ;
: md-imports ( -- ) err? 0= if back ['] md-import md-walk ?stop then ;
\ The header's own tokens (`prelude`, `module`, `all`) are the data's
\ scope Lean.Parser.Module.header, active for the header alone (Lean's
\ parseHeader adds them to a token table of its own).
: md-header ( -- )
  0 md md-msgs ! ps-command ?stop gr-scope-mark sk-header gr-scope-open ?stop
  ws err? 0= if sk-header run-parser then gr-scope-cut ?stop md-imports
  err? dup md md-recovering ! ps ps-stop @ 0= and if md-message md-error-line then ;
: md-opens-reset ( -- ) \ no open, no namespace found, opens as written
  0 md-open-texts slab-cut 0 md-open-marks slab-cut 0 md-found slab-cut
  0 md-names slab-cut md-names-ready 0 md md-spaces-xt ! 0 md md-names-xt ! ;
: md-scopes-reset ( -- ) \ no scope, namespace, universe, variable or reason
  0 md-scopes slab-cut 0 md-ns slab-cut 0 md-univ-texts slab-cut
  0 md-var-texts slab-cut 0 md-var-marks slab-cut 0 md md-scope-why !
  0 md-in-marks slab-cut 0 md-simp-texts slab-cut 0 md-simp-marks slab-cut ;
: md-reset ( all? -- )
  md md-all ! 0 md md-errors ! false md md-recovering ! 0 md md-why ! false md md-opened !
  md-scopes-reset md-opens-reset 0 gr-scope-cut ?stop ['] md-command md md-each !
  0 0 md-jw jw-init drop true md-jw jw-lean ! ;
: md-outcome ( -- outcome )
  md md-msgs @ if md-error-line then ps ps-stop @ ?dup if md-stopped exit then
  md md-errors @ if outcome-invalid else outcome-ok then ;
: md-run ( c-addr u -- outcome )
  crlf>lf ps-open dup ok? 0= if exit then drop md-header
  begin md-next while dup md-show md-scopers md-dispatch repeat md-outcome ;
: parse-text ( c-addr u all? -- outcome ) md-reset md-run ;
: parse-each-with ( c-addr u xt spaces-xt names-xt -- outcome )
  true md-reset md md-names-xt ! md md-spaces-xt ! md md-each ! md-run ;
: parse-each-in ( c-addr u xt spaces-xt -- outcome ) 0 parse-each-with ;
: parse-each ( c-addr u xt -- outcome ) 0 parse-each-in ;
: parse-namespace ( -- c-addr u ) md-ns slab-data ;
: parse-opens ( -- addr n ) md-open-texts slab-data ;
: parse-universes ( -- addr n ) md-univ-texts slab-data ;
: parse-variables ( -- addr n ) md-var-texts slab-data ;
: parse-scope-why ( -- why | 0 ) md md-scope-why @ ;
: md-simp-at ( i -- a-addr ) md-simp-texts slab-at ;
: parse-simp-count ( -- n ) md-simp-texts slab-count ;
\ xt ( i*x c-addr u erased? -- i*x ) on each simp change in scope, oldest
\ first (the outer loop, run once, keeps xt as its index).
: parse-simp-each ( i*x xt -- i*x )
  dup 1+ swap ?do parse-simp-count 0 ?do
    i md-simp-at md-simp-name 2@ i md-simp-at md-simp-erased @ j execute loop loop ;
: parse-errors ( -- n ) md md-errors @ ;
: parse-stop ( -- outcome ) ps ps-stop @ ;

base !   \ the BASE this file was loaded with
