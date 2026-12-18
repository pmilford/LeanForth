\ The parser of the Lean-source parser (converter slice 1a): the runners
\ of Lean's parser combinators that the syntax data names
\ (Lean/Parser/Basic.lean and Extension.lean), the Pratt loop of a
\ category (prattParser, leadingParser, trailingLoop) and its longest
\ match. A parser is a compiled tree of syntax/grammar.fs; run ( ip -- )
\ runs the node at ip, its runner reading its arguments from the cells
\ after it. Each runner does what Lean's function does to the state, in
\ the same order, so that the tree it leaves is Lean's. Untrusted;
\ LeanForth-specific.
\
\ run-parser ( id -- ) runs a named parser; category ( id -- ) Lean's
\ categoryParser at the current precedence. Not supported (the parse
\ stops with outcome-unsupported): antiquotations, interpolated strings,
\ parserOfStack, an unknown checkStackTop test.
\ Recursion: run calls itself through the runners, as Lean's parser
\ functions do: the depth grows with the text's nesting, at most
\ parse-depth-most categories deep, whose stacks context-need asks of
\ every context (lib/context.fs); deeper text stops the parse, exhausted.
\ State: syntax/state.fs. Loads in decimal whatever BASE is, then
\ restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/slab.fs
require ../lib/bits.fs
require ../lib/bytes.fs
require ../lib/text-run.fs
require ./stx.fs
require ./grammar.fs
require ./state.fs
require ./lexer.fs

: p-arg ( ip n -- x ) + gr-code@ ;
\ After a stop every parser fails at once, with no input read, so that
\ every loop ends; its place a missing node.
: run ( ip -- ) ps ps-stop @ if drop c" parse stopped" raise exit then dup gr-code@ execute ;
: unsupported ( -- ) outcome-unsupported ps-stop! missing ;
: run-parser ( id -- ) gr-root dup 0< if drop unsupported else run then ;
\ Lean's adaptCacheableContextFn: x in the context field at addr while
\ the parser at ip runs.
: ps-with ( x addr ip -- ) >r dup @ >r tuck ! r> swap r> -rot 2>r run 2r> ! ;

\ ---- Sequences and choices.
: p-andthen ( ip -- ) dup 1 p-arg run err? if drop else 2 p-arg run then ;
: p-orelse ( ip -- )
  size pos@ 2>r dup 1 p-arg run err? pos@ r@ = and if 2r> ps-restore 2 p-arg run else 2r> 2drop drop then ;
: p-atomic ( ip -- ) pos@ >r 1 p-arg run err? if r@ pos! then r> drop ;
: p-optional ( ip -- )
  size pos@ 2>r 1 p-arg run err? pos@ r@ = and if 2r@ ps-restore then 2r> drop sk-null swap node ;
: p-lookahead ( ip -- ) size pos@ 2>r 1 p-arg run err? if 2r> 2drop else 2r> ps-restore then ;
: p-not-followed ( ip -- ) size pos@ 2>r 1 p-arg run err? 2r> ps-restore 0= if c" unexpected" raise then ;
: wrap-many ( sz -- ) dup 1+ size < if sk-null swap node-of else drop then ;
: many-step ( p -- p more? )
  size pos@ 2>r dup run 2r> err? if dup pos@ = if ps-restore else 2drop then false exit then
  pos@ = if drop c" invalid 'many' parser combinator application" raise false exit then
  wrap-many true ;
: many-aux ( p -- ) begin many-step 0= until drop ;
: many1 ( p -- ) size >r dup run err? if drop else many-aux then sk-null r> node ;
: p-many ( ip -- ) 1 p-arg size >r many-aux sk-null r> node ;
: p-many1 ( ip -- ) 1 p-arg many1 ;
: p-many1-unbox ( ip -- )
  1 p-arg many1 err? if exit then back dup stx-args# 1 = if 0 stx-arg pop push else drop then ;
: sep-p-fail ( opt sz pos -- ) dup pos@ < if 2drop drop exit then rot if ps-restore else 2drop missing then ;
: sep-sep ( ip -- done? ) size pos@ 2>r 2 p-arg run 2r> err? if ps-restore true else drop wrap-many false then ;
: sep-step ( ip opt -- ip done? )
  >r size pos@ 2>r dup 1 p-arg run 2r> r> err? if -rot sep-p-fail true exit then
  2drop wrap-many dup sep-sep ;
: sep-by ( ip opt -- ) size >r begin sep-step 0= while dup 3 p-arg repeat drop sk-null r> node ;
: p-sep-by ( ip -- ) true sep-by ;
: p-sep-by1 ( ip -- ) false sep-by ;

\ ---- Nodes and precedence.
: prec-error ( -- )
  c" unexpected token at this precedence level; consider parenthesizing the term" raise ;
: check-prec ( prec -- ) ps ps-prec @ < if prec-error then ;
: check-lhs ( prec -- ) ps ps-lhs @ > if prec-error then ;
: set-lhs ( prec -- ) err? if drop else ps ps-lhs ! then ;
: p-checkprec ( ip -- ) 1 p-arg check-prec ;
: p-node ( ip -- ) size >r dup 2 p-arg run 1 p-arg r> node ;
: p-leading ( ip -- )
  dup 2 p-arg check-prec err? if drop exit then
  size >r dup 3 p-arg run dup 1 p-arg r> node 2 p-arg set-lhs ;
: p-trailing ( ip -- )
  dup 2 p-arg check-prec err? if drop exit then dup 3 p-arg check-lhs err? if drop exit then
  size >r dup 4 p-arg run dup 1 p-arg r> 1- node-of 2 p-arg set-lhs ;
: p-push-none ( ip -- ) drop sk-null size node-of ;
: p-skip ( ip -- ) drop ;
: p-expected ( ip -- ) 2 p-arg run ;
: p-ref ( ip -- ) 1 p-arg run-parser ;
: p-unsupported ( ip -- ) drop unsupported ;

\ ---- Tokens.
\ A symbol's text as Lean's symbol takes it, String.trim: no whitespace
\ (lexer.fs's, newlines too: ctor's "\n| ", seq1's ";\n") at either end.
: sym-black? ( char -- flag ) lx-white? 0= ;
: sym-text ( id -- c-addr u )
  gr-text 2dup ['] sym-black? text-scan /string
  begin dup while 2dup + 1- c@ lx-white? while 1- repeat then ;
: atom-is? ( stx c-addr u -- flag )
  rot dup stx-kind stx-atom = if stx-range ps-text compare 0= else drop 2drop false then ;
: sym-check ( pos flag -- ) if drop else c" unexpected token" swap unexpected-token then ;
: p-symbol ( ip -- ) pos@ token err? if 2drop exit then back rot 1 p-arg sym-text atom-is? sym-check ;
: p-unicode ( ip -- )
  pos@ token err? if 2drop exit then
  back 2 pick 1 p-arg sym-text atom-is? back 3 pick 2 p-arg sym-text atom-is? or rot drop sym-check ;
: token-text? ( stx c-addr u -- flag )
  2>r dup stx-token? if stx-range ps-text 2r> compare 0= else drop 2r> 2drop false then ;
: as-atom ( -- )
  back dup stx-kind stx-ident = if dup stx-range rot stx-trail stx-atom stx-token pop push? else drop then ;
: p-non-reserved ( ip -- )
  token err? if drop exit then back swap 1 p-arg sym-text token-text?
  if as-atom else c" unexpected token" 0 unexpected-token then ;
: p-ident ( ip -- )
  drop size pos@ stx-ident c" identifier" expect-token err? if 2drop exit then
  back stx-range ps-text gr-name if forbidden? else false then
  if swap c" forbidden token" -rot error-at else 2drop then ;
: p-raw-ident ( ip -- ) drop pos@ 0 0 lx-ident ;
: p-num ( ip -- ) drop sk-num c" numeral" expect-token ;
: p-str ( ip -- ) drop sk-str c" string literal" expect-token ;
: p-char ( ip -- ) drop sk-char c" character literal" expect-token ;
: p-name ( ip -- ) drop sk-name c" Name literal" expect-token ;
: p-scientific ( ip -- ) drop sk-scientific c" scientific number" expect-token ;
: p-field ( ip -- )
  drop pos@ cur dup dec? swap [char] 0 <> and
  if ['] dec? lx-while sk-field lx-lit else c" field index" swap size error-at then ;
: p-hexnum ( ip -- ) drop pos@ ['] hex? true lx-digits sk-hexnum lx-lit ;
: p-comment-body ( ip -- ) drop pos@ true lx-block err? if drop exit then pos@ stx-atom lx-tok ;
: p-raw-ch ( ip -- )
  pos@ ps-end? if drop eoi-error exit then
  dup 1 p-arg gr-text lean-char drop cur <> if drop c" unexpected character" raise exit then
  pos@ adv swap 2 p-arg if pos@ stx-atom lx-tok else pos@ dup stx-atom stx-token push? then ;

\ ---- Checks of the position, the whitespace and the stack.
: stx-none? ( stx -- flag )
  dup stx-kind stx-missing = if drop true exit then dup stx-kind sk-null = swap stx-args# 0= and ;
: non-none ( -- stx )
  size begin dup ps ps-floor @ > while
    1- dup ps-stack slab-at @ dup stx-none? 0= if nip exit then drop
  repeat drop 0 ;
: tail-gap ( stx -- n ) stx-tail dup 0< if exit then dup stx-trail swap stx-range nip - ;
: p-ws-before ( ip -- ) drop non-none tail-gap 0> 0= if c" space before" raise then ;
: p-no-ws-before ( ip -- ) drop non-none tail-gap 0<> if c" no space before" raise then ;
: tail-break? ( stx -- flag )
  stx-tail dup 0< if drop false exit then dup stx-range nip swap stx-trail ps-text 10 byte-scan nip 0<> ;
: p-linebreak ( ip -- ) drop back tail-break? 0= if c" line break" raise then ;
: pos-check ( ip xt -- )
  nip ps ps-saved @ 0< if drop exit then
  >r pos@ ps-line-col ps ps-saved @ ps-line-col r> execute 0= if c" position" raise then ;
: col>= ( l c l' c' -- flag ) >r drop nip r> >= ;
: col> ( l c l' c' -- flag ) >r drop nip r> > ;
: col= ( l c l' c' -- flag ) >r drop nip r> = ;
: line= ( l c l' c' -- flag ) drop nip = ;
: p-col-ge ( ip -- ) ['] col>= pos-check ;
: p-col-gt ( ip -- ) ['] col> pos-check ;
: p-col-eq ( ip -- ) ['] col= pos-check ;
: p-line-eq ( ip -- ) ['] line= pos-check ;
: p-error-saved ( ip -- )
  ps ps-saved @ dup 0< if 2drop exit then swap 2 p-arg if ps-next then pos! c" unexpected" raise ;
: ident-or? ( stx -- flag )
  dup stx-kind stx-ident = over stx-kind sk-dot-ident = or swap stx-kind sk-proj = or ;
: p-stack-top ( ip -- )
  1 p-arg dup sk-is-ident = if drop back stx-kind stx-ident = else
    sk-is-ident-or = 0= if unsupported exit then back ident-or? then
  0= if c" expected preceding identifier" raise then ;

\ ---- Positions and forbidden tokens of the context.
: p-with-pos ( ip -- ) pos@ ps ps-saved rot 1 p-arg ps-with ;
: p-without-pos ( ip -- ) -1 ps ps-saved rot 1 p-arg ps-with ;
: p-pos-after-break ( ip -- ) back tail-break? if p-with-pos else 1 p-arg run then ;
: p-without-forbidden ( ip -- ) -1 ps ps-forbid rot 1 p-arg ps-with ;
: p-with-forbidden ( ip -- ) forbid-mark >r dup 1 p-arg forbid 2 p-arg run r> forbid-back ;
: forbid-all ( sip -- ) dup gr-code@ 0 ?do dup i 1+ + gr-code@ forbid loop drop ;
: p-with-forbiddens ( ip -- ) forbid-mark >r dup 1 p-arg forbid-all 2 p-arg run r> forbid-back ;
: p-hygiene-push ( pos trail -- )
  size >r >r dup r> stx-ident stx-token push? sk-hygiene r> node-of ;
: p-hygiene-prev ( -- )
  back dup stx-tail dup stx-range nip swap stx-trail >r >r r@ stx-retail pop push?
  r> r> p-hygiene-push ;
: p-hygiene ( ip -- )
  drop size ps ps-floor @ > if back stx-tail 0< 0= if p-hygiene-prev exit then then
  pos@ dup p-hygiene-push ;

\ ---- The longest match (Lean's longestMatchFn) over the candidates
\ from base to the top of ps-cands, its state in a frame of ps-frames.
1 cells context-slab: ps-cands
begin-structure /lm
  field: lm-left   field: lm-size   field: lm-lhs   field: lm-pos   field: lm-prio
  field: lm-perr   field: lm-pmsg   field: lm-ptk   field: lm-pstop   field: lm-psize
  field: lm-plhs
end-structure
/lm context-slab: ps-frames
: lm ( f -- addr ) ps-frames slab-at ;
: lm-cand@ ( i -- e ) ps-cands slab-at @ ;
: run-lm ( left lhs id -- )
  >r over 0< if drop 1024 then ps ps-lhs ! size swap dup 0< if drop else push then
  r> run-parser dup 1+ size = if drop exit then
  err? if shrink missing else drop c" longestMatch parsers must generate exactly one Syntax node" raise then ;
: lm-run ( f id -- ) >r dup lm lm-left @ swap lm lm-lhs @ r> run-lm ;
: lm-save-error ( addr -- ) err? over lm-perr ! ps ps-msg @ over lm-pmsg ! ps ps-tk @ swap lm-ptk ! ;
: lm-save ( f -- )
  lm dup lm-save-error pos@ over lm-pstop ! size over lm-psize ! ps ps-lhs @ swap lm-plhs ! ;
: lm-order ( f prio -- n ) \ the previous score against the new one: -1, 0 or 1
  over lm lm-pstop @ pos@ u-order ?dup if nip nip exit then
  over lm lm-perr @ err? swap u-order ?dup if nip nip exit then
  swap lm lm-prio @ swap u-order ;
: keep-new ( f -- ) back swap lm lm-size @ shrink push ;
: keep-prev ( f -- )
  lm dup lm-psize @ shrink dup lm-pstop @ pos! dup lm-plhs @ ps ps-lhs !
  dup lm-perr @ ps ps-err ! dup lm-pmsg @ ps ps-msg ! lm-ptk @ ps ps-tk ! ;
: keep-both ( f -- )
  lm dup lm-perr @ if lm-psize @ shrink else lm-plhs @ ps ps-lhs @ min ps ps-lhs ! then ;
: lm-decide ( f prio -- )
  2dup lm-order dup 0< if drop over lm lm-prio ! keep-new exit then
  0> if drop keep-prev exit then over lm lm-prio ! keep-both ;
: lm-step ( f e -- )
  over lm-save size 2 pick lm lm-pos @ ps-restore
  dup ge-prio@ >r ge-id@ over swap lm-run r> lm-decide ;
: lm-fill ( left addr -- )
  tuck lm-left ! size over lm-size ! ps ps-lhs @ over lm-lhs ! pos@ swap lm-pos ! ;
: lm-new ( left -- f true | false )
  ps-frames slab-claim-one dup ok? 0= if ps-stop! 2drop missing false exit then
  drop lm-fill ps-frames slab-count 1- true ;
: lm-first ( base f -- base f )
  over lm-cand@ 2dup ge-prio@ swap lm lm-prio ! ge-id@ over swap lm-run ;
: lm-rest ( base f -- f ) ps-cands slab-count rot 1+ ?do dup i lm-cand@ lm-step loop ;
: lm-end ( f -- )
  dup lm lm-size @ dup 1+ size < if sk-choice swap node-of else drop then ps-frames slab-cut ;
: longest-one ( left base -- ) lm-cand@ ge-id@ ps ps-lhs @ swap run-lm ;
: longest-many ( left base -- ) swap lm-new if lm-first lm-rest lm-end else drop then ;
: longest ( left base -- )
  dup >r ps-cands slab-count over - 1 = if longest-one else longest-many then
  r> ps-cands slab-cut ;

\ ---- The candidates of a table tb for a token (Lean's indexed): a
\ symbol's, a literal's kind's, or an identifier's as the category's
\ behaviour says; then, leading, the category's unindexed parsers.
: cand-ok? ( scope -- flag ) dup 0< if drop true else gr-active? then ;
: cand-keep ( e -- next )
  dup gr-entry cand-ok? nip nip if swap ps-cands slab-push ?stop else nip then ;
: cands-from ( e -- ) begin dup 0< 0= while cand-keep repeat drop ;
: key-cands ( tb key -- ) gr-first cands-from ;
: tok-key ( stx -- id true | false ) stx-range ps-text gr-name ;
: ident-part ( stx -- c-addr u ) \ an identifier's one-part name, or empty text
  stx-range ps-text 2dup s" ." search nip nip if 2drop 0 0 exit then
  dup 2 > if over c@ $c2 = if 2 /string 2 - then then ;
: ident-key ( stx -- id true | false ) ident-part dup if gr-name else 2drop false then ;
: ident-both ( tb b val -- )
  over 1 = over sk-ident = or nip nip if drop exit then sk-ident key-cands ;
: ident-cands ( tb b stx -- )
  over 0= if 2drop sk-ident key-cands exit then ident-key 0= if drop sk-ident key-cands exit then
  2 pick over gr-first dup 0< if 2drop drop sk-ident key-cands exit then
  cands-from ident-both ;
: indexed ( tb b stx -- ) \ an identifier, a literal (a node) or an atom
  dup stx-kind stx-ident = if ident-cands exit then nip
  dup stx-node? if stx-kind key-cands exit then tok-key if key-cands else drop then ;
: leading-cands ( cat stx -- ) >r dup 2* dup gr-unindexed cands-from swap gr-behavior r> indexed ;
: trailing-cands ( cat stx -- ) >r 2* 1+ dup 0 r> indexed gr-unindexed cands-from ;

\ ---- The Pratt loop of a category (Lean's prattParser).
: antiquot? ( -- flag )
  cur [char] $ = 1 after dup id-start? over [char] ( = or swap [char] _ = or and ;
: leading-none ( -- ) token err? if exit then c" unexpected token" 0 unexpected-token ;
: mk-result ( sz -- ) dup 1+ size = if drop else sk-null swap node then ;
: leading ( cat -- )
  antiquot? if drop unsupported exit then
  peek 0= if drop exit then size >r ps-cands slab-count >r leading-cands
  r> dup ps-cands slab-count = if ps-cands slab-cut r> drop leading-none exit then
  -1 swap longest r> mk-result ;
: trailing-fail ( left sz pos -- ) dup pos@ = if swap 1- swap ps-restore push else 2drop drop then ;
: trailing-step ( cat -- cat more? )
  size pos@ 2>r peek 0= if 2r> ps-restore false exit then
  ps-cands slab-count >r over swap trailing-cands r>
  dup ps-cands slab-count = if ps-cands slab-cut 2r> 2drop false exit then
  back dup >r pop swap longest r> 2r> err? if trailing-fail false else 2drop drop true then ;
: pratt ( cat -- ) dup leading err? if drop exit then begin trailing-step 0= until drop ;
: with-floor ( i*x xt floor -- j*x ) ps ps-floor @ >r ps ps-floor ! execute r> ps ps-floor ! ;
\ Lean's withCacheFn: the parser sees a stack of its own, starts at
\ precedence 0 with no error, and its result (one tree, lhsPrec, the
\ position, the error) is kept under its name, the position, the cacheable
\ context (prec, savedPos?, forbiddenTks; quotDepth and suppressInsideQuot
\ are always 0 and false here) and the cache's generation, which
\ withResetCache renews; a second call with the same key takes it.
: key, ( addr x -- addr' ) over ! cell+ ;
: cache-key ( pos name -- key )
  ps ps-key swap key, swap key, ps ps-prec @ key, ps ps-saved @ key, ps ps-forbid @ key,
  ps ps-gen @ key, drop ps ps-key ;
: cell@+ ( addr -- addr' x ) dup cell+ swap @ ;
: cache-hit ( value -- )
  cell@+ push cell@+ ps ps-lhs ! cell@+ pos! cell@+ ps ps-err ! cell@+ ps ps-msg ! @ ps ps-tk ! ;
: cache-keep ( value -- )
  back key, ps ps-lhs @ key, pos@ key, ps ps-err @ key, ps ps-msg @ key, ps ps-tk @ key, drop ;
: cache-put ( pos name -- )
  cache-key ps-memo memo-put dup ok? if drop cache-keep else nip ps-stop! then ;
: cache-run ( x xt -- ) 0 ps ps-lhs ! false ps ps-err ! size with-floor ;
: cached ( x xt name -- )
  pos@ swap 2dup cache-key ps-memo memo-find ?dup if >r 2drop 2drop r> cache-hit exit then
  2>r size >r cache-run size r> 1+ = ps ps-stop @ 0= and 2r> rot if cache-put else 2drop then ;
\ Host stacks: each nested category (a parenthesis, an argument) takes 7
\ data and at most 64 return cells (measured 2026-12-15, Gforth 1.0: 7 and
\ 57 a parenthesis); 192 data and 1024 return cells are kept for the
\ combinators between categories and the command loop. parse-depth-most
\ is how deep categories may nest on this host's stacks (557 under
\ bin/leanforth's -r 1M, 46 on Gforth 1.0's default stacks); deeper text
\ stops the parse, exhausted. Jobs' workers are asked for that much.
7 constant parse-data-cells   64 constant parse-return-cells
: parse-guard ( r d -- n )
  192 - parse-data-cells / swap 1024 - parse-return-cells / min 16 max ;
s" RETURN-STACK-CELLS" env-cells s" STACK-CELLS" env-cells parse-guard constant parse-depth-most
parse-depth-most parse-data-cells * 192 + parse-depth-most parse-return-cells * 1024 + context-need
: nested ( x xt name -- ) 1 ps ps-depth +! cached -1 ps ps-depth +! ;
: too-deep? ( -- flag ) ps ps-depth @ parse-depth-most < 0= ;
: category ( id -- )
  too-deep? if drop outcome-exhausted ps-stop! missing exit then
  dup sk-syntax = if drop sk-stx then dup gr-cat dup 0< if 2drop c" unknown parser category" raise exit then
  ['] pratt rot nested ;
: p-with-cache ( ip -- ) dup 2 p-arg ['] run rot 1 p-arg cached ;
: renewed ( i*x xt -- j*x ) \ xt run with a cache generation of its own
  ps ps-gen @ >r 1 ps ps-gens +! ps ps-gens @ ps ps-gen ! execute r> ps ps-gen ! ;
: run-unfloored ( ip -- ) ['] run 0 with-floor ;
: p-reset-cache ( ip -- ) 1 p-arg ['] run-unfloored renewed ;
\ Lean's withOpen and withOpenDecl (Parser/Extension.lean:605-648): after
\ a simple or scoped open decl, p parsed with its namespaces active, as
\ module.fs's parse-open-in makes them, then all as before
\ (parse-open-out), through withNamespaces' adaptUncacheableContextFn:
\ withResetCacheFn, a cache of its own and the stack floor reset to 0
\ (withStackDrop 0, Types.lean:530-542), as p-reset-cache; after any
\ other (only, hiding, renaming) p as it is (withOpenDeclFnCore, 616-629).
\ The decl: withOpen's, the second part of an open command on the stack;
\ withOpenDecl's, whatever is on the stack (0, none: p as it is). Loaded
\ alone, an open activates nothing.
defer parse-open-in ( decl -- )   ' drop is parse-open-in
defer parse-open-out ( -- )       ' noop is parse-open-out
: open-active? ( decl | 0 -- flag )
  dup if stx-kind sk-open-simple sk-open-scoped one-of2? then ;
: open-run ( ip decl | 0 -- )
  dup open-active? 0= if drop 1 p-arg run exit then
  parse-open-in 1 p-arg ['] run-unfloored renewed parse-open-out ;
: p-with-open ( ip -- )
  back dup if dup stx-kind sk-open = if 1 stx-arg open-run exit then then drop 1 p-arg run ;
: p-with-open-decl ( ip -- ) back open-run ;
: p-category ( ip -- ) ps ps-prec @ >r dup 2 p-arg ps ps-prec ! 1 p-arg category r> ps ps-prec ! ;

\ ---- The runners, by the names the data gives them, with their
\ arguments: p a parser, s a name, n a number, b a flag, S names.
: prim ( xt "name" "spec" -- ) parse-name parse-name dup 1 = if over c@ [char] - = + then gr-primitive ;
' p-andthen prim andthen pp                ' p-orelse prim orelse pp
' p-atomic prim atomic p                   ' p-optional prim optionalNoAntiquot p
' p-lookahead prim lookahead p             ' p-not-followed prim notFollowedBy ps
' p-many prim manyNoAntiquot p             ' p-many1 prim many1NoAntiquot p
' p-many1-unbox prim many1Unbox p          ' p-sep-by prim sepByNoAntiquot ppb
' p-sep-by1 prim sepBy1NoAntiquot ppb      ' p-checkprec prim checkPrec n
' p-node prim node sp                      ' p-leading prim leadingNode snp
' p-trailing prim trailingNode snnp        ' p-push-none prim pushNone -
' p-skip prim skip -                       ' p-expected prim setExpected Sp
' p-ref prim ref s                         ' p-unsupported prim interpolatedStr p
' p-unsupported prim parserOfStack nn      ' p-symbol prim symbolNoAntiquot s
' p-unicode prim unicodeSymbolNoAntiquot ssb  ' p-non-reserved prim nonReservedSymbolNoAntiquot sb
' p-ident prim identNoAntiquot -           ' p-raw-ident prim rawIdentNoAntiquot -
' p-num prim numLitNoAntiquot -            ' p-str prim strLitNoAntiquot -
' p-char prim charLitNoAntiquot -          ' p-name prim nameLitNoAntiquot -
' p-scientific prim scientificLitNoAntiquot -  ' p-field prim fieldIdx -
' p-hexnum prim hexnumNoAntiquot -         ' p-comment-body prim Command.commentBody -
' p-raw-ch prim rawCh sb                   ' p-ws-before prim checkWsBefore s
' p-no-ws-before prim checkNoWsBefore s    ' p-linebreak prim checkLinebreakBefore s
' p-col-ge prim checkColGe s               ' p-col-gt prim checkColGt s
' p-col-eq prim checkColEq s               ' p-line-eq prim checkLineEq s
' p-error-saved prim errorAtSavedPos sb    ' p-stack-top prim checkStackTop ss
' p-with-pos prim withPosition p           ' p-without-pos prim withoutPosition p
' p-pos-after-break prim withPositionAfterLinebreak p
' p-without-forbidden prim withoutForbidden p  ' p-with-forbidden prim withForbidden sp
' p-with-forbiddens prim withForbiddens Sp  ' p-hygiene prim hygieneInfoNoAntiquot -
' p-category prim categoryParser sn       ' p-with-cache prim withCache sp
' p-reset-cache prim withResetCache p
' p-with-open prim withOpen p              ' p-with-open-decl prim withOpenDecl p

base !   \ the BASE this file was loaded with
