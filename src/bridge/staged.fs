\ Declarations held as the records of an export and not as Lean's objects (ADR 0025, D15):
\ one stage of its own beside the kernel's session, into which the export lines of one
\ declaration are read, and beside them, when asked, those of Lean's constants of the same
\ names. Equal names, levels and expressions have one number in a stage, so two constants
\ are compared by numbers. The stage gives nothing to the kernel. On the trust boundary
\ for two answers: which constants a declaration names and declares
\ (bridge/units-check.fs), and that it equals the one of Lean's module file (never that it
\ is accepted).
\
\ Two constants compare as bridge/compare.fs has it, with its names for the results
\ (cmp-equal to cmp-different, cmp-renumbered, cmp-quoted, cmp-placed), but for what the
\ lines do not hold: metadata (so none is cmp-noted), and the mark of a `let` that was
\ written `have`.
\ Two expressions equal but for the names and kinds of binders are found by a walk over
\ both, each pair of nodes once.
\
\ Words (lf-bridge):
\   staged-new ( -- )  the stage empty: made, or what it held let go
\   staged-put ( xt -- outcome )  the lines that xt ( -- outcome ) gives to staged-line
\       ( c-addr u -- outcome ) read into the stage, after what it holds. A line is
\       changed while it is read. Any outcome but ok, or a THROW, leaves the stage empty
\   staged-cinfos ( cinfos -- outcome )  a Lean Array of ConstantInfos (borrowed) so
\   staged# ( -- n )  the declarations held, numbered from 0; an inductive block is one
\       (staged-block? ( d -- flag )), then each of its types, constructors and recursors
\   staged-kind ( d -- kind )  its kind as ConstantInfo's tag
\   staged-name ( d -- name )  its name, a new Lean Name
\   staged-safe? ( d -- flag )  neither unsafe nor partial
\   staged-lines ( -- n )  the declarations given by a line of their own
\   staged-uses ( i*x xt -- i*x )  xt ( i*x name -- i*x ) on the name (borrowed) of each
\       constant that an expression held names, once
\   staged-nat? ( -- flag ), staged-text? ( -- flag )  one of them has a number, a text
\   staged-same-name? ( d1 d2 -- flag )
\   staged-sorry? ( d -- flag )  its type is `sorryAx P true`, for some P
\   staged-how ( d1 d2 -- how )  how two constants of one name compare
\   staged-renamed? ( d1 d2 -- flag )  an axiom, a definition, a theorem or an opaque
\       constant and another are one but for names that renamed.fs's name-renamed? takes
\       for one: of constants, of variables, and written out as data
\   staged-theorem? ( d1 d2 -- flag )  module-parts.fs's same-theorem? of the two
\   staged-free ( -- )
\
\ Example (lines in a text, the module's constant beside it):
\   staged-new  ' lines staged-put drop  staged#  module-cinfos staged-cinfos drop
\   0 swap staged-how cmp-equal = .
\
\ State: one context record, sd.

base @ decimal
require ../lib/memo.fs
require ../lib/duo.fs
require ../lib/slab.fs
require ../import/stage.fs
require ./export.fs
require ./compare.fs
require ./renamed.fs

bridge-open
lf-bridge-private set-current
\ The stage's kinds (import/ndjson.fs): the bridge gave their names to tags of its own.
get-order  forth-wordlist 1 set-order
kind-axiom constant stage-axiom  kind-quot constant stage-quot
set-order
begin-structure /sd
  /stage +field sd-stage
  /tier-mark +field sd-start   \ the empty stage's tier
  /duo +field sd-pairs         \ the pairs of expressions found equal but for binders
  /memo +field sd-seen         \ the names given out by staged-uses
  field: sd-cinfos             \ the ConstantInfos being written (borrowed)
  field: sd-named              \ true: alike? asks of the binders too (renumbered?)
  field: sd-also               \ 0, or xt ( e1 e2 -- flag ): alike too (with-also?)
  field: sd-renames            \ true: names compare by name-renamed? (by-name)
end-structure
/sd context-record: sd
10 constant sd-log2            \ the stage's first table: 2^10 expressions
: held-stage ( -- stage ) sd sd-stage ;
: held-tier ( -- tier ) held-stage stage-tier ;

lf-bridge set-current
: staged-free ( -- )
  held-stage stage-free sd sd-pairs duo-free sd sd-seen memo-free sd /sd erase ;
' staged-free context-teardown
lf-bridge-private set-current
: stage-there? ( -- flag ) held-stage stage-state @ staging-blank <> ;
: stage-made ( -- )   \ once
  stage-there? if exit then
  sd-log2 held-stage stage-init ?room  true held-stage stage-any-version!
  held-stage stage-start sd sd-start /tier-mark move
  1 0 sd sd-seen memo-init ?room ;
\ (Back to the mark of the empty stage: a later read took marks of its own.)
: stage-emptied ( -- )
  sd sd-start held-stage stage-start /tier-mark move  held-stage stage-rollback ?room
  sd sd-pairs duo-free ;
lf-bridge set-current
: staged-new ( -- ) stage-made stage-emptied ;
: staged# ( -- n ) held-stage stage-decls ;
: staged-line ( c-addr u -- outcome ) held-stage stage-line ;
: staged-put ( xt -- outcome )
  staged# if held-stage stage-extend ?room then
  held-stage stage-produce ;
: staged-cinfos ( cinfos -- outcome )
  sd sd-cinfos !
  [: ( -- outcome ) ['] staged-line bx-start sd sd-cinfos @ bx-cinfos bx-end ;]
  staged-put ;

\ ---- One declaration.
: staged-block? ( d -- flag ) held-stage staged-kind@ kind-inductive = ;
\ (The stage has the block itself between a quotient and a type.)
: staged-kind ( d -- kind )
  held-stage staged-kind@ dup stage-quot > if 1- then stage-axiom - ;
lf-bridge set-current
: staged-name ( d -- name ) held-stage staged-name@ held-tier tier-name ;
: staged-safe? ( d -- flag )
  dup held-stage staged-unsafe? 0= swap held-stage staged-safety@ 0= and ;
lf-bridge-private set-current
\ A block's members have the block's line; every other declaration one of its own.
: own-line? ( d -- flag ) held-stage staged-kind@ kind-inductive 1+ < ;
lf-bridge set-current
: staged-lines ( -- n ) 0 staged# 0 ?do i own-line? if 1+ then loop ;

\ ---- The constants named.
lf-bridge-private set-current
: exprs# ( -- n ) held-stage input-exprs ;
: tag@ ( e -- tag ) held-tier expr-tag@ ;
: a@ ( e -- u ) held-tier expr-a@ ;      : b@ ( e -- u ) held-tier expr-b@ ;
: new-name? ( id -- flag )
  sd sd-seen memo-count >r  0 sd sd-seen memo-claim ?room drop
  sd sd-seen memo-count r> > ;
\ The name that expression e is the first to use, a new Lean Name, or 0.
: use-of ( e -- name | 0 )
  dup tag@ tag-const <> if drop 0 exit then
  a@ dup new-name? if held-tier tier-name else drop 0 then ;
: after ( e -- n ) dup held-tier expr-next swap - ;
lf-bridge set-current
: staged-uses ( i*x xt -- i*x )
  sd sd-seen memo-empty {: xt :}
  exprs# 0 ?do i use-of ?dup if {: name :} name xt execute name dec then
  i after +loop ;
lf-bridge-private set-current
: has-tag? ( tag -- flag )
  {: t :} exprs# 0 ?do i tag@ t = if true unloop exit then i after +loop false ;
lf-bridge set-current
: staged-nat? ( -- flag ) tag-nat has-tag? ;
: staged-text? ( -- flag ) tag-str has-tag? ;
: staged-same-name? ( d1 d2 -- flag )
  [: held-stage staged-name@ ;] 2each = ;
lf-bridge-private set-current
: const-is? ( e c-addr u -- flag )   \ the constant of that name
  2>r dup tag@ tag-const <> if drop 2r> 2drop false exit then
  a@ held-tier tier-name 2r> dotted [: name-eq 0<> ;] of-both ;
lf-bridge set-current
: staged-sorry? ( d -- flag )
  held-stage staged-type@ dup held-tier expr-app-spine 2 =
  if s" sorryAx" const-is? swap b@ s" Bool.true" const-is? and else 2drop false then ;

\ ---- Two of them compared.
lf-bridge-private set-current
\ What two nodes equal but for binders share besides their parts; 0 for a leaf: two that
\ have not one number differ.
1 constant lam-node  3 constant let-node  4 constant app-node
: node-shape ( head -- u )
  dup head-tag  dup binder-tag? if nip tag-lam - 2 rshift lam-node + exit then
  dup let-tag? if 2drop let-node exit then
  dup tag-app = if 2drop app-node exit then
  tag-proj = and ;
: shape@ ( e -- u ) held-tier expr-head@ node-shape ;
: pair-known? ( e1 e2 -- flag ) sd sd-pairs duo-find 0<> ;
: pair! ( e1 e2 -- ) sd sd-pairs duo-claim ?room drop ;
\ Their binders' kinds are one, and their names but for numbers (level.fs's like-name?).
: head-name ( head -- name ) head-payload held-tier tier-name ;
: by-names? ( -- flag ) sd sd-renames @ ;
: heads-alike? ( head1 head2 -- flag )
  2dup = by-names? 0= and if 2drop true exit then
  2dup ['] head-tag 2each <> if 2drop false exit then
  by-names? if ['] variable-renamed? else ['] like-name? then
  >r ['] head-name 2each r> of-both ;
: names-fit? ( e1 e2 -- flag )
  dup shape@ dup lam-node < swap let-node > or if 2drop true exit then
  [: held-tier expr-head@ ;] 2each heads-alike? ;
\ Two names written out as data (quoted.fs): asked of each as Lean's Expr, its levels left
\ out. No node of another sort is in one, and one of more than quoted-most is none here.
400 constant quoted-most
: text-of ( e -- c-addr u ) a@ held-tier tier-texts text@ ;
: bare-const ( e -- expr ) a@ held-tier tier-name 0 box expr-mk-const ;
: nat-expr ( e -- expr ) text-of cstr-to-nat 0 ctor-1 expr-mk-lit ;
: str-expr ( e -- expr ) text-of mk-string 1 ctor-1 expr-mk-lit ;
: leaf-expr ( e -- expr | 0 )
  dup tag@ case  tag-const of bare-const endof
    tag-nat of nat-expr endof  tag-str of str-expr endof
    nip 0 swap endcase ;
defer plain-expr ( n e -- n' expr | n' 0 )   \ of at most n nodes
: app-expr ( n e -- n' expr | n' 0 )
  tuck a@ plain-expr ?dup 0= if nip 0 exit then
  rot b@ swap >r plain-expr  dup if r> swap expr-mk-app else r> dec then ;
:noname ( n e -- n' expr | n' 0 )
  over 0= if drop 0 exit then  swap 1- swap
  dup held-tier expr-app? if app-expr else leaf-expr then ;
is plain-expr
: calls? ( e n c-addr u -- flag )   \ quoted.fs's called?
  2>r swap held-tier expr-app-spine rot =
  if 2r> const-is? else drop 2r> 2drop false then ;
: numbered-name? ( e -- flag ) 2 s" Lean.Name.mkNum" calls? ;
: names-in-both? ( e1 e2 -- flag )
  over numbered-name? 0= if 2drop false exit then
  [: quoted-most swap plain-expr nip ;] 2each ['] quoted-alike? of-both ;
defer alike? ( e1 e2 -- flag )
\ The place of a panic (placed.fs). A number is a literal, or nine nodes with one in it.
9 constant numeral-nodes
: number-here? ( e -- flag )
  dup tag@ tag-nat = if drop true exit then
  numeral-nodes swap plain-expr nip dup if dup numeral 0<> swap dec then ;
: panic-here? ( e -- flag )
  dup 7 s" panicWithPosWithDecl" calls? swap 6 s" panicWithPos" calls? or ;
: numbers-off ( e1 e2 -- e1' e2' flag )   \ the last arguments off; flag: numbers both
  2dup [: b@ number-here? ;] 2each and >r  ['] a@ 2each r> ;
: panics-alike? ( e1 e2 -- flag )
  2dup ['] panic-here? 2each and 0= if 2drop false exit then
  2dup ['] b@ 2each alike? 0= if 2drop false exit then
  ['] a@ 2each numbers-off >r numbers-off r> and if alike? else 2drop false then ;
: same-or-also? ( e1 e2 -- flag )
  2dup = if 2drop true exit then  sd sd-also @ ?dup if execute else 2drop false then ;
\ Under a renaming two nodes of one number are not therefore alike: a name in both can
\ hold a number that goes with another. Names decide; other leaves are alike by number.
: names-one? ( id1 id2 -- flag )
  [: held-tier tier-name ;] 2each ['] name-renamed? of-both ;
: constants-one? ( e1 e2 -- flag )
  2dup ['] b@ 2each = >r  ['] a@ 2each names-one? r> and ;
: const? ( e -- flag ) tag@ tag-const = ;
: name-written ( e -- name | 0 )
  dup numbered-name? over 2 s" Lean.Name.mkStr" calls? or 0= if drop 0 exit then
  quoted-most swap plain-expr nip dup if dup quoted-name swap dec then ;
: by-name-written ( e1 e2 -- flag true | e1 e2 false )
  2dup ['] name-written 2each  2dup 0<> swap 0<> and {: both? :}
  ['] name-renamed? of-both both? if nip nip true else drop false then ;
: by-name ( e1 e2 -- flag true | e1 e2 false )
  2dup ['] const? 2each and if constants-one? true exit then
  over shape@ 0= if = true exit then  by-name-written ;
: decided? ( e1 e2 -- flag true | e1 e2 false )
  by-names? if by-name exit then
  2dup same-or-also? if 2drop true true else false then ;
: bodies-alike? ( e1 e2 -- flag ) [: held-tier expr-body@ ;] 2each alike? ;
: parts-alike? ( e1 e2 -- flag )
  2dup ['] a@ 2each alike? 0= if 2drop false exit then
  dup tag@ tag-proj = if ['] b@ 2each = exit then
  2dup ['] b@ 2each alike? 0= if 2drop false exit then
  dup tag@ let-tag? if bodies-alike? else 2drop true then ;
: same-shape? ( e1 e2 -- flag ) ['] shape@ 2each over 0<> -rot = and ;
: heads-fit? ( e1 e2 -- flag )
  2dup same-shape? 0= if 2drop false exit then
  sd sd-named @ if names-fit? else 2drop true then ;
:noname ( e1 e2 -- flag )
  decided? if exit then
  2dup heads-fit? 0= if 2drop false exit then
  2dup pair-known? if 2drop true exit then
  2dup parts-alike? dup if -rot pair! else nip nip then ;
is alike?
: field-alike? ( e1 e2 -- flag )   \ a field may have no expression
  2dup none? swap none? or if = else alike? then ;
\ The flags that say what a constant is: not its group mark, nor the stage's own mark.
staged-marked-bit 3 group-shift lshift or invert constant flags-kept
3 hints-shift lshift invert constant hints-dropped
: flags@ ( d -- u ) held-stage staged-flags@ flags-kept and ;
\ The same field of both, by staged-params@ and the like.
: both@ ( d1 d2 xt -- x1 x2 )
  {: d1 d2 xt :}  d1 held-stage xt execute  d2 held-stage xt execute ;
: same-parts? ( d1 d2 -- flag )   \ the type, the value and the other data
  2dup ['] staged-type@ both@ = >r  2dup ['] staged-value@ both@ = >r
  ['] staged-more@ both@ =  r> and r> and ;
: same-marks? ( d1 d2 -- flag )   \ the flags and the hints
  2dup ['] flags@ 2each =  -rot ['] staged-hint@ both@ =  and ;
: same-by-all? ( d1 d2 -- flag )
  2dup same-parts? >r  2dup same-marks? >r  ['] staged-params@ both@ =  r> and r> and ;
\ The other data equal, a recursor's rules but for binders: rules are items of three, the
\ last the expression.
: tuple@ ( i t -- u ) held-stage stage-tuples tuple-item ;
: long ( t -- n ) held-stage stage-tuples tuple-length ;
: item-alike? ( t1 t2 i -- t1 t2 flag )
  >r 2dup r@ swap tuple@ swap r@ swap tuple@ swap
  r> /rule-items mod rule-rhs-item = if alike? else = then ;
: rules-alike? ( t1 t2 -- flag )
  2dup ['] long 2each <> if 2drop false exit then
  dup long ['] item-alike? all? nip nip ;
: item= ( t1 t2 i -- t1 t2 flag )
  >r 2dup r@ swap tuple@ swap r> swap tuple@ = ;
: rules@ ( t -- t' ) more-rec-rules swap tuple@ ;
: more-alike? ( d1 d2 -- flag )
  2dup ['] staged-more@ both@ = if 2drop true exit then
  dup held-stage staged-kind@ kind-recursor <> if 2drop false exit then
  ['] staged-more@ both@ more-rec-rules ['] item= all? 0= if 2drop false exit then
  ['] rules@ 2each rules-alike? ;
: same-heads? ( d1 d2 -- flag )
  2dup [: flags@ hints-dropped and ;] 2each =  -rot ['] staged-params@ both@ = and ;
: near? ( d1 d2 -- flag )
  2dup same-heads? 0= if 2drop false exit then
  2dup ['] staged-type@ both@ field-alike? 0= if 2drop false exit then
  2dup ['] staged-value@ both@ field-alike? 0= if 2drop false exit then  more-alike? ;
\ Two theorems with one "all" list and one list of universe parameters.
: theorem-pair? ( d1 d2 -- flag )
  2dup [: staged-kind kind-thm = ;] 2each and >r
  2dup ['] staged-params@ both@ = >r  ['] staged-more@ both@ =  r> and r> and ;
\ With their binders asked. (Pairs found alike without them do not count here; those found
\ with them count after it.)
: renumbered? ( d1 d2 -- flag )
  2dup same-marks? 0= if 2drop false exit then
  sd sd-pairs duo-free  ['] near? true sd sd-named cell-with ;
: staged-sign? ( d -- flag )   \ as compare.fs's
  dup staged-kind kind-defn <> if drop false exit then
  dup held-stage staged-type@ s" Lean.Macro" const-is? 0= if drop false exit then
  staged-name dup sign-name? swap dec ;
: with-also? ( d1 d2 xt -- flag )
  >r ['] renumbered? r> sd sd-also cell-with sd sd-pairs duo-free ;
: placed? ( d1 d2 -- flag )
  leans-own? if ['] panics-alike? with-also? else 2drop false then ;
: quoted? ( d1 d2 -- flag )
  2dup ['] staged-sign? 2each and leans-own? and
  if ['] names-in-both? with-also? else 2drop false then ;
\ The other data of these kinds is one list of names (its "all") or, of an axiom, none.
: name-at? ( t1 t2 i -- t1 t2 flag )
  >r 2dup r@ swap tuple@ swap r> swap tuple@ swap names-one? ;
: lists-one? ( t1 t2 -- flag )
  2dup none? swap none? or if = exit then
  2dup ['] long 2each <> if 2drop false exit then
  dup long ['] name-at? all? nip nip ;
: renamed-parts? ( d1 d2 -- flag )
  2dup ['] staged-params@ both@ <> if 2drop false exit then
  2dup ['] staged-more@ both@ lists-one? 0= if 2drop false exit then
  2dup ['] staged-type@ both@ alike? 0= if 2drop false exit then
  ['] staged-value@ both@ field-alike? ;
: with-names? ( d1 d2 -- flag )
  true sd sd-renames !  ['] renamed-parts? true sd sd-named cell-with
  false sd sd-renames ! ;
: simple? ( d -- flag ) staged-kind kind-opaque 1+ u< ;
lf-bridge set-current
: staged-renamed? ( d1 d2 -- flag )
  2dup ['] simple? 2each and 0= if 2drop false exit then
  2dup same-marks? 0= if 2drop false exit then
  sd sd-pairs duo-free  with-names?  sd sd-pairs duo-free ;
: staged-theorem? ( d1 d2 -- flag )
  2dup theorem-pair? if ['] staged-type@ both@ alike? else 2drop false then ;
lf-bridge-private set-current
: one-statement? ( d1 d2 -- flag )   \ of two theorems
  2dup theorem-pair? if ['] staged-type@ both@ = else 2drop false then ;
lf-bridge-private set-current
: numbered-how ( d1 d2 -- how | 0 )   \ but for made-up numbers and places
  2dup renumbered? if 2drop cmp-renumbered exit then
  2dup placed? if 2drop cmp-placed exit then  quoted? cmp-quoted and ;
lf-bridge set-current
: staged-how ( d1 d2 -- how )
  2dup same-by-all? if 2drop cmp-equal exit then
  2dup numbered-how ?dup if nip nip exit then
  2dup near? if 2drop cmp-near exit then
  one-statement? if cmp-proof else cmp-different then ;
bridge-close
base !
