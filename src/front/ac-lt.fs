\ ACLt, the term order of simp's ordered rewriting (simp batch 4, task
\ P): a port of Lean 4.35.0's Meta/ACLt.lean, clause by clause, one word
\ per clause. Simp rewrites with a perm theorem (one whose sides are
\ equal up to its variables, simp/theorems.fs's isPerm) only to a term
\ this order calls smaller (Rewrite.lean:141-148, simp/rewrite.fs).
\ - lf-ac-lt ( a b mode -- flag ): acLt a b mode (ACLt.main): a below b
\   in Lean's LPO-like order, mode one of lf-ac-reduce (DiscrTree.reduce
\   under the configuration in force), lf-ac-reduce-simple
\   (reduceSimpleOnly: the same under ACLt.config, a fresh configuration
\   at reducible transparency with iota off and proj := no) and
\   lf-ac-reduce-none (no reduction). As Lean: equal terms (==,
\   term-eqv.fs) are not below; annotations (Lean's mdata) are taken
\   off; each side without loose bound variables is reduced; then lpo:
\   a is below b when a child of b is at least a; else by ctorWeight
\   (bvar 0, fvar, mvar, sort, const, lit, mdata, proj, app, lam,
\   forallE, letE 11), a heavier a not below; else every child of a
\   must be below b; then a lighter a is below, and two of one
\   constructor are compared by lexSameCtor: bound variables by index,
\   free variables by their place in the current local context (Lean's
\   LocalDecl.index: lctx-views.fs's view, oldest first), sorts by
\   Level.normLt (level-normalize.fs), constants by Name.lt (their
\   universe levels ignored), literals by Literal.lt (a number below a
\   string; numbers by value, strings by bytes, which is the order of
\   their code points), projections by index then structure, binders by
\   domain then body, lets by value then body, applications by ltApp:
\   heads, then the number of arguments, then the arguments left to
\   right, an instance-implicit parameter of the head skipped
\   (getFunInfoNArgs' isInstance, fun-info.fs; none skipped for a head
\   with loose bound variables). allChildrenLt skips the same arguments.
\ Unsupported (thrown), never a guess, where Lean's answer is not known
\ here: two different metavariables (Lean orders them by their unique
\ names, which LeanForth does not number as Lean does), a sort whose
\ level holds a level metavariable or two sorts of different forms (the
\ legacy numeric one), a free variable the current context lacks (Lean
\ would panic), a term with no ctorWeight, and an application of a
\ closed head to more arguments than a cell has bits (the instance mask
\ is one cell); also wherever reduce, inferType or getFunInfoNArgs is.
\ Each lpo step spends one step of the Meta budget (Lean's checkSystem,
\ ACLt.lean:178): a comparison that runs long ends exhausted.
\ The recursion is Lean's, on the host's stacks: its depth follows the
\ terms' depth (plan task 6.2.0 lists such walks); past al-depth-most
\ nested lt calls the call ends full, never a host stack overflow. The
\ guard counts nested lt calls, not term depth (a level can nest more
\ than one): measured, a left-nested sum or a projection chain against a
\ small term ends full from a few levels under the limit, where pinned
\ Lean answers, a lambda chain one past it (measured at a limit of 200,
\ review simp-b4 re-check R2: 190 and 201; at 150 the deepest
\ application chain answered is 148; the rest is inferred).
\ Throws as meta-must.fs's words do. Untrusted: the order only chooses
\ whether simp rewrites; the kernel checks the proof. State: the cell
\ al-mode (the mode of the call under way), the cell al-depth (its lt
\ calls under way) and the memo al-masks (each head's instance mask,
\ made and freed by each call), in the checker
\ context (ADR 0009), given back after each call, a throw included.
\ Example: with a and b free variables, a older,
\   a b ( k b a ) ( k a b ) lf-ac-reduce-simple lf-ac-lt  gives false
\ (k b a is not below k a b: b is not below a).
\ Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/bounds.fs
require ../lib/context.fs
require ../lib/bignum.fs
require ../lib/bits.fs
require ../lib/memo.fs
require ../lib/portability.fs
require ../core/terms.fs
require ../core/annotations.fs
require ../core/literals.fs
require ../core/string-literals.fs
require ../core/projections.fs
require ../core/let-terms.fs
require ../core/mvar-leaves.fs
require ../core/constant-term-boundary.fs
require ./meta-config.fs
require ./mvars.fs
require ./lctx-views.fs
require ./instantiate.fs
require ./level-normalize.fs
require ./term-eqv.fs
require ./fun-info.fs
require ./discr-keys.fs
require ./meta-must.fs
require ../present/print-analysis.fs

0 constant lf-ac-reduce   1 constant lf-ac-reduce-simple   2 constant lf-ac-reduce-none
1 cells context-record: al-mode
/memo context-record: al-masks   \ each head's instance mask, for one call
1 cells context-record: al-depth   \ lt calls under way, for one call
\ Host stacks: a nested lt call holds about 12 return-stack and 4 data-
\ stack cells (measured 2026-12-12 on Gforth 1.0: 11 and 3.9 per call on
\ application, projection and same-head chains). The guard is sized at
\ load from the stacks Gforth was started with (batch 9 item 6; bin/
\ leanforth and the tests pass scripts/gforth-options' -r 1M, 131,072
\ return cells): half of each, RETURN-STACK-CELLS / 24 and STACK-CELLS
\ / 8, the smaller, the other half left for the callers (portability.fs's
\ env-cells): with that option 512 levels on Gforth 1.0 (data stack 4096
\ cells) and 256 on 0.7.3 (2048 data cells; measured 2026-12-12, the
\ environment answering 131072 and 2048), so AC depth past 256 ends full
\ (unsupported) on 0.7.3 only. A Gforth started without it keeps a small
\ guard: 165 on Gforth 1.0's default 3968 return cells, and on 0.7.3's
\ 1920 the floor of 150 (measured 2026-12-12: the test passes there at
\ 165 and overflows at 180). The floor assumes stacks of at least 1800
\ return and 600 data cells, as both Gforths' defaults are; one started
\ with smaller ones (-d 4k: 512 data cells) or a deep caller can still
\ overflow, THROW -5, never an accepted answer. Jobs' workers are asked
\ for that much (lib/context.fs's context-need); lib/task.fs gives each
\ the main task's stacks or more. The count is of lt calls, not of term depth:
\ sums and projection chains end full from a few levels under it,
\ lambda chains from one past it (the header).
12 constant al-return-cells   4 constant al-data-cells   \ per lt call
\ The guard for host stacks of r and d cells (0: not known).
: al-guard ( r d -- n ) al-data-cells 2* / swap al-return-cells 2* / min 150 max ;
s" RETURN-STACK-CELLS" env-cells s" STACK-CELLS" env-cells al-guard
constant al-depth-most
al-depth-most al-data-cells * al-depth-most al-return-cells * context-need

defer al-lt ( a b -- flag )
\ lt a b, else lt b a: 1, -1, or 0 when neither (ltPair's and ltApp's tests).
: al-cmp ( a b -- n ) 2dup al-lt if 2drop 1 exit then swap al-lt if -1 else 0 then ;

\ ---- reduce: none with loose bound variables; else by the mode.
: al-closed? ( e -- flag ) lf-meta-loose lf-must 0= ;
: al-dt-reduce ( e -- e' ) lf-dt-reduce lf-must ;
\ ACLt.config, a fresh Config: simpGlobalConfig's (SimpTheorems.lean:282,
\ meta-config.fs's lf-with-simp-keys) with zetaDelta at its default, on.
: al-zeta-delta ( i*x xt -- j*x )
  lf-defeq-flags lf-meta-no-zeta-delta invert and lf-defeq-mode lf-meta-with ;
: al-simple ( e -- e' ) ['] al-dt-reduce ['] al-zeta-delta lf-with-simp-keys ;
: al-by-mode ( e -- e' )
  al-mode @ dup lf-ac-reduce-none = if drop exit then
  lf-ac-reduce = if al-dt-reduce else al-simple then ;
: al-reduce ( e -- e' ) dup al-closed? if al-by-mode then ;

\ ---- getParamsInfo: the instance parameters of f's first n, as a mask
\ of one cell: a head of more arguments than a cell has bits is refused
\ (fun-info.fs refuses more than fi-deps-most parameters before that).
\ Each head's mask is kept for the rest of the call in the memo al-masks
\ (key f and n), as getFunInfoNArgs' cache spares Lean the work; a put
\ the heap refuses only leaves the mask to be made again.
: al-instance ( mask i -- mask' )
  dup lf-param-instance? lf-must if 1 swap lshift or else drop then ;
: al-infos ( f n -- mask )
  dup cell-bits > if lf-unported then
  lf-meta-fun-deps lf-must 0 swap 0 ?do i al-instance loop ;
: al-kept ( f n -- mask ) 2dup al-infos dup 2swap al-masks memo! drop ;
: al-instances ( f n -- mask )
  over al-closed? 0= if 2drop 0 exit then
  2dup al-masks memo@ if nip nip else al-kept then ;
: al-spine-mask ( a -- a mask n ) dup lf-meta-head-args 2dup 2>r al-instances 2r> nip ;
: al-skip? ( mask i -- flag ) rshift 1 and 0<> ;
: al-masked ( a b -- a b mask n ) swap al-spine-mask 2>r swap 2r> ;

\ ---- ltApp: heads, the number of arguments, then each argument pair.
: al-arg-at ( a b i -- a b n )
  >r 2dup r@ lf-meta-app-arg swap r> lf-meta-app-arg swap al-cmp ;
: al-arg ( a b mask i -- a b mask n )
  2dup al-skip? if drop 0 exit then swap >r al-arg-at r> swap ;
: al-args ( a b mask n -- flag )
  0 ?do i al-arg ?dup if nip nip nip 0> unloop exit then loop drop 2drop false ;
: al-heads ( a b -- n ) lf-meta-head swap lf-meta-head swap al-cmp ;
: al-counts ( a b -- n )
  lf-meta-args# swap lf-meta-args# 2dup = if 2drop 0 else < 2* 1+ then ;
: al-lt-app ( a b -- flag )
  2dup al-heads ?dup if nip nip 0> exit then
  2dup al-counts ?dup if nip nip 0> exit then al-masked al-args ;
\ ltPair (a1 a2 b1 b2 in Lean's order): a1 against b1, then a2 against b2.
: al-pair ( a2 b2 a1 b1 -- flag ) al-cmp ?dup if nip nip 0> else al-lt then ;
: al-binders ( a b -- flag ) 2dup lf-terms-second@ 2swap lf-pp-firsts al-pair ;
: al-lets ( a b -- flag )
  2dup lf-let-body swap lf-let-body swap
  2swap lf-let-value swap lf-let-value swap al-pair ;

\ ---- lexSameCtor: one word per constructor, by ctorWeight.
: al-bvar ( a b -- flag ) lf-pp-firsts < ;
: al-place ( fvar -- i ) lf-mctx-view swap lf-view-find 0= if lf-unported then ;
: al-fvar ( a b -- flag ) swap al-place swap al-place < ;
\ Two different metavariables (Name.lt of their ids), and mdata
\ (unreachable!: lt takes it off): unsupported.
: al-unknown ( a b -- flag ) 2drop lf-unported false ;
: al-level ( sort -- level )
  lf-term-first@ dup lf-level-has-mvar? lf-must if lf-unported then ;
: al-symbolic? ( sort -- flag ) lf-tag-symbolic-sort lf-term-tag? ;
: al-legacy ( a b -- flag )
  2dup al-symbolic? swap al-symbolic? or if lf-unported then lf-pp-firsts < ;
: al-sort ( a b -- flag )
  2dup al-symbolic? swap al-symbolic? and 0= if al-legacy exit then
  swap al-level swap al-level lf-meta-level-norm-lt lf-must ;
: al-const ( a b -- flag ) lf-const-name swap lf-const-name swap lf-meta-name-cmp 0< ;
\ Literal.lt: numbers by value (normalized limbs: fewer bits is smaller;
\ two of one bit length, so of one count of limbs, by lib/bignum.fs's
\ limbs-compare), strings by bytes, a number below a string.
: al-limbs< ( a b -- flag ) lf-lit-vector drop swap lf-lit-vector limbs-compare 0> ;
: al-nat< ( a b -- flag )
  over lf-lit-bits over lf-lit-bits 2dup <> if u< nip nip exit then 2drop al-limbs< ;
: al-str< ( a b -- flag ) lf-str-text rot lf-str-text 2swap compare 0< ;
: al-lit ( a b -- flag )
  over lf-str-leaf? if dup lf-str-leaf? if al-str< else 2drop false then exit then
  dup lf-str-leaf? if 2drop true else al-nat< then ;
: al-proj ( a b -- flag )
  2dup lf-pp-firsts lf-proj-idx swap lf-proj-idx swap 2dup <> if < nip nip exit then
  2drop lf-terms-second@ al-lt ;
align here
  ' al-bvar , ' al-fvar , ' al-unknown , ' al-sort , ' al-const , ' al-lit ,
  ' al-unknown , ' al-proj , ' al-lt-app , ' al-binders , ' al-binders , ' al-lets ,
constant al-lex

\ ---- ctorWeight by the store's tag (two sort forms, two literal kinds,
\ two let kinds); -1 for a tag no term has, any tag above 17 the last
\ entry's (thrown unsupported).
align here
  -1 , 3 , 0 , 8 , 9 , 10 , 3 , 4 , -1 , 1 , -1 , 5 , 11 , 5 , 7 , 11 , 2 , 6 , -1 ,
constant al-weights
18 constant al-tags
: al-weight ( e -- w )
  lf-term-tag@ 0 max al-tags min cells al-weights + @ dup 0< if lf-unported then ;
: al-lex-same ( a b -- flag ) over al-weight cells al-lex + @ execute ;

\ ---- allChildrenLt: every child of a below b, instance arguments skipped.
: al-under ( a b i -- a b flag ) >r 2dup swap r> lf-meta-app-arg swap al-lt ;
: al-below? ( a b mask i -- a b mask flag )
  2dup al-skip? if drop true exit then swap >r al-under r> swap ;
: al-args-below ( a b mask n -- flag )
  0 ?do i al-below? 0= if drop 2drop false unloop exit then loop drop 2drop true ;
: al-app-below ( a b -- flag ) al-masked al-args-below ;
: al-both-below ( c1 c2 b -- flag ) rot over al-lt if al-lt else 2drop false then ;
: al-binder-below ( a b -- flag )
  >r dup lf-term-first@ swap lf-term-second@ r> al-both-below ;
: al-let-below ( a b -- flag ) >r dup lf-let-value swap lf-let-body r> al-both-below ;
: al-proj-below ( a b -- flag ) swap lf-proj-struct swap al-lt ;
: al-all-lt ( a b -- flag )
  over al-weight case
    7 of al-proj-below endof   8 of al-app-below endof
    9 of al-binder-below endof   10 of al-binder-below endof
    11 of al-let-below endof   >r 2drop true r> endcase ;

\ ---- lpo: someChildGe b a, then the weights, then the children of a,
\ then lexSameCtor.
: al-ge-child? ( a b -- flag ) swap al-all-lt 0= ;
: al-weights< ( a b -- flag ) al-weight swap al-weight swap < ;
\ checkSystem (ACLt.lean:178): a step of the budget, exhausted when none
\ is left.
: al-spend ( -- ) lf-meta-spend? 0= if outcome-exhausted lf-must then ;
: al-lpo ( a b -- flag )
  al-spend 2dup al-ge-child? if 2drop true exit then
  2dup swap al-weights< if 2drop false exit then
  2dup al-all-lt 0= if 2drop false exit then
  2dup al-weights< if 2drop true exit then al-lex-same ;
\ lt: equal terms are not below; annotations taken off; a, then b, reduced.
: al-stripped ( a b -- a' b' ) lf-annot-strip swap lf-annot-strip swap ;
: al-lt-here ( a b -- flag )
  al-stripped 2dup lf-eqv! if 2drop false exit then
  swap al-reduce swap al-reduce al-lpo ;
\ Each lt one level deeper on the host's return stack: past
\ al-depth-most levels the call ends full (Lean's lt recurses on the
\ native stack, which a deep enough term overflows: a crash there).
: al-deeper ( -- )
  al-depth @ al-depth-most < 0= if outcome-full lf-must then 1 al-depth +! ;
:noname ( a b -- flag ) al-deeper al-lt-here -1 al-depth +! ; is al-lt
\ The masks' memo made for the call and freed after it, a throw included
\ (made or not: a memo the heap refused finds nothing and keeps nothing).
: al-guarded ( a b -- flag ) ['] al-lt 0 al-depth cell-with ;
: al-run ( a b -- flag )
  2 1 al-masks memo-init drop ['] al-guarded catch al-masks memo-free throw ;
: lf-ac-lt ( a b mode -- flag ) ['] al-run swap al-mode cell-with ;

base !   \ the BASE this file was loaded with
