\ Lean's resolveGlobalName (src/lean/Lean/ResolveName.lean:194-216 of the
\ pinned toolchain) over name texts: the one resolver of the authoring
\ words (author/namespaces.fs) and the converter (convert/convert.fs),
\ review of converter slices 1b-1c, H3. A name T written in namespace P,
\ with some namespaces open, is
\ 1. for _root_.T': T' itself, or nothing (resolveExact, 154-162);
\ 2. else for P and each namespace around it, innermost first, the first
\    that gives a candidate: P.T when it is a constant, and every alias of
\    P.T (resolveUsingNamespace, 146-151; resolveQualifiedName, 134-143);
\ 3. else T itself, when T has a dot and is a constant (resolveExact);
\ 4. else T at the root, every alias of T, and what each open declaration
\    gives (Lean's OpenDecl; resolveOpenDecls, 165-185): `open O` and
\    `open O hiding ..`, O.T and the aliases of O.T as in 2, unless T is a
\    name hidden; `open O (a)` and `open O renaming a -> b`, O.a for T a
\    (b), and O.a.R for T a.R (b.R) when that is a constant: all of them,
\    which must be one constant. Lean would try each against the expected
\    type, which the callers do not have, so two stop as ambiguous. A name
\    an open hides or opens that is no constant of its namespace stops
\    every name that reaches step 4 (rn-bad-open): Lean's open itself
\    fails (Elab/Open.lean's resolveId), so no name after it is read.
\ Through a namespace (P.T in 2, O.T in 4) a T of one part never finds a
\ protected constant, and its aliases never a protected one (getAliases
\ with skipProtected, 85-92). A constant whose protection the caller
\ cannot tell (a library's, with elaboration data older than format 4.5:
\ cli/leanforth-convert.fs) stops a one-part T there instead (H1): Lean
\ would skip a protected one and may then take an alias of `export`,
\ which such data does not hold either (`open Nat` then `min` is Min.min
\ through `export Min (min)`, not the protected Nat.min). Private names
\ (resolvePrivateName) and the projection loop (213: x.f where x is a
\ constant) are not resolved here.
\
\ rn-resolve ( t-addr t-u p-addr p-u env -- c-addr u 0 | why )
\   T's answer, valid until the next call, or why there is none: rn-absent,
\   rn-ambiguous, rn-short (the stop above), rn-long (a joined name over
\   rn-capacity characters), rn-bad-open. env, a /rn-env record
\   (rn-env!), holds the caller's three hooks: kind ( c-addr u -- kind )
\   says what a name is: rn-none, rn-plain, rn-protected or rn-unknown (a
\   constant whose protection is not known); opens ( -- ) gives each open
\   declaration to rn-open ( o-addr o-u -- ), a namespace with no name
\   hidden, to rn-open-hiding ( a-addr n -- ), n texts (address, length
\   each) at a-addr: the namespace, then the n-1 names it hides, or to
\   rn-open-explicit ( a-addr -- ), three texts at a-addr: the namespace,
\   the name in it and the name it is opened as;
\   aliases ( c-addr u -- ) gives each alias of the name to rn-alias (
\   c-addr' u' kind -- ), its target's name and kind (rn-plain or
\   rn-protected), and does nothing when the caller has no alias table.
\   Example: with only Nat.succ a constant (rn-unknown) and no opens or
\   aliases, `s" Nat.succ" 0 0 env rn-resolve` gives Nat.succ and 0,
\   `s" succ" s" Nat" env ...` rn-short.
\ rn-env! ( kind-xt opens-xt aliases-xt env -- ) fills a /rn-env record.
\ rn-namespace ( n-addr n-u p-addr p-u xt -- c-addr u true | false ) is
\   Lean's resolveNamespaceUsingScope? (ResolveName.lean:220-230): the
\   namespace N written in namespace P means through the scope, P.N for P
\   and each namespace around it, innermost first, the first that xt (
\   c-addr u -- flag ) says is a namespace, else N itself (_root_. taken
\   off) when it is one; valid until the next call. The opens' namespaces
\   (resolveNamespaceUsingOpenDecls) are the caller's. The authoring
\   words' open (author/namespaces.fs) and the parser's (syntax/module.fs)
\   use it. Example: with Lean.Grind.Semiring a namespace, `s" Semiring"
\   s" Lean.Grind" xt rn-namespace` gives Lean.Grind.Semiring and true.
\ rn-rooted? ( c-addr u -- flag ) whether a name starts _root_. and
\   rn-unrooted ( c-addr u -- c-addr' u' ) the name after that prefix (the
\   name itself without one).
\ Names are texts of parts joined by dots (a dot inside a «» part is not
\ expected). Untrusted: a name resolved is only a name; the kernel checks
\ what is built with it. State: the context record rn (the call's T, its
\ hooks, the open declaration read, why, the answer and a scratch text),
\ one call at a time per context; the hooks must not call rn-resolve.

require ../lib/lib.fs
require ../lib/bytes.fs
require ../lib/context.fs
require ../lib/bounds.fs

0 constant rn-none   1 constant rn-plain   2 constant rn-protected   3 constant rn-unknown
1 constant rn-absent   2 constant rn-ambiguous   3 constant rn-short   4 constant rn-long
5 constant rn-bad-open
256 constant rn-capacity
begin-structure /rn-env   \ a caller's hooks
  field: rn-env-kind   field: rn-env-opens   field: rn-env-aliases
end-structure
: rn-env! ( kind-xt opens-xt aliases-xt env -- ) rn-env-kind cell-triple! ;
begin-structure /rn
  2 cells +field rn-t            \ the name resolved, its _root_. taken off
  2 cells +field rn-o            \ the namespace of the open declaration read
  field: rn-env
  field: rn-spaces               \ rn-namespace's xt: is a name a namespace
  field: rn-why                  \ 0, or why the call stopped
  field: rn-found                \ true: rn-answer holds a candidate
  field: rn-answer-u   rn-capacity +field rn-answer
  field: rn-scratch-u  rn-capacity +field rn-scratch
end-structure
/rn context-record: rn

: rn-rooted? ( c-addr u -- flag ) 7 min s" _root_." compare 0= ;
: rn-unrooted ( c-addr u -- c-addr' u' ) 2dup rn-rooted? if 7 /string then ;

: rn-stop ( why -- ) rn rn-why ! ;
: rn-done? ( -- flag ) rn rn-found @ rn rn-why @ or ;
: rn-one-part? ( -- flag ) rn rn-t 2@ [char] . byte-scan nip 0= ;
\ P.T in the scratch text (T alone for an empty P); too long: rn-long and
\ an empty name, which no constant has.
: rn-text ( -- c-addr u ) rn rn-scratch rn rn-scratch-u @ ;
: rn-put ( c-addr u -- )
  dup rn rn-scratch-u @ + rn-capacity > if 2drop rn-long rn-stop exit then
  tuck rn-text + swap move rn rn-scratch-u +! ;
: rn-so-far ( -- c-addr u ) rn rn-why @ if 0 0 else rn-text then ;
\ rn-prefix P then rn-then T: P.T, the "." left out after an empty P.
: rn-prefix ( p-addr p-u -- ) 0 rn rn-scratch-u ! rn-put ;
: rn-then ( t-addr t-u -- c-addr u )
  rn rn-scratch-u @ if s" ." rn-put then rn-put rn-so-far ;
: rn-join ( p-addr p-u -- c-addr u ) rn-prefix rn rn-t 2@ rn-then ;
: rn-in-open ( t-addr t-u -- c-addr u ) rn rn-o 2@ rn-prefix rn-then ; \ O.T
: rn-hook ( offset -- xt ) rn rn-env @ + @ ;
: rn-kind ( c-addr u -- kind ) dup if 0 rn-env-kind rn-hook execute else nip then ;
: rn-aliases ( c-addr u -- ) 0 rn-env-aliases rn-hook execute ;
\ A candidate: the first is the answer, another name stops as ambiguous;
\ one over rn-capacity characters (an alias's target, which the caller's
\ data gives) stops as rn-long, never written past the answer.
: rn-same? ( c-addr u -- flag ) rn rn-answer rn rn-answer-u @ compare 0= ;
: rn-candidate ( c-addr u -- )
  rn rn-found @ if rn-same? 0= if rn-ambiguous rn-stop then exit then
  dup rn-capacity > if 2drop rn-long rn-stop exit then
  dup rn rn-answer-u ! rn rn-answer swap move true rn rn-found ! ;
\ resolveQualifiedName: a constant reached through a namespace, and the
\ aliases of that name; for a one-part T, a protected one is skipped.
: rn-through ( c-addr u kind -- )
  rn-one-part? 0= if drop rn-candidate exit then
  dup rn-protected = if drop 2drop exit then
  rn-unknown = if 2drop rn-short rn-stop else rn-candidate then ;
: rn-alias ( c-addr u kind -- )
  rn-protected = rn-one-part? and if 2drop else rn-candidate then ;
: rn-qualified ( p-addr p-u -- )
  rn-join 2dup rn-aliases 2dup rn-kind ?dup if rn-through else 2drop then ;
: rn-itself ( -- ) 0 0 rn-join 2dup rn-kind if rn-candidate else 2drop then ;
: rn-around ( p-addr p-u -- )
  begin dup rn-done? 0= and while 2dup rn-qualified dotted-parent repeat 2drop ;
: rn-exact ( -- ) rn-one-part? 0= if rn-itself then ;
\ The open declarations (resolveOpenDecls): a name an open names must be
\ a constant of its namespace, else rn-bad-open (one stop made before kept).
: rn-bad-open? ( c-addr u -- flag ) \ no constant
  rn-kind 0= dup rn rn-why @ 0= and if rn-bad-open rn-stop then ;
: rn-open ( o-addr o-u -- ) rn rn-why @ if 2drop else rn-qualified then ;
: rn-hides ( flag h-addr h-u -- flag' ) \ or T is h; h checked in O
  2dup rn-in-open rn-bad-open? drop rn rn-t 2@ compare 0= or ;
: rn-open-hiding ( a-addr n -- ) \ O, then the n-1 names it hides
  1- >r dup 2@ rn rn-o 2! false swap 2 cells + r> ['] rn-hides pairs-each
  rn rn-why @ or 0= if rn rn-o 2@ rn-qualified then ;
\ T past b, when b is T or its first parts (Lean's isPrefixOf): the rest R,
\ empty or from its dot on.
: rn-head ( u -- c-addr u' ) rn rn-t cell+ @ swap rn rn-t @ min ; \ T's first u characters
: rn-rest ( u -- r-addr r-u ) >r rn rn-t 2@ r> /string ;
: rn-part-end? ( r-addr r-u -- flag ) [char] . byte-index 0= ; \ empty, or a "." first
: rn-past ( b-addr b-u -- r-addr r-u true | false )
  tuck dup rn-head compare if drop false exit then
  rn-rest 2dup rn-part-end? dup 0= if nip nip then ;
: rn-beyond ( r-addr r-u -- ) \ O.a then R: a candidate when a constant
  rn-put rn-so-far 2dup rn-kind if rn-candidate else 2drop then ;
: rn-open-explicit ( a-addr -- ) \ O, a and b at a-addr: b is O.a
  rn rn-why @ if drop exit then dup 2@ rn rn-o 2!
  dup 2 cells + 2@ rn-in-open rn-bad-open? if drop exit then
  4 cells + 2@ rn-past if rn-beyond then ;
: rn-opened ( -- ) rn-itself 0 0 rn-join rn-aliases 0 rn-env-opens rn-hook execute ;
: rn-search ( p-addr p-u -- )
  rn-around rn-done? 0= if rn-exact then rn-done? 0= if rn-opened then ;
: rn-answer@ ( -- c-addr u 0 | why )
  rn rn-why @ ?dup if exit then
  rn rn-found @ if rn rn-answer rn rn-answer-u @ 0 else rn-absent then ;
: rn-start ( t-addr t-u env -- )
  rn rn-env ! rn rn-t 2! 0 rn-stop false rn rn-found ! ;
: rn-root ( t-addr t-u p-addr p-u env -- ) nip nip >r 7 /string r> rn-start rn-itself ;
: rn-resolve ( t-addr t-u p-addr p-u env -- c-addr u 0 | why )
  >r 2over rn-rooted? r> swap if rn-root else >r 2swap r> rn-start rn-search then
  rn-answer@ ;
\ The scope's namespace: P.N (N in rn-t, P.N in the scratch text) for P
\ and each namespace around it; P._root_.N is no namespace (no name has
\ such a part), so _root_.N reaches only the last step, N at the root.
: rn-space? ( c-addr u -- flag ) rn rn-spaces @ execute ;
: rn-space-in? ( p-addr p-u -- flag ) 0 rn-stop rn-join rn-space? ;
: rn-scoped? ( p-addr p-u -- flag )
  begin dup while 2dup rn-space-in? if 2drop true exit then dotted-parent repeat
  2drop false ;
: rn-namespace ( n-addr n-u p-addr p-u xt -- c-addr u true | false )
  rn rn-spaces ! 2swap rn rn-t 2! rn-scoped? if rn-text true exit then
  rn rn-t 2@ rn-unrooted 2dup rn-space? dup 0= if nip nip then ;
