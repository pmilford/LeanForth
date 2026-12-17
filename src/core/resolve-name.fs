\ Lean's resolveGlobalName (src/lean/Lean/ResolveName.lean:192-219 of the
\ pinned toolchain) over name texts: the one resolver of the authoring
\ words (author/namespaces.fs) and the converter (convert/convert.fs),
\ review of converter slices 1b-1c, H3. A name T written in namespace P,
\ with some namespaces open, is
\ 1. for _root_.T': T' itself, or nothing (resolveExact, 155-164);
\ 2. else P.T for P and each namespace around it, innermost first: the
\    first that is a constant (resolveUsingNamespace, 145-151);
\ 3. else T itself, when T has a dot and is a constant (resolveExact);
\ 4. else T at the root and O.T for each namespace O open (resolveOpenDecls,
\    167-187, and 207-210): all of them, which must be one constant. Lean
\    would try each against the expected type, which the callers do not
\    have, so two stop as ambiguous.
\ Through a namespace (P.T in 2, O.T in 4) a T of one part never finds a
\ protected constant (resolveQualifiedName, 134-143). A constant whose
\ protection the caller cannot tell (a library's: neither the export nor
\ the elaboration data says) stops a one-part T there instead (H1): the
\ protected one is skipped by Lean, which may then take an alias of
\ `export` (getAliases, 138 and 211), which no data holds either
\ (`open Nat` then `min` is Min.min through `export Min (min)`, not the
\ protected Nat.min). Private names (resolvePrivateName) and the
\ projection loop (217: x.f where x is a constant) are not resolved here.
\
\ rn-resolve ( t-addr t-u p-addr p-u kind-xt opens-xt -- c-addr u 0 | why )
\   T's answer, valid until the next call, or why there is none: rn-absent,
\   rn-ambiguous, rn-short (the stop above), rn-long (a joined name over
\   rn-capacity characters). kind-xt ( c-addr u -- kind ) says what a name
\   is: rn-none, rn-plain, rn-protected or rn-unknown (a constant whose
\   protection is not known); opens-xt ( xt -- ) runs xt ( c-addr u -- ) on
\   each open namespace's full name. Example: with only Nat.succ a
\   constant (rn-unknown), `s" Nat.succ" 0 0 ' kind ' opens rn-resolve`
\   gives Nat.succ and 0, `s" succ" s" Nat" ...` rn-short.
\ rn-parent ( c-addr u -- c-addr u' ) a name less its last part and the
\   dot before it (empty for one part); rn-rooted? ( c-addr u -- flag )
\   whether it starts _root_. and rn-unrooted ( c-addr u -- c-addr' u' )
\   the name after that prefix (the name itself without one).
\ Names are texts of parts joined by dots (a dot inside a «» part is not
\ expected). Untrusted: a name resolved is only a name; the kernel checks
\ what is built with it. State: the context record rn (the call's T, its
\ kind word, why, the answer and a scratch text), one call at a time per
\ context; kind-xt and opens-xt must not call rn-resolve.

require ../lib/lib.fs
require ../lib/bytes.fs
require ../lib/context.fs

0 constant rn-none   1 constant rn-plain   2 constant rn-protected   3 constant rn-unknown
1 constant rn-absent   2 constant rn-ambiguous   3 constant rn-short   4 constant rn-long
256 constant rn-capacity
begin-structure /rn
  2 cells +field rn-t            \ the name resolved, its _root_. taken off
  field: rn-kind-xt
  field: rn-why                  \ 0, or why the call stopped
  field: rn-found                \ true: rn-answer holds a candidate
  field: rn-answer-u   rn-capacity +field rn-answer
  field: rn-scratch-u  rn-capacity +field rn-scratch
end-structure
/rn context-record: rn

: rn-parent ( c-addr u -- c-addr u' )
  begin dup while 1- 2dup chars + c@ [char] . = until then ;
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
: rn-join ( p-addr p-u -- c-addr u )
  0 rn rn-scratch-u ! dup if rn-put s" ." rn-put else 2drop then rn rn-t 2@ rn-put
  rn rn-why @ if 0 0 else rn-text then ;
: rn-kind ( c-addr u -- kind ) dup if rn rn-kind-xt @ execute else nip then ;
\ A candidate: the first is the answer, another name stops as ambiguous.
: rn-same? ( c-addr u -- flag ) rn rn-answer rn rn-answer-u @ compare 0= ;
: rn-candidate ( c-addr u -- )
  rn rn-found @ if rn-same? 0= if rn-ambiguous rn-stop then exit then
  dup rn rn-answer-u ! rn rn-answer swap move true rn rn-found ! ;
\ resolveQualifiedName: a constant reached through a namespace.
: rn-through ( c-addr u kind -- )
  rn-one-part? 0= if drop rn-candidate exit then
  dup rn-protected = if drop 2drop exit then
  rn-unknown = if 2drop rn-short rn-stop else rn-candidate then ;
: rn-qualified ( p-addr p-u -- ) rn-join 2dup rn-kind ?dup if rn-through else 2drop then ;
: rn-itself ( -- ) 0 0 rn-join 2dup rn-kind if rn-candidate else 2drop then ;
: rn-around ( p-addr p-u -- )
  begin dup rn-done? 0= and while 2dup rn-qualified rn-parent repeat 2drop ;
: rn-exact ( -- ) rn-one-part? 0= if rn-itself then ;
: rn-open ( o-addr o-u -- ) rn rn-why @ if 2drop else rn-qualified then ;
: rn-opened ( opens-xt -- ) rn-itself ['] rn-open swap execute ;
: rn-search ( p-addr p-u opens-xt -- )
  >r rn-around rn-done? 0= if rn-exact then rn-done? if r> drop else r> rn-opened then ;
: rn-answer@ ( -- c-addr u 0 | why )
  rn rn-why @ ?dup if exit then
  rn rn-found @ if rn rn-answer rn rn-answer-u @ 0 else rn-absent then ;
: rn-start ( t-addr t-u kind-xt -- )
  rn rn-kind-xt ! rn rn-t 2! 0 rn-stop false rn rn-found ! ;
: rn-resolve ( t-addr t-u p-addr p-u kind-xt opens-xt -- c-addr u 0 | why )
  >r >r 2swap 2dup rn-rooted? if 2swap 2drop 7 /string r> rn-start r> drop rn-itself
  else r> rn-start r> rn-search then rn-answer@ ;
