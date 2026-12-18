\ The LeanForth side of the omega helper replay (batch O1;
\ tests/front/omega/replay.py, which writes the list): Init's export and
\ its elaboration data read once (simp-init.fs's si-open), then for each
\ helper theorem of the list (one name a line, as Lean prints names) its
\ binders opened as locals (forallTelescope), by-omega's core run on all
\ of them (omega/omega.fs's lf-omega-false) and the proof closed over the
\ ones it uses (closure.fs, as mkAuxTheorem): "NAME same" when that type
\ and value are the helper's up to alpha-equivalence, else "NAME digest T
\ V", the digests of the type and value replay.lean prints for Lean's
\ replay (its header: FNV-1a over 64 bits, bottom up with a memo, a leaf's
\ of its text as elab-dump.fs's printer gives it, an inner node's of a
\ letter and its children's), or "NAME stop CODE" and the return stack
\ of the first unsupported throw (simp-init.fs's <bt> .. </bt>). Each helper runs in an authoring run
\ of its own (its terms given back after it). Gforth 1.0 only: a test
\ tool. Nothing here accepts a theorem: the comparison is with the terms
\ pinned Lean's replay prints (replay.lean).
\ Usage:
\   gforth tests/front/omega/replay.fs -e 's" EXPORT" s" DATA" s" LIST" omega-replay bye'
\ With OMEGA_REPLAY_CHECK=1 in the environment (a test of the data words,
\ ADR 0022, which the front end's walks skip on), each helper's lines end
\ with "NAME data-words N", N the term store's records whose cached word
\ differs from Lean's rules (0; tests/support/expr-data-sweep.fs), swept
\ before the helper's terms are given back.
require ../simp-init.fs
require ../elab-dump.fs
require ../../../src/lib/memo.fs
require ../../support/expr-data-sweep.fs
decimal

: rp-false ( -- t ) s" False" lf-mk-const0 ;
: rp-eqv ( a b -- flag ) lf-meta-eqv lf-must ;
: rp-value ( d -- v ) lf-menv-value 0= abort" omega replay: a helper with no value" ;
: rp-close ( d -- type' value' )
  lf-menv-type ['] drop lf-forall-telescope drop
  lf-local-hyps ['] lf-reject ['] 2drop lf-omega-false rp-false swap
  lf-value-type-closure drop ;
: rp-same? ( d type' value' -- flag )
  >r over lf-menv-type rp-eqv swap rp-value r> rp-eqv and ;
: rp-name. ( d -- ) lf-menv-name .nm ;

\ ---- The digest (replay.lean's dig), each term's kept in rp-memo while
\ one helper runs (term handles are not reused within it).
create rp-memo /memo allot  1 1 rp-memo memo-init throw
$cbf29ce484222325 constant rp-fnv0
: rp-fnv ( h x -- h' ) xor $100000001b3 * ;
: rp-text ( h c-addr u -- h' ) bounds ?do i c@ rp-fnv loop ;
: rp-printed ( t xt -- d ) >string-execute 2dup rp-fnv0 -rot rp-text -rot drop free throw ;
defer rp-dig ( t -- d )
: rp-mix ( h t -- h' ) rp-dig rp-fnv ;
: rp-node ( t c-addr u -- t h ) rp-fnv0 -rot rp-text ;
: rp-pair ( t c-addr u -- d ) rp-node over lf-term-first@ rp-mix swap lf-term-second@ rp-mix ;
: rp-let ( t c-addr u -- d )   \ letE T v b: the binder node holds T and b
  rp-node over lf-term-second@ lf-term-first@ rp-mix over lf-term-first@ rp-mix
  swap lf-term-second@ lf-term-second@ rp-mix ;
: .rp-proj ( t -- ) ." j" lf-proj-leaf dup lf-proj-name .nm space lf-proj-idx 0 .r ;
: rp-proj ( t -- d ) dup ['] .rp-proj rp-printed swap lf-proj-struct rp-mix ;
: rp-inner ( t -- d )
  dup lf-term-tag@ case
    lf-tag-app of s" a" rp-pair endof  lf-tag-lam of s" l" rp-pair endof
    lf-tag-pi of s" p" rp-pair endof  lf-tag-let of s" L" rp-let endof
    lf-tag-let-nondep of s" N" rp-let endof  lf-tag-projection of rp-proj endof
    >r ['] .t rp-printed r> endcase ;
: rp-leaf? ( t -- flag ) dup lf-lit-leaf? swap lf-str-leaf? or ;
: rp-new ( t -- d ) dup rp-leaf? if ['] .t rp-printed else rp-inner then ;
:noname ( t -- d )
  dup 0 rp-memo memo@ if nip exit then dup rp-new tuck swap 0 rp-memo memo! throw ;
  is rp-dig
: rp-hex. ( d -- ) base @ >r hex 0 <# 16 0 do # loop #> type r> base ! ;
: rp-digests. ( type' value' -- )
  rp-memo memo-clear ."  digest " swap rp-dig rp-hex. space rp-dig rp-hex. ;

: rp-result ( d type' value' -- )
  2 pick rp-name. 2dup 2>r rp-same? 2r> rot if 2drop ."  same" else rp-digests. then cr ;
variable rp-closed   \ the time (microseconds) omega's closure ended
: rp-us ( -- u ) utime drop ;
: rp-body ( d -- ) dup rp-close rp-us rp-closed ! rp-result ;
: rp-scoped ( d -- ) ['] rp-body lf-with-new-locals ;
: rp-stop ( d code -- ) swap rp-name. ."  stop " . si-bt. cr ;
: rp-one ( d -- ) dup ['] rp-scoped catch ?dup if nip rp-stop else drop then ;
\ Then a line "NAME ms CLOSE ALL" (replay.py reads only the verdicts): the
\ milliseconds to omega's closure (0 when it stopped) and in all.
: rp-ms. ( u0 u -- ) swap - 1000 / 0 .r ;
: rp-timed ( d -- )
  rp-us dup rp-closed ! >r dup rp-one rp-name. ."  ms " r@ rp-closed @ rp-ms. space
  r> rp-us rp-ms. cr ;
s" OMEGA_REPLAY_CHECK" getenv s" 1" str= constant rp-check?
: rp-checked ( d -- )
  rp-check? if rp-name. ."  data-words " term-data-sweep 0 .r cr else drop then ;
: rp-line ( c-addr u -- )
  0 si-rp ! lf-author-begin 2dup lfa-intern lf-menv-find?
  if nip nip dup rp-timed rp-checked exit then
  type ."  missing" cr ;
: rp-names ( fid -- ) begin dup si-next while rp-line repeat close-file throw ;
: omega-replay ( export-a export-u data-a data-u list-a list-u -- )
  2>r si-open 2r> r/o open-file throw
  ['] si-throw is throw rp-names si-throw0 is throw ;
