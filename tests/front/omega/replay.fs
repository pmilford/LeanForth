\ The LeanForth side of the omega helper replay (batch O1;
\ tests/front/omega/replay.py, which writes the list): Init's export and
\ its elaboration data read once (simp-init.fs's si-open), then for each
\ helper theorem of the list (one name a line, as Lean prints names) its
\ binders opened as locals (forallTelescope), by-omega's core run on all
\ of them (omega/omega.fs's lf-omega-false) and the proof closed over the
\ ones it uses (closure.fs, as mkAuxTheorem): "NAME same" when that type
\ and value are the helper's up to alpha-equivalence, else "NAME type SX"
\ and "NAME value SX" (elab-dump.fs's printer, Lean's twins' format), or
\ "NAME stop CODE" and the return stack of the first unsupported throw
\ (simp-init.fs's <bt> .. </bt>). Each helper runs in an authoring run
\ of its own (its terms given back after it). Gforth 1.0 only: a test
\ tool. Nothing here accepts a theorem: the comparison is with the terms
\ pinned Lean's replay prints (replay.lean).
\ Usage:
\   gforth tests/front/omega/replay.fs -e 's" EXPORT" s" DATA" s" LIST" omega-replay bye'
require ../simp-init.fs
require ../elab-dump.fs
decimal

: rp-false ( -- t ) s" False" lf-mk-const0 ;
: rp-eqv ( a b -- flag ) lf-meta-eqv lf-must ;
: rp-value ( d -- v ) lf-menv-value 0= abort" omega replay: a helper with no value" ;
: rp-close ( d -- type' value' )
  lf-menv-type ['] drop lf-forall-telescope drop
  lf-local-hyps lf-omega-false rp-false swap lf-value-type-closure drop ;
: rp-same? ( d type' value' -- flag ) >r over lf-menv-type rp-eqv swap rp-value r> rp-eqv and ;
: rp-name. ( d -- ) lf-menv-name .nm ;
: rp-show ( d type' value' -- )
  2 pick rp-name. ."  type " swap .t cr  swap rp-name. ."  value " .t cr ;
: rp-result ( d type' value' -- )
  3dup rp-same? if 2drop rp-name. ."  same" cr else rp-show then ;
: rp-body ( d -- ) dup rp-close rp-result ;
: rp-scoped ( d -- ) ['] rp-body lf-with-new-locals ;
: rp-stop ( d code -- ) swap rp-name. ."  stop " . si-bt. cr ;
: rp-one ( d -- ) dup ['] rp-scoped catch ?dup if nip rp-stop else drop then ;
: rp-line ( c-addr u -- )
  0 si-rp ! lf-author-begin 2dup lfa-intern lf-menv-find? if nip nip rp-one exit then
  type ."  missing" cr ;
: rp-names ( fid -- ) begin dup si-next while rp-line repeat close-file throw ;
: omega-replay ( export-a export-u data-a data-u list-a list-u -- )
  2>r si-open 2r> r/o open-file throw
  ['] si-throw is throw rp-names si-throw0 is throw ;
