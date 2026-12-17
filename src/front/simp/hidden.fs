\ Lemmas hidden from simp's default set: the library as if it ended
\ before a theorem T (converter batch 1d; check --simp-hide FILE). Lean
\ proved each theorem of Init in its own file, where the default set held
\ only the lemmas declared before it; check reads the whole library, whose
\ set holds T itself and every lemma after it, so a converted copy of T
\ can be proved by T (review of converter slices 1b-1c, M3). FILE names
\ the lemmas to leave out, one a line; each is passed over where simp
\ would try it (simp/rewrite.fs), as Lean's set without it would be: the
\ other lemmas keep their order. Which lemmas came after T is not in the
\ shipped data: the converter's yardstick computes it from pinned Lean's
\ declaration ranges and module imports (tests/convert/init-before.lean).
\ A name is its parts joined by dots, a part of decimal digits a number
\ part (a private name's); a name the library lacks, an empty line or a
\ file that cannot be read refuses the file. Untrusted: a lemma passed
\ over only takes a rewrite away; the kernel checks what is left.
\ lf-simp-hide-file ( c-addr u -- outcome ) reads FILE into the set, ok
\ or why (invalid for a name, the reader's outcome otherwise);
\ lf-simp-hidden? ( d -- flag ) whether data declaration d is in it;
\ lf-simp-hidden# ( -- n ) its size; lf-simp-hidden-clear ( -- ) empties it.
\ Example: with a file holding `Nat.zero_xor`, `s" FILE" lf-simp-hide-file`
\ gives ok and lf-simp-hidden# 1.
\ State: the context memo sh-set and line reader sh-rd, both freed at the
\ context's teardown; the set lasts until lf-simp-hidden-clear.
\ Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../../lib/lib.fs
require ../../lib/bytes.fs
require ../../lib/decimal.fs
require ../../lib/memo.fs
require ../../lib/context.fs
require ../../core/compact-names.fs
require ../elab-data.fs

/memo context-record: sh-set
/reader context-record: sh-rd
:noname ( -- ) sh-set memo-free sh-rd reader-free ; context-teardown
: lf-simp-hidden# ( -- n ) sh-set memo-count ;
: lf-simp-hidden-clear ( -- ) sh-set memo-clear ;
: lf-simp-hidden? ( d -- flag )
  lf-simp-hidden# if 0 sh-set memo@ dup if nip then else drop false then ;

\ A name's text, part by part, looked up in the data's names (-1: none).
: sh-split ( c-addr u -- part-addr part-u rest-addr rest-u )
  2dup s" ." search if 2>r r@ - 2r> 1 /string else 2drop 2dup + 0 then ;
: sh-seek ( prefix c-addr u -- name )
  2dup decimal-digits? if decimal>number 2drop drop elab-tier name-seek-num
  else elab-tier name-seek-str then drop ;
: sh-name ( c-addr u -- name )
  0 -rot begin sh-split 2>r sh-seek dup 0< r@ 0= or 2r> rot until 2drop ;
: sh-decl ( c-addr u -- d true | false )
  sh-name dup 0< if drop false else elab-decl-of then ;
: sh-live ( -- outcome )
  sh-set memo-live? if outcome-ok else 1 1 sh-set memo-init then ;
: sh-add ( d -- outcome ) sh-live ok-then? if true swap 0 sh-set memo! then ;
: sh-line ( c-addr u -- outcome ) sh-decl 0= if outcome-invalid exit then sh-add ;
: sh-lines ( -- outcome )
  outcome-ok begin dup ok? sh-rd reader-more? and while
    drop sh-rd reader-line ok-then? if sh-line else nip then repeat ;
: sh-read ( c-addr u -- outcome )
  sh-rd reader-open dup ok? if drop sh-lines sh-rd reader-close outcome-and then ;
: lf-simp-hide-file ( c-addr u -- outcome )
  256 65536 sh-rd reader-init dup ok? if drop sh-read else nip nip then
  sh-rd reader-free ;

base !   \ the BASE this file was loaded with
