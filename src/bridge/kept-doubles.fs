\ Theorems that two modules prove otherwise, when rows of proofs checked before are used
\ (ADR 0029 K5; kept.fs). Such a theorem's name stands for either proof, and a check of
\ everything takes one of them: behind a theorem given by its statement nobody would see
\ that it is a wrong one. So each proof of each such theorem that the file reaches must
\ have a row. Reached is a name through types, values and proofs, those of the theorems
\ given by their statement too, and through each of the proofs of such a theorem.
\
\ Word (lf-bridge):
\   doubles-settled ( names -- flag )  names ( -- ) calls cl-names for the names from
\       which the file reaches something. The proofs without a row are checked, those of a
\       module in a session of their own, and their rows put; true: none lacks one now. A
\       session that is open is closed when there is such a proof, and ks-over!'s words
\       are then none's of the caller's: it says them again. The closure of the caller is
\       gone
\
\ Untrusted as kept.fs is. State: one context record, ktp.

base @ decimal
require ./recheck.fs
require ./kept.fs

bridge-open
lf-bridge-private set-current
begin-structure /ktp
  field: ktp-round          \ the module whose proofs are meant
  field: ktp-names           \ the names reached, an Array, or 0
end-structure
/ktp context-record: ktp
: ktp-free ( -- ) ktp ktp-names held-go  ktp /ktp erase ;
' ktp-free context-teardown

\ ---- What the file reaches. The walk writes nothing: its hook does all.
: place-below ( cinfo place -- ) drop dup cl-hold gone-below ;
: double-below ( name -- )
  dup seen-twice if dup ktp ktp-names noted-in then  ['] place-below mp-seen-each ;
: of-doubles? ( name -- flag ) vw vw-proofs @ named-in? ;
: reach-walked ( cinfo -- true )
  dup cl-hold  dup info-name dup of-doubles? if nip double-below else drop gone-below then
  true ;
: any-name ( name -- true ) drop true ;   \ (the file's own, which its other units show)
: doubles-reached ( names -- )
  ktp ktp-names held-go  mk-empty-array ktp ktp-names !
  ['] mp-find ['] none-pass ['] cl-at-once cl-start
  ['] reach-walked cl-had!  ['] any-name cl-bare!  execute ;

\ ---- Their proofs. In a module's round each such name means what that module has, or
\ else one that it imports, directly or not: so its proof is found right, and at home.
: here-or-under ( place|0 cinfo place' -- place'' )
  {: p c q :}  q place-module ktp ktp-round @ = if q exit then
  p if p exit then  ktp ktp-round @ q place-module reaches? if q else 0 then ;
: round-place ( name -- place | 0 ) 0 swap ['] here-or-under mp-seen-each ;
: round-finds ( name -- cinfo | 0 )
  dup of-doubles? if dup round-place ?dup if nip placed exit then then  mp-found ;
: lacks-proof? ( name -- flag )   \ the round's module has it, without a row
  round-place dup 0= if exit then
  dup place-module ktp ktp-round @ = swap place-row 0= and ;
: any-reached? ( xt -- flag )   \ xt ( name -- flag )
  false swap ktp ktp-names @ [: ( flag xt name -- flag' xt )
    over execute rot or swap ;] array-each drop ;
: proof-asked ( name -- )
  dup lacks-proof? ks-broken? 0= and
  if ks-dump cl-ok? 0= if cl-again then else drop then ;
: round-made ( -- )
  ['] round-finds ['] ks-library? ['] mp-lacks? ks-over!  ['] kept-proof? ks-stated!
  0 ks-enter ok? if
    ktp ktp-names @ ['] proof-asked array-each  rows-checked rows-taken
  else drop then  ks-close ;
: rounds-made ( -- )
  reach-made  mp-modules 0 ?do  i ktp ktp-round !
    ['] lacks-proof? any-reached? if round-made then loop ;
: all-proofs? ( -- flag )
  ['] lacks-row ktp ktp-names @ swap array-first 0= ;
lf-bridge set-current
: doubles-settled ( names -- flag )
  kept-doubles? if drop true exit then
  doubles-reached  cl-ok? 0= if cl-again false exit then
  all-proofs? if true exit then  kss-open? if ks-left ks-close then
  rounds-made  0 0 0 ks-over!  all-proofs? ;
bridge-close
base !
