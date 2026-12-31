\ For tests/elab/elab_checked.py only: what a forger can do to the list of good module files
\ (ADR 0039, "Who can write the list"). In the kept file LF_KEPT the row of the module file
\ LF_OLEAN, of one part, gets one number more, LF_NUMBER; all else stays. Prints how many
\ numbers the row has then.
require ../../src/bridge/kept-store.fs
lf-lib order+ lf-rt order+ lf-bridge order+ lf-bridge-private order+
wordlist dup order+ set-current
create owner sha-digest-bytes allot   create key sha-digest-bytes allot
create gd /good allot   gd /good erase
create list 4096 allot   0 value n
: kept ( -- c-addr u ) s" LF_KEPT" getenv ;
: owner-read ( -- )   \ whose file it is: as it says itself
  ksf st-file sections-init  kept ksf st-file sections-open throw
  owner sha-digest-bytes 0 ksf st-file sections-read throw
  ksf st-file sections-close throw ;
: key-of-one ( -- )
  s" LF_OLEAN" getenv slurp-file key forth-sha256  key sha-digest-bytes key forth-sha256 ;
: number ( -- u ) 0 0 s" LF_NUMBER" getenv >number 2drop drop ;
: list+ ( u -- ) list n 4 * + u32-le!  n 1+ to n ;
: numbers-with ( a-addr n u -- )   \ in their order
  {: a m u | in? :}
  m 0 ?do i 4 * a + u32-le@  dup u > in? 0= and if u list+ true to in? then  list+ loop
  in? 0= if u list+ then ;
: forged ( -- )
  owner-read key-of-one  kept owner kept-fetch
  key kept-part dup 0= abort" no row of that file"
  dup row-found swap kept-numbers number numbers-with
  key swap list n gd good-put  kept-dropped
  kept owner gd kept-write type  n . cr ;
decimal forged bye
