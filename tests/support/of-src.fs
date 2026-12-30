\ Whether a word's body lies in LeanForth's own source, the generator of machine code
\ apart: what the tests translate. (With the generator among them its last step, giving its
\ lists back, would run as machine code too, whatever a test puts in its place.)
\ Test-only.
\   of-src? ( addr -- flag )
: holds? ( c-addr u c-addr2 u2 -- flag ) search nip nip ;
: of-src-file? ( c-addr u -- flag )
  2dup s" src/" holds? -rot s" src/lib/native/" holds? 0= and ;
: of-src? ( addr -- flag )
  addr>view dup if view>filename# loadfilename#>str of-src-file? then ;
