\ Test support: all that a stage holds, copied into a slab of bytes, so that a test can
\ ask whether two ways of filling it gave the same (tests/bridge/two-ways.fs, ADR 0030).
\ Copied: the records and texts of the tier's five families, the three index maps, the
\ declarations, their lines, the table by name, the count of mdata nodes, the reader's
\ counters with those of each kind of record, and its reason for a refusal.
\   shot-from ( stage -- )  the shots from now on hold what comes after this point (and
\       always the whole table by name, whose earlier entries a step may change)
\   shot! ( stage slab -- )  the slab emptied, then filled (shot-new makes one)
\   shot-new ( slab -- )   same-shots? ( slab1 slab2 -- flag )
require ../../src/lib/slab.fs
require ../../src/import/stage.fs

tier-families 2* 6 + constant #parts      \ the table by name is the last
create part-starts #parts cells allot
\ xt ( i*x slab -- j*x ) for each part.
: stage-parts ( i*x stage xt -- j*x )
  {: stage xt :}
  tier-families 0 do
    i stage stage-tier tier-family dup >r cons-records xt execute r> cons-bytes xt execute
  loop
  stage stage-name-map xt execute  stage stage-level-map xt execute
  stage stage-expr-map xt execute  stage stage-decl-records xt execute
  stage stage-lines xt execute     stage stage-by-name xt execute ;
: start, ( a-addr slab -- a-addr' ) slab-count over ! cell+ ;
: shot-from ( stage -- )
  part-starts swap ['] start, stage-parts drop  0 part-starts #parts 1- cells + ! ;
: shot-new ( slab -- ) 1 swap slab-open abort" no room for a shot" ;
: bytes+ ( addr u out -- ) slab-append abort" no room for a shot" ;
: cell+shot ( x out -- ) swap pad ! pad cell rot bytes+ ;
: tail ( from slab -- addr u )
  tuck slab-count min over 2dup slab-since over slab-unit * >r slab-at r> rot drop ;
: part, ( out a-addr slab -- out a-addr' )
  {: out at slab :}
  slab slab-count out cell+shot  at @ slab tail out bytes+  out at cell+ ;
: counters, ( out export -- )
  {: out x :}
  x export-names @ out cell+shot  x export-levels @ out cell+shot
  x export-exprs @ out cell+shot  x export-decls @ out cell+shot
  x export-metas @ out cell+shot  x export-at @ out cell+shot
  x export-why @ out cell+shot    x export-kinds kind-count cells out bytes+ ;
: shot! ( stage out -- )
  {: stage out :}  out slab-clear
  out part-starts stage ['] part, stage-parts 2drop
  stage stage-mdata @ out cell+shot  out stage stage-export counters, ;
: shot-text ( slab -- addr u ) slab-data ;   \ a unit is a byte
: same-shots? ( slab1 slab2 -- flag ) shot-text rot shot-text compare 0= ;
