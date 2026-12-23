\ A double of a file's final Kernel.Environment, whose constants are Lean's SMap: the imports'
\ in map1, the file's own in map2 (bridge/settled.fs's own-constants-each reads it). Included
\ after module-double.fs (header').
: some-size ( n -- raw ) box 0 box 0 ctor-2 ;
\ (The imports' map is one object in every Environment, as Lean's own, until Lean code of the
\ file makes another one: imports-anew.)
900 some-size value map1
: imports-anew ( -- ) 900 some-size to map1 ;
: entry ( cinfo -- e ) dup inc 0 box swap 0 ctor-2 ;
\ The file's constants as a PersistentHashMap: the newest alone, the others in a node of a
\ node, the oldest in a collision.
: collision ( cinfo -- node ) dup inc mk-empty-array swap array-push mk-empty-array swap 1 ctor-2 ;
: entries+ ( array l -- array ) begin dup scalar? 0= while
  dup tl scalar? if dup hd collision 1 ctor-1 else dup hd entry then rot swap array-push swap tl
  repeat drop ;
: map2 ( list -- node ) mk-empty-array 2 box array-push swap entries+ 0 ctor-1 ;
: smap ( list stage1 -- smap )
  >r map2 map1 dup inc swap 0 2 1 alloc-ctor {: m1 m2 o :}
  o 0 m1 ctor-set o 1 m2 ctor-set o 16 r> ctor-set-uint8 o ;
: environment ( own list stage1 -- kenv )   \ own: the file's own; list: all that find gives
  swap >r smap r> 0 box 0 box 0 box header' 2 6 0 alloc-ctor
  5 field! 4 field! 3 field! 2 field! 1 field! 0 field! ;
