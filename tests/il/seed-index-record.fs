\ An index with a forged record and right SHA-256s (ADR 0036, "What a bad index can do"):
\ refused, as it is not the one that LeanForth knows. And were it that one (pin): no record
\ declares a function, and a constant would get another initialiser: so it must be refused.
include ./seed-index-cases.fs
lf-lib order+  lf-il order+  lf-il-private order+
: other-init ( -- )   \ Ix.v2 with the initialiser of Ix.v1
  mk mk-others /slab + slab-data s" Ix.v2 Ix.init2" search 0= abort" no such record"
  drop 13 + [char] 1 swap c! ;
\ A function among the other records is refused before it is declared.
: function-in ( -- )
  mk mk-others dup slab-data s" M Ix.A" search 0= abort" no such record" nip {: sl left :}
  left negate sl slab-count + {: head :}  sl slab-data drop head save-mem {: a u :}
  sl slab-clear  a u sl slab-append drop
  s\" F Ix.odd tobj 0\nV 1 tobj num 1\nR 1\nend 0 1 0\n" sl slab-append drop ;
: forged-by ( xt -- outcome )
  {: xt :}  maker-begun  seeds# 0 do i seed-name i seed-taken loop
  xt execute rows-sorted  index-name written ;
1000000 load-new drop constant ld2
T{ ' function-in forged-by  pin  ' seed-name index-name ld2 load-indexed
   s" Ix.odd" lean-decls search-wordlist -> outcome-ok 0 outcome-invalid 0 }T
T{ ' other-init forged-by indexed -> outcome-ok why-unknown outcome-ok }T
pin
T{ indexed ld load-init ran @ -> 0 outcome-ok outcome-ok 113 }T
T{ s" Ix.v2" value-of unbox 4 s" Ix.sum" call1 -> 1 57 }T
cr .( tests/il/seed-index-record.fs: all tests passed) cr
bye
