\ An index of other seeds of the same size, in a run that does not hash them, and one with a
\ forged record (ADR 0036, "What a bad index can do"): what is not used does no harm, the
\ function that differs is refused at its first use, and a forged record is believed.
include ./seed-index-cases.fs
lf-lib order+  lf-il order+  lf-il-private order+
: other-init ( -- )   \ Ix.v2 with the initialiser of Ix.v1
  mk mk-others /slab + slab-data s" Ix.v2 Ix.init2" search 0= abort" no such record"
  drop 13 + [char] 1 swap c! ;
: forged ( -- outcome )
  maker-begun  seeds# 0 do i seed-name i seed-taken loop
  other-init rows-sorted  index-name written ;
T{ forged -> outcome-ok }T
s" 6" seed-c
T{ indexed ld load-init ran @ -> 0 outcome-ok outcome-ok 113 }T
T{ s" Ix.v2" value-of unbox 4 s" Ix.sum" call1 -> 1 57 }T
T{ s" Ix.apart" il-find s" Ix.apart" info-find info-kind @ -> 0 info-failed }T   \ no words
cr .( tests/il/seed-index-stale.fs: all tests passed) cr
bye
