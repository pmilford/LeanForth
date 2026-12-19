\ The runtime leaves the search order as it found it (src/rt/words.fs, rt-open): after
\ src/load/rt.fs loads with the default order, none of lf-rt, lf-rt-private and
\ lf-rt-inline is searched, so no runtime name hides a Forth or library word, and Forth's
\ /string, floor and fabs and the library's words are what the names find (the runtime
\ has floor and fabs of its own, on Float bit patterns). The order's depth and the
\ definitions word list are those before (review L6).
include ../support/tester.fs
require ../../src/lib/module.fs   \ the libraries' own word list joins the order here (ADR 0010)
: order-depth ( -- n ) get-order dup >r 0 ?do drop loop r> ;
get-current order-depth 2constant before   \ the definitions word list, the order's depth
require ../../src/load/rt.fs

variable probe
: in-order? ( wid -- flag ) probe ! get-order false swap 0 ?do swap probe @ = or loop ;
: forth-xt ( addr u -- xt ) forth-wordlist search-wordlist 0= abort" not Forth's" ;
[undefined] name>interpret [if] : name>interpret ( nt -- xt ) name>int ; [then]   \ 0.7.3
: found-xt ( addr u -- xt ) 2dup forth-xt drop find-name name>interpret ;
T{ lf-rt in-order? lf-rt-private in-order? lf-rt-inline in-order? -> false false false }T
T{ lf-rt-forms in-order? get-current order-depth -> false before }T
T{ lf-rt-hooks in-order? -> false }T   \ the hooks too (review tr-p3b M2)
T{ s" /string" found-xt s" /string" forth-xt = -> true }T
T{ s" floor" found-xt s" floor" forth-xt = s" fabs" found-xt s" fabs" forth-xt = -> true true }T
T{ s" floor" lf-rt search-wordlist nip s" append" lf-rt-private search-wordlist nip -> -1 -1 }T
cr .( src/rt: the runtime's word lists are not in the search order) cr
bye
