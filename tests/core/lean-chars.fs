\ Tests of src/core/lean-chars.fs: Lean's identifier characters, at each
\ range's ends and just outside them, and lean-char on valid, truncated and
\ invalid UTF-8.
include ../support/tester.fs
require ../../src/core/lean-chars.fs

\ lean-char: code point and length; a byte that starts no sequence, and 0.
T{ s" a" lean-char -> char a 1 }T
T{ s\" \xce\xbb" lean-char -> $3bb 2 }T
T{ s\" \xf0\x9d\x92\x9c" lean-char -> $1d49c 4 }T
T{ s\" \xce" lean-char -> $ce 0 }T
T{ s\" \xff" lean-char -> $ff 0 }T
T{ s\" \xe2\x82" lean-char -> $e2 0 }T

\ isIdFirst at each range's ends and outside them.
T{ char A lean-id-first? char Z lean-id-first? char _ lean-id-first? -> true true true }T
T{ char a lean-id-first? char z lean-id-first? -> true true }T
T{ char @ lean-id-first? char [ lean-id-first? char ` lean-id-first? char { lean-id-first? -> false false false false }T
T{ char 0 lean-id-first? char ' lean-id-first? char ! lean-id-first? -> false false false }T
T{ $c0 lean-id-first? $d6 lean-id-first? $d7 lean-id-first? $f7 lean-id-first? -> true true false false }T
T{ $391 lean-id-first? $3a9 lean-id-first? $3a0 lean-id-first? $3a3 lean-id-first? -> true true false false }T
T{ $3b1 lean-id-first? $3bb lean-id-first? $3bc lean-id-first? $3fc lean-id-first? -> true false true false }T
T{ $1f00 lean-id-first? $1fff lean-id-first? $2100 lean-id-first? $2150 lean-id-first? -> true false true false }T
T{ $1d49c lean-id-first? $1d59f lean-id-first? $1d5a0 lean-id-first? -> true true false }T

\ isIdRest adds digits, ' ! ? and the subscripts, but not the subscript signs.
T{ char 0 lean-id-rest? char 9 lean-id-rest? char ' lean-id-rest? char ! lean-id-rest? char ? lean-id-rest? -> true true true true true }T
T{ char a lean-id-rest? $3bb lean-id-rest? char . lean-id-rest? char " lean-id-rest? -> true false false false }T
T{ $2080 lean-id-rest? $2089 lean-id-rest? $208a lean-id-rest? $208d lean-id-rest? -> true true false false }T
T{ $2090 lean-id-rest? $209c lean-id-rest? $1d62 lean-id-rest? $1d6a lean-id-rest? $2c7c lean-id-rest? -> true true true true true }T
T{ $1d61 lean-id-rest? $1d6b lean-id-rest? $2c7b lean-id-rest? -> false false false }T

\ Stack effects: one cell in, one out, whatever the code.
T{ 1 -1 lean-id-first? -> 1 false }T
T{ 1 -1 lean-id-rest? -> 1 false }T
bye
