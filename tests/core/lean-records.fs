\ Unit tests of the shared record layer of Lean exports
\ (src/import/lean-records.fs), outside the checker: every record word's
\ line pinned byte for byte in Lean's key order (the forms of lean4export
\ 3.1.0, as tests/core/check-declaration-cases/*.ndjson hold them); a code
\ out of its enumeration refused (invalid) and nothing sent; the sink's
\ refusal kept and every later line withheld; a line of any length (one of
\ 200,000 bytes), one that finds no room full and nothing sent; bytes that
\ are not UTF-8 invalid; the first refusal kept;
\ the meta line; a new run starting clean. Loaded under HEX: loading must
\ not depend on BASE.
include ../support/tester.fs
include ../support/heap-watch.fs
hex require ../../src/import/lean-records.fs base @ decimal constant base-after-load

T{ base-after-load -> 16 }T
\ The sink keeps the last line and counts the lines; refusing? refuses.
200000 constant room
create last room 32 + allot  variable last#  variable sent  variable refusing?
: keep ( c-addr u -- outcome )
  refusing? @ if 2drop outcome-full exit then
  dup last# ! last swap move 1 sent +! outcome-ok ;
: go ( -- ) 0 sent ! 0 last# ! false refusing? ! ['] keep lrw-start ;
: line ( -- c-addr u ) last last# @ ;
: is? ( c-addr u -- flag ) line compare 0= ;

\ Names.
T{ go 1 0 s" Nat" lrw-name-str s\" {\"in\":1,\"str\":{\"pre\":0,\"str\":\"Nat\"}}" is?
   lrw-outcome -> true outcome-ok }T
T{ go 4 3 7 lrw-name-num s\" {\"in\":4,\"num\":{\"i\":7,\"pre\":3}}" is? -> true }T
\ Levels.
T{ go 1 0 lrw-succ s\" {\"il\":1,\"succ\":0}" is? -> true }T
T{ go 3 2 lrw-param s\" {\"il\":3,\"param\":2}" is? -> true }T
T{ go 3 1 2 lrw-max s\" {\"il\":3,\"max\":[1,2]}" is? -> true }T
T{ go 4 2 1 lrw-imax s\" {\"il\":4,\"imax\":[2,1]}" is? -> true }T
\ Expressions: bvar, app, const and forallE before "ie", the rest after.
T{ go 0 0 lrw-sort s\" {\"ie\":0,\"sort\":0}" is? -> true }T
T{ go 1 0 lrw-bvar s\" {\"bvar\":0,\"ie\":1}" is? -> true }T
T{ go 3 1 2 lrw-app s\" {\"app\":{\"arg\":2,\"fn\":1},\"ie\":3}" is? -> true }T
\ A binder, streamed: info, body, name, type.
: binder ( ie info c-addr u -- )
  2>r swap 2r> lrw-expr-open lrw-binder-info 1 s" body" lrw-member 2 s" name" lrw-member
  0 s" type" lrw-member lrw-expr-close ;
T{ go 3 1 s" forallE" binder
   s\" {\"forallE\":{\"binderInfo\":\"implicit\",\"body\":1,\"name\":2,\"type\":0},\"ie\":3}" is?
   -> true }T
T{ go 4 3 s" lam" binder
   s\" {\"ie\":4,\"lam\":{\"binderInfo\":\"instImplicit\",\"body\":1,\"name\":2,\"type\":0}}" is?
   -> true }T
: holds? ( c-addr u -- flag ) line 2swap search nip nip ;
T{ go 5 2 s" lam" binder s\" \"binderInfo\":\"strictImplicit\"" holds? -> true }T
T{ go 5 0 s" lam" binder s\" \"binderInfo\":\"default\"" holds? -> true }T
\ A binder information code out of 0 .. 3 is written default, as before.
T{ go 5 9 s" lam" binder s\" \"binderInfo\":\"default\"" holds? lrw-outcome -> true outcome-ok }T
T{ go 7 s" letE" lrw-expr-open 1 s" body" lrw-member 2 s" name" lrw-member
   true s" nondep" lrw-flag 0 s" type" lrw-member 4 s" value" lrw-member lrw-expr-close
   s\" {\"ie\":7,\"letE\":{\"body\":1,\"name\":2,\"nondep\":true,\"type\":0,\"value\":4}}" is?
   -> true }T
: const-line ( -- )
  6 s" const" lrw-expr-open 5 s" name" lrw-member s" us" lrw-list 0 lrw-u 3 lrw-u lrw-list-end
  lrw-expr-close ;
T{ go const-line s\" {\"const\":{\"name\":5,\"us\":[0,3]},\"ie\":6}" is? -> true }T
T{ go 2 s" 18446744073709551616" lrw-nat
   s\" {\"ie\":2,\"natVal\":\"18446744073709551616\"}" is? -> true }T
T{ go 3 s\" a\tb\"" lrw-str s\" {\"ie\":3,\"strVal\":\"a\\u0009b\\\"\"}" is? -> true }T
T{ go 3 s" proj" lrw-expr-open 0 s" idx" lrw-member 2 s" struct" lrw-member
   1 s" typeName" lrw-member lrw-expr-close
   s\" {\"ie\":3,\"proj\":{\"idx\":0,\"struct\":2,\"typeName\":1}}" is? -> true }T
\ Declarations, members in key order.
: axiom-line ( -- )
  s" axiom" lrw-decl-open false lrw-unsafe s" levelParams" lrw-list 2 lrw-u lrw-list-end
  1 s" name" lrw-member 3 s" type" lrw-member lrw-decl-close ;
T{ go axiom-line
   s\" {\"axiom\":{\"isUnsafe\":false,\"levelParams\":[2],\"name\":1,\"type\":3}}" is? -> true }T
: def-line ( hints height safety -- )
  >r s" def" lrw-decl-open s" all" lrw-list 1 lrw-u lrw-list-end lrw-hints
  s" levelParams" lrw-list lrw-list-end 1 s" name" lrw-member r> lrw-safety
  3 s" type" lrw-member 4 s" value" lrw-member lrw-decl-close ;
T{ go 2 5 1 def-line
   s\" {\"def\":{\"all\":[1],\"hints\":{\"regular\":5},\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":3,\"value\":4}}"
   is? -> true }T
T{ go 0 0 0 def-line s\" \"hints\":\"opaque\"" holds? s\" \"safety\":\"unsafe\"" holds?
   -> true true }T
T{ go 1 0 2 def-line s\" \"hints\":\"abbrev\"" holds? s\" \"safety\":\"partial\"" holds?
   -> true true }T
\ A code out of its enumeration: invalid, and the line never sent.
T{ go 3 0 1 def-line lrw-outcome sent @ -> outcome-invalid 0 }T
T{ go 2 0 3 def-line lrw-outcome sent @ -> outcome-invalid 0 }T
T{ go -1 0 1 def-line lrw-outcome sent @ -> outcome-invalid 0 }T
\ Keys out of order are refused by the writer's sorted mode.
T{ go s" axiom" lrw-decl-open 1 s" name" lrw-member false lrw-unsafe lrw-decl-close
   lrw-outcome sent @ -> outcome-invalid 0 }T
\ LeanForth's own mark of a relaxed declaration (ADR 0023): none for 0, its
\ three words, and any other code refused, nothing sent.
: marked-line ( code -- ) s" axiom" lrw-decl-open lrw-group lrw-decl-close ;
T{ go 0 marked-line s\" {\"axiom\":{}}" is? -> true }T
T{ go 1 marked-line s\" {\"axiom\":{\"group\":\"alone\"}}" is? -> true }T
T{ go 2 marked-line s\" {\"axiom\":{\"group\":\"more\"}}" is? -> true }T
T{ go 3 marked-line s\" {\"axiom\":{\"group\":\"last\"}}" is? -> true }T
T{ go 4 marked-line lrw-outcome sent @ -> outcome-invalid 0 }T
T{ go -1 marked-line lrw-outcome sent @ -> outcome-invalid 0 }T
\ The meta line, the exporter LeanForth, format 3.1.0.
T{ go lrw-meta
   s\" {\"meta\":{\"exporter\":{\"name\":\"leanforth\",\"version\":\"0.1.0-dev\"},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"none\",\"version\":\"4.35.0\"}}}"
   is? -> true }T
\ The sink's refusal is kept; no later line is sent.
T{ go true refusing? ! 0 0 lrw-sort lrw-outcome -> outcome-full }T
T{ false refusing? ! 1 0 lrw-sort lrw-outcome sent @ -> outcome-full 0 }T
\ A line grows as it needs (the braces, keys, index and quotes take 20 bytes), its bytes
\ kept whole; the short line after it holds nothing of it.
create long room allot  long room char a fill  char z long room 1- + c!
T{ go 0 long room lrw-str lrw-outcome sent @ last# @ -> outcome-ok 1 room 20 + }T
T{ last 18 + room long room compare  line 2 - + 2 s\" \"}" compare -> 0 0 }T
T{ 1 0 lrw-succ s\" {\"il\":1,\"succ\":0}" is? -> true }T
\ No room for the line: full, nothing sent, a later line withheld (a buffer of n bytes at
\ most stands for a heap that refuses); one that just fits is sent.
: held-to ( n -- ) lrw lrw-line slab-free 1 swap lrw lrw-line slab-init drop ;
T{ go 1000 held-to 0 long 981 lrw-str lrw-outcome sent @ 1 0 lrw-succ sent @ -> outcome-full 0 0 }T
T{ go 0 long 980 lrw-str lrw-outcome sent @ last# @ -> outcome-ok 1 1000 }T
max-n held-to
\ The JSON writer's own limit (jw-limit), when a caller sets one: full.
T{ go 20 lrw-w jw-limit ! 0 long 1 lrw-str lrw-outcome sent @ max-n lrw-w jw-limit !
   -> outcome-full 0 }T
\ A quotient's kinds, and one out of range refused (invalid), nothing sent.
: quot ( code -- ) s" quot" lrw-decl-open lrw-quot-kind 3 s" name" lrw-member lrw-decl-close ;
T{ go 0 quot s\" {\"quot\":{\"kind\":\"type\",\"name\":3}}" is? -> true }T
T{ go 1 quot s\" {\"quot\":{\"kind\":\"ctor\",\"name\":3}}" is? -> true }T
T{ go 2 quot s\" {\"quot\":{\"kind\":\"lift\",\"name\":3}}" is? -> true }T
T{ go 3 quot s\" {\"quot\":{\"kind\":\"ind\",\"name\":3}}" is? -> true }T
T{ go 4 quot lrw-outcome sent @ -> outcome-invalid 0 }T
\ An inductive block's deepest nesting: a recursor's rule, six containers open.
: rule-line ( -- ) s" inductive" lrw-decl-open s" recs" lrw-list lrw-open s" rules" lrw-list
  lrw-open 5 s" ctor" lrw-member lrw-close lrw-list-end lrw-close lrw-list-end lrw-decl-close ;
T{ go rule-line s\" {\"inductive\":{\"recs\":[{\"rules\":[{\"ctor\":5}]}]}}" is? -> true }T
\ Bytes that are not UTF-8: invalid.
T{ go 1 0 s\" \xff" lrw-name-str lrw-outcome sent @ -> outcome-invalid 0 }T
\ The first refusal stays; a new run starts clean.
T{ go outcome-unsupported lrw-refuse outcome-invalid lrw-refuse lrw-outcome -> outcome-unsupported }T
T{ go 0 0 lrw-sort lrw-outcome sent @ -> outcome-ok 1 }T
\ A plain record line, after an expression's: no index left over.
T{ go 2 s" sort" lrw-expr 0 lrw-u lrw-expr-end 9 s" il" lrw-record lrw-end
   s\" {\"il\":9}" is? sent @ -> true 2 }T
\ A context's line buffer is freed with it.
: context-line ( -- )
  context-new throw dup context-use go 0 long 1 lrw-str context-main context-use
  context-free throw ;
T{ live-blocks @ context-line live-blocks @ = -> true }T
\ BASE is kept: the numbers are decimal whatever BASE is.
T{ go hex 0b 0a lrw-succ decimal s\" {\"il\":11,\"succ\":10}" is? -> true }T

.( lean-records.fs: all tests passed) cr bye
