\ Unit tests of src/bridge/mdata.fs (docs/development/BRIDGE.md, "Questions to the kernel"):
\ the terms under mdata nodes noted, and which expressions may have lost one.
include ../support/heap-watch.fs
include support.fs
include leaks.fs
require ../../src/bridge/mdata.fs
bridge-bind

: md ( e -- e' ) 0 box swap expr-mk-mdata ;
: f0 ( -- e ) s" f" cst ;   : a0 ( -- e ) s" a" cst ;   : b0 ( -- e ) s" b" cst ;
: fa ( e -- e' ) f0 swap app ;
create notes /memo allot   notes /memo erase
: marks-of ( e -- n ) notes memo-free notes /memo erase  notes mdatas-in  notes memo-count ;
: lost? ( e -- flag ) false notes mdata-lost? ;
: lost-nf? ( e -- flag ) true notes mdata-lost? ;

\ ---- What is noted: under every kind of node, at the root, through two mdata; once each.
T{ a0 marks-of a0 md marks-of a0 md md marks-of a0 fa marks-of -> 0 1 1 0 }T
T{ a0 md fa marks-of f0 md a0 app marks-of f0 a0 md app b0 md app marks-of -> 1 1 2 }T
T{ f0 a0 md app a0 md app marks-of a0 md a0 md lam marks-of a0 md b0 md all marks-of -> 1 2 2 }T
T{ s" x" nm a0 md b0 md f0 md 0 expr-mk-let marks-of s" S" nm 0 box a0 md expr-mk-proj marks-of -> 3 1 }T
\ Also a parameter alone or applied.
T{ a0 0 bv md lam marks-of a0 0 bv a0 app md lam marks-of a0 0 bv md a0 app md lam marks-of -> 1 1 2 }T
T{ a0 0 bv fa md lam marks-of -> 1 }T

\ ---- What may have lost one: a node equal to a term noted, wherever it is.
T{ f0 a0 app b0 md app marks-of a0 lost? b0 lost? b0 fa lost? -> 1 false true true }T
T{ f0 lost? a0 b0 lam lost? b0 a0 all lost? -> false true true }T
\ (Not at the head of a normal form.)
T{ b0 lost-nf? b0 fa lost-nf? -> false true }T
\ A bound variable of the pattern is anything; levels are not looked at.
T{ a0 0 bv fa md lam marks-of a0 fa lost? b0 a0 app lost? a0 fa fa lost? -> 1 true false true }T
T{ s" c" zero cst-u md fa marks-of s" c" zero succ cst-u lost? s" d" zero cst-u lost? -> 1 true false }T
T{ zero sort md fa marks-of zero succ sort lost? a0 lost? -> 1 true false }T
T{ 3 nat-lit md fa marks-of 3 nat-lit fa lost? 4 nat-lit fa lost? s" 3" str-lit lost? -> 1 true false false }T
T{ a0 b0 lam fa md fa marks-of a0 b0 lam fa lost? b0 b0 lam fa lost? a0 a0 lam fa lost? a0 b0 all fa lost?
   -> 1 true false false false }T
T{ a0 b0 all md fa marks-of a0 b0 all lost? a0 a0 all lost? -> 1 true false }T
: let-e ( t v b -- e ) >r >r s" x" nm swap r> r> 0 expr-mk-let ;
T{ a0 b0 f0 let-e md fa marks-of a0 b0 f0 let-e lost? b0 b0 f0 let-e lost? a0 a0 f0 let-e lost? a0 b0 b0 let-e lost?
   -> 1 true false false false }T
: proj-e ( i e -- e' ) >r box s" S" nm swap r> expr-mk-proj ;
T{ 1 a0 proj-e md fa marks-of 1 a0 proj-e lost? 0 a0 proj-e lost? 1 b0 proj-e lost? -> 1 true false false }T
\ (An mdata inside the pattern is seen through.)
T{ a0 md fa md f0 swap app marks-of a0 fa lost? b0 fa lost? -> 2 true false }T
\ The type of a binder is matched with those alone, by lambda and Pi.
T{ a0 md b0 all marks-of a0 fa lost? a0 b0 all lost? a0 b0 lam lost? b0 a0 all lost? -> 1 false true true false }T
T{ a0 md b0 all marks-of a0 b0 all fa lost-nf? a0 b0 all lost-nf? a0 lost? -> 1 true true false }T
\ A parameter alone is any node, but for the head of a normal form; as the type of a binder
\ any such type. A free variable is itself alone.
T{ a0 0 bv md lam marks-of a0 lost? a0 lost-nf? a0 fa lost-nf? -> 1 true false true }T
T{ a0 0 bv md b0 all lam marks-of a0 fa lost? a0 b0 all lost? -> 1 false true }T
T{ s" v" fv md fa marks-of s" v" fv fa lost? s" w" fv fa lost? a0 fa lost? -> 1 true false false }T
\ An mdata around a fun, or around one applied, stops a reduction of Lean's: any node.
T{ a0 b0 lam md a0 app marks-of b0 lost? a0 b0 lam a0 app md fa marks-of b0 lost? b0 lost-nf? -> 1 true 1 true false }T
\ A `have` is noted, a plain let not; it is no other let.
: have-e ( t v b -- e ) >r >r s" x" nm swap r> r> 1 expr-mk-let ;
T{ a0 b0 f0 let-e marks-of a0 b0 f0 have-e marks-of a0 b0 f0 let-e lost? a0 a0 f0 let-e lost? a0 lost?
   -> 0 1 true false false }T
T{ a0 b0 f0 have-e fa marks-of a0 b0 f0 let-e fa lost? a0 a0 b0 f0 have-e lam marks-of -> 1 true 1 }T
\ In a term whose type is inferred the type of a fun's variable leaves its binder, that of a
\ Pi's does not.
: own-marks ( e -- n ) notes memo-free notes /memo erase  notes mdatas-of-own  notes memo-count ;
T{ a0 md b0 lam marks-of a0 lost? a0 md b0 lam own-marks a0 lost? a0 md b0 all own-marks a0 lost?
   -> 1 false 2 true 1 false }T
\ Nothing noted: nothing lost; and two terms of one hash are both kept.
T{ a0 marks-of a0 fa lost? -> 0 false }T
lf-bridge-private order+
: collided ( -- )   \ b under the place of a's hash
  a0 marks-of drop  2 1 notes memo-once drop  b0 a0 expr-hash 0 notes memo! drop
  a0 0 notes note ;
T{ collided notes memo-count a0 0 notes noted-at a0 lost? b0 lost? -> 2 2 true true true }T
\ Terms with shared parts (n + 1 is n applied to n) take time as graphs: each pair once.
: shared ( n -- e ) a0 swap 0 ?do dup dup inc swap app loop ;
T{ 18 shared md fa marks-of 18 shared false notes lost-in? alike memo-count free-alike -> 1 true 19 }T
T{ 60 shared md fa marks-of 60 shared lost? 59 shared fa lost? alike memo-live? -> 1 true false false }T
\ Nothing stays after a THROW: an argument alike, then a function too deep.
: tower ( n -- e ) a0 swap 0 ?do fa loop ;
: deep ( -- e ) 200000 tower a0 app ;
: throws? ( e -- flag ) ['] lost? catch dup if nip then 0<> ;
a0 marks-of drop   2 1 notes memo-once throw   deep 0 notes note   deep constant deep-e
T{ deep-e throws? alike memo-live? -> true false }T
T{ :noname deep-e throws? drop ; leaked-by -> 0 }T
previous
T{ :noname a0 md fa dup marks-of drop dup lost? drop dec notes memo-free ; leaked-by -> 0 }T
cr .( src/bridge/mdata.fs: all tests passed) cr
bye
