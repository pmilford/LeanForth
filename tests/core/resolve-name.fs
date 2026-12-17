\ Tests of src/core/resolve-name.fs (converter batch 1d, review of
\ converter slices 1b-1c H1 and H3): Lean's resolveGlobalName over name
\ texts, by the classes of docs/development/TEST_COVERAGE_REVIEW.md:
\ outcomes (each step's answer, rn-absent, rn-ambiguous, rn-short,
\ rn-long, rn-bad-open), the protected rule, _root_, the opens (plain,
\ hiding names and explicit: Lean's OpenDecl, converter fix round after
\ the 1d-1e review, H1), the aliases of `export` (converter batch 1e:
\ through a namespace, an open and the root; a protected target skipped
\ for a short name), malformed input (empty and over-long names),
\ interfaces (the stack effects, the answer valid until the next call),
\ and rn-rooted? and rn-unrooted. The world: a table of names and their
\ kinds, the opens and the aliases.
include ../support/tester.fs
require ../../src/core/resolve-name.fs
decimal

\ The constants: a name and its kind, one a line.
create world 64 cells allot  variable world#
: entry ( i -- addr ) 3 * cells world + ;
: c: ( kind "name" -- ) world# @ entry >r parse-name save-mem r@ 2! r> 2 cells + ! 1 world# +! ;
: kind-of ( c-addr u -- kind )
  world# @ 0 ?do 2dup i entry 2@ compare 0= if 2drop i entry 2 cells + @ unloop exit then loop
  2drop rn-none ;
rn-plain c: Foo.bar          rn-plain c: Foo.Sub.x      rn-protected c: Foo.min
rn-plain c: Baz.bar          rn-unknown c: Lib.succ     rn-plain c: min
rn-plain c: Foo.Foo.only     rn-plain c: Foo.only       rn-plain c: bar
rn-unknown c: Lib.Deep.z     rn-plain c: Sub.x          rn-plain c: Baz.qux
rn-plain c: Baz.qux.deep
rn-plain c: Baz.quxq.deep   \ q of qq.deep is not the part q

\ The opens: up to four plain namespaces, one hiding up to three names,
\ and up to two explicit ones (the namespace, the name in it, the name
\ it is opened as).
create opens 8 cells allot  variable opens#
: open: ( "name" -- ) parse-name save-mem opens opens# @ 2* cells + 2! 1 opens# +! ;
create hiding 8 cells allot  variable hiding#   \ the namespace, then the names
: hiding: ( "name" "names" -- )
  0 hiding# ! begin parse-name dup while
    save-mem hiding hiding# @ 2* cells + 2! 1 hiding# +! repeat 2drop ;
create explicits 12 cells allot  variable explicits#
: explicit: ( "name" "from" "to" -- )
  explicits explicits# @ 6 * cells + 3 0 do parse-name save-mem 2 pick 2! 2 cells + loop drop
  1 explicits# +! ;
: no-opens ( -- ) 0 opens# ! 0 hiding# ! 0 explicits# ! ;
no-opens
: each-open ( -- )
  opens# @ 0 ?do i 2* cells opens + 2@ rn-open loop
  hiding# @ ?dup if hiding swap rn-open-hiding then
  explicits# @ 0 ?do i 6 * cells explicits + rn-open-explicit loop ;
\ The aliases: a name and its target, the target's kind from the world.
create aliases 32 cells allot  variable aliases#   \ up to eight
: alias: ( "name" "target" -- )
  aliases aliases# @ 4 * cells + parse-name save-mem 2 pick 2! parse-name save-mem rot
  2 cells + 2! 1 aliases# +! ;
: no-aliases ( -- ) 0 aliases# ! ;
: alias-at ( i -- addr ) 4 * cells aliases + ;
: alias-give ( c-addr u i -- c-addr u )
  >r 2dup r@ alias-at 2@ compare if r> drop exit then
  r> alias-at 2 cells + 2@ 2dup kind-of rn-alias ;
: each-alias ( c-addr u -- ) aliases# @ 0 ?do i alias-give loop 2drop ;
create env /rn-env allot  ' kind-of ' each-open ' each-alias env rn-env!
: res ( t-addr t-u p-addr p-u -- c-addr u 0 | why ) env rn-resolve ;
: res= ( t-addr t-u p-addr p-u c-addr u -- flag ) 2>r res if 2r> 2drop false else 2r> compare 0= then ;

\ ---- rn-rooted?, rn-unrooted.
T{ s" _root_.x" rn-rooted? s" _root_" rn-rooted? s" x" rn-rooted? -> true false false }T
T{ s" _root_.x.y" rn-unrooted s" x.y" compare s" x" rn-unrooted s" x" compare -> 0 0 }T

\ ---- 2. The namespaces, innermost first: the first that has the name.
no-opens
T{ s" bar" s" Foo" s" Foo.bar" res= -> true }T
T{ s" Sub.x" s" Foo" s" Foo.Sub.x" res= -> true }T
\ A dotted name in Foo.Sub: Foo.Sub.Sub.x is none, Foo.Sub.x is (the
\ namespace around), before Sub.x at the root.
T{ s" Sub.x" s" Foo.Sub" s" Foo.Sub.x" res= -> true }T
\ Foo.Foo.only before Foo.only: the innermost namespace's.
T{ s" Foo.only" s" Foo" s" Foo.Foo.only" res= -> true }T
\ ---- The protected rule: Foo.min skipped for the short min, which the
\ root then gives; as a dotted name it is found.
T{ s" min" s" Foo" s" min" res= -> true }T
T{ s" Foo.min" 0 0 s" Foo.min" res= -> true }T
\ A short name reaching a constant of unknown protection: rn-short,
\ through a namespace and through an open; dotted, found.
T{ s" succ" s" Lib" res -> rn-short }T
T{ s" Deep.z" s" Lib" s" Lib.Deep.z" res= -> true }T
open: Lib
T{ s" succ" 0 0 res -> rn-short }T
T{ s" Lib.succ" 0 0 s" Lib.succ" res= -> true }T
no-opens
\ ---- 3. A dotted name itself, before the opens.
open: Foo
T{ s" Sub.x" 0 0 s" Sub.x" res= -> true }T
\ ---- 4. The root and the opens: one constant, or ambiguous.
no-opens open: Baz
T{ s" bar" 0 0 res -> rn-ambiguous }T
no-opens open: Foo open: Baz
T{ s" bar" s" Nope" res -> rn-ambiguous }T
no-opens open: Foo
T{ s" only" 0 0 s" Foo.only" res= -> true }T
\ The same constant twice is one: Foo open twice.
open: Foo
T{ s" only" 0 0 s" Foo.only" res= -> true }T
no-opens
\ ---- 4. `open O hiding ..`: O.T unless T is hidden (Lean's exs.contains
\ id); the others still found; a name hidden that is no constant of O
\ stops (Lean's open fails), as does one past rn-capacity.
hiding: Baz bar
T{ s" bar" 0 0 s" bar" res= s" qux" 0 0 s" Baz.qux" res= -> true true }T
no-opens hiding: Baz qux bar
T{ s" bar" 0 0 s" bar" res= s" qux" 0 0 res -> true rn-absent }T
\ Only the name itself is hidden: qux.deep is not qux.
T{ s" qux.deep" 0 0 s" Baz.qux.deep" res= -> true }T
no-opens hiding: Baz zork
T{ s" bar" 0 0 res -> rn-bad-open }T
\ Steps 1-3 never read the opens: a dotted constant found first.
T{ s" Sub.x" 0 0 s" Sub.x" res= -> true }T
no-opens hiding: Foo bar
open: Baz
T{ s" bar" 0 0 res -> rn-ambiguous }T
no-opens
\ ---- 4. `open O (a)`, `open O renaming a -> b`: O.a for b, taken
\ whatever its protection; O.a.R for b.R when a constant, a prefix by
\ parts only; a name opened that is no constant of O stops every name
\ that reaches the opens (Lean's open fails), one found before them not.
explicit: Foo only only
T{ s" only" 0 0 s" Foo.only" res= -> true }T
no-opens explicit: Foo min fm
T{ s" fm" 0 0 s" Foo.min" res= s" min" 0 0 s" min" res= -> true true }T
no-opens explicit: Foo bar bar
T{ s" bar" 0 0 res -> rn-ambiguous }T
no-opens explicit: Baz qux q
T{ s" q" 0 0 s" Baz.qux" res= s" q.deep" 0 0 s" Baz.qux.deep" res= -> true true }T
T{ s" q.none" 0 0 res s" qq.deep" 0 0 res s" qux" 0 0 res -> rn-absent rn-absent rn-absent }T
explicit: Foo zork z
T{ s" z" 0 0 res s" z.deep" 0 0 res s" w" 0 0 res -> rn-bad-open rn-bad-open rn-bad-open }T
\ A stop made by an open before (a hidden name no constant) is kept.
no-opens hiding: Baz zork
explicit: Foo only only
T{ s" only" 0 0 res -> rn-bad-open }T
T{ s" Sub.x" 0 0 s" Sub.x" res= -> true }T
no-opens
\ ---- 1. _root_: the name itself, never the namespace's.
T{ s" _root_.bar" s" Foo" s" bar" res= -> true }T
T{ s" _root_.only" s" Foo" res -> rn-absent }T
\ ---- Absent, empty and over-long names.
T{ s" zork" s" Foo" res -> rn-absent }T
T{ s" " s" Foo" res -> rn-absent }T
create long 300 allot  long 300 char a fill
T{ long 300 0 0 res -> rn-long }T
T{ long 200 long 100 res -> rn-long }T
\ ---- The aliases (getAliases): of P.T in a namespace, of O.T for an open
\ O, of T at the root; a protected target is skipped for a one-part T, and
\ taken for a dotted one; an alias and a constant of one level are two.
no-aliases alias: Foo.tail Baz.bar  alias: Lib.m Foo.min  alias: top Foo.only
T{ s" tail" s" Foo" s" Baz.bar" res= -> true }T
open: Foo
T{ s" tail" 0 0 s" Baz.bar" res= -> true }T
no-opens
T{ s" top" 0 0 s" Foo.only" res= -> true }T
T{ s" m" s" Lib" res -> rn-absent }T
T{ s" Lib.m" 0 0 s" Foo.min" res= -> true }T
alias: Sub.y Foo.min
T{ s" Sub.y" s" Foo" s" Foo.min" res= -> true }T
alias: Foo.bar Baz.bar
T{ s" bar" s" Foo" res -> rn-ambiguous }T
\ An alias whose target is longer than rn-capacity (the caller's data):
\ rn-long, the answer never written past (review of batches 1d-1e, M1);
\ one of rn-capacity characters is taken.
create big 600 allot  big 600 char Q fill
: big-alias ( u -- ) >r no-aliases s" lng" aliases 2! big r> aliases 2 cells + 2! 1 aliases# ! ;
600 big-alias
T{ s" lng" 0 0 res -> rn-long }T
T{ 9 s" lng" 0 0 res drop -> 9 }T
rn-capacity big-alias
T{ s" lng" 0 0 res rot drop -> rn-capacity 0 }T
no-aliases
\ The same target as the constant itself is one candidate.
no-aliases alias: Foo.bar Foo.bar
T{ s" bar" s" Foo" s" Foo.bar" res= -> true }T
no-aliases
\ ---- Interfaces: the stack below is left as it was, the answer valid
\ until the next call.
T{ 7 s" bar" s" Foo" res drop 2drop -> 7 }T
: kept-after ( -- flag ) \ a second call overwrites the first answer
  s" bar" s" Foo" res drop 2>r s" min" 0 0 res drop 2drop 2r> s" Foo.bar" compare 0<> ;
T{ kept-after -> true }T

\ ---- rn-namespace: Lean's resolveNamespaceUsingScope?. The namespaces
\ are the prefixes of the world's names (A.B.c makes A and A.B).
: below? ( s-addr s-u c-addr u -- flag ) \ c is s.more
  2over nip over < 0= if 2drop 2drop false exit then
  over 3 pick + c@ [char] . = >r drop over compare 0= r> and ;
: world-space? ( c-addr u -- flag )
  world# @ 0 ?do 2dup i entry 2@ below? if 2drop true unloop exit then loop 2drop false ;
: nsp ( n-addr n-u p-addr p-u -- c-addr u true | false ) ['] world-space? rn-namespace ;
: nsp= ( n-addr n-u p-addr p-u c-addr u -- flag ) 2>r nsp if 2r> compare 0= else 2r> 2drop false then ;
T{ s" Foo" world-space? s" Foo.Sub" world-space? s" Foo.bar" world-space? s" Fo" world-space?
   -> true true false false }T
\ P.N innermost first, then each namespace around; N at the root last.
T{ s" Sub" s" Foo" s" Foo.Sub" nsp= -> true }T
T{ s" Foo" s" Foo" s" Foo.Foo" nsp= -> true }T
T{ s" Sub" s" Foo.Sub" s" Foo.Sub" nsp= -> true }T
T{ s" Foo" s" Baz" s" Foo" nsp= -> true }T
T{ s" Deep" s" Lib.Deep" s" Lib.Deep" nsp= -> true }T
\ _root_.N: N at the root only; a name that is no namespace: none.
T{ s" _root_.Foo" s" Foo" s" Foo" nsp= -> true }T
T{ s" _root_.Sub" s" Foo" s" Sub" nsp= -> true }T
T{ s" Bar" s" Foo" nsp -> false }T
T{ s" bar" s" Foo" nsp -> false }T
T{ s" Nope" s" Foo.Sub" nsp -> false }T
\ The stack below is left as it was; the xt is the caller's each call.
: nsp-kept ( x c-addr u p-addr p-u -- x flag ) nsp >r 2drop r> ;
T{ 9 s" Sub" s" Foo" nsp-kept -> 9 true }T
: never ( c-addr u -- flag ) 2drop false ;
T{ s" Foo" 0 0 ' never rn-namespace -> false }T
bye
