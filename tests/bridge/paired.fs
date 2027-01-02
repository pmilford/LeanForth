\ Unit tests of bridge/renamed.fs, inits.fs and paired.fs: the constants that only a text has
\ and those that only Lean's module has, equal but for the number of the command in their own
\ names; the attack of two `initialize` programs exchanged; and each of the five conditions of
\ paired.fs, held and broken.
include ../support/heap-watch.fs
include support.fs
include leaks.fs
require ../../src/bridge/paired.fs
lf-bridge-private order+
wordlist dup order+ set-current   \ the test's own names first
include module-double.fs
include quoted-names.fs

\ ---- Names, constants, and what `initialize` leaves.
: hyg ( K N x-addr x-u -- name )
  nm s" _@" nm. s" M" nm. swap nm# s" _hygCtx" nm. s" _hyg" nm. swap nm# ;
: fn ( N -- name ) 2 swap s" initFn" hyg ;                 \ the program of command N
: made ( value name -- cinfo ) type0 swap as-defn ;
: prog ( value N -- cinfo ) fn made ;
: pair ( name1 name2 -- entry ) 0 ctor-2 ;
: set ( x1 .. xn n -- a ) exprs ;
: fills ( c-addr u N -- entry ) >r nm r> fn pair ;          \ initialize NAME ← ..
: runs ( N -- entry ) fn 0 box pair ;                       \ initialize ..
: attributed ( entries builtin -- a )
  >r s" Lean.other" dotted mk-empty-array pair  s" Lean.regularInitAttr" dotted rot pair
  s" Lean.builtinInitAttr" dotted r> pair  3 set ;
: init-imported ( -- imports ) s" Init" nm import-of 1 set ;
variable header   init-imported header !
: data-of ( cinfos a -- md )
  header @ counted rot dup names-of swap mk-empty-array 0 5 1 alloc-ctor  \ ( a i ns cs x md )
  3 field! 2 field! 1 field! 0 field! 4 field! ;
: beside-with ( own own-a lean lean-a -- )   \ a: what `attributed` gives
  data-of {: own a md :}  own  md md-imports  md compare-data drop
  mk-empty-array a data-of init-entries dup compare-renamed ?dup if dec then ;
: plain ( cinfos entries -- cinfos a ) mk-empty-array attributed ;
\ Renamed, equal, different, only here, only in Lean's; and whether a text has all of Lean's.
: ways ( -- renamed equal different here lean alike? )
  cmp-renamed compared# cmp-equal compared# cmp-different compared# cmp-here compared#
  cmp-lean compared# compared-alike? ;
: p0 ( -- e ) s" p" cst ;   : p9 ( -- e ) s" q" cst ;

\ ---- Numbers and names.
: number-of ( name -- n | -1 ) command-number dup if unbox else drop -1 then ;
T{ 7 fn number-of  s" x" nm number-of  0 box number-of  7 fn s" y" nm. number-of  s" x" nm 3 nm# number-of -> 7 -1 -1 -1 -1 }T
\ Made up, but with no command's number in it: _hyg alone, or _hygCtx behind a text.
T{ s" x" nm s" _hyg" nm. 3 nm# number-of  s" x" nm s" _hygCtx" nm. s" _hyg" nm. 3 nm# number-of -> -1 -1 }T
\ The last command's, of a name that was made up from a made-up one.
: twice ( N1 N2 -- name ) >r fn s" M" nm. r> nm# s" _hygCtx" nm. s" _hyg" nm. 3 nm# ;
T{ 7 8 twice number-of -> 8 }T
T{ renaming-new 1 box 2 box goes+  3 box 3 box goes+  1 box 2 box goes+  1 box 4 box goes+  5 box 2 box goes+  3 box 6 box goes+  6 box 3 box goes+  renaming# -> true true true false false false false 2 }T
T{ 1 fn 2 fn name-renamed?  2 fn 1 fn name-renamed?  1 fn 1 fn name-renamed?  2 fn 2 fn name-renamed? -> true false false false }T
T{ 3 fn 3 fn name-renamed?  4 fn 4 fn name-renamed?  4 fn 5 fn name-renamed?  ' name-renamed? 4 fn 5 fn rot loosely  4 fn 5 fn name-renamed? -> true true false true false }T
T{ 1 4 twice 2 4 twice name-renamed?  1 4 twice 1 4 twice name-renamed?  4 1 twice 4 2 twice name-renamed? -> true false true }T
\ K, the module, the first part and a plain number are none of them.
T{ 3 1 s" initFn" hyg 2 fn name-renamed?  2 1 s" other" hyg 2 fn name-renamed?  s" x" nm 1 nm# s" x" nm 2 nm# name-renamed?  s" x" nm s" x" nm name-renamed?  s" x" nm 0 box name-renamed? -> false false false true false }T
T{ 1 renaming-cut 3 fn 3 fn name-renamed?  3 box 6 box goes+ renaming# -> true true 2 }T
\ A variable's name: the commands' numbers go as they do; two others that meet go together,
\ each with one, there alone; and a number that is an object of its own is not remembered.
T{ 3 fn 6 fn variable-renamed?  3 fn 4 fn variable-renamed?  7 fn 6 fn variable-renamed? -> true false false }T
T{ 7 fn 8 fn variable-renamed?  7 fn 8 fn variable-renamed?  7 fn 9 fn variable-renamed?  9 fn 8 fn variable-renamed?  7 fn 7 fn variable-renamed? -> true true false false false }T
T{ 7 fn 8 fn name-renamed?  7 fn 7 fn name-renamed?  renaming# -> false true 2 }T
: hyg-huge ( c-addr u -- name )
  cstr-to-nat >r s" x" nm s" _@" nm. r> name-mk-num s" _hygCtx" nm. s" _hyg" nm. 2 nm# ;
: a-huge ( -- name ) s" 99999999999999999999" hyg-huge ;   : b-huge ( -- name ) s" 99999999999999999998" hyg-huge ;
T{ a-huge a-huge variable-renamed?  a-huge b-huge variable-renamed?  renames rn-met slab-count -> true false 1 }T
T{ renaming-new 7 fn 9 fn variable-renamed? -> true }T
renaming-free

\ ---- One command, and its number.
T{ p0 1 prog 1 set  s" small" 1 fills 1 set plain  p0 2 prog 1 set  s" small" 2 fills 1 set plain  beside-with ways -> 1 0 0 0 0 true }T
T{ compared-same? -> false }T
\ The number of a constant that both have is not free for another.
T{ p0 1 prog p9 5 prog 2 set  5 runs 1 runs 2 set plain  p0 5 prog p9 2 prog 2 set  5 runs 2 runs 2 set plain  beside-with ways -> 0 0 1 1 1 false }T
\ Without the entries of one side nothing is renamed.
: no-entries ( -- a ) mk-empty-array p0 2 set ;
T{ p0 1 prog 1 set  s" small" 1 fills 1 set plain  p0 2 prog 1 set no-entries beside-with ways -> 0 0 0 1 1 false }T
T{ p0 1 prog 1 set no-entries  p0 2 prog 1 set  s" small" 2 fills 1 set plain  beside-with ways -> 0 0 0 1 1 false }T

\ Nor where the file does not import Init: Lean.Name.mkNum can be another's there.
mk-empty-array header !
T{ p0 1 prog 1 set  s" small" 1 fills 1 set plain  p0 2 prog 1 set  s" small" 2 fills 1 set plain  beside-with ways -> 0 0 0 1 1 false }T
init-imported header !

\ ---- The attack: two programs exchanged, the constants all alike but for their numbers.
\ initialize small ← p, initialize large ← q; the text has small ← q and large ← p.
: two-programs ( value1 N1 value2 N2 -- cinfos a )   \ small gets the first, large the second
  {: v n w m :}  v n prog w m prog 2 set  s" small" n fills s" large" m fills 2 set plain ;
T{ p0 11 p9 12 two-programs  p0 21 p9 22 two-programs beside-with ways -> 2 0 0 0 0 true }T
T{ p9 11 p0 12 two-programs  p0 21 p9 22 two-programs beside-with ways -> 0 0 0 2 2 false }T
\ Of one value both: which is which stands in the entries alone.
T{ p0 11 p0 12 two-programs  p0 21 p0 22 two-programs beside-with ways -> 2 0 0 0 0 true }T
\ The same two with their numbers exchanged is no attack: each still fills its own.
T{ p0 22 p9 21 two-programs  p0 21 p9 22 two-programs beside-with compared-alike? -> false }T

\ ---- 2: where two could be the one, each is different.
T{ p0 11 prog p0 12 prog 2 set  11 runs 12 runs 2 set plain  p0 21 prog p0 22 prog 2 set  21 runs 22 runs 2 set plain  beside-with ways -> 0 0 2 0 2 false }T
T{ p0 11 prog p0 12 prog 2 set  11 runs 12 runs 2 set plain  p0 21 prog 1 set  21 runs 1 set plain  beside-with ways -> 0 0 2 0 1 false }T

\ (A command beside them that can be only one keeps its answer.)
: no-inits ( -- a ) mk-empty-array mk-empty-array attributed ;
T{ p0 11 prog p0 12 prog p9 13 prog 3 set  no-inits  p0 21 prog p0 22 prog p9 23 prog 3 set  no-inits  beside-with ways -> 1 0 2 0 2 false }T

\ ---- 1, asked last of all the pairs together: command 1 of the text and 2 of Lean's are a
\ pair, where N already goes with N'. (could-be-one? lets no such pair in; the last look
\ does not lean on that.)
: judged ( N N' -- flag )
  tallies-new  mk-empty-array no-inits data-of init-entries dup pairing-begun cp cp-inits !
  1 box pg pg-own slab-push ?room  2 box pg pg-lean slab-push ?room  0 0 pg pg-maybe slab-2push ?room
  box swap box swap goes+ drop  pairing-judged  pg pg-good @  pairing-free compare-free ;
T{ 1 2 judged  1 3 judged  3 2 judged  3 4 judged -> true false false true }T

\ ---- 3: all else exactly: value, type, kind of constant, K, a variable's name, a name that is data.
: one-each ( cinfo1 cinfo2 -- ) >r 1 set 1 runs 1 set plain  r> 1 set 2 runs 1 set plain beside-with ;
T{ p0 1 prog p9 2 prog one-each ways -> 0 0 0 1 1 false }T
T{ p0 1 prog  p0 A 2 fn as-defn one-each ways -> 0 0 0 1 1 false }T
T{ p0 3 1 s" initFn" hyg made  p0 2 prog one-each ways -> 0 0 0 1 1 false }T
: lam-n ( name -- e ) prop 0 bv 0 expr-mk-lambda ;
: v-of ( K N -- name ) s" v" hyg ;
T{ 9 1 v-of lam-n 1 prog  9 2 v-of lam-n 2 prog one-each ways -> 1 0 0 0 0 true }T
T{ 9 1 v-of lam-n 1 prog  8 2 v-of lam-n 2 prog one-each ways -> 0 0 0 1 1 false }T
\ (Of a variable the number can be a further one; not where it is data, nor K.)
T{ 9 3 v-of lam-n 1 prog  9 4 v-of lam-n 2 prog one-each ways -> 1 0 0 0 0 true }T
T{ 9 3 v-of lam-n 1 prog  8 4 v-of lam-n 2 prog one-each ways  9 3 q 1 prog  9 4 q 2 prog one-each ways -> 0 0 0 1 1 false 0 0 1 0 1 false }T
: lam-of ( name e -- e' ) >r prop r> 0 expr-mk-lambda ;
T{ 9 3 v-of 9 3 q lam-of 1 prog  9 4 v-of 9 4 q lam-of 2 prog one-each ways -> 0 0 1 0 1 false }T
: lams ( N N' -- e ) 9 swap v-of p0 lam-of  9 rot v-of swap lam-of ;
T{ 3 3 lams 1 prog  4 4 lams 2 prog one-each ways  3 4 lams 1 prog  4 3 lams 2 prog one-each ways -> 1 0 0 0 0 true 1 0 0 0 0 true }T
T{ 3 3 lams 1 prog  4 5 lams 2 prog one-each ways  3 4 lams 1 prog  5 5 lams 2 prog one-each ways -> 0 0 1 0 1 false 0 0 1 0 1 false }T
T{ 9 3 v-of lam-n 1 prog  9 3 v-of lam-n 2 prog one-each ways -> 1 0 0 0 0 true }T
T{ 9 1 q 1 prog  9 2 q 2 prog one-each ways -> 1 0 0 0 0 true }T
T{ 9 1 q 1 prog  9 1 q 2 prog one-each ways  9 1 q 1 prog  8 2 q 2 prog one-each ways -> 0 0 0 1 1 false 0 0 0 1 1 false }T
\ A kind of constant with more than these parts is in no pair, however alike.
: a-quot ( N -- cinfo ) fn none type0 cval 0 1 1 alloc-ctor 0 field! 1 cells 0 flag-at info-quot cinfo-new ;
T{ renaming-new 1 box 2 box goes+  1 a-quot 2 a-quot 2dup ' expr-equal same? -rot objects-renamed? -> true true false }T
renaming-free
\ A constant that names another of them.
: c-of ( N -- e ) fn 0 box expr-mk-const ;
: chain ( N1 N2 of -- cinfos a )   \ N2's value names N1, or what of says
  {: n m k :}  p0 n prog k c-of m prog 2 set  n runs m runs 2 set plain ;
T{ 11 12 11 chain  21 22 21 chain beside-with ways -> 2 0 0 0 0 true }T
T{ 11 12 12 chain  21 22 21 chain beside-with compared-alike? -> false }T

\ The same two constants as objects and as lines, with 1 for 2 and 5 for 5: one answer.
: two-ways ( cinfo1 cinfo2 -- flag same? )
  renaming-new 1 box 2 box goes+ drop  5 box 5 box goes+ drop
  2dup objects-renamed? {: c1 c2 f :}
  staged-new  c1 c2 2 set staged-cinfos ok? 0= abort" not staged"
  renaming-new 1 box 2 box goes+ drop  5 box 5 box goes+ drop  f  0 1 staged-renamed? f = ;
: prog-1 ( value -- cinfo ) 1 prog ;   : prog-2 ( value -- cinfo ) 2 prog ;
T{ p0 prog-1 p0 prog-2 two-ways  p0 prog-1 p9 prog-2 two-ways  p0 prog-1 p0 A 2 fn as-defn two-ways -> true true false true false true }T
T{ 9 1 v-of lam-n prog-1  9 2 v-of lam-n prog-2 two-ways  9 1 v-of lam-n prog-1  8 2 v-of lam-n prog-2 two-ways -> true true false true }T
\ (A name of the same number on both sides is another one, where the number goes with 2.)
T{ 9 1 v-of lam-n prog-1  9 1 v-of lam-n prog-2 two-ways  9 5 v-of lam-n prog-1  9 5 v-of lam-n prog-2 two-ways -> false true true true }T
\ Further numbers of variables, as above.
T{ 3 3 lams prog-1  4 4 lams prog-2 two-ways  3 3 lams prog-1  4 5 lams prog-2 two-ways  3 4 lams prog-1  5 5 lams prog-2 two-ways -> true true false true false true }T
T{ 9 3 v-of 9 3 q lam-of prog-1  9 4 v-of 9 4 q lam-of prog-2 two-ways -> false true }T
T{ 9 1 q prog-1  9 2 q prog-2 two-ways  9 1 q prog-1  9 1 q prog-2 two-ways  9 5 q prog-1  9 5 q prog-2 two-ways -> true true false true true true }T
T{ 1 c-of prog-1  2 c-of prog-2 two-ways  1 c-of prog-1  1 c-of prog-2 two-ways  5 c-of prog-1  5 c-of prog-2 two-ways -> true true false true true true }T
\ Under an application, a function's type, a `let` and a projection.
: wrapped ( e -- e' ) p9 swap app ;
: let-in ( e -- e' ) >r s" x" nm prop r> 0 bv 0 expr-mk-let ;
T{ 1 c-of wrapped prog-1  2 c-of wrapped prog-2 two-ways  1 c-of wrapped prog-1  1 c-of wrapped prog-2 two-ways -> true true false true }T
T{ 1 c-of let-in prog-1  2 c-of let-in prog-2 two-ways  1 c-of let-in prog-1  1 c-of let-in prog-2 two-ways -> true true false true }T
: proj ( e -- e' ) >r s" S" nm 0 box r> expr-mk-proj ;
T{ 1 c-of proj prog-1  2 c-of proj prog-2 two-ways  1 c-of proj prog-1  1 c-of proj prog-2 two-ways -> true true false true }T
\ Other levels, other hints, another kind of constant; axioms; names in `all`.
: c-at ( N u -- e ) >r fn r> 0 box swap 0 ?do level-mk-succ loop 0 box list-cons expr-mk-const ;
T{ 1 0 c-at prog-1  2 0 c-at prog-2 two-ways  1 0 c-at prog-1  2 1 c-at prog-2 two-ways -> true true false true }T
: axiom-of ( N -- cinfo ) >r r> fn none type0 cval 0 axiom-val 0 decl ci ;
T{ 1 axiom-of 2 axiom-of two-ways  1 axiom-of p0 prog-2 two-ways -> true true false true }T
\ The names of its levels: the same, others, none.
: levelled ( N names -- cinfo ) >r fn r> type0 cval 0 axiom-val 0 decl ci ;
T{ 1 s" u" one levelled 2 s" u" one levelled two-ways  1 s" u" one levelled 2 s" v" one levelled two-ways  1 s" u" one levelled 2 none levelled two-ways
   -> true true false true false true }T
: theorem-of ( N all -- cinfo ) {: n l :} n fn none A cval p0 l thm-val 2 decl ci ;
: names-of-2 ( N1 N2 -- list ) fn 0 box list-cons swap fn swap list-cons ;
T{ 1 1 5 names-of-2 theorem-of 2 2 5 names-of-2 theorem-of two-ways  1 1 5 names-of-2 theorem-of 2 5 2 names-of-2 theorem-of two-ways
   -> true true false true }T
renaming-free staged-free

\ ---- 4: the list of `initialize`, entry by entry, in its order.
T{ p0 11 prog p9 12 prog 2 set  12 runs 11 runs 2 set plain  p0 21 prog p9 22 prog 2 set  21 runs 22 runs 2 set plain  beside-with ways -> 0 0 2 0 2 false }T
T{ p0 1 prog 1 set  s" small" 1 fills 1 set plain  p0 2 prog 1 set  s" large" 2 fills 1 set plain  beside-with ways -> 0 0 0 1 1 false }T
T{ p0 1 prog 1 set  1 runs 1 set plain  p0 2 prog 1 set  mk-empty-array plain  beside-with ways -> 0 0 0 1 1 false }T
T{ p0 1 prog 1 set  mk-empty-array plain  p0 2 prog 1 set  2 runs 1 set plain  beside-with ways -> 0 0 0 1 1 false }T
\ An entry more that names none of them; one of builtin_init instead of init.
T{ p0 1 prog 1 set  1 runs s" a" nm s" b" nm pair 2 set plain  p0 2 prog 1 set  2 runs 1 set plain  beside-with ways -> 0 0 1 0 1 false }T
T{ p0 1 prog 1 set  mk-empty-array 1 runs 1 set attributed  p0 2 prog 1 set  2 runs 1 set plain  beside-with ways -> 0 0 1 0 1 false }T
T{ p0 1 prog 1 set  mk-empty-array 1 runs 1 set attributed  p0 2 prog 1 set  mk-empty-array 2 runs 1 set attributed  beside-with ways -> 1 0 0 0 0 true }T

\ The list alone, where no constant is of the class: @[init p] opaque a.
: a-b ( -- cinfos ) p0 s" a" nm made p9 s" b" nm made 2 set ;
: filled ( c-addr u c-addr2 u2 -- entry ) 2>r nm 2r> nm pair ;
: a-by-p ( -- entry ) s" a" s" p" filled ;   : b-by-q ( -- entry ) s" b" s" q" filled ;
: a-by-q ( -- entry ) s" a" s" q" filled ;   : b-by-p ( -- entry ) s" b" s" p" filled ;
: list-ways ( own lean -- equal how alike? )
  2>r a-b 2r@ drop  a-b 2r> nip beside-with cmp-equal compared# compared-inits compared-alike? ;
: listed ( entry1 entry2 -- a ) 2 set mk-empty-array attributed ;
T{ a-by-p b-by-q listed a-by-p b-by-q listed list-ways -> 2 inits-one true }T
T{ a-by-q b-by-p listed a-by-p b-by-q listed list-ways -> 2 inits-other false }T
T{ b-by-q a-by-p listed a-by-p b-by-q listed list-ways -> 2 inits-other false }T
T{ no-inits no-inits list-ways  no-inits a-by-p b-by-q listed list-ways  a-by-p b-by-q listed no-inits list-ways -> 2 inits-one true 2 inits-other false 2 inits-other false }T
T{ mk-empty-array a-by-p 1 set attributed  a-by-p 1 set mk-empty-array attributed list-ways -> 2 inits-other false }T
\ A list that could not be had is none that is the same.
T{ no-entries a-by-p b-by-q listed list-ways  a-by-p b-by-q listed no-entries list-ways -> 2 inits-unread false 2 inits-unread false }T
\ A file without Init is asked too.
mk-empty-array header !
T{ a-by-p b-by-q listed a-by-p b-by-q listed list-ways  a-by-q b-by-p listed a-by-p b-by-q listed list-ways -> 2 inits-one true 2 inits-other false }T
init-imported header !
\ Beside a pair of the class it is held under the renaming.
T{ p0 11 p9 12 two-programs  p0 21 p9 22 two-programs beside-with compared-inits -> inits-one }T
T{ p9 11 p0 12 two-programs  p0 21 p9 22 two-programs beside-with compared-inits -> inits-other }T

\ ---- 5: a name that a person wrote; and a command with a constant more.
T{ p0 s" a" nm made 1 set mk-empty-array plain  p0 s" b" nm made 1 set mk-empty-array plain  beside-with ways -> 0 0 0 1 1 false }T
: ext ( N -- cinfo ) >r p9 3 r> s" ext" hyg made ;
T{ p0 1 prog 1 ext 2 set  1 runs 1 set plain  p0 2 prog 2 ext 2 set  2 runs 1 set plain  beside-with ways -> 2 0 0 0 0 true }T
T{ p0 1 prog 1 ext 2 set  1 runs 1 set plain  p0 2 prog 1 set  2 runs 1 set plain  beside-with ways -> 0 0 0 2 1 false }T
T{ p0 1 prog 1 set  1 runs 1 set plain  p0 2 prog 2 ext 2 set  2 runs 1 set plain  beside-with ways -> 0 0 0 1 2 false }T
\ A number that both files have in a name goes with itself, and with no other then.
T{ p0 5 prog 1 ext 2 set no-inits  p0 5 prog 5 ext 2 set no-inits  beside-with ways -> 0 1 0 1 1 false }T
\ Beside a constant that differs in earnest the class still says its own.
T{ p0 1 prog p0 s" a" nm made 2 set 1 runs 1 set plain  p0 2 prog p9 s" a" nm made 2 set 2 runs 1 set plain  beside-with ways -> 1 0 1 0 0 false }T

\ ---- The entries of a module's data that is no writer's.
: entries? ( a -- flag ) mk-empty-array swap data-of init-entries dup if dec true then ;
T{ mk-empty-array entries?  p0 entries?  p0 1 set entries?  s" x" nm p0 pair 1 set entries?  p0 1 set mk-empty-array attributed entries?  mk-empty-array p0 1 set attributed entries?  0 box mk-empty-array pair 1 set entries?
   -> true false false false false false true }T

\ ---- Everything is given back: two files made once, compared again and again.
p0 11 p9 12 two-programs 2constant text-made   p0 21 p9 22 two-programs 2constant lean-made
: data-held ( 2: cinfos a -- md ) over inc dup inc data-of ;
text-made data-held constant text-md   lean-made data-held constant lean-md
: compared-once ( -- )
  text-made drop lean-md md-imports lean-md compare-data drop
  text-md init-entries dup compare-renamed dec  compare-free ;
T{ ' compared-once leaked-by -> 0 }T
\ And the two names made for a question, whether it is asked or one of them is none.
1 2 q constant q12   1 3 q constant q13   prop constant no-quote
: names-asked ( e1 e2 -- ) ['] quoted-name 2each ['] name-renamed? both-asked if drop then ;
: both-quoted ( -- ) q12 q13 names-asked ;
: one-quoted ( -- ) q12 no-quote names-asked ;
: other-quoted ( -- ) no-quote q13 names-asked ;
T{ ' both-quoted leaked-by  ' one-quoted leaked-by  ' other-quoted leaked-by -> 0 0 0 }T
T{ pg pg-own slab-live?  pg pg-maybe slab-live?  renames rn-pairs slab-live?  cp @ -> false false false 0 }T
cr .( bridge/paired: done) cr bye
