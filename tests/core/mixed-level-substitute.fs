include ../support/tester.fs
include ../support/heap-watch.fs
require ../../src/core/constant-references.fs
require ../../src/core/constant-term-boundary.fs
require ../../src/core/generation-handles.fs
require ../../src/core/level-scope.fs
require ../../src/core/levels.fs
require ../../src/core/literals.fs
require ../../src/core/names.fs
require ../../src/core/symbolic-session.fs
require ../../src/core/tagged-sort-boundary.fs
require ../../src/core/terms.fs
require ../../src/kernel/mixed-level-substitute.fs
require ../support/store-faults.fs

\ The rows count the nodes each substitution makes and gives back, the
\ same substitution again included: hash-consing (compact-store plan
\ steps S3, S4) is off.
false lf-term-sharing!
create formals 2 cells allot
create actuals 4 cells allot
create args 4 cells allot
variable fixture-root variable root-id variable cref-id
variable result variable result-id variable constant-id
: pair! ( index addr -- ) >r dup r@ ! lf-level-identity 0= abort" identity" r> cell+ ! ;
: setup ( -- )
  lf-name-reset lf-level-reset lf-term-reset lf-lscope-context-reset lf-cref-reset
  11 lf-lscope-context-add 0= abort" context"
  22 lf-lscope-context-add 0= abort" context"
  33 lf-lscope-context-add 0= abort" context"
  lf-ssession-begin 0= abort" session"
  0 s" C" lf-name-str 0= abort" name" drop
  11 lf-level-param 0= abort" p" drop
  22 lf-level-param 0= abort" q" drop
  33 lf-level-param 0= abort" x" drop
  1 2 lf-level-max 0= abort" max" drop
  11 formals ! 22 formals cell+ !
  2 actuals pair! 3 actuals 2 cells + pair!
  4 args pair! 2 args 2 cells + pair!
  0 lf-name-generation @ args 2 lf-cref-new 0= abort" cref" cref-id ! drop
  0 cref-id @ lf-cterm-new 0= abort" const" constant-id ! drop
  1 dup lf-level-identity 0= abort" level" lf-hterm-sort 0= abort" sort"
  result-id ! result !
  0 constant-id @ 0 constant-id @ lf-hterm-app 0= abort" inner"
  result @ result-id @ lf-hterm-app 0= abort" app" root-id ! fixture-root ! ;
setup
: run-substitution ( fuel -- index id 0 | status )
  >r fixture-root @ root-id @ formals actuals 2 r> lf-mixed-level-substitute ;
T{ 500 run-substitution -> 7 term-serial outcome-ok }T
T{ 7 term-serial 500 lf-cterm-check -> outcome-ok }T
\ Made depth first, as the walk returns: the constant 4, app C C 5, the Sort 6.
T{ 7 lf-term-read -> lf-tag-app 5 6 true }T
T{ 5 lf-term-read -> lf-tag-app 4 4 true }T
T{ 4 lf-term-read -> lf-tag-constant 1 0 true }T
T{ 1 lf-cref-serial @ 0 lf-cref-level -> 5 level-serial true }T
T{ 5 lf-level-read -> lf-level-tag-max 2 3 true }T
T{ 1 lf-cref-serial @ 1 lf-cref-level -> 3 3 lf-level-identity drop true }T
\ The source audit alone, as mixed-signature-audit runs it, against the
\ formals 11 and 22. Term 3 = app (app C C) (Sort 1): terms 3, 1, 2, 0
\ and 0 again cost five units, level 1 one unit, and C's levels 4 = max 1 2
\ and 2 four units, checked at C's first visit only (a term reached again
\ is skipped, as Lean's replace caches a shared node): 10 in all. With only
\ formal 11 the audit stops at level 2, the second child of level 4, after
\ eight units. Nothing is allocated.
lf-term-count @ constant source-terms
lf-level-count @ lf-cref-count @ 2constant source-counts
T{ 3 formals 2 100 lf-mls-audit-formals -> 90 outcome-ok }T
T{ 3 formals 2 10 lf-mls-audit-formals -> 0 outcome-ok }T
T{ 3 formals 2 9 lf-mls-audit-formals -> 0 outcome-exhausted }T
T{ 3 formals 1 100 lf-mls-audit-formals -> 92 outcome-invalid }T
T{ lf-term-count @ lf-level-count @ lf-cref-count @ -> source-terms source-counts }T
\ Negative fuel and a negative count spend nothing. There is no other
\ limit on the count (plan task 6.2.0): 1,000 formals, the two above and
\ 998 more, give the same audit.
T{ 3 formals 2 -1 lf-mls-audit-formals -> -1 outcome-invalid }T
T{ 3 formals -1 100 lf-mls-audit-formals -> 100 outcome-invalid }T
create many-formals 1000 cells allot
: many-formals! ( -- )
  formals many-formals 2 cells move
  1000 2 do i 1000 + i cells many-formals + ! loop ;
many-formals!
T{ 3 many-formals 1000 100 lf-mls-audit-formals -> 90 outcome-ok }T
\ Source must be audited in its real session context, not merely formals.
33 formals cell+ !
T{ 500 run-substitution -> outcome-invalid }T
22 formals cell+ !
\ Even unused replacements are audited, including identities and scope.
actuals cell+ @ 1+ actuals cell+ !
T{ 500 run-substitution -> outcome-invalid }T
2 actuals pair!
44 lf-level-param drop constant out-of-scope
out-of-scope actuals pair!
T{ 500 run-substitution -> outcome-invalid }T
2 actuals pair!
T{ 0 run-substitution -> outcome-exhausted }T
T{ -1 run-substitution -> outcome-invalid }T
\ A count larger than the replacement array's room, with the heap refusing its
\ growth: one cell, full, and the stores as they were (a stray nip in
\ lf-mls-prepare's refusal path once left two cells); then the heap works.
: big-count ( -- n ) lf-mls-actual-cells slab-capacity 1000 + ;
lf-term-count @ constant hf-terms
lf-level-count @ constant hf-levels
lf-cref-count @ constant hf-crefs
1 heap-refusals !
T{ fixture-root @ root-id @ formals actuals big-count 500 lf-mixed-level-substitute
   -> outcome-full }T
0 heap-refusals !
T{ lf-term-count @ lf-level-count @ lf-cref-count @ -> hf-terms hf-levels hf-crefs }T
11 formals cell+ !
T{ 500 run-substitution -> outcome-invalid }T
22 formals cell+ !
\ Unchanged replacements preserve the original graph and allocate nothing.
1 actuals pair! 2 actuals 2 cells + pair!
lf-term-count @ variable unchanged-terms unchanged-terms !
lf-level-count @ variable unchanged-levels unchanged-levels !
lf-cref-count @ variable unchanged-crefs unchanged-crefs !
T{ 500 run-substitution -> fixture-root @ root-id @ outcome-ok }T
T{ lf-term-count @ lf-level-count @ lf-cref-count @ -> unchanged-terms @ unchanged-levels @ unchanged-crefs @ }T
\ Every level pair of a reference is compared: a constant over levels 1, 2
\ whose first level stays and whose second becomes 3 is rebuilt.
: kept-first-fixture ( -- index id )
  1 args pair! 2 args 2 cells + pair!
  0 lf-name-generation @ args 2 lf-cref-new 0= abort" cref"
  lf-cterm-new 0= abort" const" ;
kept-first-fixture 2constant kept-first
1 actuals pair! 3 actuals 2 cells + pair!
lf-term-count @ constant kept-index
T{ kept-first formals actuals 2 500 lf-mixed-level-substitute
   -> kept-index term-serial outcome-ok }T
T{ kept-index lf-term-read -> lf-tag-constant 3 0 true }T
T{ 3 lf-cref-serial @ 1 lf-cref-level -> 3 3 lf-level-identity drop true }T
2 actuals pair! 3 actuals 2 cells + pair!
\ Formal membership alone must not bless an out-of-context input level.
44 formals !
out-of-scope dup lf-level-identity drop lf-hterm-sort drop
variable bad-id variable bad-root bad-id ! bad-root !
T{ bad-root @ bad-id @ formals actuals 2 500 lf-mixed-level-substitute -> outcome-invalid }T
11 formals !
\ Invalid source references are rejected, and nothing made is kept.
lf-term-count @ variable audit-terms audit-terms !
lf-level-count @ variable audit-levels audit-levels !
lf-cref-count @ variable audit-crefs audit-crefs !
0 lf-term-own-stamp @ variable saved-stamp saved-stamp !
0 0 lf-term-own-stamp !
T{ 500 run-substitution -> outcome-invalid }T
T{ lf-term-count @ lf-level-count @ lf-cref-count @ -> audit-terms @ audit-levels @ audit-crefs @ }T
saved-stamp @ 0 lf-term-own-stamp !
\ A later constant uses session parameter 33, absent from the formal list.
\ Its earlier sibling is rebuilt before the walk meets it (ADR 0033): every
\ store has its count back, and the identities spent do not come back.
variable bad-constant-root variable bad-constant-id
variable before-term-serial variable before-level-serial variable before-cref-serial
: make-bad-constant-fixture ( -- )
  3 args pair!
  0 lf-name-generation @ args 1 lf-cref-new 0= abort" cref"
  lf-cterm-new 0= abort" const"
  0 constant-id @ 2swap lf-hterm-app 0= abort" app"
  bad-constant-id ! bad-constant-root ! ;
make-bad-constant-fixture
lf-term-count @ audit-terms ! lf-level-count @ audit-levels ! lf-cref-count @ audit-crefs !
term-serial before-term-serial ! level-serial before-level-serial !
lf-cref-serial @ before-cref-serial !
T{ bad-constant-root @ bad-constant-id @ formals actuals 2 500 lf-mixed-level-substitute -> outcome-invalid }T
T{ lf-term-count @ lf-level-count @ lf-cref-count @ -> audit-terms @ audit-levels @ audit-crefs @ }T
T{ term-serial before-term-serial @ > level-serial before-level-serial @ >
   lf-cref-serial @ before-cref-serial @ > -> true true true }T
\ Sweep the shared fuel budget across audit and build. Every exhausted call
\ restores all counts, including when it consumed allocation identities.
variable saw-partial variable sweep-fuel
: fuel-sweep ( -- flag )
  false saw-partial !
  500 0 do
    i sweep-fuel !
    lf-term-count @ >r lf-level-count @ >r lf-cref-count @ >r
    level-serial >r
    sweep-fuel @ run-substitution dup outcome-exhausted = if
      drop level-serial r> > if true saw-partial ! then
      lf-cref-count @ r> <> lf-level-count @ r> <> or
      lf-term-count @ r> <> or if false unloop exit then
    else
      outcome-ok <> if r> drop r> drop r> drop r> drop false unloop exit then
      2drop r> drop r> drop r> drop r> drop
      saw-partial @ unloop exit
    then
  loop false ;
T{ fuel-sweep -> true }T
\ No image outlives its call: a substitution that changes nothing leaves
\ the root as its own image, and the next, with other levels, rebuilds it.
setup
1 actuals pair! 2 actuals 2 cells + pair!
T{ 500 run-substitution -> fixture-root @ root-id @ outcome-ok }T
2 actuals pair! 3 actuals 2 cells + pair!
T{ 500 run-substitution -> 7 term-serial outcome-ok }T
\ The reached set (plan task 6.5.5; compact-store plan step S3): the audit
\ alone enters the terms it reaches in a hash set of the call, empty again
\ when it ends. The set given every term, as if an audit had left them
\ there (a THROW out of it), the next audit starts by emptying it.
T{ 3 formals 2 100 lf-mls-audit-formals -> 90 outcome-ok }T
: stale-set ( -- )
  lf-mls-reached @ 0 ?do i lf-mls-node lf-mls-find drop i swap lf-mls-set htab-put loop ;
stale-set
T{ lf-mls-set htab-count -> 4 }T
\ The audit alone lists each reached term once (term 3, then 2, 1 and 0;
\ the repeated edges to term 0 add nothing), with the set empty after.
T{ 3 formals 2 100 lf-mls-audit-formals -> 90 outcome-ok }T
T{ lf-mls-set htab-count lf-mls-reached @ -> 0 4 }T
\ A count below zero is invalid before any allocation, and so is a stale or out-of-range actual, even when the source
\ is a bare variable that has no level to substitute.
: counts@ ( -- terms levels crefs ) lf-term-count @ lf-level-count @ lf-cref-count @ ;
: substitute-count ( count -- index id 0 | status )
  >r fixture-root @ root-id @ formals actuals r> 500 lf-mixed-level-substitute ;
setup
T{ -1 substitute-count -> outcome-invalid }T
T{ counts@ -> 4 5 1 }T
: bare-variable ( -- ) 0 lf-hterm-bvar 0= abort" bvar" root-id ! fixture-root ! ;
bare-variable
T{ fixture-root @ root-id @ -> 4 term-serial }T
actuals cell+ @ 1+ actuals cell+ !
T{ 2 substitute-count -> outcome-invalid }T
2 actuals pair! lf-level-capacity actuals !
T{ 2 substitute-count -> outcome-invalid }T
T{ counts@ -> 5 5 1 }T
2 actuals pair!
T{ 2 substitute-count -> 4 root-id @ outcome-ok }T
\ Terms without a data word (core/terms.fs: a bound variable of index
\ 2^20 - 1 or more, and every term above it) are audited and
\ rebuilt as before compact-store step S4, never skipped as closed: app
\ (Sort p) (bvar U) becomes app (Sort q) (bvar U), the same variable
\ kept as its own image; the variable alone is its own image.
setup
: no-data-var ( -- index id ) lf-data-ranges 1- lf-hterm-bvar 0= abort" bvar" ;
: no-data-app ( -- index id )
  result @ result-id @ no-data-var lf-hterm-app 0= abort" app" ;
no-data-var 2constant var-u
no-data-app 2constant app-u
T{ var-u drop lf-term-data@ app-u drop lf-term-data@ -> false false }T
: substituted ( index id -- index' id' outcome )
  formals actuals 2 500 lf-mixed-level-substitute ;
: halves ( index -- second first ) dup lf-term-second@ swap lf-term-first@ ;
T{ var-u substituted -> var-u outcome-ok }T
T{ app-u substituted nip swap halves lf-term-read
   -> outcome-ok app-u drop lf-term-second@ lf-tag-symbolic-sort 2 0 true }T
\ The heap refusing to grow the replacements' array (trimmed first): full
\ with no diagnostic, every count as before; the next call grows it.
\ (Refusals of the audit's set and list, the memo, the walk's room and the
\ new level pairs are in tests/core/mixed-level-substitute-crowded.fs.)
: outcome-of ( index id 0 | status -- outcome ) dup ok? if nip nip then ;
: refused ( -- outcome diag reached? )
  lf-diag-clear 1 heap-refusals ! app-u substituted outcome-of
  lf-diag-code@ heap-refusals @ 0= 0 heap-refusals ! ;
create counted 3 cells allot
: counts! ( -- ) counts@ counted 2 cells + ! counted cell+ ! counted ! ;
: kept? ( -- flag )
  counts@ counted 2 cells + @ = swap counted cell+ @ = and swap counted @ = and ;
: actuals-refused ( -- outcome diag reached? )
  counts! lf-mls-actual-cells slab-trim drop refused ;
T{ actuals-refused kept? -> outcome-full 0 true true }T
T{ app-u substituted outcome-of -> outcome-ok }T
\ ---- A level's facts are kept by its place (level-make.fs). A place given back
\ and taken by another level: the substitution asks for that one's facts.
\ Here succ 0 is never zero, and max p q, in its place, can be.
setup
create before-one /store-mark allot
: one-then-max ( -- same-place? )
  before-one lf-levels store-mark drop  0 lf-level-succ drop dup lf-lmk-flags drop
  before-one lf-level-rollback drop  1 2 lf-level-max drop = ;
T{ one-then-max -> true }T
: max-with-0 ( -- index id )
  lf-level-count @ 1- 0 lf-level-max drop dup lf-level-identity 0= abort" id" lf-hterm-sort drop ;
max-with-0 2constant over-max
T{ over-max substituted outcome-of  over-max substituted 2drop over-max drop =
   -> outcome-ok false }T
\ ---- One walk (ADR 0033): it checks each node it meets and builds on its
\ way back. The fuel spent of 1,000 is counted. The stores get room first.
lf-term-capacity constant term-room  lf-level-capacity constant level-room
T{ 500000 lf-term-capacity! 1000 lf-level-capacity! -> outcome-ok outcome-ok }T
setup
: h ( node -- index id ) dup lf-term-identity 0= abort" stamp" ;
: made ( index id true | false -- index ) 0= abort" made" drop ;
: app ( n1 n2 -- n ) >r h r> h lf-hterm-app made ;
: spent ( n -- outcome units )
  h formals actuals 2 1000 lf-mixed-level-substitute outcome-of 1000 lf-mls-fuel @ - ;
\ 40 applications, each to one node twice (2^40 paths): 2 units for the
\ actuals' scope, the root's visit, 2 for each application, 1 for the level.
: doubled ( n k -- n' ) 0 ?do dup app loop ;
T{ result @ 40 doubled spent -> outcome-ok 84 }T
\ The same for one level of 2^40 paths, under one Sort.
: level-doubled ( level k -- level' ) 0 ?do dup lf-level-max 0= abort" max" loop ;
: sort-of ( level -- n ) dup lf-level-identity 0= abort" id" lf-hterm-sort made ;
T{ 1 40 level-doubled sort-of spent -> outcome-ok 84 }T
\ A level met again costs its one unit: app (Sort (max p q)) (Sort (max p q))
\ over two Sort nodes spends 2, 3 terms, 3 levels and 1.
T{ 4 sort-of 4 sort-of 2dup = -rot app spent -> false outcome-ok 9 }T
\ A part without a parameter comes back for its one visit, whatever it holds:
\ 2, the root, that part, Sort p and its level.
0 sort-of 40 doubled constant no-params
T{ no-params result @ app spent  lf-term-count @ 1- lf-term-first@ no-params =
   -> outcome-ok 6 true }T
\ So does a literal, alone or in such a part; the walk has no other way for it.
create five 5 ,
five 1 lf-hterm-lit made constant five-term
T{ five-term result @ app spent  five-term 0 sort-of app result @ app spent
   lf-term-count @ 1- lf-term-first@ lf-term-first@ five-term = -> outcome-ok 6 outcome-ok 6 true }T
\ With 8 units it runs out at that last visit, and none is owed.
T{ 4 sort-of 4 sort-of app h formals actuals 2 8 lf-mixed-level-substitute lf-mls-fuel @
   -> outcome-exhausted 0 }T
\ Each level is built once: max p q and max q p under two Sorts make two levels.
T{ 4 sort-of 2 1 lf-level-max drop sort-of app lf-level-count @ swap spent
   rot lf-level-count @ swap - -> outcome-ok 11 2 }T
\ A deep term, 100,000 applications down its first side: the walk keeps its
\ place on the heap, not on the return stack, and the image is as deep.
: deep ( n k -- n' ) 0 ?do result @ app loop ;
: first-depth ( n -- k ) 0 swap begin dup lf-term-tag@ lf-tag-app = while lf-term-first@ swap 1+ swap repeat drop ;
result @ 100000 deep constant deep-root
T{ deep-root h formals actuals 2 1000000 lf-mixed-level-substitute rot first-depth rot drop
   -> outcome-ok 100000 }T
\ With one unit too little it is exhausted, and every store has its count back.
: deep-units ( -- n ) 1000000 lf-mls-fuel @ - ;
deep-units constant deep-cost   counts@ 2constant deep-levels constant deep-terms
T{ deep-root h formals actuals 2 deep-cost 1- lf-mixed-level-substitute counts@
   -> outcome-exhausted deep-terms deep-levels }T
T{ lf-term-reset lf-level-reset term-room lf-term-capacity! level-room lf-level-capacity!
   -> outcome-ok outcome-ok }T
\ A node the walk meets below the root is asked what the root is asked: a
\ child that is not older than its parent, a tag that is none, a Sort or a
\ constant without its own stamp, and a bound variable with a second field
\ are refused; nothing made stays.
setup
: refuses ( -- flag ) counts! 500 run-substitution outcome-invalid = kept? and ;
: kept-field ( xt@ xt! i x -- flag ) {: xt@ xt! i x :}
  i xt@ execute x i xt! execute refuses swap i xt! execute ;
T{ ' lf-term-first@ ' term-first! 2 2 kept-field -> true }T
T{ ' lf-term-second@ ' term-second! 2 3 kept-field -> true }T
T{ ' lf-term-tag@ ' term-tag! 1 99 kept-field -> true }T
T{ ' lf-term-second@ ' term-second! 0 1 kept-field -> true }T
T{ 1 lf-term-own-stamp @ 0 1 lf-term-own-stamp ! refuses swap 1 lf-term-own-stamp ! -> true }T
T{ 500 run-substitution outcome-of -> outcome-ok }T
no-data-app drop h 2constant far-app
: far-run ( -- outcome ) far-app substituted outcome-of ;
T{ far-run  1 far-app drop lf-term-second@ term-second! far-run -> outcome-ok outcome-invalid }T
\ A level that is none, a parameter's node with a second part, and a node
\ whose reference is none are each refused where they are met.
T{ -1 lf-mls-new-sort  -1 lf-lsubst-reach  11 1 0 lf-lsubst-param
   -> 0 outcome-invalid outcome-invalid outcome-invalid }T
T{ far-app drop lf-term-second@ lf-mls-rebuilt -> 0 outcome-invalid }T
\ A THROW out of the walk leaves it busy, so that the next call is refused
\ and changes nothing; lf-mls-reset makes it idle again.
setup
: thrown-look ( node frames -- ) -77 throw ;
: thrown-run ( -- code )
  lf-mls-builder lf-walker-look @ >r  ['] thrown-look lf-mls-builder lf-walker-look !
  500 ['] run-substitution catch nip  r> lf-mls-builder lf-walker-look ! ;
T{ thrown-run  refuses  lf-mls-reset  500 run-substitution outcome-of -> -77 true outcome-ok }T
\ A full reference store: the constant, whose levels change, needs a new
\ reference, and there is no room for it. That is full, and every count
\ is restored.
setup
: fill-crefs ( -- )
  begin lf-cref-count @ lf-cref-capacity < while
    0 lf-name-generation @ 0 0 lf-cref-new 0= abort" fill" 2drop repeat ;
fill-crefs
counts@ 2constant full-counts constant full-terms
T{ 500 run-substitution counts@ -> outcome-full full-terms full-counts }T
setup
\ Failure after a newly allocated level and reference restores all counts:
\ the term serial runs out, which is full (out of room), not exhausted.
lf-term-count @ constant before-term
lf-level-count @ constant before-level
lf-cref-count @ constant before-cref
-1 1 rshift 2 - term-serial!
T{ 500 run-substitution -> outcome-full }T
T{ lf-term-count @ lf-level-count @ lf-cref-count @ -> before-term before-level before-cref }T
T{ term-serial -> -1 1 rshift }T
T{ level-serial before-level > -> true }T
T{ lf-cref-serial @ before-cref > -> true }T
\ Rolled-back identities cannot be revived by slot reuse.
before-level level-identity@ constant discarded-level-id
T{ before-level lf-level-count @ = -> true }T
: reuse-level 33 lf-level-param 0= abort" reuse" drop ;
reuse-level
T{ before-level discarded-level-id lf-hlevel-valid? -> false }T
\ Reuse a rolled-back cref slot; its discarded identity remains stale.
lf-cref-storage before-cref lf-cref-slot-cells * cells + @ constant discarded-cref-id
: reuse-discarded-cref 0 lf-name-generation @ 0 0 lf-cref-new 0= abort" reuse discarded cref" 2drop ;
reuse-discarded-cref
T{ before-cref discarded-cref-id lf-cref-valid? -> false }T
\ Reusing a captured original reference invalidates the original input.
lf-cref-reset
: reuse-cref 0 lf-name-generation @ 0 0 lf-cref-new 0= abort" reuse cref" 2drop ;
reuse-cref
T{ 500 run-substitution -> outcome-invalid }T
bye
