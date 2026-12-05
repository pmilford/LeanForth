\ Unit tests of src/front/eqn-data.fs (format 4.2's equation data; simp
\ family, data piece D) and of the format-4.2 part of src/front/
\ elab-data.fs it rests on: the fixtures of tests/front/eqn-data/
\ (tests/front/test_eqn_data.py writes them) and the slice's own data
\ (tests/front/eqns-slice.elab.ndjson, written by scripts/export-elab.sh
\ with ELAB_FORMAT=4.2) read against the equation test slice's export:
\ Nat.add's equations and eq_def realized on demand, bne's equation in the
\ library, Nat.pow's left out, Nat.pow.match_1's templates, the ext
\ lemmas and backward_defeq tags; data of format 4.1 answering
\ unsupported, never "none"; every damaged file refused with its outcome,
\ line and code, nothing eq-kept; every heap allocation of a read refused in
\ turn (full or the same answer, never another); the context's memory
\ given back when it is freed. Loaded under HEX: loading must not depend
\ on BASE, and must leave BASE as it found it.
include ../support/tester.fs
include ../support/heap-watch.fs
include ../support/meta-sweeps.fs
hex require ../../src/front/eqn-data.fs base @ decimal constant base-after-load
T{ base-after-load eqn-recursive-kind eqn-backward-kind elab-e-eqn-twice -> 16 18 23 53 }T

create lib /stage allot
: digest ( -- sha ) lib stage-manifest manifest-digest ;
T{ 12 lib stage-init s" tests/front/eqns-slice.ndjson" lib stage-read -> outcome-ok outcome-ok }T
: part ( n c-addr u -- n' ) lib stage-tier name-seek-str drop ;
: top ( c-addr u -- d ) 0 -rot part lib stage-find drop ;
: nat ( c-addr u -- d ) 0 s" Nat" part -rot part lib stage-find drop ;
: nat3 ( c-addr u c-addr u -- d ) 2>r 0 s" Nat" part -rot part 2r> part lib stage-find drop ;
: fx ( c-addr u -- outcome ) lib digest elab-read ;
create fx-buf 128 allot
: fx+ ( u c-addr n -- u' ) >r over fx-buf + r@ move r> + ;
: fixture ( "name" -- c-addr u )
  0 s" tests/front/eqn-data/" fx+ parse-name fx+ s" .elab.ndjson" fx+ fx-buf swap ;
: eq-kept ( -- n ) lf-eqns-count lf-match-count + lf-ext-count + ;
: cells@ ( a n -- x0 .. xn-1 n ) dup >r cells bounds ?do i @ 1 cells +loop r> ;

\ Before any read: unsupported, never "none".
T{ s" add" nat lf-eqns-for s" add" nat lf-recursive? s" add" nat lf-unfold-eqn-for nip
   -> 0 0 outcome-unsupported false outcome-unsupported false outcome-unsupported }T

\ The slice's own data: 15 recursive definitions, 7 eqns records (Nat.add,
\ bne, Nat.pow, Nat.pred, Int.natAbs, List.merge, and PEmpty.elim's with
\ no equations), 235 left out, 3 matchers' templates, 4 ext lemmas, 12
\ backward_defeq tags.
T{ s" tests/front/eqns-slice.elab.ndjson" fx eqn-data? eq-kept eqn-recursive-kind elab-count
   eqn-backward-kind elab-count eqn-left-kind elab-count
   -> outcome-ok true 14 15 12 235 }T
\ Nat.add: recursive, eq_1 and eq_2 and eq_def, all made in the user's file.
T{ s" add" nat lf-eqns-for rot rot cells@ -> outcome-ok
   s" add" s" eq_1" nat3 s" add" s" eq_2" nat3 2 }T
T{ s" add" nat lf-recursive? s" add" nat lf-eqns-on-demand? s" add" nat lf-unfold-on-demand?
   -> true outcome-ok true true }T
T{ s" add" nat lf-unfold-eqn-for -> s" add" s" eq_def" nat3 true outcome-ok }T
\ bne: not recursive, its eq_1 already in the library, no eq_def.
T{ s" bne" top lf-eqns-for rot rot cells@ s" bne" top lf-eqns-on-demand?
   -> outcome-ok 0 s" bne" part s" eq_1" part lib stage-find drop 1 false }T
T{ s" bne" top lf-recursive? s" bne" top lf-unfold-eqn-for nip s" bne" top lf-unfold-on-demand?
   -> false outcome-ok false outcome-ok false }T
\ Int.natAbs: not recursive, its equations and its eq_def in the library
\ (Init.Omega.Int realized the eq_def): getUnfoldEqnFor? gives that
\ eq_def (Meta/Eqns.lean:316-318; review simp-family-2 B1).
: int ( c-addr u -- d ) 0 s" Int" part -rot part lib stage-find drop ;
: int3 ( c-addr u c-addr u -- d ) 2>r 0 s" Int" part -rot part 2r> part lib stage-find drop ;
T{ s" natAbs" int lf-recursive? s" natAbs" int lf-eqns-on-demand?
   s" natAbs" int lf-unfold-on-demand? -> false outcome-ok false false }T
T{ s" natAbs" int lf-unfold-eqn-for -> s" natAbs" s" eq_def" int3 true outcome-ok }T
\ Nat.mul: recursive, its equations left out of the slice: unsupported.
T{ s" mul" nat lf-recursive? s" mul" nat lf-eqns-for s" mul" nat lf-unfold-eqn-for nip
   -> true outcome-ok 0 0 outcome-unsupported false outcome-unsupported }T
\ Nat.pred: not recursive, eq_1 and eq_2 on demand, no eq_def.
T{ s" pred" nat lf-recursive? s" pred" nat lf-eqns-on-demand? s" pred" nat lf-unfold-eqn-for nip
   -> false outcome-ok true false outcome-ok }T
\ A declaration with no record (a theorem): none; ite's equations, left
\ out of the slice: unsupported.
T{ s" add" s" eq_1" nat3 lf-eqns-for s" add" s" eq_1" nat3 lf-recursive?
   -> 0 0 outcome-ok false outcome-ok }T
T{ s" ite" top lf-eqns-for -> 0 0 outcome-unsupported }T
T{ s" add" s" eq_1" nat3 lf-eqns-on-demand? s" ite" top lf-unfold-on-demand? -> false false }T
\ Nat.pow.match_1's templates under LeanForthEqns's private prefix.
: pm ( -- d ) s" pow" s" match_1" nat3 ;
: tpl ( c-addr u -- d )
  2>r 0 s" _private" part s" LeanForthEqns" part 0 lib stage-tier name-seek-num drop
  s" Nat" part s" pow" part s" match_1" part 2r> part lib stage-find drop ;
T{ pm lf-match-eqns-for rot dup lf-match-splitter swap lf-match-eqns@ cells@
   -> true outcome-ok s" splitter" tpl s" eq_1" tpl s" eq_2" tpl 2 }T
T{ s" bne" top lf-match-eqns-for -> 0 false outcome-ok }T
\ The ext lemmas in file order (funext, propext, PUnit.ext, Prod.ext),
\ each rank 0.
T{ 1 lf-ext@ 3 lf-ext@ 3 lf-ext-rank 3 lf-ext-keys nip
   -> s" propext" top 1000 0 s" Prod" part s" ext" part lib stage-find drop 1000 0 3 }T
T{ s" add" s" eq_1" nat3 lf-backward-defeq? s" add" s" eq_def" nat3 lf-backward-defeq?
   -> true outcome-ok false outcome-ok }T
\ The moves (2026-12-04): Nat.add's getEqnsFor? realizes eq_def, eq_1 and
\ eq_2 at the caller's level, bringing its matcher's splitter (the
\ slice lacks the matcher's equations: the finisher dropped them);
\ getUnfoldEqnFor? eq_def alone. Nat.pred's moves Nat.pow.match_1's
\ splitter first. bne's eq_1 is the library's: nothing moves. A
\ declaration with no record knows none.
: add-split ( -- d )
  0 s" _private" part s" LeanForthEqns" part 0 lib stage-tier name-seek-num drop
  s" Nat" part s" add" part s" match_1" part s" splitter" part lib stage-find drop ;
T{ s" add" nat lf-eqns-known? s" add" nat lf-eqns-moves cells@ s" add" nat lf-eqns-brings cells@
   -> true s" add" s" eq_def" nat3 s" add" s" eq_1" nat3 s" add" s" eq_2" nat3 3 add-split 1 }T
T{ s" add" nat lf-unfold-moves cells@ s" add" nat lf-unfold-brings cells@
   -> s" add" s" eq_def" nat3 1 add-split 1 }T
T{ s" pred" nat lf-eqns-moves cells@ s" pred" nat lf-eqns-brings nip
   -> s" splitter" tpl s" pred" s" eq_1" nat3 s" pred" s" eq_2" nat3 3 2 }T
T{ s" bne" top lf-eqns-known? s" bne" top lf-eqns-moves nip s" bne" top lf-unfold-moves nip
   -> true 0 0 }T
T{ s" add" s" eq_1" nat3 lf-eqns-known? s" add" s" eq_1" nat3 lf-eqns-moves nip -> false 0 }T

\ The good fixture: the same records with two left out.
T{ fixture good fx eq-kept eqn-left-kind elab-count -> outcome-ok 14 2 }T

\ A format-4.1 file has no equation kinds: error 11 at the first.
T{ fixture v41-recursive fx elab-error-line elab-error-code -> outcome-invalid 5 11 }T

\ Every damaged file refused: outcome, line, code; nothing eq-kept.
: refused ( c-addr u -- outcome line code eq-kept )
  fx elab-error-line elab-error-code eq-kept ;
T{ fixture eqns-order refused -> outcome-invalid 22 37 0 }T
T{ fixture eqns-other refused -> outcome-invalid 22 37 0 }T
T{ fixture unfold-eq1 refused -> outcome-invalid 22 37 0 }T
T{ fixture unfold-demand refused -> outcome-invalid 25 37 0 }T
T{ fixture eqns-none refused -> outcome-invalid 25 37 0 }T
\ The moves (2026-12-04): all four members or none, each a list of
\ declarations; another member is refused too.
T{ fixture moves-some refused -> outcome-invalid 22 10 0 }T
T{ fixture moves-list refused -> outcome-invalid 22 10 0 }T
T{ fixture moves-unknown refused -> outcome-invalid 22 12 0 }T
T{ fixture moves-extra refused -> outcome-invalid 25 10 0 }T
T{ fixture eqns-twice refused -> outcome-invalid 48 53 0 }T
T{ fixture eqns-thm refused -> outcome-invalid 25 14 0 }T
T{ fixture eqns-def refused -> outcome-invalid 25 14 0 }T
T{ fixture eqns-unknown refused -> outcome-invalid 25 12 0 }T
T{ fixture eqns-flag refused -> outcome-invalid 25 10 0 }T
T{ fixture eqns-member refused -> outcome-invalid 25 10 0 }T
T{ fixture match-module refused -> outcome-invalid 28 10 0 }T
T{ fixture unfold-other refused -> outcome-invalid 22 37 0 }T
T{ fixture match-module-two refused -> outcome-invalid 28 10 0 }T
T{ fixture match-thm refused -> outcome-invalid 28 14 0 }T
T{ fixture match-split refused -> outcome-invalid 28 37 0 }T
T{ fixture match-split-thm refused -> outcome-invalid 28 14 0 }T
T{ fixture match-order refused -> outcome-invalid 28 37 0 }T
T{ fixture match-not refused -> outcome-invalid 28 14 0 }T
T{ fixture rec-twice refused -> outcome-invalid 48 53 0 }T
T{ fixture rec-thm refused -> outcome-invalid 12 14 0 }T
T{ fixture ext-cut refused -> outcome-invalid 33 30 0 }T
T{ fixture ext-twice refused -> outcome-invalid 48 53 0 }T
T{ fixture back-def refused -> outcome-invalid 44 14 0 }T
T{ fixture left-twice refused -> outcome-invalid 48 53 0 }T
\ Left out and given equations or templates, either first (review L4).
T{ fixture left-eqns refused -> outcome-invalid 48 53 0 }T
T{ fixture eqns-left refused -> outcome-invalid 26 53 0 }T
T{ fixture left-match refused -> outcome-invalid 48 53 0 }T
\ After a refusal nothing answers; the next read works again.
T{ eqn-data? s" add" nat lf-eqns-for -> false 0 0 outcome-unsupported }T
T{ fixture good fx eqn-data? -> outcome-ok true }T

\ The name rules alone: eq_k's text, a child of a base.
T{ s" eq_1" 1 eqd-eq-text? s" eq_12" 12 eqd-eq-text? s" eq_01" 1 eqd-eq-text? s" eq_" 0 eqd-eq-text?
   s" eq_2" 1 eqd-eq-text? s" fq_1" 1 eqd-eq-text? -> true true false false false false }T

\ The heap: every allocation of a read of the good file refused in turn
\ (the kinds' slabs and the memo given back before each run, so that each
\ first claim allocates): full or the same records, never others.
: anew ( -- )
  eqd-eqns sweep-slab-anew eqd-matches sweep-slab-anew eqd-exts sweep-slab-anew
  eqd-units sweep-slab-anew eqd-thms sweep-slab-anew sd-index memo-free ;
' anew sweep-slabs-xt !
: good ( -- outcome ) s" tests/front/eqn-data/good.elab.ndjson" fx ;
: read-good ( e -- x outcome ) drop good eq-kept eqn-left-kind elab-count + swap ;
T{ 0 ' read-good heap-sweep swap 0> -> 0 true }T
' noop sweep-slabs-xt !
\ A context's slabs and memo go with it: no heap block kept.
: in-fresh ( -- ) context-new throw dup context-use good drop context-main context-use
  context-free throw ;
T{ live-blocks @ in-fresh live-blocks @ = -> true }T
T{ elab-reset eq-kept eqn-data? -> 0 false }T
T{ lib stage-free -> }T
bye
