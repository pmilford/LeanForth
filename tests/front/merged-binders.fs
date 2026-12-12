\ Unit tests of src/front/merged-binders.fs (format 4.3's merged-binder
\ list; simp batch 8, task B2) and of the format-4.3 part of src/front/
\ elab-data.fs it rests on: the fixture tests/front/binder-merge.elab.ndjson
\ and the fixtures of tests/front/merged-binders/ (tests/front/
\ test_merged_binders.py writes them), read against tests/front/
\ binder-merge.lean's export, read but not sealed. Nodes 480 (BK.impl's
\ and BK.expl's type), 484 and 487 (BK.zr's type, BK.takesImpl's domain)
\ are listed: the export's, never Lean's own; a lambda or Pi the export
\ wrote and the list does not name is Lean's own (BK.solo's type, 503);
\ an expression the tier made after the list was read is not (the
\ generator never walked it); no list, a list not complete or of another
\ expression count, data older than 4.3, read against another stage, one
\ whose read continued a tier, or one whose tier holds more than the
\ export's expressions: none is (today's rule). Every damaged file refused
\ with its code, its list forgotten, also a list whose nodes a tier that
\ held some of them before the export was read numbers out of order; every heap allocation of a read refused in turn (full
\ or the same answer, never another); lib-decode.fs's decoded binders
\ marked or not by the list. Loaded under HEX: loading must not depend on
\ BASE, and must leave BASE as it found it.
include ../support/tester.fs
include ../support/heap-watch.fs
include ../support/meta-sweeps.fs
hex require ../../src/front/merged-binders.fs base @ decimal constant base-after-load
T{ base-after-load elab-e-merged lf-merged-kind ed-format-level -> 16 54 24 0 }T

create lib /stage allot
: bm ( -- c-addr u ) s" tests/front/binder-merge.ndjson" ;
T{ 12 lib stage-init bm lib stage-read -> outcome-ok outcome-ok }T
: fx-on ( c-addr u stage -- outcome ) dup stage-manifest manifest-digest elab-read ;
: fx ( c-addr u -- outcome ) lib fx-on ;
create fx-buf 128 allot
: fx+ ( u c-addr n -- u' ) >r over fx-buf + r@ move r> + ;
: fx-path ( "name" -- c-addr u )
  0 s" tests/front/merged-binders/" fx+ parse-name fx+ s" .elab.ndjson" fx+ fx-buf swap ;
: fixture ( "name" -- outcome ) fx-path fx ;
: fixture-on ( stage "name" -- outcome ) >r fx-path r> fx-on ;
: node ( n -- e ) lib export>expr ;
: own? ( n -- flag ) node lib lf-merged-own? ;
: listed ( -- f480 f484 f487 ) 480 own? 484 own? 487 own? ;
: solo ( -- flag ) 503 own? ;
: refused ( outcome -- code line flag )
  elab-error-code elab-error-line rot outcome-invalid = ;

\ Node 503 is BK.solo's type, an explicit Pi; 0 is no binder.
T{ 503 node lib stage-tier expr-tag@ tag-pi = 0 node lib stage-tier expr-tag@ binder-tag?
   -> true false }T
\ Before any read: none is own.
T{ solo listed -> false false false false }T

\ The fixture's own data: the listed nodes the export's, BK.solo's type
\ Lean's own; the data's other kinds read as before.
T{ s" tests/front/binder-merge.elab.ndjson" fx elab-format43? elab-format42? lf-merged-kind elab-count
   -> outcome-ok true true 1 }T
T{ solo listed -> true false false false }T
T{ 504 own? 505 own? -> false true }T   \ an application; BK.solo's value, a lambda
\ One list in two records, and an empty one: every unlisted binder own.
T{ fixture two solo listed -> outcome-ok true false false false }T
T{ fixture empty solo listed -> outcome-ok true true true true }T
\ No list, a list not complete, one of another expression count, read
\ against another stage: none own (the export's kinds, as before).
T{ fixture none solo -> outcome-ok false }T
T{ fixture incomplete solo -> outcome-ok false }T
T{ fixture other-exprs solo -> outcome-ok false }T
create other /stage allot
T{ fixture good 503 node other lf-merged-own? solo -> outcome-ok false true }T
\ Damaged lists: refused with their code and line, nothing kept.
T{ fixture exprs-differ refused solo -> 54 3 true false }T
T{ fixture complete-differ refused solo -> 54 3 true false }T
T{ fixture descending refused -> 54 2 true }T
T{ fixture descending-unmapped refused -> 54 2 true }T   \ the map unused: the order still checked
T{ fixture repeated refused -> 54 3 true }T
T{ fixture beyond refused -> 54 2 true }T
T{ fixture not-binder refused -> 54 2 true }T
T{ fixture not-array refused -> 10 2 true }T
T{ fixture not-number refused -> 10 2 true }T
T{ fixture digest-text refused -> 10 2 true }T
T{ fixture digest-negative refused -> 10 2 true }T
T{ fixture missing refused -> 10 2 true }T
T{ fixture extra refused -> 10 2 true }T
T{ fixture exprs-text refused -> 10 2 true }T
T{ fixture complete-number refused -> 10 2 true }T
T{ fixture wide elab-error-code elab-error-line rot -> 19 2 outcome-unsupported }T
T{ fixture in-4.2 refused -> 11 2 true }T
T{ solo elab-format43? mb-records slab-count -> false false 0 }T

\ A read that continues a filled stage's tier (stage-continue), here with
\ the export again: its tier holds the map's expressions alone, but the
\ map is the second read's only, so none is own (today's rule).
create cont /stage allot
T{ 12 cont stage-init bm cont stage-read bm cont stage-continue -> outcome-ok outcome-ok outcome-ok }T
T{ cont stage-tier tier-exprs cons-numbers cont stage-expr-map slab-count = -> true }T
T{ cont fixture-on good 503 cont export>expr cont lf-merged-own? -> outcome-ok false }T
T{ elab-reset cont stage-free -> }T
\ A tier that held two of the export's binders before it was read, node
\ 4 (Nat → Sort u) then node 2 (Nat → Nat), numbers them out of the
\ export's order: a list of both refused (error 54), never searched out
\ of order; on a fresh stage it reads.
create pre /stage allot
: pt ( -- tier ) pre stage-tier ;
: pname ( c-addr u -- name ) name-anonymous -rot pt name-str drop ;
: no-levels ( -- list ) pt tier-tuples dup tuple-start drop tuple-end drop ;
: nat ( -- e ) s" Nat" pname no-levels pt expr-const drop ;
: sort-u ( -- e ) s" u" pname pt level-param drop pt expr-sort drop ;
: forall ( domain body c-addr u -- e ) pname 0 pi-head -rot pt expr-make drop ;
T{ 12 pre stage-init nat sort-u s" t" forall nat nat s" n" forall bm pre stage-read
   -> outcome-ok 2 3 outcome-ok }T
T{ pt tier-exprs cons-numbers pre stage-expr-map slab-count = 4 pre export>expr 2 pre export>expr
   -> true 2 3 }T
T{ pre fixture-on crossed refused -> 54 2 true }T
T{ elab-reset pre stage-free fixture crossed solo -> outcome-ok true }T

\ The heap: every allocation of a read of the fixture's data refused in
\ turn (the slabs given back before each run, so that each first claim
\ allocates): full or the same answer, never another.
: anew ( -- ) mb-records sweep-slab-anew mb-units sweep-slab-anew ;
' anew sweep-slabs-xt !
: read-good ( e -- x outcome ) drop s" tests/front/merged-binders/good.elab.ndjson" fx
  solo 1 and 480 own? 2 and or swap ;
T{ 0 ' read-good heap-sweep swap 0> -> 0 true }T
' noop sweep-slabs-xt !
\ A context's slabs go with it: no heap block kept.
: in-fresh ( -- ) context-new throw dup context-use s" tests/front/merged-binders/two.elab.ndjson"
  fx drop context-main context-use context-free throw ;
T{ live-blocks @ in-fresh live-blocks @ = -> true }T
\ An expression the tier makes after the list was read: never walked.
\ A list read after it, the tier no longer the export's image: none own.
: lam ( -- e ) 0 0 lam-head 504 node dup lib stage-tier expr-make drop ;
T{ fixture good lam dup lib lf-merged-own? swap mb mb-exprs @ < solo -> outcome-ok false false true }T
T{ fixture good solo listed 505 own? -> outcome-ok false false false false false }T
T{ elab-reset solo lib stage-free -> false }T
bye
