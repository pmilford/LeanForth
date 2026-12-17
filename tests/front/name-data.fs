\ Unit tests of src/front/name-data.fs (format 4.5's aliases and binder
\ names, converter batch 1e) and of src/front/elab-data.fs's protected and
\ subobject tags,
\ over tests/front/whnf-slice.ndjson and the fixtures of tests/front/
\ name-data/ (written by tests/front/test_name_data.py: the slice's records
\ under a format-4.5 header; the first added record is the file's line
\ 811). Classes (docs/development/TEST_COVERAGE_REVIEW.md): each outcome
\ (read; refused with its code at its line, nothing nd-kept), malformed input
\ (a member missing or added, a part neither text nor number, an unknown
\ target or tagged name, a definition's names, a type's subobject tag, a
\ theorem twice, another count, the 4.5 kinds in a 4.4 file), resources
\ (every heap allocation of a read refused in turn, the names' texts
\ given room for j characters), interfaces (lf-alias-each's order and stack,
\ lf-names-of and lf-names-at, a hygienic and the anonymous name as the
\ empty text), state (a later read or reset forgets the records), and the
\ loading neither depending on BASE nor changing it.
include ../support/tester.fs
include ../support/heap-watch.fs
include ../support/meta-sweeps.fs
hex require ../../src/front/name-data.fs base @ decimal constant base-after-load
T{ base-after-load elab-tag-protected elab-tag-subobject nd-alias-kind nd-binders-kind
   -> 16 10 11 26 27 }T

create lib /stage allot
T{ 14 lib stage-init s" tests/front/whnf-slice.ndjson" lib stage-read -> outcome-ok outcome-ok }T
: fx-on ( c-addr u stage -- outcome ) dup stage-manifest manifest-digest elab-read ;
create fx-buf 128 allot
: fx+ ( u c-addr n -- u' ) >r over fx-buf + r@ move r> + ;
: fixture ( "name" -- outcome )
  0 s" tests/front/name-data/" fx+ parse-name fx+ s" .elab.ndjson" fx+ fx-buf swap lib fx-on ;
: refused ( outcome -- code line flag ) elab-error-code elab-error-line rot outcome-invalid = ;
: part ( n c-addr u -- n' ) lib stage-tier name-seek-str drop ;
: nat ( c-addr u -- d ) 0 s" Nat" part -rot part lib stage-find drop ;
: protected? ( c-addr u -- flag ) nat elab-tag-protected elab-tagged? ;
: subobject? ( c-addr u -- flag ) nat elab-tag-subobject elab-tagged? ;
\ The aliases of a name: each target's text, as one text, and the count.
create seen 64 allot  variable seen#
: one-seen ( t-addr t-u d -- ) drop tuck seen seen# @ + swap move seen# +! ;
: aliases ( c-addr u -- c-addr' u' ) 0 seen# ! ['] one-seen lf-alias-each seen seen# @ ;
: theorem-names ( c-addr u -- b ) nat lf-names-of 0= abort" no binder names" ;

\ The good fixture: two protected tags (one an inductive type's), a
\ subobject tag, the aliases (a dotted target; a name no declaration
\ has), Lean's names.
T{ fixture good lf-names-data? -> outcome-ok true }T
T{ s" add" protected? s" le" protected? s" succ" protected? -> true true false }T
T{ elab-tag-protected elab-tag-count s" add" subobject? s" le" subobject? -> 2 true false }T
T{ s" min" aliases s" Nat.succ" compare s" Foo.x" aliases s" Nat.add" compare -> 0 0 }T
T{ s" max" aliases nip s" mi" aliases nip s" " aliases nip -> 0 0 0 }T
T{ 7 s" min" ' one-seen lf-alias-each -> 7 }T
T{ s" succ_le_succ" theorem-names dup 0 lf-names-at s" n" compare
   over 1 lf-names-at nip rot 2 lf-names-at nip -> 0 0 0 }T
T{ s" add" nat lf-names-of s" succ" nat lf-names-of -> false false }T
\ No records: none found; a reset forgets the good fixture's.
T{ fixture none s" min" aliases nip s" succ_le_succ" nat lf-names-of -> outcome-ok 0 false }T
T{ fixture parent s" add" subobject? elab-tag-subobject elab-tag-count -> outcome-ok false 1 }T
T{ fixture good drop elab-reset s" min" aliases nip lf-names-data? -> 0 false }T
\ Refused reads, nothing nd-kept: a member missing or added (10), a part
\ neither text nor number (10; an alias's, a binder's name), an unknown
\ target or tagged name (12), a definition's names and a type's subobject
\ tag (14), one theorem twice (55, at its second record), another count
\ (37); the 4.5 kinds in a 4.4 file: the tags malformed (10), the alias
\ kind unknown (11).
T{ fixture missing refused fixture extra refused -> 10 811 true 10 811 true }T
T{ fixture part refused fixture unknown refused -> 10 811 true 12 811 true }T
T{ fixture def-names refused fixture twice refused -> 14 811 true 55 812 true }T
T{ fixture count refused s" succ_le_succ" nat lf-names-of -> 37 811 true false }T
T{ fixture names-part refused fixture tag-unknown refused -> 10 811 true 12 811 true }T
T{ fixture subobject-type refused fixture subobject-in-4.4 refused -> 14 811 true 10 811 true }T
T{ fixture protected-in-4.4 refused fixture alias-in-4.4 refused -> 10 811 true 11 811 true }T
T{ elab-tag-protected elab-tag-count s" min" aliases nip -> 0 0 }T
\ The heap: every allocation of a read of the good fixture refused in turn
\ (the slabs and the memo given back before each run, so that each first
\ claim allocates): full or the same records, never others.
: anew ( -- )
  nd-aliases sweep-slab-anew nd-binders sweep-slab-anew nd-spans sweep-slab-anew
  nd-texts sweep-slab-anew nd-index memo-free ;
' anew sweep-slabs-xt !
\ What a read keeps: the length of min's aliases' text and of the first
\ binder name of Nat.succ_le_succ (99 when it has none).
: nd-kept ( -- n )
  s" min" aliases nip s" succ_le_succ" nat lf-names-of if 0 lf-names-at nip else 99 then + ;
: read-good ( e -- x outcome )
  drop s" tests/front/name-data/good.elab.ndjson" lib fx-on dup ok? if nd-kept else 0 then swap ;
T{ 0 ' read-good heap-sweep swap 0> -> 0 true }T
' noop sweep-slabs-xt !
\ The names' texts with room for j characters, every j until the read
\ fits: full or the same records (a dot between parts refused too).
' nd-texts sweep-slab-xt !
T{ 0 ' read-good slab-sweep swept? -> true }T
\ Data of format 4.4 holds no names: lf-names-data? is false.
T{ s" tests/front/whnf-slice.elab.ndjson" lib fx-on lf-names-data? -> outcome-ok false }T
bye
