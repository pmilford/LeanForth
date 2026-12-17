\ Unit tests of src/front/refl-data.fs (format 4.4's @[refl] lemmas, batch
\ 12, item S1) and of src/front/elab-data.fs's coe_decl tag, over
\ tests/front/whnf-slice.ndjson and the fixtures of tests/front/refl-data/
\ (written by tests/front/test_refl_data.py: the slice's records under a
\ format-4.4 header, Nat.le_refl standing in for Mathlib's le_refl under
\ the keys pinned Lean's mkPath gives @LE.le Nat instLENat). First each
\ fixture read on a stage of the slice that is not sealed: read, or
\ refused with its code at its line (a refl record is the file's line
\ 811); a root's ranks refused at its first build and at its query. Then
\ the slice loaded (tests/front/menv-slice.fs) with the good fixture:
\ lf-refl-match is getMatch (the relation's own keys, never a prefix's),
\ rfl on fa < fa is Lean's 529 and on fa ≤ fa not supported yet
\ (src/front/meta-tactic/goal.fs), and data of an older format answers
\ unsupported. The loading must not depend on BASE
\ and must leave BASE as it found it.
include ../support/tester.fs
hex require ../../src/front/refl-data.fs base @ decimal constant base-after-load
require ./menv-slice.fs
require ../../src/front/meta-tactic/goal.fs   \ rfl, below: loaded before any store is made
:noname ( -- c-addr u ) s" tests/front/refl-data/good.elab.ndjson" ; is menv-data
T{ base-after-load refl-kind elab-tag-coe-decl -> 16 25 9 }T

create lib /stage allot
T{ 14 lib stage-init s" tests/front/whnf-slice.ndjson" lib stage-read -> outcome-ok outcome-ok }T
: fx-on ( c-addr u stage -- outcome ) dup stage-manifest manifest-digest elab-read ;
create fx-buf 128 allot
: fx+ ( u c-addr n -- u' ) >r over fx-buf + r@ move r> + ;
: fixture ( "name" -- outcome )
  0 s" tests/front/refl-data/" fx+ parse-name fx+ s" .elab.ndjson" fx+ fx-buf swap lib fx-on ;
: refused ( outcome -- code line flag ) elab-error-code elab-error-line rot outcome-invalid = ;
: le-keys# ( r -- n ) lf-refl-keys nip ;
\ The one lemma's key count and rank, -1 -1 when not one was read (a
\ refused read leaves no record to look at).
: one-lemma ( -- n rank ) lf-refl-count 1 = if 0 le-keys# 0 lf-refl-rank else -1 -1 then ;

\ The good fixture: one lemma, its keys and rank; the coe_decl tag on id.
T{ fixture good lf-refl-count one-lemma -> outcome-ok 1 3 0 }T
T{ elab-tag-coe-decl elab-tag-count 4 elab-format-at? ed-format-level -> 1 true 4 }T
T{ fixture none lf-refl-count elab-tag-coe-decl elab-tag-count -> outcome-ok 0 0 }T
\ Refused reads: a member missing, added or of another type (10), keys
\ that are not one term (30), an unknown name (12), a rank beyond 32 bits
\ (19, unsupported), coe_decl on a theorem (14); in a format-4.3 file the
\ refl kind is unknown (11) and the coe_decl tag malformed (10). Nothing
\ is kept.
: beyond ( outcome -- code flag ) elab-error-code swap outcome-unsupported = ;
T{ fixture missing refused fixture extra refused -> 10 811 true 10 811 true }T
T{ fixture rank-text refused fixture keys-short refused -> 10 811 true 30 811 true }T
T{ fixture unknown refused fixture wide beyond lf-refl-count -> 12 811 true 19 true 0 }T
T{ fixture coe-thm refused elab-tag-coe-decl elab-tag-count -> 14 811 true 0 }T
T{ fixture refl-in-4.3 refused fixture coe-in-4.3 refused -> 11 811 true 10 811 true }T

\ A root's ranks, checked at its first build (data-index.fs): 0 and 1
\ built; two lemmas of rank 0, or rank 1 alone, refused (invalid), the
\ index marked refused until the next read.
: root-built ( -- outcome )
  rfl-rix dix-same-data rfl-kind rfl-rix lf-rix-kind! rfl-rix lf-rix-roots drop
  0 lf-refl-keys drop rfl-rix lf-rix-force ;
T{ fixture two root-built rfl-rix lf-rix-refused? lf-refl-count -> outcome-ok outcome-ok false 2 }T
T{ fixture same-rank root-built rfl-rix lf-rix-refused? -> outcome-ok outcome-invalid true }T
\ ... and a query of it is that refusal, never "no lemma" (the relation is
\ not looked at: 0 stands for it).
T{ 0 lf-refl-match rot drop -> 0 outcome-invalid }T
T{ fixture gap root-built rfl-rix lf-rix-refused? -> outcome-ok outcome-invalid true }T
T{ fixture good root-built rfl-rix lf-rix-refused? -> outcome-ok outcome-ok false }T
T{ elab-reset lib stage-free -> }T

\ ---- getMatch on the loaded slice.
require ./whnf-cases.fs
: rel ( c-addr u inst-u -- t ) 2>r l0 1 2swap cn nat app 0 2r> cn app ;
s" LE.le" s" instLENat" rel constant le-rel
s" LT.lt" s" instLTNat" rel constant lt-rel
: first-lemma? ( a n outcome -- n outcome flag ) rot @ 0 lf-refl@ = ;
T{ le-rel lf-refl-match first-lemma? -> 1 outcome-ok true }T
T{ lt-rel lf-refl-match rot drop -> 0 outcome-ok }T
\ The relation applied to its sides is no relation's key: none (getMatch,
\ never getMatchWithExtra's prefixes).
T{ le-rel fa app fa app lf-refl-match rot drop -> 0 outcome-ok }T
\ The index is made once per read: a second query, the same answer.
T{ le-rel lf-refl-match first-lemma? -> 1 outcome-ok true }T

\ ---- rfl on a relation other than Eq (goal.fs, Rfl.lean:98-117), the
\ sides defeq: fa < fa has no @[refl] lemma, Lean's 529 with its hint;
\ fa ≤ fa has one (Nat.le_refl here), whose application is not ported:
\ not supported yet.
: self ( rel -- t ) fa app fa app ;
lt-rel self constant lt-self  le-rel self constant le-self
: rfl-code ( type -- code ) 0 lf-mctx-view lf-goal-new made ['] lf-goal-refl catch dup if nip then ;
: detail-has? ( c-addr u -- flag ) 0 lfa-detail slab-at lfa-detail slab-count 2swap search nip nip ;
T{ lt-self rfl-code lf-author-code -> lf-author-throw 529 }T
T{ s" Hint: Add the `[refl]` attribute to reflexivity lemmas for" detail-has? -> true }T
lf-tac-forget
\ Sides that differ but are defeq: the goal shown is the relation on the
\ left side twice (Lean's `rel lhs lhs`), never the goal as written
\ (review of batch 12, M1).
lt-rel fa app nat 0 bv lam fa app app constant lt-redex
T{ lt-redex rfl-code lf-author-code -> lf-author-throw 529 }T
\ (the test's locals have no user names: fa prints as [anonymous]✝²)
T{ s" ⊢ [anonymous]✝² < [anonymous]✝²" detail-has? -> true }T
lf-tac-forget
\ Each 93 names its cause in the detail (review of batch 12, L3), on a
\ line of its own before the goal (review L1 of batch 14).
T{ le-self rfl-code lf-author-code -> lf-author-throw 93 }T
T{ s\" the cause: a @[refl] lemma, whose application is not ported\n" detail-has? -> true }T
lf-tac-forget
\ Data of an older format, or none: unsupported, never "no lemma".
: older ( -- level ) elab elab-level @ 3 elab elab-level ! ;
T{ older le-self rfl-code lf-author-code rot elab elab-level ! -> lf-author-throw 93 }T
T{ s\" the cause: elaboration data older than format 4.4, no @[refl] table\n" detail-has?
   -> true }T
lf-tac-forget
T{ elab-reset le-rel lf-refl-match rot drop lf-refl-count -> 0 outcome-unsupported 0 }T
bye
