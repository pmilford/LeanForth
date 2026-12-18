\ Tests of src/cli/leanforth-convert.fs (converter slice 1b;
\ docs/user/CONVERT.md): the library's answers to the converter (argument
\ counts, the place dot notation takes, defaults, a conclusion's head) on
\ the Init slices tests/author/init-slice.ndjson and
\ tests/front/eqns-slice.ndjson, and bin/leanforth convert's run: each
\ exit code, -o and --decl, with Init's grammar
\ (tests/convert/init.syntax.ndjson). Run from the repository root.
include ../support/tester.fs
include ../support/scratch.fs
require ../../src/load/cli.fs

[defined] >string-execute [if]
: quiet ( i*x xt -- j*x ) >string-execute 2drop ;
[else]
: quiet ( i*x xt -- j*x ) execute ;
[then]
: t= ( c-addr u c-addr' u' -- flag ) compare 0= ;
: slice ( -- c-addr u ) s" tests/author/init-slice.ndjson" ;

\ ---- 1. The library's answers.
T{ slice true lfc-library-open -> outcome-ok }T
T{ s" Nat.add_comm" cv-arity s" Eq.symm" cv-arity-all -> 2 true 4 true }T
T{ s" zork" cv-arity s" zork" cv-arity-all s" a..b" cv-arity -> false false false }T
\ Eq.symm's first explicit binder of a type headed by Eq: its only one.
T{ s" Eq.symm" s" Eq" cv-self s" Nat.add_comm" s" Eq" cv-self s" zork" s" Eq" cv-self
   -> 0 true false false }T
T{ s" Nat.add_comm" s" Nat" cv-self -> 0 true }T
: eq-result? ( c-addr u -- flag ) cv-result if s" Eq" t= else false then ;
T{ s" Nat.add_comm" eq-result? -> true }T
\ Eq.mpr's conclusion is a bound variable: no head.
T{ s" Eq.mpr" cv-result s" zork" cv-result -> false false }T
T{ s" Nat.add_comm" 0 cv-default? s" zork" 0 cv-default? -> false false }T
\ A name with a number part is no LeanForth word: the theorem stops.
T{ s" _private.Init.Data.Nat.Basic.0.Nat.add_comm.match_1_1" cvl-name
   ' cvl-spell catch nip -> 4711 }T
\ A full name store stops the theorem, as the memory running out; a
\ malformed name (a..b above) is no name.
lf-name-capacity constant names-setting
T{ lf-name-count @ lf-name-capacity! -> outcome-ok }T
T{ s" qq.fresh" ' cvl-name catch nip nip cv cv-why @ count s" the memory ran out" t=
   -> cv-throw true }T
T{ names-setting lf-name-capacity! -> outcome-ok }T
\ Lean's isNamespace for the opens (registerNamePrefixes): the prefixes of
\ the constants' user names, a private one's after its _private.M.0
\ (Nat.add_comm: its private match_1_1; its _f, internal, none); none
\ through a last part that starts with _ or is a number, or through a
\ number part; a name the library does not hold, none.
0 cvl-spaces slab-cut
T{ s" Nat" cvl-space? s" Nat.add" cvl-space? s" Nat.add_comm" cvl-space? s" Nat.brecOn" cvl-space?
   -> true true true true }T
T{ s" Nat.succ" cvl-space? s" _private" cvl-space? s" _private.Init" cvl-space? s" zork.y" cvl-space?
   -> false false false false }T
: num ( n u -- n' ) lfc-tier name-num throw ;
: str ( n c-addr u -- n' ) lfc-tier name-str throw ;
T{ s" Nat" cvl-name 7 num cvl-internal? s" Nat.add._f" cvl-name cvl-internal? s" Nat.add" cvl-name
   cvl-internal? -> true true false }T
: odd-private ( -- n ) s" _private.Init" cvl-name 0 num s" Qq" str ;
T{ odd-private cvl-user odd-private s" r" str cvl-user s" _private.Init" cvl-name 0 num cvl-user
   -> -1 -1 0 }T
: marks ( -- n ) 0 cvl-spaces slab-count cell-bits * 0 ?do i cvl-bits bit@ - loop ;
T{ marks odd-private s" r" str cvl-mark-user s" _private.Init" cvl-name 0 num s" foo" str
   cvl-mark-user s" x" cvl-name 5 num s" y" str cvl-mark-user marks = -> true }T
\ The name store full: the parse stops, full, and the answer is none; so
\ when the marks' memory runs out.
T{ lf-name-count @ lf-name-capacity! -> outcome-ok }T
T{ ps ps-stop off s" qq.spaced" cvl-space? ps ps-stop @ -> false outcome-full }T
T{ names-setting lf-name-capacity! -> outcome-ok }T
: spaces-limit ( j -- ) \ the marks' slab given back, with room for j
  cvl-spaces dup slab-unit -rot dup slab-free slab-init throw ;
cvl-spaces slab-limit constant spaces-most
T{ 4 spaces-limit ps ps-stop off s" Nat" cvl-space? ps ps-stop @ -> false outcome-full }T
\ A bit a name: a slab of 4 cells too small for the tier's names.
T{ ck-stage stage-by-name slab-count 4 cell-bits * > -> true }T
spaces-most spaces-limit  ps ps-stop off
lfc-library-close
\ List.merge (xs ys : List α) (le : α → α → Bool := by exact ...): a
\ default from its third explicit binder on.
T{ s" tests/front/eqns-slice.ndjson" true lfc-library-open -> outcome-ok }T
T{ s" List.merge" 2 cv-default? s" List.merge" 3 cv-default? -> true false }T
lfc-library-close
\ Format 4.5's names (converter batch 1e; tests/front/name-data/): a
\ constant's protection and the aliases from the data, Lean's binder names
\ where the export's differ; with older data or none, protection unknown,
\ no alias and the export's names.
: slice-data ( c-addr u -- outcome ) ck-stage dup stage-manifest manifest-digest elab-read ;
: resolves ( t-addr t-u p-addr p-u -- c-addr u 0 | why ) cv-env rn-resolve ;
: resolves-to ( t-addr t-u p-addr p-u c-addr u -- flag )
  2>r resolves if 2r> 2drop false else 2r> t= then ;
: stored-binder ( c-addr u i -- c-addr' u' ) cv-binder 0= abort" no binder" drop ;
T{ s" tests/front/whnf-slice.ndjson" true lfc-library-open -> outcome-ok }T
T{ s" Nat.add" cv-name-kind s" Nat.succ_le_succ" 1 stored-binder s" m" t= -> rn-unknown true }T
T{ s" min" 0 0 resolves -> rn-absent }T
\ Named arguments' dependence (cli/convert-stored.fs's cv-depends?):
\ Nat.succ_le_succ's third binder, n ≤ m, mentions n and m; m's type not n.
T{ 0 2 s" Nat.succ_le_succ" cv-depends? 1 2 s" Nat.succ_le_succ" cv-depends?
   0 1 s" Nat.succ_le_succ" cv-depends? -> true true false }T
\ typeMatchesBaseName on a head alone (cvl-matches: 1, 0, -1 unsure).
: k-const ( c-addr u -- e ) cvl-name 0 lfc-tier expr-const throw ;
: k-app ( f a -- e ) lfc-tier expr-app throw ;
: k-apps ( f a n -- e ) 0 ?do tuck k-app swap loop drop ;
: nat ( -- e ) s" Nat" k-const ;
: matches ( e c-addr u -- r ) cvl-name swap cvl-matches ;
\ Without elaboration data any definition may unfold (dot notation's
\ binder search, review of batches 1d-1e M2); a type never does.
T{ s" Nat.lt" k-const nat 2 k-apps s" Nat.le" matches nat s" Nat.le" matches -> -1 0 }T
T{ s" tests/front/name-data/good.elab.ndjson" slice-data -> outcome-ok }T
\ With the data: a reducible or instance-reducible definition unfolds
\ (GE.ge a b is LE.le b a), applied to enough arguments (else a lambda,
\ no match); a class's field may (unfoldProjInst?); an implicit reducible
\ one (Nat.lt), a type, a constant that is none, a binder of the
\ telescope match nothing but themselves; a recursor (whnfCore's iota)
\ and a smart unfolding (Nat.add's) are unsure, and so is a walk past
\ cvl-walk-most steps.
T{ s" GE.ge" k-const nat 4 k-apps dup s" LE.le" matches swap s" LT.lt" matches -> 1 -1 }T
T{ s" GE.ge" k-const nat 1 k-apps s" LE.le" matches s" outParam" k-const nat k-app s" Nat" matches
   -> 0 1 }T
T{ s" Nat.lt" k-const nat 2 k-apps s" Nat.le" matches nat s" LT.lt" matches -> 0 0 }T
T{ s" x" k-const s" Nat" matches 0 lfc-tier expr-bvar throw s" Nat" matches -> 0 0 }T
\ optParam α d is α: its value's second variable, the first argument.
T{ s" optParam" k-const nat k-app s" x" k-const k-app s" Nat" matches
   1 lfc-tier expr-bvar throw s" Nat" matches -> 1 0 }T
\ Nat.add has a smart unfolding: unsure whatever its status.
T{ s" Nat.add" cvl-decl drop cvl-opaque? s" GE.ge" cvl-decl drop cvl-opaque? -> true false }T
T{ s" Nat.rec" k-const s" Nat" matches s" Nat.add" k-const nat 2 k-apps s" Nat" matches -> -1 -1 }T
T{ nat nat 300 k-apps s" LT.lt" matches -> -1 }T
\ A sort, a Pi and a literal match nothing; mdata is unsure.
: type-of ( c-addr u -- e ) cvl-decl drop ck-stage staged-type@ ;
T{ s" Nat" type-of s" Nat" matches s" Nat.succ_le_succ" type-of s" Nat" matches -> 0 0 }T
T{ 0 lfc-tier expr-nat throw s" Nat" matches nat lfc-tier expr-mdata throw s" Nat" matches
   -> 0 -1 }T
\ The step table's bounds (review of batch 1f M1): a let, dependent or
\ not, is unsure (whnfCore's zeta may reach the head); a Pi and a string
\ literal match nothing; a tag outside the table is unsure.
: k-let ( nondep? -- e ) 0 swap let-head nat nat nat lfc-tier expr-let throw ;
T{ false k-let s" Nat" matches true k-let s" Nat" matches -> -1 -1 }T
T{ 0 0 pi-head nat nat lfc-tier expr-make throw s" Nat" matches
   0 lfc-tier expr-str throw s" Nat" matches -> 0 0 }T
T{ 0 cvl-step-of 21 cvl-step-of 13 cvl-step-of -> ' cvl-unsure ' cvl-unsure ' cvl-unsure }T
T{ 16 cvl-step-of 2 cvl-step-of 9 cvl-step-of 12 cvl-step-of -> ' cvl-no ' cvl-no ' cvl-no ' cvl-no }T
\ A refused claim stops the theorem, as the memory running out.
: walk-why ( e c-addr u -- code c-addr' u' ) ['] matches catch >r 2drop drop r> cv cv-why @ count ;
: slab-limit! ( j slab -- ) dup slab-unit -rot dup slab-free slab-init throw ;
cvl-args slab-limit constant args-most   cvl-envs slab-limit constant envs-most
T{ 0 cvl-args slab-limit! nat nat k-app s" Nat" walk-why s" the memory ran out" t= -> cv-throw true }T
args-most cvl-args slab-limit!
T{ 0 cvl-envs slab-limit! s" GE.ge" k-const nat 4 k-apps s" LE.le" walk-why s" the memory ran out" t=
   -> cv-throw true }T
envs-most cvl-envs slab-limit!
\ Lean's addLValArg: the first binder of any kind of the type, explicit
\ (its place among the explicit ones), implicit (Lean names it: a stop);
\ one before it that may unfold to the type stops.
: self-why ( f-addr f-u t-addr t-u -- code c-addr u )
  ['] cv-self catch >r 2drop 2drop r> cv cv-why @ count ;
T{ s" Nat.lt_of_lt_of_le" s" LT.lt" cv-self -> 0 true }T
T{ s" Nat.lt_of_lt_of_le" s" LE.le" self-why
   s" dot notation past a binder whose type may unfold to the type's head" t= -> cv-throw true }T
T{ s" Nat.le_succ_of_le" s" Nat" self-why s" dot notation Lean passes by a binder's name" t=
   -> cv-throw true }T
T{ s" Nat.add" cv-name-kind s" Nat.succ" cv-name-kind s" zork" cv-name-kind
   -> rn-protected rn-plain rn-none }T
T{ s" min" 0 0 s" Nat.succ" resolves-to -> true }T
T{ s" add" s" Nat" resolves s" succ" s" Nat" s" Nat.succ" resolves-to -> rn-absent true }T
T{ s" Nat.succ_le_succ" 0 stored-binder s" n" t= s" Nat.succ_le_succ" 1 stored-binder nip
   -> true 0 }T
T{ s" tests/front/whnf-slice.elab.ndjson" slice-data s" Nat.add" cv-name-kind
   -> outcome-ok rn-unknown }T
lfc-library-close

\ ---- 2. bin/leanforth convert: the text, its exit code.
s" convert-a.lean" scratch-file 2constant lean-file
s" convert-a.lf" scratch-file 2constant lf-file
: put ( c-addr u -- ) lean-file w/o create-file throw >r r@ write-file throw r> close-file throw ;
: set-options ( -- ) cli-options s" tests/convert/init.syntax.ndjson" cli-state opt-syntax 2!
  slice cli-state opt-env 2! lean-file 0 cli-file! ;
: run-text ( c-addr u -- code ) put set-options ['] cli-convert-run quiet ;
: run-to ( c-addr u -- code ) put set-options lf-file cli-state opt-out 2! ['] cli-convert-run quiet ;
create got 1024 chars allot
: written ( -- c-addr u )
  lf-file r/o open-file throw >r got 1024 r@ read-file throw r> close-file throw got swap ;
s" theorem t (a b : Nat) : a + b = b + a := by exact Nat.add_comm a b" 2constant add-comm
T{ add-comm run-to -> 0 }T
T{ written s\" theorem t\n  Nat explicit: a Nat explicit: b\n  a b + b a + =\n:= by\n  a b Nat.add_comm by-exact\nend t\n" t= -> true }T
T{ s" theorem t (h : 1 = 1) : 1 = 1 := by exact h.symm" run-to -> 0 }T
T{ written s" h Eq.symm by-exact" search nip nip -> true }T
\ One theorem not converted: a comment line in its place, exit 2.
T{ s" theorem t : 1 = 1 := by decide theorem u : 1 = 1 := by rfl" run-to -> 2 }T
T{ written s" \ not converted: t: a form with no row (Lean.Parser.Tactic.decide) at 1:24" search
   nip nip -> true }T
T{ add-comm run-text -> 0 }T
\ --decl: the theorem named, or exit 4 when none is.
T{ add-comm put set-options s" t" cli-state opt-decl 2! ' cli-convert-run quiet -> 0 }T
T{ add-comm put set-options s" u" cli-state opt-decl 2! ' cli-convert-run quiet -> 4 }T
\ Input it cannot read: a parse error, no syntax data, no library, a
\ file that is not UTF-8, missing files, an -o it cannot write.
T{ s" theorem t : 1 = := by rfl" run-text -> 4 }T
T{ add-comm put cli-options lean-file 0 cli-file! ' cli-convert-run quiet -> 4 }T
T{ add-comm put cli-options s" tests/convert/init.syntax.ndjson" cli-state opt-syntax 2!
   lean-file 0 cli-file! ' cli-convert-run quiet -> 4 }T
T{ s\" theorem t : 1 = 1 := by rfl \xff" run-text -> 4 }T
T{ add-comm put set-options s" tests/convert/no-such.lean" 0 cli-file! ' cli-convert-run quiet -> 4 }T
T{ add-comm put set-options s" tests/convert/no-such.ndjson" cli-state opt-syntax 2!
   ' cli-convert-run quiet -> 4 }T
T{ add-comm put set-options s" tests/convert/no-such.ndjson" cli-state opt-env 2!
   ' cli-convert-run quiet 0= -> false }T
\ An -o FILE that cannot be written: exit 4, as an input not read (review L3).
T{ add-comm put set-options s" tests/convert/no-such/x.lf" cli-state opt-out 2! ' cli-convert-run quiet
   -> 4 }T
\ The binders Lean adds itself, from the stored statement
\ (cli/convert-stored.fs; tests/convert/stored.lean, its export): each
\ binder's name and kind, the universes, each type form written, and
\ each one not written refusing the theorem at the name kept.
s" tests/convert/stored.ndjson" 2constant stored
: set-stored ( -- ) set-options stored cli-state opt-env 2! ;
: stored-to ( c-addr u -- code ) put set-stored lf-file cli-state opt-out 2! ['] cli-convert-run quiet ;
: has ( c-addr u -- flag ) written 2swap search nip nip ;
T{ stored true lfc-library-open -> outcome-ok }T
T{ s" lv" 0 cv-binder 2swap s" α" t= -> 1 true true }T
T{ s" lv" 6 cv-binder 2swap s" h" t= s" lv" 7 cv-binder s" lv" 8 cv-binder
   s" nosuch" 0 cv-binder -> 0 true true false false false }T
T{ s" hy" 1 cv-binder 2swap nip -> 3 true 0 }T
T{ s" lv" 1 cv-universe -rot s" v" t= s" lv" 2 cv-universe s" C" 0 cv-universe
   s" nosuch" 0 cv-universe -> true true false false false }T
lfc-library-close
T{ s" theorem lv (h : ζ) : ζ := by exact h" stored-to -> 0 }T
T{ written s\" theorem lv\n  universe u\n  universe v\n  u v max Sort implicit: α\n  u v imax Sort implicit: β\n  u 1 + Type implicit: γ\n  Type implicit: δ\n  u Type implicit: ε\n  Prop implicit: ζ\n  ' ζ explicit: h\n  ' ζ\n:= by\n  ' h by-exact\nend lv\n" t= -> true }T
T{ s" theorem ar (h : P) : P := by exact h" stored-to -> 0 }T
T{ s\" Prop implicit: P\n  ' P ' P -> implicit: f\n  Prop Prop -> implicit: F\n  ' F ' P $ implicit: g\n  ' P @ C implicit: c\n"
   has -> true }T
T{ s" theorem hy (h : P) : P := by exact h" stored-to -> 0 }T
T{ s" ' P @ C instance: inst✝1" has -> true }T
\ mg's statement is lv's node, its binders named ζ and h: P is none of them.
T{ s" theorem mg (h : P) : P := by exact h" stored-to s" no local and no constant (identifier P)" has
   -> 2 true }T
: refused ( c-addr u -- flag ) \ the theorem's text, not converted: a type not written
  stored-to 2 = s" a binder type the converter cannot write (identifier " has and ;
T{ s" theorem z0 (h : ζ) : ζ := by exact h" refused -> true }T
T{ s" theorem dep (h : ζ) : ζ := by exact h" refused -> true }T
T{ s" theorem ib (h : ζ) : ζ := by exact h" refused -> true }T
T{ s" theorem lm (h : ζ) : ζ := by exact h" refused -> true }T
T{ s" theorem wc (h : ζ) : ζ := by exact h" refused -> true }T
T{ s" theorem deep (h : ζ) : ζ := by exact h" refused -> true }T
T{ s" theorem lh (h : ζ) : ζ := by exact h" refused -> true }T
T{ s" theorem hb (h : ζ) : ζ := by exact h" refused -> true }T
\ Universes Lean left to elaboration (converter batch 1g): au's auto-bound
\ α and β are written `_`, their universes not declared, so the front
\ end makes them metavariables in Lean's order, also of a max (am's α,
\ Sort (max 1 u_2 u_3)); a section variable's (av) and a hidden binder's
\ (ah, Sort u_1 and Sort u_2) stop; one alone is declared (a1).
T{ s" theorem au (x : PSum α β) : x = x := by rfl" stored-to -> 0 }T
T{ written s\" theorem au\n  _ implicit: α\n  _ implicit: β\n  ' α ' β PSum explicit: x\n  x x =\n:= by\n  by-rfl\nend au\n" t=
   -> true }T
: left ( c-addr u -- flag ) stored-to 2 = s" a universe Lean leaves to elaboration" has and ;
T{ s" variable {α : Sort _} theorem av (x : PSum α β) : x = x := by rfl" left -> true }T
T{ s" theorem ah (h : a = a) (k : b = b) : True := by trivial" left -> true }T
T{ s" theorem am (h : α = PSum β γ) : True := by trivial" stored-to
   s\" _ implicit: α\n  _ implicit: β\n  _ implicit: γ\n  ' α ' β ' γ PSum = explicit: h\n" has -> 0 true }T
T{ s" theorem a1 (x : Option α) : x = x := by rfl" stored-to
   s\" theorem a1\n  universe u_1\n  u_1 Type implicit: α\n" has -> 0 true }T
\ A type that is no sort but holds such universes (converter batch 1h):
\ af's m : Type u_1 → Type u_2 is written `_` too.
T{ s" theorem af (x : MT m α) : x = x := by rfl" stored-to
   s\" theorem af\n  _ implicit: m\n  _ implicit: α\n  ' m ' α MT explicit: x\n" has -> 0 true }T
\ Under a binder (PD's ∀ m, m = n mentions n), a type Lean cleans (OP's
\ k : optParam Nat n: its default does not count), PF's h : ∀ m, m = n
\ mentioning n but not p, and a let (LD's),
\ which stops (cv-throw), as a constant not there does.
T{ s" tests/convert/stored.ndjson" true lfc-library-open -> outcome-ok }T
T{ 0 1 s" PD" cv-depends? 0 2 s" af" cv-depends? 0 1 s" af" cv-depends? -> true true false }T
T{ 0 1 s" OP" cv-depends? 1 2 s" PF" cv-depends? 0 2 s" PF" cv-depends? -> false false true }T
T{ 0 1 s" LD" ' cv-depends? catch nip nip nip nip -> 4711 }T
T{ 0 1 s" NoSuch" ' cv-depends? catch nip nip nip nip -> 4711 }T
T{ 0 3 s" PD" ' cv-depends? catch nip nip nip nip -> 4711 }T
\ A domain deeper than the walk's guard (deep's d) stops, as cvs-written's
\ does (review of batches 1g-1h, finding 3).
T{ 0 1 s" deep" ' cv-depends? catch nip nip nip nip -> 4711 }T
T{ s" theorem ag (x : PSum (NT g) β) : x = x := by rfl" stored-to
   s\" theorem ag\n  _ implicit: g\n  _ implicit: β\n" has -> 0 true }T
\ Lean's binder kinds from the elaboration data, not the export's (BK.expl
\ takes n explicitly; its export's node, shared with BK.impl, says {n}).
: bk-to ( c-addr u elab? -- code ) \ with the elaboration data when elab? is true
  >r put set-options s" tests/front/binder-merge.ndjson" cli-state opt-env 2!
  r> if s" tests/front/binder-merge.elab.ndjson" cli-state opt-elab 2! then
  lf-file cli-state opt-out 2! ['] cli-convert-run quiet ;
s" theorem BK.expl : n + 0 = n := by rfl" 2constant bk-expl
T{ bk-expl false bk-to s" implicit: n" has -> 0 true }T
T{ bk-expl true bk-to s" explicit: n" has -> 0 true }T
T{ s" theorem BK.impl : n + 0 = n := by rfl" true bk-to s" implicit: n" has -> 0 true }T
\ Dot notation by the projection records (cli/convert-stored.fs's
\ cv-proj) on the whnf slice: with its format-3.2 data (no parents
\ known), with format 4.5's, without data (a structure-like type not
\ described; Nat, recursive, surely no structure).
: dot-to ( c-addr u d-addr d-u -- code ) \ no data for d-u = 0
  2>r put set-options s" tests/front/whnf-slice.ndjson" cli-state opt-env 2!
  2r> dup if cli-state opt-elab 2! else 2drop then lf-file cli-state opt-out 2!
  ['] cli-convert-run quiet ;
s" tests/front/whnf-slice.elab.ndjson" 2constant old-data
s" tests/front/name-data/good.elab.ndjson" 2constant new-data
s" theorem t (h : 1 = 1 ∧ 2 = 2) : 2 = 2 := by exact h.2" 2constant and-2
s" theorem t (h : 1 = 1 ∧ 2 = 2) : 1 = 1 := by exact h.foo" 2constant and-foo
T{ and-2 old-data dot-to s" h And.right by-exact" has -> 0 true }T
T{ s" theorem t (h : 1 = 1 ∧ 2 = 2) (i : Fin 3) : i.1 = i.val := by exact h.left" old-data dot-to
   s" i Fin.val i Fin.val =" has s" h And.left by-exact" has -> 0 true true }T
T{ and-foo old-data dot-to s" whose parents the data does not give (identifier h.foo)" has -> 2 true }T
T{ and-foo new-data dot-to s" naming no constant of the type's namespace" has -> 2 true }T
T{ s" theorem t (i : Fin 3) : 1 = 1 := by exact i.foo" s" tests/front/name-data/parent.elab.ndjson"
   dot-to s" on a structure with a parent" has -> 2 true }T
T{ s" theorem t (l : LE Nat) : 1 = 1 := by exact l.le" old-data dot-to s" a class's field" has
   -> 2 true }T
T{ s" theorem t (h : 1 = 1 ∧ 2 = 2) : 1 = 1 := by exact h.3" old-data dot-to s" .N on no field" has
   -> 2 true }T
\ A run without data after runs with data: none read (the earlier run's
\ data were once taken for this library's, its stage at the same place).
T{ and-2 0 0 dot-to s" elaboration data does not describe" has -> 2 true }T
T{ s" theorem t (n : Nat) : n.succ = n.succ := by rfl" 0 0 dot-to s" n Nat.succ n Nat.succ =" has
   -> 0 true }T
\ Ne, not in the slice: no structure. Or, two constructors: none either.
T{ s" theorem t (h : 1 ≠ 2) : 1 = 1 := by exact h.foo" 0 0 dot-to
   s" naming no constant of the type's namespace" has -> 2 true }T
T{ s" theorem t (h : 1 = 1 ∨ 2 = 2) : 1 = 1 := by exact h.foo" 0 0 dot-to
   s" naming no constant of the type's namespace" has -> 2 true }T
\ The opens with format 4.5's protection (review of batches 1d-1e, H1;
\ its probes p29 and p37): pinned Lean refuses both theorems hiding a name
\ (Unknown identifier `succ_le_succ`; `succ` taken as an auto-bound
\ implicit, then "Function expected"), and the converter stops at it.
\ Open, or opened by name or renamed, Nat's constant is taken.
: le-succ ( c-addr u -- c-addr' u' ) \ the open, then the theorem
  s" theorem t {a b : Nat} (h : a ≤ b) : Nat.succ a ≤ Nat.succ b := by exact " ;
create opened 400 chars allot  variable opened#
: open+ ( c-addr u -- ) tuck opened opened# @ + swap move opened# +! ;
: opened-text ( o-addr o-u p-addr p-u -- c-addr u )
  0 opened# ! 2swap open+ s"  " open+ le-succ open+ open+ opened opened# @ ;
: opened-to ( o-addr o-u p-addr p-u -- code ) opened-text new-data dot-to ;
T{ s" open Nat hiding succ_le_succ" s" succ_le_succ h" opened-to
   s" no local and no constant (identifier succ_le_succ)" has -> 2 true }T
T{ s" open Nat" s" succ_le_succ h" opened-to s" h Nat.succ_le_succ by-exact" has -> 0 true }T
T{ s" open Nat (succ_le_succ)" s" succ_le_succ h" opened-to s" h Nat.succ_le_succ by-exact" has
   -> 0 true }T
T{ s" open Nat renaming succ_le_succ → ss" s" ss h" opened-to s" h Nat.succ_le_succ by-exact" has
   -> 0 true }T
T{ s\" open Nat hiding succ\ntheorem t {a b : Nat} (h : a ≤ b) : succ a ≤ succ b := by exact Nat.succ_le_succ h"
   new-data dot-to s" no local and no constant (identifier succ)" has -> 2 true }T
T{ s\" open Nat\ntheorem t {a b : Nat} (h : a ≤ b) : succ a ≤ succ b := by exact Nat.succ_le_succ h"
   new-data dot-to s" a Nat.succ b Nat.succ ≤" has -> 0 true }T
\ Named arguments with Lean's binder names (format 4.5): n named, m (a
\ hygienic name) _, the explicit h; without them, and to an eliminator,
\ a stop.
: nm-text ( c-addr u -- c-addr' u' ) \ the theorem whose proof is exact c-addr u
  0 opened# ! s" theorem t {a b : Nat} (h : a ≤ b) : Nat.succ a ≤ Nat.succ b := by exact "
  open+ open+ opened opened# @ ;
\ Past f's own binders Lean goes on into those its result unfolds to
\ (review of batches 1g-1h, H1; its probe hand_n10, Subrelation): a
\ conclusion headed by a definition (LE.le) or a bound variable (Or.elim's
\ c) stops; an inductive type (Eq) or a sort (LE.le's own Prop) does not.
s" a named argument to a function whose result may unfold to binders" 2constant unfolds
T{ s" Nat.succ_le_succ (n := a) h" nm-text new-data dot-to unfolds has -> 2 true }T
T{ s" theorem t (h : 1 = 1 ∨ 1 = 1) : 1 = 1 := by exact Or.elim (h := h) id id" new-data dot-to
   unfolds has -> 2 true }T
T{ s" theorem t (a b : Nat) (h : a = b) : b = a := by exact Eq.symm (h := h)" new-data dot-to
   s" _ _ _ h @ Eq.symm by-exact" has -> 0 true }T
T{ s" theorem t : LE.le (α := Nat) 1 1 := by exact Nat.le_refl 1" new-data dot-to
   s" Nat _ 1 1 @ LE.le" has -> 0 true }T
\ An instance binder after every argument is _ (finding 5): decide's h.
T{ s" theorem t : Decidable.decide (p := 1 = 1) = Decidable.decide (1 = 1) := by rfl"
   new-data dot-to s" 1 1 = _ @ Decidable.decide" has -> 0 true }T
T{ s" Nat.succ_le_succ (n := a) h" nm-text old-data dot-to
   s" a named argument without Lean's binder names" has -> 2 true }T
\ A name the library does not hold gives no reason (the converter has
\ stopped at it as no constant before it asks).
T{ s" " put set-options s" tests/front/whnf-slice.ndjson" cli-state opt-env 2!
   new-data cli-state opt-elab 2! cli-convert-library ok? s" zork" cv-named-why -> true 0 }T
T{ s" Nat.casesOn (zero := h)" nm-text new-data dot-to s" a named argument to an eliminator" has
   -> 2 true }T
T{ s" Nat.rec (zero := h)" nm-text new-data dot-to s" a named argument to an eliminator" has
   -> 2 true }T
\ Probe p13 of the re-check (review M2): n.f with f's first Nat binder
\ implicit, which Lean passes as (n := n); it stops, never placed later.
T{ s" theorem t (n m : Nat) (h : n ≤ m) : n ≤ Nat.succ m := by exact n.le_succ_of_le h" new-data dot-to
   s" dot notation Lean passes by a binder's name (identifier n.le_succ_of_le)" has -> 2 true }T
\ From a snapshot of the library in place of its export.
s" convert-a.lfsnap" scratch-file 2constant snap-file
T{ 20000000 ck-start slice true ck-load ok? -> true }T
T{ ck-check snap-file s" {}" ck-snapshot-save ok? -> true }T
ck-release
T{ add-comm put set-options 0 0 cli-state opt-env 2! snap-file cli-state opt-snapshot 2!
   ' cli-convert-run quiet -> 0 }T
\ Every name a lookup interns stays for the run, past the names' own
\ setting (64): 70 theorems refused for 70 names, then Nat.zero_add found,
\ a name no earlier lookup interned.
create many 4096 chars allot   variable many#
: many+ ( c-addr u -- ) tuck many many# @ + swap move many# +! ;
: digits+ ( n -- ) 0 <# #s #> many+ ;
: unknown+ ( i -- ) s"  theorem t" many+ dup digits+ s"  : y" many+ digits+ s"  = 1 := by rfl" many+ ;
: unknowns ( -- c-addr u ) 0 many# ! 70 0 do i unknown+ loop bl many many# @ + c! 1 many# +!
  s" theorem z (n : Nat) : 0 + n = n := by exact Nat.zero_add n" many+ many many# @ ;
T{ unknowns put set-options 0 0 cli-state opt-env 2! snap-file cli-state opt-snapshot 2!
   ' cli-convert-run quiet convert-counts -> 2 1 70 71 }T
T{ lf-name-capacity -> names-setting }T
\ The command line's options: -o and --decl each take the next argument.
T{ cli-options s" -o" ' cli-out-option quiet cli-state opt-out @ -> 0 }T
T{ cli-options s" --decl" ' cli-decl-option quiet cli-state opt-decl @ -> 0 }T

bye
