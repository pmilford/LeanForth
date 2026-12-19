\ Unit tests of the converter (src/convert/convert.fs, src/convert/forms.fs;
\ docs/user/CONVERT.md) outside the checker: Lean text parsed with Init's
\ grammar (tests/convert/init.syntax.ndjson, made by
\ scripts/export-syntax.sh) and written as LeanForth text, the library's
\ answers from the stub table below. Each row family and writer, each
\ refusal with its reason and place, names through namespaces and opens,
\ --decl, the layout, and every slab refusing in turn (the theorem not
\ converted, for the memory, never another text). Run from the root.
include ../support/tester.fs
require ../../src/load/convert.fs
\ Rows that are wrong (section 6 and the end), made while loading as
\ every row is (none of convert/forms.fs's): a token or a child written
\ as a term, a malformed action.
form: Lean.Parser.Tactic.tacticSorry 0
form: Lean.Parser.Term.suffices suffices
form: Lean.Parser.Tactic.tacticAdmit 0z

context-new throw context-use
T{ s" tests/convert/init.syntax.ndjson" grammar-read -> outcome-ok }T

\ ---- The stub library: NAME explicit all default result self-type place
\ (- for none): the explicit and all binder counts, the first explicit
\ binder with a default, the head of the conclusion, and the place of the
\ first explicit binder whose type is headed by self-type.
name-table: stubs
: const: ( "name" "texts" -- ) parse-name stubs name-entry align texts+ texts-end ;
const: Nat 0 0 - - - -
const: Bool 0 0 - - - -
const: List 1 1 - - - -
const: Wrap 0 0 - - - -
const: Old 0 0 - - - -
const: Cls 0 0 - - - -
const: Shy 0 0 - - - -
const: Bare 0 0 - - - -
const: Nat.succ 1 1 - Nat - -
const: Nat.le_succ_of_le 1 3 - LE.le - -
const: Nat.add_comm 2 2 - Eq - -
const: Nat.sub_eq_of_eq_add 1 4 - Eq Eq 0
const: Eq.symm 1 4 - Eq Eq 0
const: Eq.trans 2 6 - Eq Eq 0
const: LE.le.trans 2 6 - LE.le LE.le 0
const: LE.le.far 1 3 - LE.le LE.le 2
const: List.merge 3 4 2 List - -
const: Foo.bar 0 0 - - - -
const: Foo.only 0 0 - - - -
const: Foo.only.deep 0 0 - - - -
const: Baz.bar 0 0 - - - -
const: Baz.qux 0 0 - - - -
const: bar 0 0 - - - -
const: Foo.Sub.x 0 0 - - - -
const: Foo.Sub.In.y 0 0 - - - -
const: Baz.Sub.x 0 0 - - - -
const: Odd x x - - - -
const: LE.le.ghost - - - - LE.le 0
const: Half 1 - - - - -
const: List.length 1 2 - Nat List 0
const: Nat.bad 1 1 - - Bool 0
const: Prod.mk 2 4 - Prod - -
const: Prod.fst 1 3 - - Prod 0
const: Prod.snd 1 3 - - Prod 0
const: Prod.swap 1 3 - Prod Prod 0
const: Foo.Prod.swap 1 3 - Nat Prod 0
const: And.left 1 3 - - And 0
const: Wrap.val 1 1 - Nat Wrap 0
const: Old.val 1 1 - Nat Old 0
const: Pair.it 0 0 - Prod - -
const: LE.le.zz 1 3 - LE.le LE.le 0
const: Nm.f 2 3 - - - -
const: Nm.g 2 2 - - - -
const: Nm.s 1 2 - - - -
const: Nm.i 1 3 - - - -
const: Nm.dd 2 2 0 - - -
const: Nm.e 1 1 - - - -
const: Nm.u 1 2 - - - -
const: Nm.x2 2 2 - - - -
const: Nm.g2 3 3 - - - -
const: Nm.st 1 2 - - - -
: stub ( c-addr u -- texts true | false ) stubs name-table-find dup if name-entry-data true then ;
: stub-field ( c-addr u k -- c-addr2 u2 flag )
  >r stub 0= if r> drop 0 0 false exit then r> swap texts-at 2dup s" -" compare 0<> ;
: stub-number ( c-addr u k -- n true | false ) \ x: not known (-1)
  stub-field 0= if 2drop false exit then 2dup s" x" compare 0= if 2drop -1 true exit then
  decimal>number 2drop d>s true ;
:noname ( c-addr u -- n true | false ) 0 stub-number ; is cv-arity
:noname ( c-addr u -- n true | false ) 1 stub-number ; is cv-arity-all
:noname ( c-addr u k -- flag ) >r 2 stub-number if r> < 0= else r> drop false then ; is cv-default?
:noname ( c-addr u -- c-addr' u' true | false ) 3 stub-field dup 0= if nip nip then ; is cv-result
:noname ( f-addr f-u t-addr t-u -- k true | false )
  2over 4 stub-field 0= if 2drop 2drop 2drop false exit then compare
  if 2drop false else 5 stub-number then ; is cv-self
\ The structures (convert/dot.fs's cv-proj): NAME then each field's
\ projection and kind (1 a field, +2 a class's, +4 a subobject's, +8 the
\ parents not known); a type not listed is no structure, one whose field
\ is - not described by the data.
name-table: structs
: struct: ( "name" "texts" -- ) parse-name structs name-entry align texts+ texts-end ;
struct: Prod Prod.fst 1 Prod.snd 1
struct: And And.left 1 And.right 1
struct: Wrap Wrap.toBase 5 Wrap.val 1
struct: Cls Cls.op 3
struct: Old Old.val 9
struct: Shy - 8
struct: Bare Bare.it 1
: struct-text ( texts i -- c-addr u ) swap texts-at ;
: struct-kind ( texts i -- kind ) 1+ struct-text decimal>number 2drop d>s ;
:noname ( t-addr t-u k -- c-addr u kind )
  >r structs name-table-find ?dup 0= if r> drop 0 0 0 exit then
  name-entry-data r> 2* 2dup struct-text 2swap struct-kind
  >r 2dup s" -" compare 0= if 2drop 0 0 then r> ; is cv-proj

\ The stored types of the theorems with binders Lean adds (convert/
\ implicit.fs): NAME then each leading binder's name (- hygienic) and kind;
\ binder i's type is written Ti, the universe parameter is u.
name-table: binders
: binders: ( "name" "texts" -- ) parse-name binders name-entry align texts+ texts-end ;
binders: t α 1 a 1 h 0
binders: Foo.w α 1 - 3 xs 1 - 3 k 0
binders: v - 0 α 1
binders: q end 1 h 0
binders: e α 1 - 3 - 3 l 0
binders: vx n 0 h 0
binders: ni α 1 a 1 inst 3 h 0
binders: Nm.f α 1 x 0 h 0
binders: Nm.g x 0 y 0
binders: Nm.s x 0 s 2
binders: Nm.i α 1 inst 3 x 0
binders: Nm.dd x 0 y 0
binders: Nm.e x 0
binders: Nm.u x 0
binders: Nm.x2 x 0 x 0
binders: Nm.g2 x 0 y 0 h 0
binders: Nm.st s 2 x 0
binders: many n0 1 n1 1 n2 1 n3 1 n4 1 n5 1 n6 1 n7 1 n8 1 n9 1 na 1 nb 1 nc 1 nd 1 ne 1 nf 1 ng 1
: binder-text ( c-addr u k -- c-addr' u' true | false )
  >r binders name-table-find dup 0= if r> drop 0 false exit then name-entry-data r> swap texts-at
  dup 0<> ;
:noname ( c-addr u i -- n-addr n-u kind true | false )
  >r 2dup r@ 2* binder-text 0= if r> drop 2drop 2drop false exit then
  2swap r> 2* 1+ binder-text drop decimal>number 2drop d>s
  >r 2dup s" -" compare 0= if drop 0 then r> true ; is cv-binder
:noname ( c-addr u i base -- ) drop nip nip s" T" cv-word u>decimal cv-emit ; is cv-binder-type
\ named.fs's defaults, before the library's answers are set: no binder
\ names, so no named argument is placed.
T{ s" Nm.f" cv-named-why cvn-unnamed = -> true }T
T{ 0 1 s" Nm.f" ' cv-depends? catch nip nip nip nip -> cv-throw }T
\ Named arguments (convert/named.fs): Nm.f's h depends on its x, Nm.g2's
\ h on its x; Nm.e is an eliminator.
: nm-dep ( c-addr u -- k true | false ) \ the binder Nm's third binder depends on
  2dup s" Nm.f" compare 0= if 2drop 1 true exit then s" Nm.g2" compare 0= 0 swap ;
:noname ( k j c-addr u -- flag ) nm-dep if rot = swap 2 = and else 2drop false then ;
is cv-depends?
:noname ( c-addr u -- why | 0 ) s" Nm.e" compare if 0 else c" a named argument to an eliminator" then ;
is cv-named-why
:noname ( c-addr u i -- n-addr n-u true | false )
  if 2drop false exit then binders name-table-find if s" u" true else false then ; is cv-universe
\ ---- The sink and the reports, collected; the text with its layout
\ squeezed to single spaces (the layout has its own test).
create sunk 8192 chars allot  variable sunk#
create told 8192 chars allot  variable told#
: sink+ ( c-addr u -- ) tuck sunk sunk# @ chars + swap chars move sunk# +! ;
: tell+ ( c-addr u -- ) tuck told told# @ chars + swap chars move told# +! ;
' sink+ cv cv-sink !  ' tell+ cv cv-tell !
: blank? ( c -- flag ) bl 1+ < ;
: squeezed ( -- c-addr u ) \ sunk's text, each run of blanks one space
  0 sunk# @ 0 ?do sunk i chars + c@ dup blank? if drop dup if dup 1- sunk + c@ bl = 0=
    if bl over sunk + c! 1+ then then else over sunk + c! 1+ then loop
  dup if dup 1- sunk + c@ bl = if 1- then then sunk swap ;
: go ( c-addr u -- outcome ) 0 sunk# ! 0 told# ! 0 0 cv cv-decl 2! convert-text ;
\ Run XT with what it prints kept off the output (Gforth 0.7.3 has no >string-execute: it prints).
[defined] >string-execute [if]
: quiet ( i*x xt -- j*x ) >string-execute 2drop ;
[else]
: quiet ( i*x xt -- j*x ) execute ;
[then]
: conv ( c-addr u -- c-addr' u' ) go outcome-ok <> abort" conv: outcome" squeezed ;
: why ( c-addr u -- c-addr' u' ) go drop told told# @ ;
: t= ( c-addr u c-addr' u' -- flag ) compare 0= ;

\ ---- 1. Theorems converted: binders, the statement, := by, the tactics.
T{ s" theorem t {a b : Nat} (h : a ≤ b) : a ≤ b + 1 := by exact Nat.le_succ_of_le h" conv
   s" theorem t Nat implicit: a Nat implicit: b a b ≤ explicit: h a b 1 + ≤ := by h Nat.le_succ_of_le by-exact end t"
   t= -> true }T
T{ convert-counts -> 1 0 1 }T
\ The layout: a line per binder group, the tactics two spaces deeper.
T{ s" theorem t (a : Nat) : a = a := by rfl" go sunk sunk# @
   s\" theorem t\n  Nat explicit: a\n  a a =\n:= by\n  by-rfl\nend t\n" t= -> outcome-ok true }T
\ generalize's word and its two names on one line, wherever the term ends.
create gen-text 400 chars allot   variable gen#
: gen+ ( c-addr u -- ) tuck gen-text gen# @ + swap move gen# +! ;
: gen-long ( k -- c-addr u ) \ a term of k + 1 operands
  0 gen# ! s" theorem t (a : Nat) : a = a := by generalize hhhhhhhhhhhhhhhhhhhh : a" gen+
  0 ?do s"  + a" gen+ loop s"  = xxxxxxxxxxxxxxxxxxxx" gen+ gen-text gen# @ ;
: widest ( c-addr u -- n ) \ its longest line
  0 >r begin dup while 2dup 10 byte-index dup r> max >r 1+ /string repeat 2drop r> ;
: gen-one-line? ( k -- flag ) \ on one line, and no line past the printer's width
  gen-long go drop sunk sunk# @ 2dup widest lf-pf-width > 0= >r
  s" by-generalize-eq: hhhhhhhhhhhhhhhhhhhh xxxxxxxxxxxxxxxxxxxx" search nip nip r> and ;
: gen-lines? ( -- flag ) true 30 0 do i gen-one-line? and loop ;
T{ gen-lines? -> true }T
\ Binder kinds; ⦃⦄ and instance binders; a binder with no type.
T{ s" theorem t ⦃a : Nat⦄ [inst : Nat] (b) : a = b := by rfl" conv
   s" theorem t Nat strict-implicit: a Nat instance: inst _ explicit: b a ' b = := by by-rfl end t" t= -> true }T
\ An instance binder with no name: Lean's inst✝, which no text can name.
T{ s" theorem t [Nat] [List Nat] (inst : Nat) : inst = inst := by rfl" conv
   s" theorem t Nat instance: inst✝ Nat List instance: inst✝ Nat explicit: inst inst inst = := by by-rfl end t" t= -> true }T
\ Notations: operands first, the constant the macro gives.
T{ s" theorem t (a b : Nat) (l : List Nat) : a - b * a / b % a ^ b ∣ a ∧ (a ≥ b ∨ a > b) ↔ ¬ a ≠ b ∧ a ∈ l ∧ a ∉ l ∧ l ++ a :: l = l := by rfl" conv
   s" theorem t Nat explicit: a Nat explicit: b Nat List explicit: l a b a * b / a b ^ % - a ∣ a b ≥ a b > ∨ ∧ a b ≠ ¬ l a Membership.mem l a Membership.mem ¬ l a l List.cons HAppend.hAppend l = ∧ ∧ ∧ ↔ := by by-rfl end t"
   t= -> true }T
\ Binding forms: ∀, →, a dependent arrow, fun, ∃ with and without
\ brackets, a binder predicate; the closers once per local.
T{ s" theorem t : ∀ (x y : Nat), x = y → (z : Nat) → ∃ w, ∃ (u v : Nat), (fun (k : Nat) j => k) w = u + v + z := by rfl" conv
   s" theorem t Nat explicit: x Nat explicit: y x y = Nat explicit: z _ explicit: w Nat explicit: u Nat explicit: v Nat explicit: k _ explicit: j k fun fun ' w $ u v + z + = ∃ ∃ ∃ ∀ → ∀ ∀ := by by-rfl end t"
   t= -> true }T
T{ s" theorem t (l : List Nat) : (∃ x ∈ l, x < 2) ∧ ∀ y ≤ 3, y ≠ 4 ∧ (∃ z > 1, z ≥ 0) ∧ ∀ w ∉ l, w = w := by rfl" conv
   s" theorem t Nat List explicit: l _ explicit: x l ' x Membership.mem ' x 2 < ∧ ∃ _ explicit: y ' y 3 ≤ ' y 4 ≠ _ explicit: z ' z 1 > ' z 0 ≥ ∧ ∃ _ explicit: w l ' w Membership.mem ¬ ' w ' w = → ∀ ∧ ∧ → ∀ ∧ := by by-rfl end t"
   t= -> true }T
\ Terms: ascription, holes, anonymous constructors, sorts and universes.
T{ s" theorem t {α : Sort u} {β : Type v} (p : Prop) (q : Type) : (⟨(p : Prop), _⟩ : Nat × Nat) = ?_ := by rfl" conv
   s" theorem t universe u universe v u Sort implicit: α v Type implicit: β Prop explicit: p Type explicit: q << p Prop : _ >> Nat Nat Prod : ?_ = := by by-rfl end t"
   t= -> true }T
\ Applications: a constant with as many arguments as it takes, more, fewer
\ (unapplied), @ with every binder, a local function, a name alone.
T{ s" theorem t (a b : Nat) (f : Nat → Nat) : Nat.add_comm a b = Nat.add_comm a ∧ @Nat.le_succ_of_le a b f = f a := by exact Nat.succ" conv
   s" theorem t Nat explicit: a Nat explicit: b Nat Nat → explicit: f a b Nat.add_comm ' Nat.add_comm a $ = a b ' f @ Nat.le_succ_of_le ' f a $ = ∧ := by ' Nat.succ by-exact end t"
   t= -> true }T
\ Dot notation on a local: its type's head (written, or a notation's),
\ the local at the place of the first binder of that type; on a have
\ without a type, the head of its value's conclusion.
T{ s" theorem t (a b c : Nat) (h : a ≤ b) (k : b ≤ c) (e : a = b) : a ≤ c := by have q := Nat.sub_eq_of_eq_add e; exact h.trans k; exact q.symm; exact e.symm; exact (e.trans e)" conv
   s" theorem t Nat explicit: a Nat explicit: b Nat explicit: c a b ≤ explicit: h b c ≤ explicit: k a b = explicit: e a c ≤ := by e Nat.sub_eq_of_eq_add by-have:= q h k LE.le.trans by-exact ' q Eq.symm by-exact e Eq.symm by-exact e e Eq.trans by-exact end t"
   t= -> true }T

\ ---- 2. Tactics: a word each, terms first.
T{ s" theorem t (a : Nat) (h : a = a) : a = a := by intro x; intro; intro x y; intros; constructor; left; right; assumption; contradiction; exfalso; trivial; skip; done; subst_vars; subst h; clear h; specialize h a; change a = a" conv
   s" theorem t Nat explicit: a a a = explicit: h a a = := by by-intro: x by-intro: _ by-intro[ x y ] by-intros by-constructor by-left by-right by-assumption by-contradiction by-exfalso by-trivial by-skip by-done by-subst-vars h by-subst h by-clear ' h a $ by-specialize a a = by-change end t"
   t= -> true }T
T{ s" theorem t (a : Nat) (h : a = a) : a = a := by rw [h, ← Nat.add_comm] at h; rwa [h]; rwa [h] at h; simp; simp [h]; simp only [← h] at h; simp_all; simp_all [h]; simp_all only [h]; dsimp" conv
   s" theorem t Nat explicit: a a a = explicit: h a a = := by by-rw[ ' h ' Nat.add_comm <- ] at[ h ] by-rwa[ ' h ] by-rwa[ ' h ] at[ h ] by-simp by-simp[ ' h ] by-simp-only[ ' h <- ] at[ h ] by-simp-all by-simp-all[ ' h ] by-simp-all-only[ ' h ] by-dsimp end t"
   t= -> true }T
T{ s" theorem t (a : Nat) (h : a = a) : a = a := by obtain ⟨x, -⟩ := h; rintro ⟨y, _⟩ rfl; · exact x; induction a; induction a with | zero => rfl | succ k ih => exact ih" conv
   s" theorem t Nat explicit: a a a = explicit: h a a = := by ' h by-obtain[ << x - >> ] by-rintro[ << y _ >> rfl ] { ' x by-exact a by-induction a by-induction-with | zero => by-rfl | succ k ih => ' ih by-exact by-end } end t"
   t= -> true }T
\ cases and induction (prover batch A's words): with and without
\ alternatives, induction's generalizing; generalize, with an equation
\ and at a hypothesis or everywhere; (t; t'), its names kept inside it.
T{ s" theorem t (a : Nat) (h : a = a) : a = a := by cases h; cases a with | zero => rfl | succ k => exact h" conv
   s" theorem t Nat explicit: a a a = explicit: h a a = := by ' h by-cases ' a by-cases-with | zero => by-rfl | succ k => ' h by-exact by-end end t"
   t= -> true }T
T{ s" theorem t (a : Nat) (h : a = a) : a = a := by induction a generalizing h; induction a generalizing h with | zero => rfl" conv
   s" theorem t Nat explicit: a a a = explicit: h a a = := by a by-induction generalizing[ h ] a by-induction-with generalizing[ h ] | zero => by-rfl by-end end t"
   t= -> true }T
T{ s" theorem t (a : Nat) (h : a = a) : a = a := by generalize a = x at h; generalize k : a + 1 = y at *; exact k x" conv
   s" theorem t Nat explicit: a a a = explicit: h a a = := by ' a by-generalize: x at[ h ] a 1 + by-generalize-eq: k y at[ * ] ' k ' x $ by-exact end t"
   t= -> true }T
T{ s" theorem t (a : Nat) (h : a = a) : a = a := by (rfl; exact h); · rfl" conv
   s" theorem t Nat explicit: a a a = explicit: h a a = := by by-paren by-rfl ' h by-exact by-end { by-rfl } end t"
   t= -> true }T
\ omega (batch O1's by-omega); with a configuration, a stop.
T{ s" theorem t (a : Nat) : a ≤ a + 1 := by omega" conv
   s" theorem t Nat explicit: a a a 1 + ≤ := by by-omega end t" t= -> true }T
T{ s" theorem t (a : Nat) : a ≤ a + 1 := by omega +splitDisjunctions" why
   s" not converted: t: an option (Lean.Parser.Tactic.optConfig) at 1:44" t= -> true }T
T{ s" theorem t (a : Nat) : a = a := by generalize a = x, a = y" why
   s" not converted: t: several parts where one is taken (Lean.Parser.Tactic.generalize) at 1:34" t= -> true }T
T{ s" theorem t (a : Nat) (h : a = a) : a = a := by cases k : a" why
   s" not converted: t: an option (Lean.binderIdent) at 1:52" t= -> true }T
T{ s" theorem t (a : Nat) : a = a := by cases a, a" why
   s" not converted: t: several parts where one is taken (Lean.Parser.Tactic.cases) at 1:34" t= -> true }T
\ Batch 1i's tactic rows: rcases as obtain, split, ext, simpa's six words,
\ funext, rename_i, case and next, all_goals, try, infer_instance,
\ exists, replace and let with a type, decide, show; each one's stops.
: tac ( c-addr u -- c-addr' u' ) 0 gen# ! s" theorem t (a : Nat) (h : a = a) : a = a := by " gen+ gen+ gen-text gen# @ ;
: tac-conv ( c-addr u -- c-addr' u' ) tac conv s" := by " search drop 6 /string ;
T{ s" rcases h with ⟨x, -⟩; rcases (h) with x | y" tac why
   s" not converted: t: several parts where one is taken (Lean.Parser.Tactic.rcasesPatMed) at 1:84" t= -> true }T
T{ s" rcases h with ⟨x, -⟩; exact x" tac-conv s" ' h by-obtain[ << x - >> ] ' x by-exact end t" t= -> true }T
T{ s" rcases k : h with x" tac why
   s" not converted: t: an option (Lean.binderIdent) at 1:53" t= -> true }T
T{ s" rcases h, h with x" tac why
   s" not converted: t: several parts where one is taken (Lean.Parser.Tactic.rcases) at 1:46" t= -> true }T
T{ s" rcases h" tac why
   s" not converted: t: a part missing (Lean.Parser.Tactic.rcases) at 1:46" t= -> true }T
T{ s" split; split at h; split at ⊢" tac why
   s" not converted: t: a name that is no identifier (Lean.Parser.Tactic.locationType) at 1:74" t= -> true }T
T{ s" split; split at h" tac-conv s" by-split by-split at[ h ] end t" t= -> true }T
T{ s" split at *" tac why
   s" not converted: t: split at * (by-split takes one place) (Lean.Parser.Tactic.locationWildcard) at 1:55" t= -> true }T
T{ s" split at h h" tac why
   s" not converted: t: split at several places (Lean refuses) (Lean.Parser.Tactic.locationHyp) at 1:55" t= -> true }T
T{ s" split at h ⊢" tac why
   s" not converted: t: split at several places (Lean refuses) (Lean.Parser.Tactic.locationHyp) at 1:55" t= -> true }T
T{ s" split a" tac why
   s" not converted: t: an option (identifier a) at 1:52" t= -> true }T
T{ s" ext; ext x _; exact x" tac-conv s" by-ext by-ext[ x _ ] ' x by-exact end t" t= -> true }T
T{ s" ext ⟨x, y⟩" tac why
   s" not converted: t: an ext pattern that is no name or _ (Lean.Parser.Tactic.rintroPat.one) at 1:50" t= -> true }T
T{ s" ext rfl" tac why
   s" not converted: t: an ext pattern that is no name or _ (Lean.Parser.Tactic.rintroPat.one) at 1:50" t= -> true }T
T{ s" ext : 2" tac why
   s" not converted: t: an option (token :) at 1:50" t= -> true }T
T{ s" simpa; simpa [h]; simpa only [h]; simpa only; simpa using h" tac-conv
   s" by-simpa by-simpa[ ' h ] by-simpa-only[ ' h ] by-simpa-only[ ] ' h by-simpa-using end t" t= -> true }T
T{ s" simpa [h] using h; simpa only [h] using a; simpa only using h" tac-conv
   s" ' h by-simpa-using[ ' h ] ' a by-simpa-only-using[ ' h ] ' h by-simpa-only-using[ ] end t" t= -> true }T
T{ s" simpa?" tac why s" not converted: t: a form with no row (Lean.Parser.Tactic.tacticSimpa?_) at 1:46" t= -> true }T
T{ s" simpa!" tac why s" not converted: t: a form with no row (Lean.Parser.Tactic.tacticSimpa!_) at 1:46" t= -> true }T
T{ s" simpa +arith" tac why
   s" not converted: t: an option (Lean.Parser.Tactic.optConfig) at 1:52" t= -> true }T
T{ s" funext; funext x _; exact x" tac-conv s" by-funext by-funext[ x _ ] ' x by-exact end t" t= -> true }T
T{ s" funext (x, y)" tac why
   s" not converted: t: a name that is no identifier (Lean.Parser.Term.tuple) at 1:53" t= -> true }T
T{ s" rename_i x _; exact x" tac-conv s" by-rename-i[ x _ ] ' x by-exact end t" t= -> true }T
\ A block's ; goes on inside it, as Lean parses it.
T{ s\" \n  case succ k _ => exact k\n  next x => exact x\n  case _ => rfl; next => rfl" tac-conv
   s" by-case: succ k _ => ' k by-exact by-end by-next x => ' x by-exact by-end by-case: _ => by-rfl by-next => by-rfl by-end by-end end t" t= -> true }T
T{ s\" \n  next x => rfl\n  exact x" tac why
   s" not converted: t: a name that is no local and no constant (identifier x) at 3:8" t= -> true }T
T{ s" case inl | inr => rfl" tac why
   s" not converted: t: several parts where one is taken (Lean.Parser.Tactic.case) at 1:46" t= -> true }T
T{ s\" \n  all_goals rfl\n  try (exact h)\n  infer_instance; exists a, h; decide; show a = a" tac-conv
   s" by-all-goals by-rfl by-end by-try by-paren ' h by-exact by-end by-end by-infer-instance by-exists[ a h ] by-decide a a = by-show end t" t= -> true }T
T{ s" decide +kernel" tac why
   s" not converted: t: an option (Lean.Parser.Tactic.optConfig) at 1:53" t= -> true }T
T{ s" replace h : a = a := h; let x : Nat := a; exact x" tac-conv
   s" a a = ' h by-replace: h Nat ' a by-let: x ' x by-exact end t" t= -> true }T
T{ s" replace h := h" tac why
   s" not converted: t: a let or replace without its type (Lean.Parser.Term.letIdDecl) at 1:54" t= -> true }T
T{ s" let x := a" tac why
   s" not converted: t: a let or replace without its type (Lean.Parser.Term.letIdDecl) at 1:50" t= -> true }T
T{ s" replace ⟨x, y⟩ := h" tac why
   s" not converted: t: a have that names no hypothesis (Lean.Parser.Term.letPatDecl) at 1:54" t= -> true }T
\ Named arguments (batch 1h): every binder given, @ f, the rest with $;
\ an implicit or instance binder _, an explicit one the next positional
\ argument, or _ when a named one left depends on it; nested calls; the
\ stops where Lean eta-expands, leaves binders, takes a default, finds
\ no binder, elaborates an eliminator, or the head is no constant.
: nm ( c-addr u -- c-addr' u' ) 0 gen# ! s" theorem t (a : Nat) (h : a = a) : a = a := by exact " gen+ gen+ gen-text gen# @ ;
T{ s" Nm.f (x := a) h" nm conv
   s" theorem t Nat explicit: a a a = explicit: h a a = := by _ a h @ Nm.f by-exact end t" t= -> true }T
T{ s" Nm.f (h := h)" nm conv
   s" theorem t Nat explicit: a a a = explicit: h a a = := by _ _ h @ Nm.f by-exact end t" t= -> true }T
T{ s" Nm.f (x := a) h a" nm conv
   s" theorem t Nat explicit: a a a = explicit: h a a = := by _ a h @ Nm.f a $ by-exact end t" t= -> true }T
T{ s" Nm.i (x := a)" nm conv
   s" theorem t Nat explicit: a a a = explicit: h a a = := by _ _ a @ Nm.i by-exact end t" t= -> true }T
T{ s" Nm.f (x := Nm.f (x := a) h) h" nm conv
   s" theorem t Nat explicit: a a a = explicit: h a a = := by _ _ a h @ Nm.f h @ Nm.f by-exact end t" t= -> true }T
\ A name taken once (Lean's eraseNamedArg): the second x the positional;
\ the dependence read from the later binder of the name (h's on x).
T{ s" Nm.x2 (x := a) h" nm conv
   s" theorem t Nat explicit: a a a = explicit: h a a = := by a h @ Nm.x2 by-exact end t" t= -> true }T
T{ s" Nm.g2 (y := a) (h := h)" nm conv
   s" theorem t Nat explicit: a a a = explicit: h a a = := by _ a h @ Nm.g2 by-exact end t" t= -> true }T
T{ s" Nm.s (x := a) (s := a)" nm conv
   s" theorem t Nat explicit: a a a = explicit: h a a = := by a a @ Nm.s by-exact end t" t= -> true }T
T{ s" Nm.g (y := a)" nm why
   s" not converted: t: a named argument Lean eta-expands for (identifier Nm.g) at 1:52" t= -> true }T
T{ s" Nm.s (x := a)" nm why
   s" not converted: t: binders left after the named arguments (@ takes them all) (identifier Nm.s) at 1:52" t= -> true }T
T{ s" Nm.f (q := a) a h" nm why
   s" not converted: t: a named argument no binder takes (identifier Nm.f) at 1:52" t= -> true }T
T{ s" Nm.e (x := a)" nm why
   s" not converted: t: a named argument to an eliminator (identifier Nm.e) at 1:52" t= -> true }T
T{ s" h (x := a)" nm why
   s" not converted: t: a named argument to no constant (identifier h) at 1:52" t= -> true }T
T{ s" (Nm.f) (x := a)" nm why
   s" not converted: t: a named argument to no constant (Lean.Parser.Term.paren) at 1:52" t= -> true }T
T{ s" @Nm.f (x := a)" nm why
   s" not converted: t: a named argument to no constant (Lean.Parser.Term.explicit) at 1:52" t= -> true }T
\ The data with fewer binders than the count: nothing guessed.
T{ s" Nm.u (x := a)" nm why
   s" not converted: t: a named argument the converter cannot place (identifier Nm.u) at 1:52" t= -> true }T
T{ s" Nm.dd (y := a)" nm why
   s" not converted: t: an argument left out that has a default (identifier Nm.dd) at 1:52" t= -> true }T
\ A strict-implicit binder with a named argument after it is _
\ (processStrictImplicitArg); an explicit one left out with no named
\ argument left stops (Lean leaves it); a named argument taken already,
\ and a later name the data does not reach, make no dependence (eta).
T{ s" Nm.st (x := a)" nm conv
   s" theorem t Nat explicit: a a a = explicit: h a a = := by _ a @ Nm.st by-exact end t" t= -> true }T
T{ s" Nm.f (x := a)" nm why
   s" not converted: t: binders left after the named arguments (@ takes them all) (identifier Nm.f) at 1:52" t= -> true }T
T{ s" Nm.g2 (x := a) (h := h)" nm why
   s" not converted: t: a named argument Lean eta-expands for (identifier Nm.g2) at 1:52" t= -> true }T
T{ s" Nm.u (z := a)" nm why
   s" not converted: t: a named argument Lean eta-expands for (identifier Nm.u) at 1:52" t= -> true }T
\ have: with a type and a term, a term alone, by a block, unnamed.
\ Re-check H1: a constant is written as the text's reader reads it back
\ (convert.fs's cv-as-read; the reader has the namespace around and no
\ opens): _root_.bar beside the file's own Qux.bar (the probe p4.lean) or
\ the library's Foo.bar, and in a declaration's prefix namespace; bar
\ where nothing around takes it (no Qux.bar, an open, the root).
T{ s" theorem Qux.bar : 0 = 0 := by rfl namespace Qux theorem t : 0 = 0 := by exact _root_.bar end Qux" conv
   s" theorem Qux.bar 0 0 = := by by-rfl end Qux.bar namespace Qux theorem t 0 0 = := by ' _root_.bar by-exact end t end Qux"
   t= -> true }T
T{ s" namespace Qux theorem t : 0 = 0 := by exact _root_.bar end Qux" conv
   s" namespace Qux theorem t 0 0 = := by ' bar by-exact end t end Qux" t= -> true }T
T{ s" namespace Foo theorem t : 0 = 0 := by exact _root_.bar end Foo" conv
   s" namespace Foo theorem t 0 0 = := by ' _root_.bar by-exact end t end Foo" t= -> true }T
T{ s" open Foo theorem t : 0 = 0 := by exact _root_.bar" conv
   s" theorem t 0 0 = := by ' bar by-exact end t" t= -> true }T
T{ s" theorem Qux.bar : 0 = 0 := by rfl theorem t : 0 = 0 := by exact bar" conv
   s" theorem Qux.bar 0 0 = := by by-rfl end Qux.bar theorem t 0 0 = := by ' bar by-exact end t"
   t= -> true }T
T{ s" theorem Qux.bar : 0 = 0 := by rfl theorem Qux.t : 0 = 0 := by exact _root_.bar" conv
   s" theorem Qux.bar 0 0 = := by by-rfl end Qux.bar theorem Qux.t 0 0 = := by ' _root_.bar by-exact end Qux.t"
   t= -> true }T
T{ s" theorem Qux.bar : 0 = 0 := by rfl theorem Qux.t : 0 = 0 := by simp [_root_.bar]" conv
   s" theorem Qux.bar 0 0 = := by by-rfl end Qux.bar theorem Qux.t 0 0 = := by by-simp[ ' _root_.bar ] end Qux.t"
   t= -> true }T
\ An application (Eq.symm h, cv-saturated) and a dotted name.
T{ s" theorem Foo.Eq.symm : 0 = 0 := by rfl namespace Foo theorem t (h : 0 = 0) : 0 = 0 := by exact _root_.Eq.symm h end Foo" conv
   s" theorem Foo.Eq.symm 0 0 = := by by-rfl end Foo.Eq.symm namespace Foo theorem t 0 0 = explicit: h 0 0 = := by h _root_.Eq.symm by-exact end t end Foo"
   t= -> true }T
\ A file's own declaration Lean reaches through a namespace: its
\ protection is known (re-check 2, the dual stop): a plain one is taken,
\ a protected one is not; written in full it reads back.
T{ s" theorem Qux.zork : 0 = 0 := by rfl namespace Qux theorem t : 0 = 0 := by exact zork end Qux" conv
   s" theorem Qux.zork 0 0 = := by by-rfl end Qux.zork namespace Qux theorem t 0 0 = := by ' Qux.zork by-exact end t end Qux"
   t= -> true }T
T{ s" protected theorem Qux.zork : 0 = 0 := by rfl namespace Qux theorem t : 0 = 0 := by exact zork end Qux" why
   s" not converted: Qux.t: a name that is no local and no constant (identifier zork) at 1:89"
   t= -> true }T
T{ s" theorem Qux.zork : 0 = 0 := by rfl namespace Qux theorem t : 0 = 0 := by exact Qux.zork end Qux" conv
   s" theorem Qux.zork 0 0 = := by by-rfl end Qux.zork namespace Qux theorem t 0 0 = := by ' Qux.zork by-exact end t end Qux"
   t= -> true }T
\ Re-check 2 H1: what a command puts in Lean's scope. A declaration's
\ full name D and every D.x (a constructor, a field, a where's own), so
\ the probes g1 and g2 stop (at the first name D.x may capture); a mutual
\ block, an instance with no name, export, deriving and an attribute that
\ may make a declaration (ext) lose the file's names; an example, #check,
\ simp and inline do not.
: lost? ( c-addr u -- flag ) why s" may declare names the converter does not keep" search nip nip ;
T{ s" inductive P5 where | trivial namespace P5 theorem g1 : True := by exact trivial end P5" why
   s" not converted: P5.g1: a short name found through a namespace (protection unknown) (identifier True) at 1:55"
   t= -> true }T
T{ s" structure P6 where rfl : Nat namespace P6 theorem g2 : (1 : Nat) = 1 := by exact rfl end P6" why
   s" not converted: P6.g2: a short name found through a namespace (protection unknown) (identifier Nat) at 1:60"
   t= -> true }T
T{ s" def f : Nat := g where g : Nat := 1 namespace f theorem t : 0 = 0 := by exact bar end f" why
   s" not converted: f.t: a short name found through a namespace (protection unknown) (identifier bar) at 1:78"
   t= -> true }T
\ Re-check 3 H2: the file's instances change Lean's instance resolution
\ (the probes q11, q12): a named instance, attribute [instance] and
\ [default_instance] lose the file's names too. Re-check 3 H1: a
\ variable's instance binder (q1, q10), which Lean includes and the
\ text's statement does not carry, stops a theorem the library does not
\ hold. Re-check 3 M1: nothing after #exit converts (q14).
T{ s" instance foo : Inhabited Nat := ⟨0⟩ namespace foo theorem t : 0 = 0 := by exact bar end foo" lost?
   s" def Q12.five : Inhabited Nat := ⟨5⟩ attribute [instance] Q12.five theorem t : 0 = 0 := by rfl" lost?
   s" attribute [default_instance] Foo.bar theorem t : 0 = 0 := by rfl" lost? -> true true true }T
T{ s" variable [trivial : Inhabited Nat] theorem Q1.t : True := by exact trivial" why
   s" not converted: Q1.t: a variable's instance binder the text does not carry (Lean.Parser.Command.declaration) at 1:35"
   t= -> true }T
T{ s" section variable [Inhabited Nat] end theorem t : 0 = 0 := by rfl" conv
   s" theorem t 0 0 = := by by-rfl end t" t= -> true }T
T{ s" variable (n : Nat) theorem t : 0 = 0 := by rfl" conv s" theorem t 0 0 = := by by-rfl end t" t= -> true }T
T{ s" variable [Inhabited Nat] theorem Foo.bar : 0 = 0 := by rfl" conv
   s" theorem Foo.bar 0 0 = := by by-rfl end Foo.bar" t= -> true }T
T{ s" theorem a : 1 = 1 := by rfl #exit theorem b : 2 = 2 := by rfl" conv
   s" theorem a 1 1 = := by by-rfl end a" t= convert-counts -> true 1 0 1 }T
T{ s" #exit theorem b : 2 = 2 := by rfl" go drop s" theorem t : 0 = 0 := by rfl" conv
   s" theorem t 0 0 = := by by-rfl end t" t= -> true }T
\ Re-check 3 M2: a plain attribute not listed loses the names; a span
\ covers every D.x below D, not only its children (q15: Foo.Prod.mk.injEq
\ before the library's Prod.mk.injEq; here Qux.Foo.Sub.x before Foo.Sub.x).
T{ s" @[nospecialize] theorem Qux.e : 0 = 0 := by rfl theorem t : 0 = 0 := by rfl" lost? -> true }T
T{ s" structure Qux.Foo where mk :: a : Nat namespace Qux theorem t : 0 = 0 := by exact Foo.Sub.x end Qux" why
   s" not converted: Qux.t: a declaration of the file the text does not hold (identifier Foo.Sub.x) at 1:82"
   t= -> true }T
T{ s" mutual theorem P5m.trivial : 1 = 1 := by rfl end namespace P5m theorem g5 : True := by exact trivial end P5m" lost?
   s" instance : Inhabited Nat := ⟨0⟩ theorem t : 0 = 0 := by rfl" lost?
   s" export Foo (bar) theorem t : 0 = 0 := by rfl" lost?
   s" structure S where x : Nat deriving Repr theorem t : 0 = 0 := by rfl" lost?
   s" @[ext] theorem Qux.e : 0 = 0 := by rfl theorem t : 0 = 0 := by rfl" lost?
   s" attribute [ext] Foo.bar theorem t : 0 = 0 := by rfl" lost? -> true true true true true true }T
\ A declaration kind the table does not name (coinductive): its names are lost.
T{ s" coinductive C : Prop where | mk : C → C theorem t : 0 = 0 := by rfl" lost? -> true }T
T{ s" @[simp] theorem Qux.e : 0 = 0 := by rfl theorem t : 0 = 0 := by rfl" lost?
   s" attribute [inline] Foo.bar theorem t : 0 = 0 := by rfl" lost?
   s" attribute [-simp] Foo.bar theorem t : 0 = 0 := by rfl" lost?
   s" example : 0 = 0 := by rfl theorem t : 0 = 0 := by rfl" lost?
   s" #check 0 theorem t : 0 = 0 := by rfl" lost? -> false false false false false }T
\ Lost costs nothing to a theorem the library holds (Init's: the library
\ then holds what the file declares).
T{ s" export Foo (bar) theorem Foo.bar : 0 = 0 := by rfl" conv
   s" theorem Foo.bar 0 0 = := by by-rfl end Foo.bar" t= -> true }T
\ Re-check 2 M1: a theorem naming one the converter stopped stops, the
\ file's others convert (the probe g8).
T{ s" theorem P8.ok : 2 = 2 := by rfl private theorem P8.foo : 1 = 1 := by rfl namespace P8 theorem g8 : 1 = 1 := by exact P8.foo end P8" go
   drop told told# @ s" not converted: P8.foo: a private theorem (Lean.Parser.Command.private) at 1:32not converted: P8.g8: a declaration of the file the text does not hold (identifier P8.foo) at 1:117" t=
   sunk sunk# @ s" end P8.ok" search nip nip -> true true }T
\ Re-check 2 L1: rooting in an @ call, in a short application, in the
\ constants a notation writes; a second, shorter file in the same
\ context reads no name of the first (the tables' end marks).
T{ s" theorem Foo.Eq.symm : 0 = 0 := by rfl namespace Foo theorem t (h : 0 = 0) : 0 = 0 := by exact @_root_.Eq.symm Nat 0 0 h end Foo" conv
   s" theorem Foo.Eq.symm 0 0 = := by by-rfl end Foo.Eq.symm namespace Foo theorem t 0 0 = explicit: h 0 0 = := by Nat 0 0 h @ _root_.Eq.symm by-exact end t end Foo"
   t= -> true }T
T{ s" theorem Foo.Eq.symm : 0 = 0 := by rfl namespace Foo theorem t : 0 = 0 := by exact _root_.Eq.symm end Foo" conv
   s" theorem Foo.Eq.symm 0 0 = := by by-rfl end Foo.Eq.symm namespace Foo theorem t 0 0 = := by ' _root_.Eq.symm by-exact end t end Foo"
   t= -> true }T
T{ s" theorem Qux.Prod.mk : 0 = 0 := by rfl namespace Qux theorem t (a : Nat) : (a, a) = (a, a) := by rfl end Qux" conv
   s" theorem Qux.Prod.mk 0 0 = := by by-rfl end Qux.Prod.mk namespace Qux theorem t Nat explicit: a a a _root_.Prod.mk a a _root_.Prod.mk = := by by-rfl end t end Qux"
   t= -> true }T
T{ s" theorem Qux.aaa : 0 = 0 := by rfl theorem Qux.bar : 0 = 0 := by rfl" go
   s" theorem Q.b : 0 = 0 := by rfl namespace Qux theorem t : 0 = 0 := by exact _root_.bar end Qux" conv
   s" theorem Q.b 0 0 = := by by-rfl end Q.b namespace Qux theorem t 0 0 = := by ' bar by-exact end t end Qux"
   t= -> outcome-ok true }T
T{ s" theorem Qux.zork : 0 = 0 := by rfl" go
   s" namespace Qux theorem t : 0 = 0 := by exact zork end Qux" why
   s" not converted: Qux.t: a name that is no local and no constant (identifier zork) at 1:44"
   t= -> outcome-ok true }T
T{ s" theorem Foo.Prod.mk : 0 = 0 := by rfl namespace Foo theorem t (a : Nat) : _root_.Prod.mk a = _root_.Prod.mk a := by rfl end Foo" conv
   s" theorem Foo.Prod.mk 0 0 = := by by-rfl end Foo.Prod.mk namespace Foo theorem t Nat explicit: a ' _root_.Prod.mk a $ ' _root_.Prod.mk a $ = := by by-rfl end t end Foo"
   t= -> true }T
\ A declaration whose name is not kept (over 255 bytes, a count's most)
\ stops every later theorem the library does not hold: the converter no
\ longer knows the file's names. One of 255 bytes is kept.
create lbuf 320 allot
: n-decl ( n -- c-addr u ) s" theorem " lbuf swap move lbuf 8 + over [char] A fill
  s"  : 0 = 0 := by rfl theorem t : 0 = 0 := by rfl" 2 pick lbuf 8 + + swap move lbuf swap 54 + ;
: n-lost? ( n -- flag ) n-decl why s" may declare names the converter does not keep" search nip nip ;
T{ 255 n-lost? 256 n-lost? 260 n-lost? -> false true true }T
T{ 260 n-decl why s" not converted: t: a command before it that may declare names the converter does not keep (Lean.Parser.Command.declaration) at 1:287"
   t= -> true }T
\ A name bound in ( .. ) or all_goals stays a local after it, as in Lean's
\ goal; after try t, which Lean keeps only when t succeeds, a use of it
\ stops, a library constant of the name not taken (review of batch 1i);
\ a name bound again after the try is a local, and a slot a try's name
\ held, once freed, holds a sure one.
T{ s\" theorem t (h : 0 = 0) : 0 = 0 := by\n  (have zork : 0 = 0 := h)\n  exact zork" conv
   s" theorem t 0 0 = explicit: h 0 0 = := by by-paren 0 0 = ' h by-have: zork by-end ' zork by-exact end t" t= -> true }T
T{ s\" theorem t (h : 0 = 0) : 0 = 0 := by\n  all_goals have zork : 0 = 0 := h\n  exact zork" conv
   s" theorem t 0 0 = explicit: h 0 0 = := by by-all-goals 0 0 = ' h by-have: zork by-end ' zork by-exact end t" t= -> true }T
T{ s\" theorem t (h : 0 = 0) : 0 = 0 := by\n  try have zork : 0 = 0 := h\n  exact zork" why
   s" not converted: t: a name a try may have bound (Lean.Parser.Tactic.exact) at 3:2" t= -> true }T
T{ s\" theorem t (h : 0 = 0) : 0 = 0 := by\n  try have bar : 0 = 0 := h\n  exact bar" why
   s" not converted: t: a name a try may have bound (Lean.Parser.Tactic.exact) at 3:2" t= -> true }T
T{ s\" theorem t (h : 0 = 0) : 0 = 0 := by\n  try have zork : 0 = 0 := h\n  have zork : 0 = 0 := h\n  exact zork" conv
   s" theorem t 0 0 = explicit: h 0 0 = := by by-try 0 0 = ' h by-have: zork by-end 0 0 = ' h by-have: zork ' zork by-exact end t" t= -> true }T
T{ s\" theorem t (h : 0 = 0) : 0 = 0 := by\n  · try have zork : 0 = 0 := h\n    exact h\n  have k : 0 = 0 := h\n  exact k" conv
   s" theorem t 0 0 = explicit: h 0 0 = := by { by-try 0 0 = ' h by-have: zork by-end ' h by-exact } 0 0 = ' h by-have: k ' k by-exact end t" t= -> true }T
\ A name bound inside a · block or a have's own by is no local after it
\ (review L2): zork there is a global, which the stub has not.
T{ s\" theorem t (h : 0 = 0) : 0 = 0 := by\n  · have zork : 0 = 0 := h\n    exact zork\n  exact h" conv
   s" theorem t 0 0 = explicit: h 0 0 = := by { 0 0 = ' h by-have: zork ' zork by-exact } ' h by-exact end t" t= -> true }T
T{ s\" theorem t (h : 0 = 0) : 0 = 0 := by\n  · have zork : 0 = 0 := h\n    exact zork\n  exact zork" why
   s" not converted: t: a name that is no local and no constant (identifier zork) at 4:8" t= -> true }T
T{ s\" theorem t (h : 0 = 0) : 0 = 0 := by\n  have k : 0 = 0 := by\n    have zork : 0 = 0 := h\n    exact zork\n  exact zork" why
   s" not converted: t: a name that is no local and no constant (identifier zork) at 5:8" t= -> true }T
T{ s\" theorem t (a : Nat) (h : a = a) : a = a := by\n  have k : a = a := h; have m := h; have := h\n  have n : a = a := by exact h\n  exact n" conv
   s" theorem t Nat explicit: a a a = explicit: h a a = := by a a = ' h by-have: k ' h by-have:= m ' h by-have a a = by-have-by: n ' h by-exact by-end ' n by-exact end t"
   t= -> true }T

\ ---- 3. Names: the namespace's first, then the opens; _root_.
\ Lean's resolveGlobalName (core/resolve-name.fs): a dotted name in the
\ namespace first, else itself; a short name that reaches a library
\ constant through a namespace or an open stops, for the data does not
\ say whether it is protected (Lean skips a protected one, and may then
\ take an export alias: `open Nat` then `min` is Min.min, review H1).
T{ s" namespace Foo theorem t : Foo.only = Foo.only := by rfl end Foo" conv
   s" namespace Foo theorem t Foo.only Foo.only = := by by-rfl end t end Foo" t= -> true }T
T{ s" namespace Foo theorem t : only = 0 := by rfl end Foo" why
   s" not converted: Foo.t: a short name found through a namespace (protection unknown) (identifier only) at 1:26" t= -> true }T
T{ s" namespace Foo theorem t : bar = 0 := by rfl end Foo" why
   s" not converted: Foo.t: a short name found through a namespace (protection unknown) (identifier bar) at 1:26" t= -> true }T
\ The theorem's own name is no constant in its statement (Lean's
\ environment does not hold it yet; batch 1i): bar in Foo.bar is
\ _root_.bar, Foo.bar there none.
T{ s" namespace Foo theorem bar : bar = bar := by rfl end Foo" conv
   s" namespace Foo theorem bar _root_.bar _root_.bar = := by by-rfl end bar end Foo" t= -> true }T
T{ s" namespace Foo theorem bar : Foo.bar = 0 := by rfl end Foo" why
   s" not converted: Foo.bar: a name that is no local and no constant (identifier Foo.bar) at 1:28" t= -> true }T
\ In its proof the theorem's name is a local of Lean's (withAuxDecl): the
\ full name and each of its whole-part suffixes stop, a recursive call
\ (review M1), in a term, a have's type and simp's brackets alike; a
\ binder of the name shadows it, _root_.N and a part's tail are no match.
T{ s" namespace Foo theorem bar : 0 = 0 := by exact bar end Foo" why
   s" not converted: Foo.bar: a name of the theorem itself (a recursive call) (identifier bar) at 1:46" t= -> true }T
T{ s" theorem Foo.Sub.x : 0 = 0 := by exact Sub.x" why
   s" not converted: Foo.Sub.x: a name of the theorem itself (a recursive call) (identifier Sub.x) at 1:38" t= -> true }T
T{ s" theorem Foo.Sub.x : 0 = 0 := by exact Foo.Sub.x" why
   s" not converted: Foo.Sub.x: a name of the theorem itself (a recursive call) (identifier Foo.Sub.x) at 1:38" t= -> true }T
T{ s" namespace Foo theorem Sub.x : 0 = 0 := by simp [x] end Foo" why
   s" not converted: Foo.Sub.x: a name of the theorem itself (a recursive call) (identifier x) at 1:48" t= -> true }T
T{ s" namespace Foo theorem bar : 0 = 0 := by have h : bar = bar := rfl; exact h end Foo" why
   s" not converted: Foo.bar: a name of the theorem itself (a recursive call) (identifier bar) at 1:49" t= -> true }T
T{ s" namespace Foo theorem bar (bar : 0 = 0) : 0 = 0 := by exact bar end Foo" conv
   s" namespace Foo theorem bar 0 0 = explicit: bar 0 0 = := by ' bar by-exact end bar end Foo" t= -> true }T
T{ s" theorem Foo.bar : 0 = 0 := by exact _root_.bar" conv
   s" theorem Foo.bar 0 0 = := by ' _root_.bar by-exact end Foo.bar" t= -> true }T
T{ s" theorem Foo.bar : 0 = 0 := by exact ar" why
   s" not converted: Foo.bar: a name that is no local and no constant (identifier ar) at 1:36" t= -> true }T

T{ s" open Baz theorem t : qux = _root_.bar := by rfl" why
   s" not converted: t: a short name found through a namespace (protection unknown) (identifier qux) at 1:21" t= -> true }T
T{ s" open Baz theorem t : Baz.qux = _root_.bar := by rfl" conv
   s" theorem t Baz.qux bar = := by by-rfl end t" t= -> true }T
\ The opens as Lean's OpenDecl (Elab/Open.lean; review of batches 1d-1e,
\ H1): `open X hiding a` skips X.a for a; `open X (a)` gives X.a for a
\ and X.a.R for a.R, whatever the protection; `open X renaming a -> b`
\ the same for b, not a; a name an open hides or opens that is no
\ constant of X stops (Lean's open fails at it).
T{ s" open Foo hiding bar theorem t : bar = _root_.bar := by rfl" conv
   s" theorem t bar bar = := by by-rfl end t" t= -> true }T
T{ s" open Foo hiding zork theorem t : bar = 0 := by rfl" why
   s" not converted: t: an open naming no constant of its namespace (identifier bar) at 1:33" t= -> true }T
T{ s" open Foo (only) theorem t : only = only.deep := by rfl" conv
   s" theorem t Foo.only Foo.only.deep = := by by-rfl end t" t= -> true }T
T{ s" open Foo (bar) theorem t : bar = 0 := by rfl" why
   s" not converted: t: a name with several meanings (identifier bar) at 1:27" t= -> true }T
T{ s" open Foo renaming only → o, bar → b theorem t : o = b := by rfl" conv
   s" theorem t Foo.only Foo.bar = := by by-rfl end t" t= -> true }T
T{ s" open Foo renaming only → o theorem t : only = 0 := by rfl" why
   s" not converted: t: a name that is no local and no constant (identifier only) at 1:39" t= -> true }T
T{ s" open Foo (zork) theorem t : zork = 0 := by rfl" why
   s" not converted: t: an open naming no constant of its namespace (identifier zork) at 1:28" t= -> true }T
\ The namespace an open names as Lean's resolveNamespace finds it, with
\ the library's word for what is a namespace (cv cv-spaces; the command
\ line sets its own): Sub in namespace Foo is Foo.Sub, Sub after `open
\ Foo` too; without the word, Sub as written. Two namespaces where Lean
\ takes one, and one that is none, fail the open whole; `open X (a)`
\ takes a in each; `open scoped` opens none (Lean adds no OpenDecl).
texts-begin texts+ Foo Foo.Sub Foo.Sub.In Baz Baz.Sub
texts-end constant stub-spaces
2variable sought-space
: space-hit? ( pair c-addr u -- flag ) rot 2@ compare 0= ;
: stub-space? ( c-addr u -- flag )
  sought-space 2! sought-space ['] space-hit? stub-spaces texts-find 0<> ;
: spaced ( c-addr u -- c-addr' u' ) ['] stub-space? cv cv-spaces ! why 0 cv cv-spaces ! ;
: spaced-conv ( c-addr u -- c-addr' u' ) ['] stub-space? cv cv-spaces ! conv 0 cv cv-spaces ! ;
T{ s" namespace Foo open Sub theorem t : In.y = In.y := by rfl end Foo" spaced-conv
   s" namespace Foo theorem t Foo.Sub.In.y Foo.Sub.In.y = := by by-rfl end t end Foo" t= -> true }T
T{ s" namespace Foo open Sub theorem t : In.y = In.y := by rfl end Foo" why
   s" not converted: Foo.t: a name that is no local and no constant (identifier In.y) at 1:35" t= -> true }T
T{ s" open Foo open Sub theorem t : In.y = In.y := by rfl" spaced-conv
   s" theorem t Foo.Sub.In.y Foo.Sub.In.y = := by by-rfl end t" t= -> true }T
\ A failed open is Lean's error, the file rejected: each theorem in its
\ scope stops (review of batch 1f, L2), the first reason kept.
T{ s" open Foo Nope theorem t : Sub.x = Sub.x := by rfl" spaced
   s" not converted: t: an open Lean refuses (no namespace, or several where it takes one) (Lean.Parser.Command.declaration) at 1:14" t= -> true }T
T{ s" open Foo Baz open Sub renaming x → z theorem t : z = z := by rfl" spaced
   s" not converted: t: an open Lean refuses (no namespace, or several where it takes one) (Lean.Parser.Command.declaration) at 1:37" t= -> true }T
T{ s" section open Nope end theorem t : Foo.bar = bar := by rfl" spaced-conv
   s" theorem t Foo.bar bar = := by by-rfl end t" t= -> true }T
T{ s" open Nope attribute [local simp] Foo.bar theorem t : 0 = 0 := by rfl" spaced
   s" not converted: t: an open Lean refuses (no namespace, or several where it takes one) (Lean.Parser.Command.declaration) at 1:41" t= -> true }T
T{ s" open Foo Baz open Sub (x) theorem t : x = x := by rfl" spaced
   s" not converted: t: a name with several meanings (identifier x) at 1:38" t= -> true }T
T{ s" open Foo open Sub renaming x → z theorem t : z = z := by rfl" spaced-conv
   s" theorem t Foo.Sub.x Foo.Sub.x = := by by-rfl end t" t= -> true }T
\ An open of names (`open X (a)`) opens no namespace for a later open
\ (Lean's resolveNamespaceUsingOpenDecls takes the simple ones only).
T{ s" open Foo (only) open Sub theorem t : only = In.y := by rfl" spaced
   s" not converted: t: an open Lean refuses (no namespace, or several where it takes one) (Lean.Parser.Command.declaration) at 1:25" t= -> true }T
T{ s" open Nope (only) theorem t : only = 0 := by rfl" spaced
   s" not converted: t: an open Lean refuses (no namespace, or several where it takes one) (Lean.Parser.Command.declaration) at 1:17" t= -> true }T
T{ s" open scoped Foo theorem t : Foo.bar = bar := by rfl" conv
   s" theorem t Foo.bar bar = := by by-rfl end t" t= -> true }T
\ An open ends with its section, its names with it.
T{ s" section open Foo (only) end theorem t : only = 0 := by rfl" why
   s" not converted: t: a name that is no local and no constant (identifier only) at 1:40" t= -> true }T
\ A dotted name: its names resolve in the namespace it adds (Foo.Sub
\ here); _root_.N is N, written in no namespace, its names resolved in
\ the namespace around it.
T{ s" namespace Foo theorem Sub.t : In.y = Sub.x := by rfl end Foo" conv
   s" namespace Foo theorem Sub.t Foo.Sub.In.y Foo.Sub.x = := by by-rfl end Sub.t end Foo" t= -> true }T
T{ s" namespace Foo theorem _root_.Baz.t : Foo.only = qux := by rfl end Foo" why
   s" not converted: Baz.t: a name that is no local and no constant (identifier qux) at 1:48" t= -> true }T
T{ s" namespace Foo theorem _root_.Baz.t : Foo.only = 0 := by rfl end Foo" conv
   s" theorem Baz.t Foo.only 0 = := by by-rfl end Baz.t" t= -> true }T
T{ s" namespace Foo @[simp] theorem _root_.Baz.qux : Foo.only = 0 := by rfl end Foo" conv
   s" \ Lean's attributes, not written: simp theorem Baz.qux Foo.only 0 = := by by-rfl end Baz.qux" t= -> true }T
\ Quiet options before in, a doc comment, public and protected; the
\ attributes of a theorem the library holds, named in a comment line.
T{ s" set_option linter.all false in set_option doc.verso true in /-- d -/ public protected theorem Foo.only : 1 = 1 := by rfl" conv
   s" protected theorem Foo.only 1 1 = := by by-rfl end Foo.only" t= -> true }T
T{ s" namespace Foo @[simp, local grind =] theorem bar : 1 = 1 := by rfl end Foo" go sunk sunk# @
   s\" namespace Foo\n\\ Lean's attributes, not written: simp grind\ntheorem bar\n  1 1 =\n:= by\n  by-rfl\nend bar\nend Foo\n" t=
   -> outcome-ok true }T
\ An attribute a scope sets for itself (attribute [local ..], [-..],
\ local instance, a theorem's own @[local ..] or @[scoped ..]) stops
\ each later theorem in that scope (Lean elaborates them with it; Init/
\ Grind/Ring/Basic.lean:151's local instance, converter batch 1g); the
\ theorem that sets one, a global attribute and a scope ended do not. A
\ simp attribute (local, scoped or erased) stops only a step that reads
\ the simp set (batch 1h): simp, simp_all, dsimp without only, trivial,
\ cases, induction, obtain, rintro, contradiction; one for every theorem
\ replaces it, never the other way. Since batch 1i a plain `attribute
\ [local simp] a` or `attribute [-simp] a` goes into simp's, simp_all's
\ and simpa's brackets instead, first, as ' _root_.A and -' _root_.A: A
\ resolved where the attribute stands, as Lean fixes the constant there,
\ and rooted, so that no later namespace, declaration prefix or local
\ captures it (review H1); a name with no constant there, and another
\ change (←, a priority, scoped, two in one), stops.
T{ s" attribute [local simp] Foo.bar theorem t : Foo.bar = bar := by rfl" conv
   s" theorem t Foo.bar bar = := by by-rfl end t" t= -> true }T
T{ s" attribute [local simp] Foo.bar theorem t : Foo.bar = bar := by simp" conv
   s" theorem t Foo.bar bar = := by by-simp[ ' _root_.Foo.bar ] end t" t= -> true }T
T{ s" attribute [local simp] Foo.bar attribute [-simp] Nat.add_comm theorem t : Foo.bar = bar := by simp [Eq.symm] at *; simp_all; simpa using bar" conv
   s" theorem t Foo.bar bar = := by by-simp[ ' _root_.Foo.bar -' _root_.Nat.add_comm ' Eq.symm ] at[ * ] by-simp-all[ ' _root_.Foo.bar -' _root_.Nat.add_comm ] ' bar by-simpa-using[ ' _root_.Foo.bar -' _root_.Nat.add_comm ] end t" t= -> true }T
T{ s" namespace Foo attribute [local simp] Foo.bar end Foo theorem t : bar = bar := by simp" conv
   s" theorem t bar bar = := by by-simp end t" t= -> true }T
T{ s" namespace Foo attribute [local simp] Foo.only theorem t : Foo.only = Foo.only := by simp; simpa only end Foo" conv
   s" namespace Foo theorem t Foo.only Foo.only = := by by-simp[ ' _root_.Foo.only ] by-simpa-only[ ] end t end Foo" t= -> true }T
T{ s" section attribute [local simp] bar namespace Foo theorem t : 0 = 0 := by simp end Foo end" conv
   s" namespace Foo theorem t 0 0 = := by by-simp[ ' _root_.bar ] end t end Foo" t= -> true }T
T{ s" attribute [local simp] bar theorem Foo.t : 0 = 0 := by simp" conv
   s" theorem Foo.t 0 0 = := by by-simp[ ' _root_.bar ] end Foo.t" t= -> true }T
T{ s" attribute [local simp] bar theorem t (bar : Nat) : bar = bar := by simp" conv
   s" theorem t Nat explicit: bar bar bar = := by by-simp[ ' _root_.bar ] end t" t= -> true }T
T{ s" theorem Foo.bar : 0 = 0 := by rfl attribute [local simp] Foo.bar theorem t : 0 = 0 := by simp" conv
   s" theorem Foo.bar 0 0 = := by by-rfl end Foo.bar theorem t 0 0 = := by by-simp[ ' _root_.Foo.bar ] end t" t= -> true }T
T{ s" namespace Foo attribute [local simp] Sub.x theorem t : 0 = 0 := by simp end Foo" conv
   s" namespace Foo theorem t 0 0 = := by by-simp[ ' _root_.Foo.Sub.x ] end t end Foo" t= -> true }T
T{ s" namespace Foo attribute [local simp] only open Baz theorem t : 0 = 0 := by simp end Foo" why
   s" not converted: Foo.t: a simp attribute set for the scope alone (attribute [local simp] ..) (Lean.Parser.Tactic.simp) at 1:75" t= -> true }T
T{ s" attribute [local simp ←] Foo.bar theorem t : Foo.bar = bar := by simp" why
   s" not converted: t: a simp attribute set for the scope alone (attribute [local simp] ..) (Lean.Parser.Tactic.simp) at 1:65" t= -> true }T
T{ s" attribute [local simp] Foo.bar attribute [scoped simp] bar theorem t : Foo.bar = bar := by simp_all" why
   s" not converted: t: a simp attribute set for the scope alone (attribute [local simp] ..) (Lean.Parser.Tactic.simpAll) at 1:91" t= -> true }T
T{ s" attribute [local simp] Foo.bar attribute [local simp, -simp] bar theorem t : Foo.bar = bar := by simpa" why
   s" not converted: t: a simp attribute set for the scope alone (attribute [local simp] ..) (Lean.Parser.Tactic.simpaArgsRest)" t= -> true }T
T{ s" attribute [local simp] zork theorem t : Foo.bar = bar := by simp" why
   s" not converted: t: a simp attribute set for the scope alone (attribute [local simp] ..) (Lean.Parser.Tactic.simp) at 1:60" t= -> true }T
\ An erased name with no constant where the attribute stands stops the same way.
T{ s" attribute [-simp] zork theorem t : Foo.bar = bar := by simp" why
   s" a simp attribute set for the scope alone" search nip nip -> true }T
T{ s" attribute [local simp] Foo.bar theorem t : Foo.bar = bar := by simp only [Foo.bar]; simp_all only" conv
   s" theorem t Foo.bar bar = := by by-simp-only[ ' Foo.bar ] by-simp-all-only[ ] end t" t= -> true }T
T{ s" attribute [-simp] Foo.bar theorem t (n : Nat) : n = n := by cases n <;> simp only [Foo.bar]" why
   s" not converted: t: a simp attribute set for the scope alone (attribute [local simp] ..) (Lean.Parser.Tactic.cases) at 1:60" t= -> true }T
\ Each step of convert/forms.fs's reads: rows stops so.
: set-text ( c-addr u -- c-addr' u' )
  0 gen# ! s" attribute [local simp ←] Foo.bar theorem t (h : 1 = 1) : 1 = 1 := by " gen+ gen+
  gen-text gen# @ ;
: set-stops? ( c-addr u -- flag ) set-text why parse-simp-why count search nip nip ;
T{ s" simp_all" set-stops? s" dsimp" set-stops? s" induction h" set-stops?
   s" obtain ⟨⟩ := h" set-stops? s" rintro ⟨⟩" set-stops? s" contradiction" set-stops?
   s" exact h" set-stops? -> true true true true true true false }T
T{ s" simpa" set-stops? s" simpa only" set-stops? s" split" set-stops? s" rcases h with x" set-stops?
   s" exists 1" set-stops? s" decide" set-stops? -> true false true true true false }T
T{ s" dsimp only" set-stops? s" dsimp only [h]" set-stops? -> false false }T
T{ s" attribute [simp] Foo.bar theorem t : Foo.bar = bar := by rfl" conv
   s" theorem t Foo.bar bar = := by by-rfl end t" t= -> true }T
T{ s" section attribute [-simp] Foo.bar end theorem t : Foo.bar = bar := by simp" conv
   s" theorem t Foo.bar bar = := by by-simp end t" t= -> true }T
T{ s" namespace Foo @[scoped simp] theorem bar : 1 = 1 := by rfl theorem u : 0 = 0 := by trivial end Foo" go
   drop told told# @ s" not converted: Foo.u: a simp attribute set for the scope alone (attribute [local simp] ..) (Lean.Parser.Tactic.tacticTrivial) at 1:83" t= sunk# @ 0> -> true true }T
T{ s" local instance : Foo.bar := 0 theorem t : Foo.bar = bar := by rfl" why
   s" not converted: instance: an instance declaration (Lean.Parser.Command.declaration) at 1:0not converted: t: an attribute set for the scope alone (attribute [local ..]) (Lean.Parser.Command.declaration) at 1:30" t= -> true }T
T{ s" attribute [local irreducible] Foo.bar theorem t : Foo.bar = bar := by rfl" why
   s" not converted: t: an attribute set for the scope alone (attribute [local ..]) (Lean.Parser.Command.declaration) at 1:38" t= -> true }T
T{ s" attribute [-instance] Foo.bar theorem t : Foo.bar = bar := by rfl" why
   s" not converted: t: an attribute set for the scope alone (attribute [local ..]) (Lean.Parser.Command.declaration) at 1:30" t= -> true }T
T{ s" attribute [local simp] Foo.bar attribute [local instance] Foo.bar theorem t : Foo.bar = bar := by rfl" why
   s" not converted: t: an attribute set for the scope alone (attribute [local ..]) (Lean.Parser.Command.declaration) at 1:66" t= -> true }T
T{ s" attribute [local instance] Foo.bar attribute [local simp] Foo.bar theorem t : Foo.bar = bar := by simp" why
   s" not converted: t: an attribute set for the scope alone (attribute [local ..]) (Lean.Parser.Command.declaration) at 1:66" t= -> true }T
\ What syntax/module.fs keeps for them at the text's last command: the
\ names `variable` binds in scope (parse-variables; not an instance
\ binder's), a reason in scope (parse-scope-why, shown as !).
create scope-out 256 chars allot  variable scope-out#
: scope-out+ ( c-addr u -- ) tuck scope-out scope-out# @ + swap move scope-out# +! ;
: var-shown ( c-addr u -- ) scope-out+ s" ;" scope-out+ ;
: simp-shown ( c-addr u erased? -- ) if s" -" else s" +" then scope-out+ var-shown ;
: scope-shown ( stx -- )
  drop 0 scope-out# ! parse-variables ['] var-shown pairs-each parse-scope-why if s" !" scope-out+ then
  ['] simp-shown parse-simp-each ;
: in-scope ( c-addr u -- c-addr' u' ) ['] scope-shown 0 parse-each-in drop scope-out scope-out# @ ;
\ A names-xt (parse-each-with) gives the text each simp name is kept as,
\ or none, which stops the steps that read the set.
: test-simp-name ( c-addr u -- c-addr' u' true | false )
  s" zork" compare if s" R.x" true else false then ;
: in-scope-named ( c-addr u -- c-addr' u' )
  ['] scope-shown 0 ['] test-simp-name parse-each-with drop scope-out scope-out# @ ;
\ An instance binder is kept as "[" (no name: re-check 3 H1).
T{ s" variable (a b : Nat) {c : Nat} ⦃d : Nat⦄ [Inhabited Nat] #check a" in-scope s" a;b;c;d;[;" t=
   -> true }T
T{ s" section variable (a : Nat) end variable {b : Nat} #check b" in-scope s" b;" t= -> true }T
T{ s" variable (_ : Nat) (a : Nat) #check a" in-scope s" a;" t= -> true }T
T{ s" section attribute [local simp ↓] Foo.bar #check 0" in-scope s" !" t= -> true }T
T{ s" section attribute [local simp] Foo.bar bar attribute [-simp] Nat.add_comm #check 0" in-scope s" +Foo.bar;+bar;-Nat.add_comm;" t= -> true }T
T{ s" section attribute [local simp] Foo.bar section attribute [-simp] bar end #check 0" in-scope s" +Foo.bar;" t= -> true }T
T{ s" attribute [local simp] Foo.bar attribute [-simp] bar #check 0" in-scope-named s" +R.x;-R.x;" t= -> true }T
T{ s" attribute [local simp] Foo.bar zork #check 0" in-scope-named s" !+R.x;" t= -> true }T
T{ s" attribute [local simp] Foo.bar #check 0" in-scope s" +Foo.bar;" t= -> true }T
T{ s" section attribute [local simp] Foo.bar end variable (a : Nat) #check 0" in-scope s" a;" t=
   -> true }T
T{ s" @[local simp] theorem t : 1 = 1 := by rfl #check 0" in-scope s" !" t= -> true }T
T{ s" scoped instance : Inhabited Nat := ⟨0⟩ #check 0" in-scope s" !" t= -> true }T
T{ s" attribute [-simp] Foo.bar #check 0" in-scope s" -Foo.bar;" t= -> true }T
T{ s" attribute [local simp 1100] Foo.bar #check 0" in-scope 2drop parse-scope-why parse-simp-why = -> true }T
T{ s" attribute [local simp, local instance] Foo.bar #check 0" in-scope 2drop parse-scope-why parse-simp-why = -> false }T
T{ s" @[simp] theorem t : 1 = 1 := by rfl instance : Inhabited Nat := ⟨0⟩ #check 0" in-scope s" " t=
   -> true }T
\ A stored universe Lean left to elaboration (implicit.fs's cv-left?):
\ levelMVarToParam's u_ and digits, named by no `universe` in scope and
\ not by the text (cv-univs).
T{ s" universe u_1 #check 0" in-scope 2drop s" u_1" cv-left? s" u_2" cv-left? -> false true }T
T{ s" u" cv-left? s" u_" cv-left? s" u_x" cv-left? s" v_1" cv-left? -> false false false false }T
T{ s" u_2" cv-univs slab-2push s" u_2" cv-left? 0 cv-univs slab-cut -> outcome-ok false }T
\ --decl: that theorem alone, by its full name.
T{ s" Foo.u" cv cv-decl 2! s" namespace Foo theorem t : 0 = 0 := by rfl theorem u : 0 = 0 := by rfl end Foo"
   0 sunk# ! convert-text convert-counts -> outcome-ok 1 0 1 }T
\ An instance with no name is never the one --decl names.
T{ s" Foo.u" cv cv-decl 2! s" instance : Nat := 0" 0 sunk# ! convert-text convert-counts
   -> outcome-ok 0 0 0 }T

\ ---- 4. Refusals: why, the form or token, where; the next theorem goes on.
: refused ( c-addr u -- c-addr' u' ) why ;
T{ s" theorem t : (2 : Nat) = 2 := by rfl theorem u : 0 = 0 := by congr" refused
   s" not converted: u: a form with no row (Lean.Parser.Tactic.congr) at 1:60" t= -> true }T
T{ convert-counts -> 1 1 2 }T
T{ s" open Foo Baz theorem t : bar = bar := by rfl" refused
   s" not converted: t: a short name found through a namespace (protection unknown) (identifier bar) at 1:25" t= -> true }T
T{ s" theorem t : zork = 0 := by rfl" refused
   s" not converted: t: a name that is no local and no constant (identifier zork) at 1:12" t= -> true }T
T{ s" theorem t (h : 1 = 1) : 1 = 1 := by exact h.symm.symm" refused
   s" not converted: t: dot notation with several fields (identifier h.symm.symm) at 1:42" t= -> true }T
T{ s" theorem t (h : Nat) : 1 = 1 := by exact h.bad" refused
   s" not converted: t: dot notation Lean's rule places nowhere (identifier h.bad) at 1:40" t= -> true }T
T{ s" theorem t (h : Nat) : 1 = 1 := by exact h.symm" refused
   s" not converted: t: dot notation naming no constant of the type's namespace (identifier h.symm) at 1:40" t= -> true }T
\ Dot notation Lean resolves by what the text and the data do not give.
T{ s" theorem t (w : Wrap) : 1 = 1 := by exact w.foo" refused
   s" not converted: t: dot notation on a structure with a parent (identifier w.foo) at 1:41" t= -> true }T
T{ s" theorem t (o : Old) : 1 = 1 := by exact o.foo" refused
   s" not converted: t: dot notation on a structure whose parents the data does not give (identifier o.foo) at 1:40" t= -> true }T
T{ s" theorem t (c : Cls) : 1 = 1 := by exact c.op" refused
   s" not converted: t: dot notation on a class's field (identifier c.op) at 1:40" t= -> true }T
T{ s" theorem t (c : Cls) : 1 = 1 := by exact c.1" refused
   s" not converted: t: dot notation on a class's field (Lean.Parser.Term.proj) at 1:40" t= -> true }T
T{ s" theorem t (s : Shy) : 1 = 1 := by exact s.op" refused
   s" not converted: t: dot notation on a type the elaboration data does not describe (identifier s.op) at 1:40" t= -> true }T
T{ s" theorem t (s : Shy) : 1 = 1 := by exact s.1" refused
   s" not converted: t: dot notation on a type the elaboration data does not describe (Lean.Parser.Term.proj) at 1:40" t= -> true }T
T{ s" theorem t (p : Nat × Nat) : 1 = 1 := by exact p.3" refused
   s" not converted: t: dot notation .N on no field of a structure (Lean.Parser.Term.proj) at 1:46" t= -> true }T
T{ s" theorem LE.le.zz (h : 1 ≤ 1) : 1 = 1 := by exact h.zz" refused
   s" not converted: LE.le.zz: dot notation naming the theorem itself (identifier h.zz) at 1:49" t= -> true }T
\ A term whose type the text does not show: a local applied, an
\ application of another count, a function that is no name, a type not
\ written; several fields.
T{ s" theorem t (p : Nat × Nat) : 1 = 1 := by exact (p 1).1" refused
   s" not converted: t: dot notation on a term whose type the text does not show (Lean.Parser.Term.proj) at 1:46" t= -> true }T
T{ s" theorem t (a : Nat) : 1 = 1 := by exact (Prod.mk a).1" refused
   s" not converted: t: dot notation on a term whose type the text does not show (Lean.Parser.Term.proj) at 1:40" t= -> true }T
T{ s" theorem t (b : Bare) : 1 = 1 := by exact b.it.1" refused
   s" not converted: t: dot notation on a term whose type the text does not show (Lean.Parser.Term.proj) at 1:41" t= -> true }T
T{ s" theorem t : 1 = 1 := by exact (1 + 1).1" refused
   s" not converted: t: dot notation on a term whose type the text does not show (Lean.Parser.Term.proj) at 1:30" t= -> true }T
T{ s" theorem t : 1 = 1 := by exact ((fun x => x) 1).1" refused
   s" not converted: t: dot notation on a term whose type the text does not show (Lean.Parser.Term.proj) at 1:30" t= -> true }T
T{ s" theorem t (p) : 1 = 1 := by exact (p).1" refused
   s" not converted: t: dot notation on a term whose type the text does not show (Lean.Parser.Term.proj) at 1:34" t= -> true }T
T{ s" theorem t (p : Nat × Nat) : 1 = 1 := by exact (p).swap.fst" refused
   s" not converted: t: dot notation with several fields (Lean.Parser.Term.proj) at 1:46" t= -> true }T
T{ s" theorem t (h : 1 ≤ 1) : 1 = 1 := by exact h.far" refused
   s" not converted: t: dot notation placing past the arguments (identifier h.far) at 1:42" t= -> true }T
T{ s" theorem t (h) : 1 = 1 := by exact h.symm" refused
   s" not converted: t: dot notation on a local whose type the text does not show (identifier h.symm) at 1:34" t= -> true }T
T{ s" theorem t (a : Nat) : 1 = 1 := by exact @Nat.le_succ_of_le a" refused
   s" not converted: t: @ with another count of arguments than binders (identifier Nat.le_succ_of_le) at 1:41" t= -> true }T
T{ s" theorem t (a : Nat) : 1 = 1 := by exact List.merge a a" refused
   s" not converted: t: an argument left out that has a default (identifier List.merge) at 1:40" t= -> true }T
T{ s" theorem t : 12345678901 = 1 := by rfl" refused
   s" not converted: t: a number LeanForth does not read (num) at 1:12" t= -> true }T
T{ s" theorem t : Sort (u+1) := by rfl" refused
   s" not converted: t: a universe level that is no name (Lean.Parser.Level.paren) at 1:17" t= -> true }T
T{ s" theorem t : 1 = 1 := rfl" refused
   s" not converted: t: a proof that is no tactic block (identifier rfl) at 1:21" t= -> true }T
T{ s" theorem t : 1 = 1 | _ => rfl" refused
   s" not converted: t: a value that is no := term (Lean.Parser.Command.declValEqns) at 1:18" t= -> true }T
T{ s" theorem t : 1 = 1 := by have k := by rfl; rfl" refused
   s" not converted: t: a have by a tactic block without its type (Lean.Parser.Term.byTactic) at 1:34" t= -> true }T
T{ s" theorem t : 1 = 1 := by have ⟨a, b⟩ := 1; rfl" refused
   s" not converted: t: a have that names no hypothesis (Lean.Parser.Term.letPatDecl) at 1:29" t= -> true }T
T{ s" theorem t : 1 = 1 := by subst a b" refused
   s" not converted: t: several parts where one is taken (Lean.Parser.Tactic.subst) at 1:24" t= -> true }T
T{ s" theorem t («a b» : Nat) : 1 = 1 := by rfl" refused
   s" not converted: t: a name in guillemets (identifier «a b») at 1:11" t= -> true }T
T{ s" @[simp] theorem t : 1 = 1 := by rfl" refused
   s" not converted: t: attributes on a theorem the library lacks (Lean.Parser.Term.attributes) at 1:0" t= -> true }T
T{ s" theorem t : 1 = 1 := by simp (config := {}) " refused
   s" not converted: t: an option (Lean.Parser.Tactic.optConfig) at 1:29" t= -> true }T
T{ s" theorem t : 1 = 1 := by induction 1 using Nat.rec" refused
   s" not converted: t: an option (token using) at 1:36" t= -> true }T
T{ s" theorem t : 1 = 1 := by induction 1 with | zero => rfl | succ => exact (by rfl)" refused
   s" not converted: t: a form with no row (Lean.Parser.Term.byTactic) at 1:72" t= -> true }T
T{ s" theorem t (a : Nat) : 1 = 1 := by exact (a : by exact Nat)" refused
   s" not converted: t: a form with no row (Lean.Parser.Term.byTactic) at 1:45" t= -> true }T
\ ∀ x : T and fun x : T: T is the type of each unbracketed binder (Lean's
\ optType, a typeSpec; it was written _). A local typed ∀ or with a
\ dependent arrow is ticked when passed (review M5, faults F4 and F5).
T{ s" theorem t : ∀ n : Nat, n = n := by rfl" conv
   s" theorem t Nat explicit: n n n = ∀ := by by-rfl end t" t= -> true }T
T{ s" theorem t : (fun x : Nat => x) = (fun y => y) := by rfl" conv
   s" theorem t Nat explicit: x x fun _ explicit: y ' y fun = := by by-rfl end t" t= -> true }T
T{ s" theorem t (f : ∀ n : Nat, n = n) (g : (n : Nat) → n = n) : Nat.succ f = Nat.succ g := by rfl" conv
   s" theorem t Nat explicit: n n n = ∀ explicit: f Nat explicit: n n n = ∀ explicit: g ' f Nat.succ ' g Nat.succ = := by by-rfl end t" t= -> true }T
\ A fun binder that is a pattern stops (review M2: fun ⟨⟩ => .. was
\ written as the term ⟨⟩, with no fun); the bracketed kinds convert.
T{ s" theorem t : (fun ⟨⟩ => (1 : Nat)) = (fun _ => 1) := by rfl" why
   s" not converted: t: a fun binder that is a pattern (Lean.Parser.Term.anonymousCtor) at 1:17" t= -> true }T
T{ s" theorem t : (fun (x) => x) = (fun (y : Nat) => y) := by rfl" why
   s" not converted: t: a fun binder that is a pattern (Lean.Parser.Term.paren) at 1:17" t= -> true }T
T{ s" theorem t : (fun (x : Nat) {y : Nat} [z : Nat] w => x) = (fun a b => b) := by rfl" conv
   s" theorem t Nat explicit: x Nat implicit: y Nat instance: z _ explicit: w x fun fun fun fun _ explicit: a _ explicit: b ' b fun fun = := by by-rfl end t" t= -> true }T
T{ s" theorem t : (fun _ => 1) 2 = 1 := by rfl" refused
   s" not converted: t: a name that is no identifier (Lean.Parser.Term.hole) at 1:17" t= -> true }T
\ Modifiers: private names another constant; noncomputable is refused by the row.
T{ s" private theorem t : 1 = 1 := by rfl" refused
   s" not converted: t: a private theorem (Lean.Parser.Command.private) at 1:0" t= -> true }T
T{ s" noncomputable theorem t : 1 = 1 := by rfl" refused
   s" not converted: t: an option (Lean.Parser.Command.noncomputable) at 1:0" t= -> true }T
\ An instance: refused by its name, or as instance when it has none, at its first token.
T{ s" namespace Foo instance inst : Nat := 0 end Foo" refused
   s" not converted: Foo.inst: an instance declaration (Lean.Parser.Command.declaration) at 1:14" t= -> true }T
T{ s" /-- doc -/ instance : Nat := 0" refused
   s" not converted: instance: an instance declaration (Lean.Parser.Command.declaration) at 1:0" t= -> true }T
T{ convert-counts -> 0 1 1 }T
\ X in: a theorem after a command that changes it stops there.
T{ s" set_option linter.unusedVariables false in attribute [local simp] Nat.add_comm in theorem t : 1 = 1 := by rfl" refused
   s" not converted: t: a command before in (Lean.Parser.Command.attribute) at 1:43" t= -> true }T
T{ s" set_option maxHeartbeats 400 in theorem t : 1 = 1 := by rfl" refused
   s" not converted: t: a command before in (Lean.Parser.Command.set_option) at 1:0" t= -> true }T
\ The first such command is the one named.
T{ s" set_option maxHeartbeats 400 in attribute [local simp] Nat.add_comm in theorem t : 1 = 1 := by rfl" refused
   s" not converted: t: a command before in (Lean.Parser.Command.set_option) at 1:0" t= -> true }T
\ Other commands hold no theorem: nothing converted, nothing refused.
T{ s" def d : Nat := 0 set_option maxHeartbeats 400 in def e : Nat := 0 example : 1 = 1 := rfl" go
   convert-counts sunk# @ -> outcome-ok 0 0 0 0 }T
\ An inductive's constructors, with a doc comment before the | (Lean's
\ ctor symbol "\n| ", trimmed as Lean's symbol does): no parse error.
T{ s\" inductive D where\n  /-- z -/\n  | zero\n  | succ (n : Nat)\ntheorem t : 1 = 1 := by rfl" go
   convert-counts -> outcome-ok 1 0 1 }T
\ A parse error: the parser's outcome, nothing converted.
T{ s" theorem t : 1 = := by rfl" ' go quiet convert-counts -> outcome-invalid 0 0 0 }T

\ The same name by the namespace and an open; a dotted name in the
\ namespace; a constant whose argument count is not known.
T{ s" namespace Foo open Foo theorem t : Foo.only = Sub.x := by rfl end Foo" conv
   s" namespace Foo theorem t Foo.only Foo.Sub.x = := by by-rfl end t end Foo" t= -> true }T
\ A dotted name two opens give: two meanings.
T{ s" open Foo Baz theorem t : Sub.x = Sub.x := by rfl" why
   s" not converted: t: a name with several meanings (identifier Sub.x) at 1:25" t= -> true }T
T{ s" open Foo Foo theorem t : only = 0 := by rfl" why
   s" not converted: t: a short name found through a namespace (protection unknown) (identifier only) at 1:25" t= -> true }T
T{ s" theorem t (a : Nat) : Odd a = 0 := by rfl" conv
   s" theorem t Nat explicit: a ' Odd a $ 0 = := by by-rfl end t" t= -> true }T
\ Dot notation through an application and a parenthesis.
T{ s" theorem t (l : List Nat) (m : (List Nat)) : l.length = m.length := by rfl" conv
   s" theorem t Nat List explicit: l Nat List explicit: m l List.length m List.length = := by by-rfl end t"
   t= -> true }T
\ Lean's resolveLValAux (convert/dot.fs): .k the projection of field k;
\ .f a field of the structure itself, else the constant C.f (by
\ resolveGlobalName outside the namespace: Prod.swap, not Foo.Prod.swap).
T{ s" theorem t (p : Nat × Nat) (h : p = p ∧ p = p) : p.1 = p.snd ∧ h.1 = h.left := by rfl" conv
   s" theorem t Nat Nat Prod explicit: p p p = p p = ∧ explicit: h p Prod.fst p Prod.snd = h And.left h And.left = ∧ := by by-rfl end t"
   t= -> true }T
T{ s" namespace Foo theorem t (p : Nat × Nat) : p.swap = p := by rfl end Foo" conv
   s" namespace Foo theorem t Nat Nat Prod explicit: p p _root_.Prod.swap p = := by by-rfl end t end Foo"
   t= -> true }T
\ The term's type: a parenthesis, an ascription, a constant, a saturated
\ application, dot notation, an application whose function is e.f.
T{ s" theorem t (a b : Nat) (p) (q : Nat × Nat) (h : a ≤ b) (k : b ≤ b) : (Prod.mk a b).1 = Pair.it.2 ∧ (p : Nat × Nat).1 = q.swap.1 := by exact ((h).trans k).trans k" conv
   s" theorem t Nat explicit: a Nat explicit: b _ explicit: p Nat Nat Prod explicit: q a b ≤ explicit: h b b ≤ explicit: k a b Prod.mk Prod.fst Pair.it Prod.snd = ' p Nat Nat Prod : Prod.fst q Prod.swap Prod.fst = ∧ := by h k LE.le.trans k LE.le.trans by-exact end t"
   t= -> true }T
\ (e :): e's type (its writing stops: LeanForth has no ascription
\ without a type).
T{ s" theorem t (q : Nat × Nat) : (q).swap.1 = q.1 := by rfl" conv
   s" theorem t Nat Nat Prod explicit: q q Prod.swap Prod.fst q Prod.fst = := by by-rfl end t" t= -> true }T
T{ s" theorem t (p : Nat × Nat) : (p :).1 = (p).1 := by rfl" why
   s" not converted: t: a part missing (identifier p) at 1:29" t= -> true }T
\ A field of a structure with a parent (Lean's findField? goes on
\ through it) or data that does not say: a field of its own still found.
T{ s" theorem t (w : Wrap) (o : Old) : w.val = o.val := by rfl" conv
   s" theorem t Wrap explicit: w Old explicit: o w Wrap.val o Old.val = := by by-rfl end t" t= -> true }T
\ intro of _; a universe named twice, declared once.
T{ s" theorem t {α : Sort u} {β : Sort u} : 1 = 1 := by intro _; intro x _" conv
   s" theorem t universe u u Sort implicit: α u Sort implicit: β 1 1 = := by by-intro: _ by-intro[ x _ ] end t"
   t= -> true }T
T{ s" theorem t {α : Type} (h : α) : h.length = 0 := by rfl" refused
   s" not converted: t: dot notation on a local whose type the text does not show (identifier h.length) at 1:31" t= -> true }T
T{ s" theorem t (h : 1 = 1) : 1 = 1 := by have q := h; exact q.symm" refused
   s" not converted: t: dot notation on a local whose type the text does not show (identifier q.symm) at 1:55" t= -> true }T
T{ s" theorem t : 1 = 1 := by have q := Nat.sub_eq_of_eq_add; exact q.symm" refused
   s" not converted: t: dot notation on a local whose type the text does not show (identifier q.symm) at 1:62" t= -> true }T
\ A library whose answers disagree: a field the dot rule places but no
\ constant; a constant with no binder count for @.
T{ s" theorem t (h : 1 ≤ 1) : 1 = 1 := by exact h.ghost" refused
   s" not converted: t: dot notation naming no constant of the type's namespace (identifier h.ghost) at 1:42" t= -> true }T
T{ s" theorem t : 1 = 1 := by exact @Half 1" refused
   s" not converted: t: a name that is no constant (identifier Half) at 1:31" t= -> true }T
T{ s" theorem t : 1 = 1 := by obtain ⟨x⟩ : 1 = 1" refused
   s" not converted: t: a part missing (Lean.Parser.Tactic.obtain) at 1:24" t= -> true }T
T{ s" theorem t (a : Nat) : 1 = 1 := by induction a with | zero => ?_ | succ k ih => rfl" refused
   s" not converted: t: an alternative that is no tactic block (Lean.Parser.Term.syntheticHole) at 1:61" t= -> true }T
\ A name the reader reserves for a word (author/words.fs reserves divides,
\ a Lean identifier, when the command line loads): not written.
s" divides" lf-pf-reserve-more
T{ s" theorem t (divides : Nat) : 1 = 1 := by rfl" refused
   s" not converted: t: a name LeanForth cannot write (identifier divides) at 1:11" t= -> true }T
\ A node with no token (a theorem's empty modifiers) has no place to report.
variable placed
: no-place ( cmd -- ) 0 cv-names-back 0 stx-arg cv-at-pos cv-names-at placed ! ;
T{ s" theorem t : 1 = 1 := by rfl" ' no-place parse-each placed @ -> outcome-ok 0 }T
\ A name longer than the names' room.
create long-text 4200 chars allot
: long ( -- c-addr u ) s" theorem t : " long-text swap move
  long-text 12 + 4100 [char] x fill s"  = 0 := by rfl" long-text 4112 + swap move long-text 4126 ;
T{ long refused s" not converted: t: a name too long" search nip nip -> true }T
\ A theorem's name too long: the report cut at the names' room; the next
\ theorem starts with all of it.
: long-name ( -- c-addr u ) s" theorem " long-text swap move s" : zork = 0 := by rfl" long-text 4108 + swap move
  long-text 8 + 4100 [char] y fill long-text 4128 ;
T{ long-name go convert-counts told# @ -> outcome-ok 0 1 1 4096 2 - }T
T{ s" theorem t : 0 = 0 := by rfl" conv s" theorem t 0 0 = := by by-rfl end t" t= -> true }T

\ ---- 5. Every slab refusing in turn: the text, or the theorem not
\ converted for the memory; never another text.
create normal 2048 chars allot  variable normal#
s" theorem t {a b : Nat} (h : a ≤ b) {α : Type u} : ∀ x, x = h.trans h := by intro k; exact h" 2constant sample
: sample-run ( -- ) sample go drop ;
sample-run sunk normal sunk# @ move sunk# @ normal# !
variable slab-under   variable fulls   variable bad
: anew ( j slab -- ) dup slab-unit -rot dup slab-free slab-init drop ;
: one-run ( j -- done? ) \ done when the run ran out of nothing
  slab-under @ anew sample-run told told# @ s" not converted: t: the memory ran out" search nip nip
  if 1 fulls +! false exit then sunk sunk# @ normal normal# @ t= 0= if 1 bad +! then true ;
: slab-sweep ( slab -- fulls bad )
  dup slab-under ! slab-limit 0 fulls ! 0 bad ! -1 begin 1+ dup one-run until drop
  slab-under @ anew fulls @ bad @ ;
T{ cv-out slab-sweep -> 184 0 }T
T{ cv-locals slab-sweep -> 5 0 }T
T{ cv-argv slab-sweep -> 2 0 }T
T{ cv-univs slab-sweep -> 1 0 }T
\ The file's declarations refused (none, or Qux.bar's 9 bytes but one):
\ the theorem after it stops; with room it converts.
cv-filed slab-limit constant filed-limit
: filed-run ( j -- c-addr u )
  cv-filed anew s" theorem Qux.bar : 0 = 0 := by rfl theorem t : 0 = 0 := by rfl" go drop
  told told# @ ;
: filed-refused? ( j -- flag )
  filed-run s" t: a command before it that may declare names the converter does not keep"
  search nip nip ;
T{ 0 filed-refused? 8 filed-refused? 9 filed-refused? -> true true false }T
filed-limit cv-filed anew

\ ---- 6. Rows that are wrong (the prelude's): a token or a child written
\ as a term, an unknown text or writer; a THROW other than
\ a refusal passes on, the printer's settings put back.
T{ s" theorem t : 1 = 1 := by sorry" refused
   s" not converted: t: a token where a term is expected (token sorry) at 1:24" t= -> true }T
T{ s" theorem t : 1 = 1 := by exact (suffices h : 1 = 1 from h; rfl)" refused
   s" not converted: t: a part the row does not write (Lean.Parser.Term.sufficesDecl) at 1:40" t= -> true }T

\ ---- The notations whose macros give a constant (Init/Notation.lean,
\ Init/Core.lean, Init/GetElem.lean), operands first, each with its twin
\ of the operands swapped.
: shown ( c-addr u -- c-addr' u' ) conv 2dup s" := by" search drop nip - ;
T{ s" theorem t (a b : Nat) : (a == b) = (b == a) := by rfl" shown
   s" theorem t Nat explicit: a Nat explicit: b a b BEq.beq b a BEq.beq = " t= -> true }T
T{ s" theorem t (a b : Nat) : (b == a) = (a == b) := by rfl" shown
   s" theorem t Nat explicit: a Nat explicit: b b a BEq.beq a b BEq.beq = " t= -> true }T
T{ s" theorem t (a b : Nat) : (a &&& b) = (a ||| b) := by rfl" shown
   s" theorem t Nat explicit: a Nat explicit: b a b HAnd.hAnd a b HOr.hOr = " t= -> true }T
T{ s" theorem t (a b : Nat) : (a ^^^ b) = (b <<< a >>> b) := by rfl" shown
   s" theorem t Nat explicit: a Nat explicit: b a b HXor.hXor b a HShiftLeft.hShiftLeft b HShiftRight.hShiftRight = " t= -> true }T
\ Batch 1i: the plain notations (the constant applied, Init/Notation.lean,
\ Init/Core.lean, BitVec, List, Bool, GetElem, Int's scoped -[n+1]); a
\ tuple as Prod.mk's, a subtype as Subtype of a fun, a dependent if as
\ dite of two funs (h : c, h : ¬c); (), x • y (leftact%) and if _ stop.
T{ s" theorem t (a b : Nat) (l m : List Nat) : (~~~a)⁻¹ = a ∧ a ≍ b ∧ l ⊆ m ∧ (a != b) = (b != a) ∧ l <+: m ∧ l <:+ m ∧ l <:+: m := by rfl" shown
   s" theorem t Nat explicit: a Nat explicit: b Nat List explicit: l Nat List explicit: m a Complement.complement Inv.inv a = a b HEq l m HasSubset.Subset a b bne b a bne = l m List.IsPrefix l m List.IsSuffix l m List.IsInfix ∧ ∧ ∧ ∧ ∧ ∧ " t= -> true }T
T{ s" theorem t (f : Nat → Nat) (x : List Nat) (a b : Bool) (h : 1 < 2) : (f <$> x) = (x >>= f) ∧ 5#3 = 2#3 ∧ (a ^^ b) = (x[1]'h = 0) := by rfl" shown
   s" theorem t Nat Nat → explicit: f Nat List explicit: x Bool explicit: a Bool explicit: b 1 2 < explicit: h ' f x Functor.map x ' f Bind.bind = 3 5 BitVec.ofNat 3 2 BitVec.ofNat = a b Bool.xor x 1 h GetElem.getElem 0 = = ∧ ∧ " t= -> true }T
T{ s" open Int theorem t (a : Nat) : -[a+1] = -[2+1] := by rfl" shown
   s" theorem t Nat explicit: a a Int.negSucc 2 Int.negSucc = " t= -> true }T
T{ s" theorem t (a b : Nat) : (a, b, a) = (a, (b, a)) ∧ {x : Nat // x = a} = {y // b = y} := by rfl" shown
   s" theorem t Nat explicit: a Nat explicit: b a b a Prod.mk Prod.mk a b a Prod.mk Prod.mk = Nat explicit: x x a = fun Subtype _ explicit: y b ' y = fun Subtype = ∧ " t= -> true }T
T{ s" theorem t (a b : Nat) : (if h : a = b then h.symm else a) = (if k : b = a then a else k) := by rfl" shown
   s" theorem t Nat explicit: a Nat explicit: b a b = a b = explicit: h h Eq.symm fun a b = ¬ explicit: h a fun dite b a = b a = explicit: k a fun b a = ¬ explicit: k ' k fun dite = " t= -> true }T
T{ s" theorem t (a b : Nat) : (if h : a = b then a else b) = h := by rfl" why
   s" not converted: t: a name that is no local and no constant (identifier h) at 1:55" t= -> true }T
T{ s" theorem t : () = () := by rfl" why s" not converted: t: the unit () (Lean.Parser.Term.tuple) at 1:12" t= -> true }T
T{ s" theorem t (a b : Nat) : a • b = a := by rfl" why s" not converted: t: a form with no row («term_•_») at 1:24" t= -> true }T
T{ s" theorem t (a b : Nat) : (if _ : a = b then a else b) = a := by rfl" why
   s" not converted: t: a name that is no identifier (Lean.Parser.Term.hole) at 1:28" t= -> true }T
\ f ∘ g is Function.comp applied to two of its three explicit binders:
\ no row, as LeanForth's count of its arguments would take three.
T{ s" theorem t (f g : Nat → Nat) : f ∘ g = g ∘ f := by rfl" why
   s" not converted: t: a form with no row («term_∘_») at 1:30" t= -> true }T
T{ s" theorem t : (Nat ⊕ List Nat) = (List Nat ⊕ Nat) := by rfl" shown
   s" theorem t Nat Nat List Sum Nat List Nat Sum = " t= -> true }T
T{ s" theorem t (a b : Nat) : -a = b := by rfl" shown
   s" theorem t Nat explicit: a Nat explicit: b a Neg.neg b = " t= -> true }T
T{ s" theorem t (a b : Bool) : (a && b) = (b || !a) := by rfl" shown
   s" theorem t Bool explicit: a Bool explicit: b a b Bool.and b a Bool.not Bool.or = " t= -> true }T
T{ s" theorem t (l : List Nat) (a b : Nat) : l[a]! = l[b]! := by rfl" shown
   s" theorem t Nat List explicit: l Nat explicit: a Nat explicit: b l a GetElem?.getElem! l b GetElem?.getElem! = " t= -> true }T
T{ s" theorem t (l : List Nat) : l[0]? = l[1]? := by rfl" shown
   s" theorem t Nat List explicit: l l 0 GetElem?.getElem? l 1 GetElem?.getElem? = " t= -> true }T
\ [a, b], [], a trailing comma, #[a]: Lean's list macro.
T{ s" theorem t (a : Nat) : [a, 1] = [] ++ [a,] ∧ #[a] = #[] := by rfl" shown
   s" theorem t Nat explicit: a a 1 List.nil List.cons List.cons List.nil a List.nil List.cons HAppend.hAppend = a List.nil List.cons List.toArray List.nil List.toArray = ∧ " t= -> true }T
\ 32 elements: 63 elements and commas, Lean's own expansion; 33: %[ .. ].
create list-text 200 chars allot   variable list#
: list+ ( c-addr u -- ) tuck list-text list# @ + swap move list# +! ;
: ones ( n -- c-addr u ) 0 list# ! s" theorem t : [1" list+ 1 ?do s" ,1" list+ loop
  s" ] = [] := by rfl" list+ list-text list# @ ;
T{ 32 ones shown s" 1 List.nil" search nip nip -> true }T
T{ 33 ones why s" not converted: t: a list of 64 elements and commas or more (null) at 1:13" t= -> true }T
T{ s" theorem t (a b : Nat) : (if a = b then a else b) = (if b = a then b else a) := by rfl" shown
   s" theorem t Nat explicit: a Nat explicit: b a b = a b ite b a = b a ite = " t= -> true }T
\ Tactics: t1 <;> t2, simp's *, by_cases h : p (h bound after it; with
\ no name, Lean's h✝, refused), unfold f g at h (each name ticked).
T{ s" theorem t : 1 = 1 ∧ 2 = 2 := by constructor <;> rfl" conv
   s" theorem t 1 1 = 2 2 = ∧ := by by-constructor <;> by-rfl end t" t= -> true }T
T{ s" theorem t (h : 1 = 1) : 1 = 1 := by simp [*]" conv
   s" theorem t 1 1 = explicit: h 1 1 = := by by-simp[ '* ] end t" t= -> true }T
T{ s" theorem t (a b : Nat) : a = a := by by_cases h : a = b <;> simp [h]" conv
   s" theorem t Nat explicit: a Nat explicit: b a a = := by a b = by-cases: h <;> by-simp[ ' h ] end t" t= -> true }T
T{ s" theorem t (a b : Nat) : a = a := by by_cases a = b <;> rfl" why
   s" not converted: t: by_cases with no name («tacticBy_cases_:_») at 1:36" t= -> true }T
T{ s" theorem t (h : 1 = 1) : 1 = 1 := by have := h; rwa [Nat.add_comm] at this" conv
   s" theorem t 1 1 = explicit: h 1 1 = := by ' h by-have by-rwa[ ' Nat.add_comm ] at[ this ] end t" t= -> true }T
T{ s" theorem t (h : 1 = 1) : 1 = 1 := by unfold Nat.succ Foo.bar at h" conv
   s" theorem t 1 1 = explicit: h 1 1 = := by by-unfold[ ' Nat.succ ' Foo.bar ] at[ h ] end t" t= -> true }T
\ Universes in Lean's order (sortDeclLevelParams; review M1): the file's
\ `universe` names in scope that the theorem uses, in their order; its own
\ .{w}; the rest by name. A section's names end with it.
T{ s" universe v u theorem t {α : Sort u} {β : Sort v} (a : α) : a = a := by rfl" conv
   s" theorem t universe v universe u u Sort implicit: α v Sort implicit: β α explicit: a a a = := by by-rfl end t" t= -> true }T
T{ s" theorem t.{w} {α : Sort b} {β : Sort w} {γ : Sort a} (x : α) : x = x := by rfl" conv
   s" theorem t universe w universe a universe b b Sort implicit: α w Sort implicit: β a Sort implicit: γ α explicit: x x x = := by by-rfl end t" t= -> true }T
T{ s" section universe v end theorem t {α : Sort v} {β : Sort u} (a : α) : a = a := by rfl" conv
   s" theorem t universe u universe v v Sort implicit: α u Sort implicit: β α explicit: a a a = := by by-rfl end t" t= -> true }T
T{ s" section universe v u theorem t.{w} {α : Sort w} {β : Sort u} (a : α) : a = a := by rfl end" conv
   s" theorem t universe u universe w w Sort implicit: α u Sort implicit: β α explicit: a a a = := by by-rfl end t" t= -> true }T
\ ---- Binders Lean adds itself (convert/implicit.fs): an auto-bound
\ implicit or a section variable the statement names is kept, and the
\ theorem converted again with the stored type's binders before the
\ text's own: up to the text's first, or the last kept name and the
\ hidden instances after it; a hidden instance is inst✝ and its place.
T{ s" theorem t (h : a = a) : a = a := by exact h" conv
   s" theorem t universe u T0 implicit: α T1 implicit: a ' a ' a = explicit: h ' a ' a = := by ' h by-exact end t" t= -> true }T
T{ s" namespace Foo theorem w : xs = xs := by rfl end Foo" conv
   s" namespace Foo theorem w universe u T0 implicit: α T1 instance: inst✝1 T2 implicit: xs T3 instance: inst✝3 ' xs ' xs = := by by-rfl end w end Foo" t= -> true }T
\ The text's first binder written by Lean otherwise (kind) or absent from
\ the stored type: no binder shown, the theorem stops at the first name
\ kept, as before; a name kept that the binders do not hold, the same.
T{ s" theorem t {h : a = a} : a = a := by rfl" why
   s" not converted: t: a name that is no local and no constant (identifier a) at 1:15" t= -> true }T
T{ s" theorem t : b = b := by rfl" why
   s" not converted: t: a name that is no local and no constant (identifier b) at 1:12" t= -> true }T
T{ s" theorem t (h : a = a) : a = a := by exact c" why
   s" not converted: t: a name that is no local and no constant (identifier c) at 1:42" t= -> true }T
T{ s" theorem v : α = α := by rfl" conv
   s" theorem v universe u T0 explicit: x✝0 T1 implicit: α ' α ' α = := by by-rfl end v" t= -> true }T
\ Only the statement's names are kept: k in a proof stays unknown, though
\ the stored binders hold it; the next theorem keeps its own.
T{ s" namespace Foo theorem w : xs = xs := by exact k end Foo" why
   s" not converted: Foo.w: a name that is no local and no constant (identifier k) at 1:46" t= -> true }T
T{ s" theorem t (h : a = a) : a = a := by exact h theorem u : a = a := by rfl" why
   s" not converted: u: a name that is no local and no constant (identifier a) at 1:56" t= -> true }T
\ The text's whole binder list is matched against the stored binders
\ (review H2): [List α] (l : Nat) fits only after both stored instances,
\ so the variable's [inst✝1] is kept (matching the first instance alone
\ dropped it); a binder of the kind but another name fits nowhere; [C]
\ alone fits after either of Foo.w's two instances, and stops.
T{ s" theorem e [List α] (l : Nat) : l = l := by rfl" conv
   s" theorem e universe u T0 implicit: α T1 instance: inst✝1 ' α List instance: inst✝ Nat explicit: l l l = := by by-rfl end e" t= -> true }T
\ A binder _ has no name: only a hygienic stored binder fits it.
T{ s" theorem t (h : a = a) (_ : Nat) : a = a := by exact h" why
   s" not converted: t: a name that is no local and no constant (identifier a) at 1:15" t= -> true }T
T{ s" theorem t (g : a = a) : a = a := by exact g" why
   s" not converted: t: a name that is no local and no constant (identifier a) at 1:15" t= -> true }T
T{ s" namespace Foo theorem w [C] : xs = xs := by rfl end Foo" why
   s" not converted: Foo.w: binders Lean added that the text's own fit in two places (identifier C) at 1:25" t= -> true }T
\ No binder written: the instance after the last name kept is Lean's
\ (included with its variables), named or not.
T{ s" theorem ni : a = a := by rfl" conv
   s" theorem ni universe u T0 implicit: α T1 implicit: a T2 instance: inst ' a ' a = := by by-rfl end ni" t= -> true }T
\ A section variable, explicit, before the text's own explicit binder.
T{ s" variable (n : Nat) theorem vx (h : n = n) : n = n := by exact h" conv
   s" theorem vx universe u T0 explicit: n ' n ' n = explicit: h ' n ' n = := by ' h by-exact end vx" t= -> true }T
\ A stored name LeanForth cannot write stops the theorem at the name kept.
T{ s" theorem q (h : a = a) : a = a := by rfl" why
   s" not converted: q: a name LeanForth cannot write (identifier a) at 1:15" t= -> true }T
\ x.f keeps x; at most 16 names are kept.
T{ s" theorem t (h : a = a) : a.f = a := by rfl" why
   s" not converted: t: dot notation on a local whose type the text does not show (identifier a.f) at 1:24" t= -> true }T
T{ s" theorem many : n0 = n1 ∧ n2 = n3 ∧ n4 = n5 ∧ n6 = n7 ∧ n8 = n9 ∧ na = nb ∧ nc = nd ∧ ne = nf ∧ ng = ng := by rfl" why
   s" not converted: many: a name that is no local and no constant (identifier ng) at 1:95" t= -> true }T
\ Rows are made while loading: one added once a context exists aborts (review L4).
T{ s" form: Lean.Parser.Tactic.tacticAdmit 0" ' evaluate catch nip nip -> -2 }T
T{ s" head: X Y" ' evaluate catch nip nip -> -2 }T
T{ 0 s" ' drop cv-action: ~" ' evaluate catch nip nip nip -> -2 }T
T{ s" theorem t : 1 = 1 := by admit" ' go catch nip nip lf-print-settings nip -> -2 0 }T
T{ 0 s" nosuch" ' cv-writer-op catch nip nip nip -> -2 }T

bye
