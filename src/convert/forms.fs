\ The converter's table (converter slice 1b; docs/user/CONVERT.md): one
\ row per Lean form, in convert/convert.fs's texts, and the writers of the
\ forms that need logic: binders, sorts and universes, tactic blocks,
\ have, intro, induction alternatives, simp's words; and the theorem,
\ cv-theorem ( protected? stx -- ), which convert/command.fs calls.
\ Untrusted.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./convert.fs
require ./implicit.fs
require ./dot.fs
require ./named.fs

\ ---- Binders: a name each, its type written again before it ("_" when
\ the text gives none), the binder's word (counted) after it; locals from
\ then on.
: cv-type-or-hole ( type -- ) ?dup if cv-write else s" _" cv-word then ;
: cv-one-binder ( word type name -- word type )
  over cv-type-or-hole over cv-bind cv-newest 2over drop count cv-pair ;
: cv-binder-names ( word type names -- ) ['] cv-one-binder cv-each 2drop ;
\ ( x : T ) and its kin: the names at child 1, the type at 2/1.
: cv-bracketed ( stx word -- )
  swap dup 2 stx-get 1 stx-get swap 1 stx-get cv-binder-names ;
:noname ( stx -- ) dup 3 stx-get cv-must-absent c" explicit:" cv-bracketed ;
writer: explicit
:noname ( stx -- ) c" implicit:" cv-bracketed ; writer: implicit
:noname ( stx -- ) c" strict-implicit:" cv-bracketed ; writer: strict
\ [T] with no name: Lean names it inst✝ (with a macro scope), which no
\ Lean text can write, so no name of the text reaches it.
: cv-anonymous ( type -- )
  dup cv-write s" inst✝" rot 0 cv-bind-text cv-newest s" instance:" cv-pair ;
:noname ( stx -- )
  dup 1 stx-get cv-absent? if 2 stx-get cv-anonymous exit then
  c" instance:" swap dup 2 stx-get swap 1 stx-get cv-binder-names ;
writer: instance
:noname ( stx -- )
  c" explicit:" swap dup 1 stx-get 1 stx-get swap 0 stx-get cv-binder-names ;
writer: unbracketed
:noname ( stx -- ) c" explicit:" swap dup 3 stx-get swap 1 stx-get cv-binder-names ;
writer: bracketed
: cv-simple-binder ( type name -- type ) c" explicit:" -rot cv-one-binder nip ;
\ A name or _, (x : T), or a bracketed binder; any other term is a
\ pattern Lean matches on (fun ⟨a, b⟩ => ..), which stops (review M2).
: cv-plain-item? ( item -- flag )
  dup cv-node? 0= swap cv-hole? or ;
: cv-binder-item ( type item -- type )
  dup s" Lean.Parser.Term.typeAscription" cv-kind?
  if dup 3 stx-get cv-opt swap 1 stx-get cv-simple-binder drop exit then
  dup cv-plain-item? if cv-simple-binder exit then
  dup cv-group-kind 0< 0= c" a fun binder that is a pattern" cv-must cv-write ;
: cv-binder-items ( binders type -- ) swap ['] cv-binder-item cv-each drop ;
\ ∀ and fun: the binders, then Lean's optType, an optional typeSpec
\ ( : T ), whose T is every unbracketed binder's type.
: cv-opt-type ( opt -- type|0 ) cv-opt dup if 1 stx-get then ;
:noname ( stx -- ) dup 1 stx-get swap 2 stx-get cv-opt-type cv-binder-items ;
writer: forall-binders
:noname ( stx -- ) dup 0 stx-get swap 1 stx-get cv-opt-type cv-binder-items ;
writer: fun-binders
\ ∃ x ∈ s, p and ∀ x ∈ s, p: x bound with no type, the local the
\ predicate is about (convert.fs's {x}).
:noname ( stx -- ) 0 swap 1 stx-get cv-simple-binder drop cv-mark 1- cv cv-bound ! ;
writer: pred-binder

\ ---- Numbers, sorts, universes.
:noname ( stx -- )
  0 stx-arg cv-text 2dup decimal-digits? over 10 < and 0=
  if 2drop c" a number LeanForth does not read" cv-stop-here then cv-word ;
writer: num
: cv-level ( stx -- )
  dup cv-ident? c" a universe level that is no name" cv-must cv-text cv-word ;
: cv-sort ( stx word -- ) swap 1 stx-get cv-opt ?dup if cv-level then count cv-word ;
:noname ( stx -- ) c" Type" cv-sort ; writer: type
\ [a, b] as Lean's macro expands it, List.cons a (List.cons b List.nil),
\ when its elements and commas are fewer than 64 (more go through
\ %[ .. | ..], whose halves are let-bound); #[a, b] is List.toArray [a, b].
: cv-cons ( part -- ) drop s" List.cons" cv-fixed-word ; \ a List.cons per part
: cv-list ( stx -- )
  1 stx-get dup stx-args# 64 < c" a list of 64 elements and commas or more" cv-must
  dup ['] cv-write cv-each s" List.nil" cv-fixed-word ['] cv-cons cv-each ;
' cv-list writer: list
:noname ( stx -- ) cv-list s" List.toArray" cv-fixed-word ; writer: array
\ (a, b, c): Lean's mkPairs (Elab/BuiltinNotation.lean:246-256, 414-418),
\ Prod.mk a (Prod.mk b c): the elements, a Prod.mk per element after the
\ first; () (Unit.unit) stops.
: cv-prod ( part -- ) drop s" Prod.mk" cv-fixed-word ;
:noname ( stx -- )
  dup 1 stx-get cv-absent? 0= c" the unit ()" cv-must
  1 stx-get dup 0 stx-get cv-write 2 stx-get dup ['] cv-write cv-each
  ['] cv-prod cv-each ;
writer: tuple
\ {x : T // p}, {x // p}: Lean's macro Subtype (fun (x : T) => p), T _
\ when not written (Init/Notation.lean:583-587); x bound for p.
:noname ( stx -- ) dup 2 stx-get 1 stx-get swap 1 stx-get cv-simple-binder drop ;
writer: subtype-binder
\ if h : c then t else e: Lean's macro dite c (fun h => t) (fun h => e)
\ (Init/Notation.lean:474-477), h's types c and ¬c as dite's binders give
\ them, h a local in its branch (of type c in t, none known in e).
: cv-arm ( n stx type -- stx ) \ explicit: h, then the stx's child n
  over 1 stx-get swap cv-bind cv-newest s" explicit:" cv-pair tuck swap stx-get cv-write ;
: cv-dite-arm ( n stx type -- stx ) ['] cv-arm cv-scoped s" fun" cv-word ;
: cv-then ( stx -- stx ) 5 swap dup 3 stx-get cv-dite-arm ;
: cv-else ( stx -- stx ) 7 swap 0 cv-dite-arm ;
:noname ( stx -- )
  dup 3 stx-get dup cv-write cv-write cv-then dup 3 stx-get cv-write s" ¬" cv-word cv-else
  drop s" dite" cv-fixed-word ;
writer: dite
:noname ( stx -- ) c" Sort" cv-sort ; writer: sort
: cv-univ+ ( ident -- ) cv-name cv-univ-text+ ; \ universe NAME, once a name
: cv-sorted? ( stx -- flag )
  dup s" Lean.Parser.Term.type" cv-kind? swap s" Lean.Parser.Term.sort" cv-kind? or ;
: cv-universes ( stx -- ) \ the universe names the sorts under stx give
  dup cv-node? 0= if drop exit then
  dup cv-sorted? if 1 stx-get cv-opt dup cv-ident? if cv-univ+ else drop then exit then
  dup stx-args# 0 ?do dup i stx-arg recurse loop drop ;

\ ---- The theorem: its name, universes, a line per binder group, the
\ statement, := by and the tactics, end NAME.
: cv-block ( seq -- ) 1 cv-deeper cv-write -1 cv-deeper ;
: cv-by ( term -- seq )
  c" a proof that is no tactic block" s" Lean.Parser.Term.byTactic" cv-must-be
  1 stx-get ;
: cv-proof ( val -- )
  c" a value that is no := term" s" Lean.Parser.Command.declValSimple" cv-must-be
  dup 2 stx-get cv-must-absent dup 3 stx-get cv-must-absent 1 stx-get cv-by
  cv-line s" :=" cv-word s" by" cv-word cv-block ;
: cv-sig-binder ( binder -- ) cv-line cv-write ;
\ The name as written, but N for _root_.N (LeanForth reads no _root_ there).
: cv-declared ( stx -- c-addr u ) 1 stx-get 0 stx-arg cv-name rn-unrooted ;
: cv-theorem-word ( protected? -- c-addr u )
  if s" protected theorem" else s" theorem" then ;
: cv-theorem-head ( protected? stx -- )
  cv-line swap cv-theorem-word 2>r dup cv-declared 2r> cv-pair 1 cv-deeper
  1 stx-get 1 stx-get 1 stx-get ['] cv-univ+ cv-each ;
: cv-signature ( sig -- ) \ Lean's binders it added, then the text's, the statement
  cv-own-universes dup cv-universes cv-added-universes cv-universe-lines
  cv-prefix true cv cv-stating ! dup 0 stx-get ['] cv-sig-binder cv-each
  1 stx-get cv-line cv-write false cv cv-stating ! -1 cv-deeper ;
: cv-theorem ( protected? stx -- )
  tuck cv-theorem-head dup 2 stx-get cv-signature dup 3 stx-get cv-proof
  cv-line cv-declared s" end" cv-pair ;

\ ---- Tactics: a line each; the locals a block binds end with it.
: cv-tactic ( stx -- ) dup cv-null? 0= if cv-line then cv-write ;
: cv-tactics ( stx -- ) 0 stx-get ['] cv-tactic cv-each ;
\ A tactic block keeps the names it binds, as Lean's goals do after
\ ( .. ) and all_goals; only a block whose goal is closed (·, case, next,
\ an alternative: cv-named-block) or that is a term of its own (have's
\ by) drops them, and a try's may be bound or not (cv-maybe).
:noname ( stx -- ) cv-tactics ; writer: tactics
:noname ( stx child c-addr u -- stx ) 2drop cv-block cv-line ; cv-action: >
: cv-by-end ( -- ) cv-line s" by-end" cv-word ; \ a block's end, on a line of its own
\ · tactics (Lean's cdot: the main goal, closed at the block's end), its
\ names dropped with it; try t, whose names Lean keeps only when t
\ succeeds: a later use of one stops (cv-maybe).
:noname ( stx -- ) s" {" cv-word 1 stx-get ['] cv-block cv-scoped cv-line s" }" cv-word ;
writer: cdot
:noname ( stx -- ) s" by-try" cv-word cv-mark swap 1 stx-get cv-block cv-maybe cv-by-end ;
writer: try
\ A name or _ (a hole, or a binderIdent of either): its text, a name
\ bound as a local from then on (cv-intro-text).
: cv-tag-text ( stx -- c-addr u )
  cv-binder-id dup cv-hole? if drop s" _" else cv-name then ;
: cv-intro-text ( stx -- c-addr u ) dup cv-binder-id cv-hole? 0= if dup 0 cv-bind then
  cv-tag-text ;
: cv-intro-one ( stx -- ) cv-intro-text cv-word ;
\ A bracket's items, each by xt ( item -- ), then ]; WORD NAMES ].
: cv-items] ( list xt -- ) cv-each s" ]" cv-word ;
: cv-bracket-names ( names c-addr u -- ) cv-word ['] cv-intro-one cv-items] ;
: cv-intro-many ( names -- ) s" by-intro[" cv-bracket-names ;
: cv-intro-name ( names -- c-addr u ) dup cv-parts if 0 stx-get cv-intro-text else drop
  s" _" then ;
:noname ( stx -- )
  1 stx-get dup cv-parts 1 >
  if cv-intro-many else cv-intro-name s" by-intro:" cv-pair then ;
writer: intro
: cv-rfl? ( ident -- flag ) cv-text s" rfl" compare 0= ;
:noname ( stx -- ) 0 stx-arg dup cv-rfl? if drop s" rfl" cv-word else cv-intro-one then ;
writer: pat-name
\ have NAME : T := by ... / := e, have NAME := e, have := e, from the
\ have's letIdDecl decl: its name, type and value; NAME a local then.
: cv-have-id ( letId -- c-addr u ) \ its name; this when it has none
  dup cv-opt dup 0= over s" hygieneInfo" cv-kind? or if 2drop s" this" exit then nip
    cv-name ;
: cv-have-name ( decl -- c-addr u ) 0 stx-get cv-have-id ;
: cv-have-type ( decl -- type | 0 ) 2 stx-get cv-opt dup if 1 stx-get then ;
: cv-have-bind ( decl value -- )
  over cv-have-type swap 2>r cv-have-name 2r> cv-bind-text ;
: cv-have-by ( decl -- )
  dup 4 stx-get over cv-have-type
  c" a have by a tactic block without its type" cv-must drop
  dup cv-have-type cv-write dup cv-have-name s" by-have-by:" cv-pair
  dup 4 stx-get 1 stx-get ['] cv-block cv-scoped cv-by-end 0 cv-have-bind ;
\ A step of a value: its type when written, the value as a tactic's term,
\ the word, and the name a local then (its type and value kept).
: cv-decl-value ( decl -- decl ) dup cv-have-type cv-write? dup 4 stx-get cv-whole ;
: cv-decl-bind ( decl -- ) dup 4 stx-get cv-have-bind ;
: cv-decl-step ( decl c-addr u -- ) \ T e WORD NAME: one with a type
  2>r dup cv-have-type c" a let or replace without its type" cv-must
  cv-decl-value dup cv-have-name 2r> cv-pair cv-decl-bind ;
: cv-have-untyped ( decl -- ) \ by-have:= NAME, or by-have for this
  cv-have-name 2dup s" this" compare
  if s" by-have:=" cv-pair else 2drop s" by-have" cv-word then ;
: cv-have-term ( decl -- )
  dup cv-have-type if s" by-have:" cv-decl-step exit then
  cv-decl-value dup cv-have-untyped cv-decl-bind ;
\ The letIdDecl of a letDecl (have's, let's, replace's): no binders.
: cv-let-id ( letDecl -- decl )
  0 stx-get c" a have that names no hypothesis" s" Lean.Parser.Term.letIdDecl" cv-must-be
  dup 1 stx-get cv-must-absent ;
: cv-have-decl ( stx -- decl ) dup 1 stx-get cv-must-absent 2 stx-get cv-let-id ;
:noname ( stx -- )
  cv-have-decl dup 4 stx-get s" Lean.Parser.Term.byTactic" cv-kind?
  if cv-have-by else cv-have-term then ;
writer: have
\ NAMES => tactics, each name a local until the block's end (an
\ alternative's, a case's, next's).
: cv-names=> ( names seq -- ) swap ['] cv-intro-one cv-each s" =>" cv-word cv-block ;
: cv-named-block ( names seq -- ) ['] cv-names=> cv-scoped ;
\ induction t with and cases t with: | C names => tactics ... by-end.
: cv-alt-ctor ( lhs -- )
  s" |" cv-word 1 stx-get dup 0 stx-get cv-must-absent 1 stx-get cv-name cv-word ;
: cv-alt-body ( alt -- seq ) 1 stx-get 1 stx-get
  c" an alternative that is no tactic block" s" Lean.Parser.Tactic.tacticSeq" cv-must-be ;
: cv-alt ( alt -- )
  cv-line dup 0 stx-get 0 cv-step dup cv-alt-ctor 2 stx-get swap cv-alt-body
  cv-named-block ;
:noname ( with -- ) 2 stx-get ['] cv-alt cv-each cv-by-end ; writer: alts
\ generalize h : e = x and generalize e = x: x (and h) bound, written with
\ the word on one line.
: cv-nth-name ( k -- c-addr u ) cv-mark swap - cv-local-name ; \ the k-th newest local's
: cv-gen-gap ( -- ) 2 cv-nth-name nip 1 cv-nth-name nip + 19 + lf-pf-gap ;
: cv-gen-eq ( arg -- ) \ by-generalize-eq: h x, h and x bound
  dup 0 stx-get 0 stx-get 0 cv-bind 3 stx-get 0 cv-bind cv-gen-gap
  s" by-generalize-eq:" cv-emit s"  " cv-emit 2 cv-nth-name cv-emit s"  " cv-emit
  1 cv-nth-name cv-emit ;
: cv-gen-name ( arg -- ) 3 stx-get dup 0 cv-bind cv-name s" by-generalize:" cv-pair ;
:noname ( arg -- )
  dup 1 stx-get cv-whole dup 0 stx-get cv-absent? if cv-gen-name else cv-gen-eq then ;
writer: generalize-arg
\ simp, simp_all and simpa: no brackets, brackets, or only, child n only
\ and n+1 the arguments; the k-th word of a table, and when it opens a
\ bracket the arguments (args, the [ .. ] node, or 0) and ].
: cv-simp-at ( stx n -- k ) \ 0 no arguments, 1 arguments, 2 only
  2dup stx-get cv-absent? if 1+ stx-get cv-absent? 0= 1 and else 2drop 2 then ;
\ The k-th word's form (k mod 3; simpa's using adds 3, the table's second
\ half): 0 bare, no brackets; 1 brackets, the arguments; 2 only.
: cv-simp-form ( k -- n ) 3 mod ;
: cv-only? ( k -- flag ) cv-simp-form 2 = ;
: cv-bare? ( k -- flag ) cv-simp-form 0= ;
\ Without only, simp reads the default set (mkSimpContext, Elab/Tactic/
\ Simp.lean:555-568), which a plain `attribute [local simp] a` or
\ `attribute [-simp] a` in scope changes as the argument a or -a does:
\ the same entries (mkSimpTheoremsFromConst; Simp.lean:436-455), so the
\ names (syntax/module.fs's parse-simp-each, resolved at the attribute,
\ _root_.FULL: cv-local-simp-name) go first in the brackets, ' NAME or -' NAME;
\ any other change stops. Lean
\ puts a in the set at the attribute, before what the file declares after
\ it; a lemma of the same priority and key tried in another order shows
\ in check's comparison with Lean.
: cv-set-read? ( k -- flag ) cv-only? 0= cv cv-set-why @ 0<> and ; \ not only, set changed
: cv-with-args ( k -- k' ) dup cv-bare? - ; \ bare: brackets for the scope's
: cv-simp-tick ( erased? -- c-addr u ) if s" -'" else s" '" then ;
: cv-scope-simp ( c-addr u erased? -- ) cv-simp-tick cv-pair ; \ ' NAME, -' NAME
: cv-scope-simps ( -- )
  parse-scope-why if cv cv-set-why @ cv-stop-here then ['] cv-scope-simp parse-simp-each ;
: cv-rules ( args k -- ) \ the scope's changes, the arguments, ]
  cv-set-read? if cv-scope-simps then dup if 1 stx-get then ['] cv-write cv-items] ;
: cv-simp-rules ( args k table -- )
  over cv-set-read? if swap cv-with-args swap then
  over swap texts-at cv-word dup cv-bare? if 2drop else cv-rules then ;
: cv-simp-like ( stx table -- ) >r dup 4 stx-get swap 3 cv-simp-at r> cv-simp-rules ;
texts-begin texts+ by-simp by-simp[ by-simp-only[
texts-end constant cv-simps
texts-begin texts+ by-simp-all by-simp-all[ by-simp-all-only[
texts-end constant cv-simp-alls
\ simpa (Init/Tactics.lean:826, simpaArgsRest): simp's three by only
\ (child 2) and the arguments (3), the next three with using e (4), e
\ first as a tactic's term (Elab/Tactic/Simpa.lean:56-149).
texts-begin texts+ by-simpa by-simpa[ by-simpa-only[ by-simpa-using by-simpa-using[
  texts+ by-simpa-only-using[
texts-end constant cv-simpas
: cv-using ( rest -- k ) \ 3 with using e, e written; else 0
  4 stx-get dup cv-absent? if drop 0 else 1 stx-get cv-whole 3 then ;
:noname ( rest -- )
  dup 3 stx-get cv-opt swap dup cv-using swap 2 cv-simp-at + cv-simpas cv-simp-rules ;
writer: simpa
\ split's place (Lean's evalSplit, Elab/Tactic/Split.lean:17-41): the
\ target or one hypothesis (locationHyp, Init/Tactics.lean:530, one list
\ of places, ⊢ among them); two places Lean refuses
\ (throwMultipleLocationsAt), and at *, which by-split does not take (99).
: cv-split-at ( loc -- )
  1 stx-get dup s" Lean.Parser.Tactic.locationWildcard" cv-kind? 0=
  c" split at * (by-split takes one place)" cv-must
  dup 0 stx-get cv-parts 1 = c" split at several places (Lean refuses)" cv-must cv-write ;
:noname ( stx -- ) s" by-split" cv-word 2 stx-get cv-opt ?dup if cv-split-at then ;
writer: split
\ ext x y (Lean's evalExt, Elab/Tactic/Ext.lean:307-317, its rintro
\ patterns): a name (rcasesPat.one, not rfl) or _ each; another pattern stops.
: cv-pat-name? ( pat -- flag ) \ a name but rfl (rcasesPat.one), or _ (.ignore)
  dup s" Lean.Parser.Tactic.rcasesPat.ignore" cv-kind? if drop true exit then
  dup s" Lean.Parser.Tactic.rcasesPat.one" cv-kind? 0= if drop false exit then
  0 stx-arg cv-rfl? 0= ;
: cv-not-ext ( -- why ) c" an ext pattern that is no name or _" ;
: cv-ext-pat ( pat -- )
  cv-not-ext s" Lean.Parser.Tactic.rintroPat.one" cv-must-be
  dup 0 stx-get cv-pat-name? cv-not-ext cv-must cv-write ;
:noname ( stx -- )
  dup 2 stx-get cv-must-absent 1 stx-get dup cv-parts
  if s" by-ext[" cv-word ['] cv-ext-pat cv-items] else drop s" by-ext" cv-word then ;
writer: ext
\ funext x y (Init/NotationExtra.lean:279-284: apply funext; intro x, ..):
\ names and _; a term that is a pattern stops.
:noname ( stx -- )
  1 stx-get dup cv-parts
  if s" by-funext[" cv-bracket-names else drop s" by-funext" cv-word then ;
writer: funext
:noname ( stx -- ) 1 stx-get s" by-rename-i[" cv-bracket-names ; writer: rename-i
\ case TAG NAMES => tactics (one tag; several stop) and next NAMES =>
\ tactics (Init/Tactics.lean:333, 348: case _), then by-end.
: cv-case-arg ( stx -- names ) \ by-case: TAG written, the names left
  1 stx-get cv-one-part 0 stx-get dup 0 stx-get cv-tag-text s" by-case:" cv-pair
  1 stx-get ;
:noname ( stx -- ) dup cv-case-arg swap 3 stx-get cv-named-block cv-by-end ;
writer: case-tag
:noname ( stx -- )
  s" by-next" cv-word dup 1 stx-get swap 3 stx-get cv-named-block cv-by-end ;
writer: next
\ replace h : T := e and let x : T := e (Init/Tactics.lean:1387, letDecl;
\ tacticLet__): T e by-replace: h, T e by-let: x; with no type they stop.
:noname ( stx -- ) 1 stx-get cv-let-id s" by-replace:" cv-decl-step ; writer: replace
:noname ( stx -- ) cv-have-decl s" by-let:" cv-decl-step ; writer: let
\ rwa [..] at h: h a hypothesis's name.
:noname ( stx -- ) 3 stx-get cv-hyp ; writer: rwa-hyp
\ unfold's names: each a tactic's whole term.
:noname ( stx -- ) 1 stx-get ['] cv-whole cv-each ; writer: ticked
\ by_cases h : p, h bound; Lean names an unnamed one h✝, which no text reaches.
: cv-cases-name ( stx -- ident ) \ its name; else the theorem stops at it
  dup 1 stx-get dup cv-parts if nip 0 stx-arg exit then
  drop c" by_cases with no name" cv-stop ;
:noname ( stx -- )
  dup 2 stx-get cv-whole cv-cases-name dup cv-name s" by-cases:" cv-pair 0 cv-bind ;
writer: by-cases
:noname ( stx -- ) cv-simps cv-simp-like ; writer: simp
:noname ( stx -- ) cv-simp-alls cv-simp-like ; writer: simp-all

\ ---- The rows. Terms: Lean's notations as the constants their macros
\ give (Init/Prelude.lean, Init/Core.lean, Init/Notation.lean), in
\ LeanForth's order, operands first.
form: «term_+_» 0 2 +
form: «term_-_» 0 2 -
form: «term_*_» 0 2 *
form: «term_/_» 0 2 /
form: «term_%_» 0 2 %
form: «term_^_» 0 2 ^
form: «term_=_» 0 2 =
form: «term_≠_» 0 2 ≠
form: «term_≤_» 0 2 ≤
form: «term_<_» 0 2 <
form: «term_≥_» 0 2 ≥
form: «term_>_» 0 2 >
form: «term_∧_» 0 2 ∧
form: «term_∨_» 0 2 ∨
form: «term_↔_» 0 2 ↔
form: «term¬_» 1 ¬
form: «term_∣_» 0 2 ∣
form: «term_++_» 0 2 HAppend.hAppend
form: «term_×_» 0 2 Prod
form: «term_∈_» 2 0 Membership.mem
form: «term_∉_» 2 0 Membership.mem ¬
form: «term_::_» 0 2 List.cons
form: «term_==_» 0 2 BEq.beq
form: «term_&&&_» 0 2 HAnd.hAnd
form: «term_|||_» 0 2 HOr.hOr
form: «term_^^^_» 0 2 HXor.hXor
form: «term_<<<_» 0 2 HShiftLeft.hShiftLeft
form: «term_>>>_» 0 2 HShiftRight.hShiftRight
form: «term_⊕_» 0 2 Sum
form: «term-_» 1 Neg.neg
\ Bool's and, or and not, Lean's aliases (export Bool (or and not)).
form: «term_&&_» 0 2 Bool.and
form: «term_||_» 0 2 Bool.or
form: term!_ 1 Bool.not
form: «term__[_]_!» 0 3 GetElem?.getElem!
form: «term__[_]_?» 0 3 GetElem?.getElem?
form: «term[_]» @list
form: «term#[_,]» @array
form: termIfThenElse 1 3 5 ite
form: termDepIfThenElse @dite
form: Lean.Parser.Term.tuple @tuple
form: «term{_:_//_}» @subtype-binder 4 *fun Subtype
\ Since batch 1i: notations whose macro is the constant applied, no
\ binop%-like elaborator between (x • y is leftact% HSMul.hSMul,
\ Notation.lean:347, which no LeanForth word elaborates: no row).
form: «term~~~_» 1 Complement.complement     \ Init/Notation.lean:294
form: «term_⁻¹» 0 Inv.inv                    \ Notation.lean:295
form: «term_≍_» 0 2 HEq                      \ Notation.lean:381
form: «term_<$>_» 0 2 Functor.map            \ Notation.lean:428
form: «term_>>=_» 0 2 Bind.bind              \ Notation.lean:429
form: «term_⊆_» 0 2 HasSubset.Subset         \ Init/Core.lean:539 (export Subset, 506)
form: «term_!=_» 0 2 bne                     \ Core.lean:775-777: binrel_no_prop%, as ==
form: BitVec.«term__#__» 2 0 BitVec.ofNat    \ Init/Data/BitVec/Basic.lean:175-176
form: List.«term_<+:_» 0 2 List.IsPrefix     \ Init/Data/List/Basic.lean:1134
form: List.«term_<:+_» 0 2 List.IsSuffix     \ List/Basic.lean:1226
form: List.«term_<:+:_» 0 2 List.IsInfix     \ List/Basic.lean:1242
form: Bool.«term_^^_» 0 2 Bool.xor           \ Init/Data/Bool.lean:28-30 (namespace Bool)
form: «term__[_]'_» 0 2 4 GetElem.getElem    \ Init/GetElem.lean:85-86 (export, 78)
form: Int.«term-[_+1]» 1 Int.negSucc         \ Init/Data/Int/Basic.lean:74, scoped
form: Lean.Parser.Term.arrow 0 2 →
form: Lean.Parser.Term.app @app
form: Lean.Parser.Term.paren 0- 1
form: Lean.Parser.Term.typeAscription 0- 1 3/0 :
form: Lean.Parser.Term.hole _
form: Lean.Parser.Term.syntheticHole ?_
form: Lean.Parser.Term.anonymousCtor << 1, >>
form: Lean.Parser.Term.prop Prop
form: Lean.Parser.Term.type @type
form: Lean.Parser.Term.sort @sort
form: num @num
form: Lean.Parser.Term.forall @forall-binders 4 *∀
form: Lean.Parser.Term.depArrow 0 2 *∀
form: Lean.Parser.Term.fun 1
form: Lean.Parser.Term.basicFun @fun-binders 3 *fun
form: «term∃_,_» 1 3 *∃
form: Lean.explicitBinders 0
form: Lean.unbracketedExplicitBinders @unbracketed
form: Lean.bracketedExplicitBinders @bracketed
form: Lean.«term∃__,_» @pred-binder 2 4 ∧ *∃
form: Lean.«term∀__,_» @pred-binder 2 4 → *∀
form: Lean.«binderPred∈_» 1 {x} Membership.mem
form: Lean.«binderPred∉_» 1 {x} Membership.mem ¬
form: Lean.«binderPred<_» {x} 1 <
form: Lean.«binderPred≤_» {x} 1 ≤
form: Lean.«binderPred>_» {x} 1 >
form: Lean.«binderPred≥_» {x} 1 ≥
form: Lean.«binderPred≠_» {x} 1 ≠
form: Lean.Parser.Term.explicitBinder @explicit
form: Lean.Parser.Term.implicitBinder @implicit
form: Lean.Parser.Term.strictImplicitBinder @strict
form: Lean.Parser.Term.instBinder @instance
form: Lean.Parser.Term.typeSpec 1
form: Lean.Parser.Term.proj @proj
\ The constants heading a notation's type (for dot notation on a local).
head: «term_=_» Eq
head: «term_≠_» Ne
head: «term_≤_» LE.le
head: «term_<_» LT.lt
head: «term_∧_» And
head: «term_∨_» Or
head: «term_↔_» Iff
head: «term¬_» Not
head: «term_×_» Prod
\ A theorem's modifiers: those convert/command.fs reads (doc comment,
\ attributes, visibility, protected) and those it refuses.
form: Lean.Parser.Command.declModifiers 0- 1- 2- 3- 4? 5? 6?
\ Tactics. %N marks a step that reads Lean's simp set, which a scope's
\ local or erased simp attribute changes (syntax/module.fs's
\ parse-simp-why): mkSimpContext's (dsimp; Elab/Tactic/Simp.lean:555),
\ but with only, child 3 (Simp.lean:564-568 take no set then; simp,
\ simp_all and simpa, whose writers take a plain change as arguments,
\ check it themselves: cv-set-read?); trivial, whose macro tries simp
\ and contradiction (Init/Tactics.lean:1197, 1536); and those that reach
\ Cases.unifyEqs?, whose acyclic runs simp with the whole set
\ (Meta/Tactic/Cases.lean:236, Acyclic.lean:47): cases, induction,
\ rcases's obtain and rintro, contradiction. A row for another such step
\ (split, a term's match) gets its %N too.
form: Lean.Parser.Tactic.tacticSeq 0
form: Lean.Parser.Tactic.tacticSeq1Indented @tactics
form: Lean.cdot @cdot
form: Lean.Parser.Tactic.paren by-paren 1> by-end
form: Lean.Parser.Tactic.exact 1! by-exact
form: Lean.Parser.Tactic.apply 1! by-apply
form: Lean.Parser.Tactic.refine 1! by-refine
form: Lean.Parser.Tactic.intro @intro
form: Lean.Parser.Tactic.intros 1? by-intros
form: Lean.Parser.Tactic.tacticHave__ @have
form-open: Lean.Parser.Tactic.induction %- 2? 1/0/0? 1/0/1
  texts+ 4~by-induction 4=by-induction-with 3=generalizing[ 3/1# 3=] 4
  texts-end
form: Lean.Parser.Tactic.cases %- 2? 1/0/0? 1/0/1! 3~by-cases 3=by-cases-with 3
form: Lean.Parser.Tactic.inductionAlts 1? @alts
form: Lean.Parser.Tactic.generalize 1/0 2
form: Lean.Parser.Tactic.generalizeArg @generalize-arg
form: Lean.Parser.Tactic.constructor 1? by-constructor
form: Lean.Parser.Tactic.left 1? by-left
form: Lean.Parser.Tactic.right 1? by-right
form: Lean.Parser.Tactic.tacticRfl by-rfl
form: Lean.Parser.Tactic.assumption by-assumption
form: Lean.Parser.Tactic.contradiction %- by-contradiction
form: Lean.Parser.Tactic.tacticExfalso by-exfalso
form: Lean.Parser.Tactic.tacticTrivial %- by-trivial
form: Lean.Parser.Tactic.skip by-skip
form: Lean.Parser.Tactic.done by-done
\ omega (Init/Tactics.lean:1572, "omega" optConfig): a configuration stops.
form: Lean.Parser.Tactic.omega 1? by-omega
form: Lean.Parser.Tactic.substVars by-subst-vars
form: Lean.Parser.Tactic.subst 1/0 by-subst
form: Lean.Parser.Tactic.clear 1/0 by-clear
form: Lean.Parser.Tactic.specialize 1 by-specialize
form: Lean.Parser.Tactic.change 1 by-change 2?
form: Lean.Parser.Tactic.rwSeq 1? by-rw[ 2 ] 3
form: Lean.Parser.Tactic.rwa by-rwa[ 1 ]
form: Lean.Parser.Tactic.rwaAt by-rwa[ 1 ] at[ @rwa-hyp ]
form: Lean.Parser.Tactic.rwRuleSeq 1,
form: Lean.Parser.Tactic.rwRule 1! 0=<-
form: Lean.Parser.Tactic.location 1
form: Lean.Parser.Tactic.locationHyp at[ 0# 1? ]
form: Lean.Parser.Tactic.locationWildcard at[ * ]
form: Lean.Parser.Tactic.simp 1? 2? @simp 5
form: Lean.Parser.Tactic.simpAll 1? 2? @simp-all
form: Lean.Parser.Tactic.simpLemma 0? 2! 1=<-
form: Lean.Parser.Tactic.simpStar '*
form: Lean.Parser.Tactic.«tactic_<;>_» 0 <;> 2
form: «tacticBy_cases_:_» @by-cases
form: Lean.Parser.Tactic.unfold by-unfold[ @ticked ] 2
form: Lean.Parser.Tactic.dsimp %3 1? 2? 3? 4? by-dsimp 5
form: Lean.Parser.Tactic.obtain %- 3/1/0! by-obtain[ 1 ] 2?
form: Lean.Parser.Tactic.rintro %- by-rintro[ 1 ] 2?
form: Lean.Parser.Tactic.rintroPat.one 0
form: Lean.Parser.Tactic.rcasesPatMed 0/0
form: Lean.Parser.Tactic.rcasesPatLo 0 1?
form: Lean.Parser.Tactic.rcasesPat.tuple << 1, >>
form: Lean.Parser.Tactic.rcasesPat.one @pat-name
form: Lean.Parser.Tactic.rcasesPat.clear -
form: Lean.Parser.Tactic.rcasesPat.ignore _
form: Lean.Parser.Tactic.rcasesPat.paren 1
\ rcases e with pat: RCases.rcases #[(none, e)] pat, as obtain pat := e
\ (Elab/Tactic/RCases.lean:521-543); h : e, several targets and no with
\ (Lean's pattern ⟨⟩) stop.
form: Lean.Parser.Tactic.rcases %- 1/0/0? 1/0/1! by-obtain[ 2/1 ]
form: Lean.Parser.Tactic.split %- 1? @split
form: Lean.Elab.Tactic.Ext.ext @ext
form: Lean.Parser.Tactic.simpa 1? 2? 3
form: Lean.Parser.Tactic.simpaArgsRest 0? 1? @simpa
form: tacticFunext___ @funext
form: Lean.Parser.Tactic.renameI @rename-i
form: Lean.Parser.Tactic.case @case-tag
form: Lean.Parser.Tactic.«tacticNext_=>_» @next
form: Lean.Parser.Tactic.allGoals by-all-goals 1> by-end
\ try t (Init/Tactics.lean:445, first | t | skip); infer_instance (518,
\ exact inferInstance); exists e, .. (1293, refine ⟨e, .., ?_⟩; try
\ trivial, whose macro tries simp).
form: Lean.Parser.Tactic.tacticTry_ @try
form: Lean.Parser.Tactic.tacticInfer_instance by-infer-instance
form: Lean.Parser.Tactic.«tacticExists_,,» %- by-exists[ 1, ]
form: Lean.Parser.Tactic.replace @replace
form: Lean.Parser.Tactic.tacticLet__ @let
form: Lean.Parser.Tactic.decide 1? by-decide
form: Lean.Parser.Tactic.show 1 by-show

' cv-app writer: app

base !   \ the BASE this file was loaded with
