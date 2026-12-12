\ Authoring errors (ADR 0017 §10): a stable code, the position and text of
\ the token being acted on, and sometimes a second position the message
\ refers to (where a binder was opened, where a constant was written), a
\ number the code defines, and lines of detail printed after the message
\ (a tactic error's goals, as Lean prints them under its message).
\ docs/programming/LEANFORTH_WORDS.md is the catalogue; tests pin the
\ codes, never the wording. A LeanForth word that finds a mistake calls
\ lfa-fail, which records the error and THROWs lf-author-throw; only the
\ runner (runner.fs) catches it, as the authoring program's top level
\ (ADR 0018), and turns it into an outcome. Untrusted authoring code: an
\ error stops the authoring run; it never reaches the checker.
\ Detail: lfa-detail+ ( c-addr u -- ) appends text for the error about to
\ be recorded (a caller adds it only while no error is recorded yet);
\ text the heap cannot hold is cut, and the print says so.
\ State: one context record, lfa-error, and the slab lfa-detail; the
\ catalogue is a shared, read-only table.

require ../lib/lib.fs
require ../lib/decimal.fs
require ./source.fs

\ The THROW code of an authoring error, in the range ADR 0018 reserves for
\ LeanForth (proposed there as -4129).
-4129 constant lf-author-throw

\ Codes. Each has an outcome (ADR 0008): invalid for a mistake in the
\ text, unsupported for a form the term store cannot hold yet, full for a
\ store or table that ran out of room, exhausted for fuel spent. Codes
\ are stable, in ranges, a new one taking the next free number of its
\ range; each branch of a slice
\ writes only its own range (docs/design/S1_INTERFACE.md §5):
\   1-73     the words (ADR 0017), the runner, the stores, natural text read (FE1a)
\   74-79    elaboration and the hand-over to the kernel (FE1c, FE1e, FE1f; 74-77
\            used, 78-79 kept for S4's auxiliary declarations)
\   80-99    tactic proofs (FE1g; all used: 81-88 the reading of FE1g-2,
\            80 and 89-93 the runner of FE1g-3, 94-99 the tactics of FE1g-4)
\   100-109  Meta errors a user sees: invalid universe level, the stuck
\            signal's and the undo trail's refusals (S1, branch s1-meta)
\   110-124  instances: failed to synthesize, the instance codes, one per
\            unsupported instance rule (S1, branch s1-synth; 110 and 112-116
\            are front/instances.fs's, 111 and 117-121 front/synth.fs's)
\   125-139  elaboration: numerals, applications, binop%/binrel%, default
\            instances, the declaration glue, #check, the front end's fuel,
\            FE1E 2.7's other unsupported rows (S1, branch s1-elab)
\   140-199  elaboration in FE2: one per Lean error and unsupported
\            condition, structures, notation, commands (S5, S6)
\   200-249  tactics after FE1g-4 (FE1g-5 to FE1g-8, FE5's; S2 on;
\            docs/design/S2_INTERFACE.md §8): 200-204 branch s2-unfold
\            (200 a smart-unfolding marker reached a declaration, merge
\            B), 205-224 branch s2-tactics (induction, alternatives,
\            case, rewriting), 225-229 branch s2-steps, 230-249 FE5
\   250-269  decide (S3)
\   270-299  omega and its opt-in flag (S4)
\   300-309  the runner's Forth faults (fix-batch, 2026-11-18): 300 a host
\            stack, the dictionary or the heap ran out (41 is any other)
\   310-     free
1 constant lfa-e-unknown        \ no word, variable, universe or constant has the name
2 constant lfa-e-no-name         \ a name must follow on the same line
3 constant lfa-e-missing         \ a value is missing above the binder or declaration
4 constant lfa-e-outside         \ terms belong inside a declaration
5 constant lfa-e-not-term        \ a universe level where a term is needed
6 constant lfa-e-not-level       \ a term where a universe level is needed
7 constant lfa-e-universe-term   \ a universe parameter where a term is needed
8 constant lfa-e-not-universe    \ a variable where a universe parameter is needed
9 constant lfa-e-not-constant    \ ^ after something that is not a constant
10 constant lfa-e-many-levels    \ more than 8 universe arguments
11 constant lfa-e-arity          \ wrong number of universe arguments
12 constant lfa-e-body           \ a binder's body is not exactly one term
13 constant lfa-e-no-binder      \ fun or forall with no binder of this term open
14 constant lfa-e-nested         \ a declaration inside a declaration
15 constant lfa-e-not-empty      \ values on the stack before a declaration
16 constant lfa-e-universe-late  \ universe after a binder or a term
17 constant lfa-e-define-here    \ := where it is not expected
18 constant lfa-e-statement      \ the statement is not exactly one term
19 constant lfa-e-no-define      \ := is missing
20 constant lfa-e-proof          \ the proof is not exactly one term
21 constant lfa-e-open-binder    \ a binder of the proof is still open
22 constant lfa-e-end-name       \ end names another declaration or namespace
23 constant lfa-e-no-namespace   \ end names no open namespace
24 constant lfa-e-namespace-here \ namespace or open inside a declaration
25 constant lfa-e-namespaces     \ too many namespaces open
26 constant lfa-e-unknown-space  \ open names no known namespace
27 constant lfa-e-ambiguous      \ a short name found in two places
28 constant lfa-e-declared       \ a constant or universe declared twice
29 constant lfa-e-label-twice    \ a label used twice in one declaration
30 constant lfa-e-bad-name       \ not a name: number-like, an empty part, a leading zero
31 constant lfa-e-var-index      \ var# outside the binders
32 constant lfa-e-count          \ a count (a number) is needed
33 constant lfa-e-unfinished     \ the text ends inside a declaration
34 constant lfa-e-not-value      \ a cell that is no live, unused LeanForth value
35 constant lfa-e-not-word       \ a number-like token that is no plain decimal
36 constant lfa-e-interpreter    \ a name word not run by the text interpreter
37 constant lfa-e-note-end       \ a note without its closing " on the line
38 constant lfa-e-unknown-constant \ root: names no constant
39 constant lfa-e-line           \ a line longer than the runner's buffer
40 constant lfa-e-file           \ the file cannot be opened or read
41 constant lfa-e-forth          \ another Forth exception
42 constant lfa-e-comment-end    \ a ( comment without its closing ) on the line
43 constant lfa-e-protected-here \ protected not right before a declaration word
44 constant lfa-e-protected-root \ a protected declaration outside every namespace
45 constant lfa-e-compiling      \ a run started, or a line ended, while Forth compiles
46 constant lfa-e-character      \ a character no line may hold
47 constant lfa-e-search-order   \ the caller's search order is too long to save
48 constant lfa-e-stub-checked   \ import-stub in a checked run
49 constant lfa-e-nothing        \ a checked text that declares nothing
50 constant lfa-e-literal        \ unsupported: natural-number literals
51 constant lfa-e-sketch
  \ unsupported: let, have, projections, strings, by, import
52 constant lfa-e-hole           \ unsupported: holes are for the elaborator
53 constant lfa-e-root-name      \ unsupported: _root_ in a declaration's name
54 constant lfa-e-export         \ unsupported: export and its aliases
55 constant lfa-e-library-short  \ unsupported: a short name of a library constant
56 constant lfa-e-leaf           \ a projection leaf anywhere but before $
57 constant lfa-e-form-here      \ kernel-form inside a declaration
58 constant lfa-e-natural-only   \ a word of natural LeanForth in kernel-form text
59 constant lfa-e-tick           \ ' not followed by a name
60 constant lfa-e-terms-full     \ the term store is full
61 constant lfa-e-levels-full    \ the level store or a level is too large
62 constant lfa-e-names-full     \ the name store is full, or a name too long
63 constant lfa-e-references-full \ the constant-reference store is full
64 constant lfa-e-values-full    \ too many values in one declaration
65 constant lfa-e-binders-full   \ too many binders or lists open
66 constant lfa-e-entries-full   \ too many names, namespaces or declarations
67 constant lfa-e-notes-full     \ too many labels and notes
68 constant lfa-e-syntax-full    \ the syntax store is full
69 constant lfa-e-by-here        \ by not right after :=
70 constant lfa-e-natural-later  \ unsupported: the word's natural form (plan FE2)
71 constant lfa-e-elaborate      \ unsupported: elaborating natural text (plan FE1e-f)
72 constant lfa-e-tactic         \ unsupported: tactics (plan FE1g)
73 constant lfa-e-arity-unknown  \ unsupported: a name's argument count not known
74 constant lfa-e-incomplete     \ a hole is left in the elaborated declaration (FE1f)
75 constant lfa-e-unused-universe \ a universe parameter nothing uses (FE1f)
76 constant lfa-e-malformed      \ the elaborator's terms are malformed (FE1f)
77 constant lfa-e-instantiate    \ unsupported: an instantiation step (FE1c)
78 constant lfa-e-reserved-name  \ a binder named by a syntax word
\ Tactic proofs read (src/front/tactic-syntax.fs, plan FE1g-2) and run
\ (src/front/tactic-run.fs, plan FE1g-3).
80 constant lfa-e-tac-run        \ unsupported: running this tactic (its number: FE1g-N)
81 constant lfa-e-tac-outside    \ a tactic word outside a tactic proof
82 constant lfa-e-tac-open       \ a block still open: by-end missing (a list: 458)
83 constant lfa-e-tac-closer     \ by-end, ] or | with no block of its kind open
84 constant lfa-e-tac-header     \ a | or by-case: header not TAG NAMES.. => on a line
85 constant lfa-e-tac-empty      \ an alternative or case block with no tactic
86 constant lfa-e-tac-values     \ the wrong number of values at a tactic word or end
87 constant lfa-e-tac-arity      \ unsupported: a hypothesis's argument count (FE1g-3)
88 constant lfa-e-tac-full       \ the tactic store is full
89 constant lfa-e-tac-unsolved   \ goals left at a block's end (Lean's unsolved goals)
90 constant lfa-e-tac-no-goals   \ a tactic with no goal (Lean's No goals to be solved)
91 constant lfa-e-tac-fuel       \ exhausted: the tactic run's fuel is spent
92 constant lfa-e-tac-record     \ a tactic record or proof state not as made
93 constant lfa-e-tac-meta       \ unsupported: an inference, reduction or binder
\ The first tactics (src/front/tactics/, plan FE1g-4).
94 constant lfa-e-tac-no-intro   \ intro with no binder or let to introduce
95 constant lfa-e-tac-unassigned \ exact's term leaves a new metavariable unassigned
96 constant lfa-e-tac-mismatch   \ exact's term has another type than the goal
97 constant lfa-e-tac-rfl        \ rfl's two sides are not definitionally equal
98 constant lfa-e-tac-assign     \ exact's term cannot be assigned to the goal
99 constant lfa-e-tac-form       \ unsupported: this case of a tactic (a later step)
\ The Meta layer's errors a user sees (S1, branch s1-meta; 102-109 free).
100 constant lfa-e-universe-level \ getDecLevel: a level that is not greater than 0
101 constant lfa-e-app-builder   \ the tactic library's Lean error (AppBuilder.lean)
\ The instance table and its check of the elaboration data
\ (src/front/instances.fs, plan FE1e3; FE1E_APPLICATIONS.md 4).
110 constant lfa-e-not-class     \ getInstances' goal is no class application
112 constant lfa-e-inst-class    \ an instance record's class is not its type's
113 constant lfa-e-inst-keys     \ an instance record's keys are not its type's
\ 114 (recorded keys wider than the type's) retired: simp batch 2 compares
\ such keys (front/elab-keys.fs).
115 constant lfa-e-inst-root     \ an instance filed under another class's root key
116 constant lfa-e-default-class \ a default instance whose type is not of its class
\ Instance search (src/front/synth.fs, plan FE1e5; 117-121 each a rule not
\ ported yet, with the plan row that ports it).
111 constant lfa-e-synth-args      \ an out-parameter past the class's arguments
117 constant lfa-e-synth-pi        \ unsupported: a goal that is a pi (FE1e5b)
118 constant lfa-e-synth-mvars     \ unsupported: an answer keeping holes (FE1e5b)
119 constant lfa-e-synth-left-out  \ unsupported: a tried instance not exported
120 constant lfa-e-synth-unchecked \ unsupported: a tried instance not verified (S2)
121 constant lfa-e-synth-check     \ unsupported: check of a result with holes (FE1e5b)
\ synthInstance (SynthInstance.lean:1023) found none: Meta's "failed to
\ synthesize", the type and a hint (the tactic library's; plan S3a).
122 constant lfa-e-synth-failed    \ failed to synthesize (Meta's synthInstance)

\ Elaboration (S1, branch s1-elab; src/front/elab-pending.fs, elab-app.fs,
\ elab-term.fs, elab-decl.fs; FE1E_APPLICATIONS.md 2). 125-130 are Lean's
\ errors, 131-137 each a form not ported yet (with the plan row that ports
\ it), 138 the front end's fuel, 139 any other step not ported yet.
125 constant lfa-e-elab-synth     \ failed to synthesize an instance (synthInstanceFailed)
126 constant lfa-e-elab-stuck     \ typeclass instance problem is stuck
127 constant lfa-e-elab-numeral   \ numerals are data: the expected type is a proposition
128 constant lfa-e-elab-numeral-u \ numerals are data: the type may be a proposition
129 constant lfa-e-elab-instance  \ failed to assign a synthesized instance
130 constant lfa-e-elab-type      \ type expected (Lean's ensureType)
131 constant lfa-e-elab-coercion  \ unsupported: a coercion (FE4)
132 constant lfa-e-elab-postpone  \ unsupported: postponing an elaboration (FE2)
133 constant lfa-e-elab-lambda    \ unsupported: an implicit lambda (FE2)
134 constant lfa-e-elab-opt-param \ unsupported: optParam, autoParam, eta arguments (FE2)
135 constant lfa-e-elab-elim      \ unsupported: elaborating as an eliminator (FE5)
136 constant lfa-e-elab-binder    \ unsupported: a binder whose kind cannot be read (S5)
137 constant lfa-e-elab-print     \ unsupported: a #check this form cannot print (FE2)
138 constant lfa-e-elab-fuel      \ exhausted: the front end's fuel (--elab-fuel)
139 constant lfa-e-elab-step      \ unsupported: another elaboration step not ported yet
\ 140 and 141, the first of FE2's command codes (S1_INTERFACE 5), are
\ #check's (review s1-elab M1): Lean has #check only as a command. In a
\ term position Lean's parser reports 140's text; in a tactic block it
\ ends the block at #check instead (unsolved goals, or the proof as far as
\ it goes), then runs #check as a command: 141 says so.
140 constant lfa-e-check-here     \ #check inside a declaration, in a term position
141 constant lfa-e-check-in-by    \ #check inside a tactic block
\ S2's tactics (branch s2-tactics, S2_INTERFACE 8): induction and its
\ alternatives (205-213; 210 and 211 by-case:'s), rewriting
\ (215-220; 214 and 221-224 kept). Each prints Lean's first message, its
\ names on the message's line (lfa-inline) and, for a tactic's failure,
\ the goals after it.
\ A smart-unfolding marker (core/annotations.fs, S2 merge B) that a
\ declaration's type or value reaches at the hand-over (front/handover.fs).
200 constant lfa-e-annotation       \ unsupported: a smart-unfolding marker reached it
205 constant lfa-e-tac-not-inductive \ induction: the target's type is no inductive type
206 constant lfa-e-tac-alt-name     \ an alternative named as no case of the eliminator
207 constant lfa-e-tac-alt-missing  \ an alternative not written
208 constant lfa-e-tac-alt-names    \ more names at an alternative than its fields
209 constant lfa-e-tac-mutual       \ induction on a mutual or nested inductive type
210 constant lfa-e-tac-case-tag     \ by-case: no unsolved goal has the tag
211 constant lfa-e-tac-case-names   \ by-case: more names than hypotheses to rename
212 constant lfa-e-tac-elim-motive  \ the motive's type does not fit the eliminator's
213 constant lfa-e-tac-alt-twice    \ an alternative written twice
215 constant lfa-e-tac-no-pattern   \ rewrite: no occurrence of the pattern
216 constant lfa-e-tac-motive       \ rewrite: the motive is not type correct
217 constant lfa-e-tac-motive-dep   \ rewrite: the target's type depends on the pattern
218 constant lfa-e-tac-not-eq       \ rewrite: the rule proves no equality
219 constant lfa-e-tac-mvar-pattern \ rewrite: the pattern is a metavariable
220 constant lfa-e-tac-occurs       \ rewrite: the rule holds the goal itself
221 constant lfa-e-elab-mismatch    \ ensureHasType: no coercion (Lean's type mismatch)
222 constant lfa-e-elab-app-mismatch \ an argument's: Lean's application type mismatch
300 constant lfa-e-forth-room       \ THROW -3, -5, -8, -59 or -61: a host stack,
                                    \ the dictionary or the heap ran out

\ The catalogue: one message record per code, in order, each followed by
\ its text and aligned; a record with code 0 closes it. Each record says
\ whether the code is Lean's own error (plan row TB2, blocks slice 1;
\ docs/design/TACTIC_BLOCKS.md 5): an error Lean's elaborator raises in
\ the same place, which try and first catch (tactic-msg.fs's
\ lf-tac-lean-error?). Only a code registered with lfa-lean (lfa-lean,
\ in the catalogue, lfa-lean as lfa-code:'s outcome) is; every other
\ code, LeanForth's own refusals, gaps and limits, is not, so a try
\ never swallows them.
begin-structure /lfa-message
  field: lfa-message-code
  field: lfa-message-outcome
  field: lfa-message-lean     \ true: Lean's own error (lfa-lean)
  field: lfa-message-length
  0 +field lfa-message-chars
end-structure
\ The outcome a code is registered with when it is Lean's own error: kept
\ as invalid, with the record's flag set (no outcome of the vocabulary).
outcome-full 2 + constant lfa-lean
: lfa-outcome, ( outcome -- )
  dup lfa-lean = if drop outcome-invalid , true , else , false , then ;
: lfa-chars, ( c-addr u -- ) here swap dup chars allot move align ;
: lfa-message, ( code outcome c-addr u -- ) 2swap swap , lfa-outcome, dup , lfa-chars, ;
: lfa-message-text ( message -- c-addr u )
  dup lfa-message-chars swap lfa-message-length @ ;
: lfa-message-next ( message -- message' ) lfa-message-text chars + aligned ;
\ A text too long for one line of this file goes on with lfa-more, on the
\ next: the message's alignment padding given back, the text appended.
: lfa-unpad ( message -- message ) dup lfa-message-text chars + here - allot ;
: lfa-more, ( message c-addr u -- )
  rot lfa-unpad over swap lfa-message-length +! lfa-chars, ;
: lfa-of, ( code c-addr u outcome -- ) -rot lfa-message, ;
: lfa-invalid, ( code c-addr u -- ) outcome-invalid lfa-of, ;
: lfa-lean, ( code c-addr u -- ) lfa-lean lfa-of, ;
: lfa-unsupported, ( code c-addr u -- ) outcome-unsupported lfa-of, ;
: lfa-full, ( code c-addr u -- ) outcome-full lfa-of, ;
: lfa-exhausted, ( code c-addr u -- ) outcome-exhausted lfa-of, ;
\ An internal fault (review N1 of 2026-11-18): a Forth exception in a run
\ is LeanForth's fault, never the text's, so its "outcome" is no outcome
\ of the vocabulary: ok? is false, outcome-sane makes it invalid, and the
\ command line's outcome>code gives 5 (cli/tally.fs).
outcome-full 1+ constant lfa-internal
: lfa-internal, ( code c-addr u -- ) lfa-internal lfa-of, ;
create lfa-catalogue
  lfa-e-unknown
  s" unknown name: no syntax word, bound variable, universe parameter or constant has it"
  lfa-invalid,
  lfa-e-no-name s" a name must follow on the same line" lfa-invalid,
  lfa-e-missing
  s" missing value: this word would use the stack below its binder or declaration"
  lfa-invalid,
  lfa-e-outside s" terms belong inside a declaration" lfa-invalid,
  lfa-e-not-term s" a term is needed here, not a universe level" lfa-invalid,
  lfa-e-not-level s" a universe level is needed here, not a term" lfa-invalid,
  lfa-e-universe-term
  s" a universe parameter is not a term (write root: NAME for a constant)" lfa-invalid,
  lfa-e-not-universe s" a universe parameter is needed here, not a variable" lfa-invalid,
  lfa-e-not-constant s" universe arguments attach only to a constant" lfa-invalid,
  lfa-e-many-levels s" too many universe arguments (at most 8)" lfa-invalid,
  lfa-e-arity
  s" wrong number of universe arguments for the constant (write each with ^)" lfa-invalid,
  lfa-e-body s" the body of the binder must be exactly one term" lfa-invalid,
  lfa-e-no-binder s" no binder of this term is open here" lfa-invalid,
  lfa-e-nested s" declarations do not nest" lfa-invalid,
  lfa-e-not-empty s" a declaration starts with an empty stack" lfa-invalid,
  lfa-e-universe-late s" universe comes right after the declaration's name" lfa-invalid,
  lfa-e-define-here s" := is not expected here" lfa-invalid,
  lfa-e-statement s" the statement before := must be exactly one term" lfa-invalid,
  lfa-e-no-define s" := is missing" lfa-invalid,
  lfa-e-proof s" the proof after := must be exactly one term" lfa-invalid,
  lfa-e-open-binder s" a binder of the proof is still open" lfa-invalid,
  lfa-e-end-name s" end names another declaration or namespace" lfa-invalid,
  lfa-e-no-namespace s" end names no open namespace" lfa-invalid,
  lfa-e-namespace-here s" namespace and open belong outside declarations" lfa-invalid,
  lfa-e-namespaces s" too many namespaces open" lfa-full,
  lfa-e-unknown-space s" unknown namespace" lfa-invalid,
  lfa-e-ambiguous s" ambiguous name: write the full name" lfa-invalid,
  lfa-e-declared s" already declared" lfa-invalid,
  lfa-e-label-twice s" label used twice in this declaration" lfa-invalid,
  lfa-e-bad-name s" not a name: an empty part, a part like a number, or a leading zero"
  lfa-invalid,
  lfa-e-var-index s" var# index outside the binders" lfa-invalid,
  lfa-e-count s" a count (a number) is needed here" lfa-invalid,
  lfa-e-unfinished s" the text ends inside a declaration or with values left" lfa-invalid,
  lfa-e-not-value s" not a live LeanForth value: each value is used once" lfa-invalid,
  lfa-e-not-word
  s" not a LeanForth word or number: numbers are plain decimals of at most 9 digits"
  lfa-invalid,
  lfa-e-interpreter s" a LeanForth word must be run by the text interpreter" lfa-invalid,
  lfa-e-note-end s\" a note must end with \" on the same line" lfa-invalid,
  lfa-e-unknown-constant s" unknown constant" lfa-lean,
  lfa-e-line s" line too long" lfa-full,
  lfa-e-file s" the file cannot be opened or read" lfa-invalid,
  lfa-e-forth s" a Forth exception, with its THROW code" lfa-internal,
  lfa-e-comment-end s" a ( comment must end with ) on the same line" lfa-invalid,
  lfa-e-protected-here
  s" protected comes right before theorem, def, axiom or import-stub" lfa-invalid,
  lfa-e-protected-root s" protected declarations must be in a namespace" lfa-invalid,
  lfa-e-compiling
  s" LeanForth text runs only while Forth interprets, never while it compiles"
  lfa-invalid,
  lfa-e-character
  s" a character no line may hold (a control or format character, or no UTF-8)"
  lfa-invalid,
  lfa-e-search-order
  s" out of room: the search order holds more wordlists than a run can save" lfa-full,
  lfa-e-stub-checked
  s" import-stub is never checked: name the library with --env and use its constant"
  lfa-invalid,
  lfa-e-nothing s" nothing to check: the text declares no theorem, definition or axiom"
  lfa-invalid,
  lfa-e-literal
  s" not supported yet: natural-number literals need literal nodes (ADR 0017 section 14)"
  lfa-unsupported,
  lfa-e-sketch
  s" not supported yet: designed in ADR 0017 but not built yet"
  lfa-unsupported,
  lfa-e-hole s" not supported yet: holes are filled by the elaborator (plan task 8.3.1)"
  lfa-unsupported,
  lfa-e-root-name s" not supported yet: _root_ in a declaration's name" lfa-unsupported,
  lfa-e-export s" not supported yet: export and the aliases it makes" lfa-unsupported,
  lfa-e-library-short
  s" not supported yet: a library constant by a short name; write the full name"
  lfa-unsupported,
  lfa-e-leaf s" a projection leaf is no term: apply it with $ to the term it projects"
  lfa-invalid,
  lfa-e-form-here s" kernel-form belongs outside declarations" lfa-invalid,
  lfa-e-natural-only
  s" a word of natural LeanForth: the text is in the kernel form (kernel-form)"
  lfa-invalid,
  lfa-e-tick s" ' takes the name right after it on the same line" lfa-invalid,
  lfa-e-terms-full s" out of room: the term store is full" lfa-full,
  lfa-e-levels-full s" out of room: the level store is full or the level too large"
    lfa-full,
  lfa-e-names-full s" out of room: the name store is full or the name too long" lfa-full,
  lfa-e-references-full s" out of room: the constant-reference store is full" lfa-full,
  lfa-e-values-full s" out of room: too many values in one declaration" lfa-full,
  lfa-e-binders-full s" out of room: too many binders or lists open" lfa-full,
  lfa-e-entries-full s" out of room: too many names, namespaces or declarations" lfa-full,
  lfa-e-notes-full s" out of room: too many labels and notes" lfa-full,
  lfa-e-syntax-full s" out of room: the syntax store is full" lfa-full,
  lfa-e-by-here s" by comes right after := and before the proof" lfa-invalid,
  lfa-e-natural-later
  s" not supported yet in natural LeanForth (plan FE2); write kernel-form first"
  lfa-unsupported,
  lfa-e-elaborate
  s" not supported yet: elaborating natural LeanForth (plan FE1e-f)" lfa-unsupported,
  lfa-e-tactic s" not supported yet: tactics (plan FE1g)" lfa-unsupported,
  lfa-e-arity-unknown
  s" not supported yet: how many arguments the name takes is not known before elaboration"
  lfa-unsupported,
  lfa-e-incomplete
  s" elaboration incomplete: a hole (metavariable) is left in the declaration"
  lfa-invalid,
  lfa-e-unused-universe
  s" unused universe parameter: the statement (or a definition's value) must use it"
  lfa-invalid,
  lfa-e-malformed
  s" malformed elaboration: a term that is no node, or a value unfit for the declaration"
  lfa-invalid,
  lfa-e-instantiate
  s" not supported yet: this step of instantiating metavariables (plan FE1c)"
  lfa-unsupported,
  lfa-e-reserved-name s" a reserved word: a syntax word cannot name a binder" lfa-invalid,
  lfa-e-tac-run s" not supported yet: running this tactic" lfa-unsupported,
  lfa-e-tac-outside s" a tactic word belongs in a tactic proof, after := by" lfa-invalid,
  here lfa-e-tac-open
  s" a block is still open: by-end closes by-induction-with, by-case: and the by- blocks"
  lfa-invalid, s" , } closes {" lfa-more,
  here lfa-e-tac-closer
  s" no block of this word's kind is open (| belongs right inside by-induction-with,"
  lfa-invalid, s"  } closes {)" lfa-more,
  lfa-e-tac-header
  s" a header is TAG NAMES... => on one line, after | or by-case:; names are no words"
  lfa-invalid,
  here lfa-e-tac-empty s" this block needs at least one tactic (an alternative, by-case:"
  lfa-invalid, s"  or a by- block)" lfa-more,
  lfa-e-tac-values
  s" wrong number of values: by-exact and by-induction take one, the others none"
  lfa-invalid,
  lfa-e-tac-arity
  s" not supported yet: how many values a hypothesis takes is known when tactics run"
  lfa-unsupported,
  lfa-e-tac-full s" out of room: the tactic store is full" lfa-full,
  lfa-e-tac-unsolved s" unsolved goals" lfa-lean,
  lfa-e-tac-no-goals s" No goals to be solved" lfa-lean,
  lfa-e-tac-fuel
  s" out of fuel: the tactic proof, or a reduction it ran, took more steps than its fuel"
  lfa-exhausted,
  lfa-e-tac-record
  s" malformed tactic record or proof state: steps not nested as read, a bad goal list"
  lfa-invalid,
  lfa-e-tac-meta
  s" not supported yet: a type inference, reduction or let binder the tactic needs (FE1c)"
  lfa-unsupported,
  here lfa-e-tac-no-intro s" Tactic `introN` failed: There are no additional binders"
  lfa-lean, s"  or `let` bindings in the goal to introduce" lfa-more,
  lfa-e-tac-unassigned
  s" don't know how to synthesize: the term leaves a metavariable it made unassigned"
  lfa-lean,
  lfa-e-tac-mismatch s" Type mismatch" lfa-lean,
  lfa-e-tac-rfl s" Tactic `rfl` failed: The left-hand side" lfa-lean,
  lfa-e-tac-assign
  s" Tactic `exact` failed: attempting to close the goal using" lfa-lean,
  lfa-e-tac-form
  s" not supported yet: this case of the tactic (FE1G_TACTICS.md 5 names its step)"
  lfa-unsupported,
  lfa-e-universe-level s" invalid universe level: not greater than 0" lfa-lean,
  here lfa-e-app-builder s" AppBuilder failed: a term the tactic library builds does not "
  lfa-lean, dup s" fit (an equality proof expected, an application type mismatch, no "
  lfa-more, s" instance found)" lfa-more,
  lfa-e-not-class s" type class instance expected" lfa-lean,
  lfa-e-synth-args
  s" type class resolution failed, insufficient number of arguments" lfa-lean,
  lfa-e-inst-class
  s" elaboration data refused: an instance is recorded under a class its type is not of"
  lfa-invalid,
  lfa-e-inst-keys
  s" elaboration data refused: an instance's recorded keys differ from its type's"
  lfa-invalid,
  lfa-e-inst-root
  s" elaboration data refused: an instance is filed under another root key than its class"
  lfa-invalid,
  lfa-e-default-class
  s" elaboration data refused: a default instance's type is not of its recorded class"
  lfa-invalid,
  lfa-e-synth-pi
  s" not supported yet: an instance problem whose type is a function type (plan FE1e5b)"
  lfa-unsupported,
  lfa-e-synth-mvars
  s" not supported yet: an instance answer that keeps the search's metavariables (FE1e5b)"
  lfa-unsupported,
  lfa-e-synth-left-out
  s" not supported yet: the search tries an instance the export left out" lfa-unsupported,
  lfa-e-synth-unchecked
  s" not supported yet: the search tries an instance whose keys could not be checked (S2)"
  lfa-unsupported,
  lfa-e-synth-check
  s" not supported yet: Lean's check of an instance that holds metavariables (FE1e5b)"
  lfa-unsupported,
  lfa-e-synth-failed s" failed to synthesize" lfa-lean,
  lfa-e-elab-synth s" failed to synthesize instance of type class" lfa-lean,
  lfa-e-elab-stuck s" typeclass instance problem is stuck" lfa-lean,
  lfa-e-elab-numeral
  s" numerals are data in Lean, but the expected type is a proposition" lfa-lean,
  here lfa-e-elab-numeral-u
  s" numerals are data in Lean, but the expected type is universe polymorphic and may be "
  lfa-lean, s" a proposition" lfa-more,
  lfa-e-elab-instance s" failed to assign synthesized type class instance" lfa-lean,
  lfa-e-elab-type s" type expected" lfa-lean,
  lfa-e-elab-coercion s" not supported yet: a coercion (plan FE4)" lfa-unsupported,
  lfa-e-elab-postpone s" not supported yet: postponing an elaboration (plan FE2)"
  lfa-unsupported,
  lfa-e-elab-lambda s" not supported yet: an implicit lambda (plan FE2)" lfa-unsupported,
  here lfa-e-elab-opt-param s" not supported yet: an optParam, autoParam or eta argument"
  lfa-unsupported, s"  (plan FE2)" lfa-more,
  lfa-e-elab-elim s" not supported yet: elaborating as an eliminator (plan FE5)"
  lfa-unsupported,
  here lfa-e-elab-binder
  s" not supported yet: a binder whose kind the declaration's type does not give"
  lfa-unsupported, s"  (plan S5)" lfa-more,
  lfa-e-elab-print s" not supported yet: #check of this form (plan FE2)" lfa-unsupported,
  lfa-e-elab-fuel s" out of fuel: the front end's work limit (--elab-fuel N gives more)"
  lfa-exhausted,
  lfa-e-elab-step s" not supported yet: an elaboration step (plans FE2-FE5, S2)"
  lfa-unsupported,
  lfa-e-check-here s" unexpected token '#check'; expected term" lfa-invalid,
  here lfa-e-check-in-by s" #check is a command: Lean would end the tactic block here; "
  lfa-invalid, s" put it after end" lfa-more,
  lfa-e-annotation
  s" not supported yet: a smart-unfolding marker reached the declaration (plan S2)"
  lfa-unsupported,
  lfa-e-tac-not-inductive
  s" Tactic `induction` failed: major premise type is not an inductive type" lfa-lean,
  lfa-e-tac-alt-name s" Invalid alternative name" lfa-lean,
  lfa-e-tac-alt-missing s" Alternative" lfa-lean,
  lfa-e-tac-alt-names s" Too many variable names provided at alternative" lfa-lean,
  lfa-e-tac-mutual s" The `induction` tactic does not support the type" lfa-lean,
  lfa-e-tac-case-tag s" Case tag" lfa-lean,
  lfa-e-tac-case-names s" too many variable names provided" lfa-lean,
  lfa-e-tac-elim-motive s" Type mismatch when assigning motive" lfa-lean,
  lfa-e-tac-alt-twice s" Duplicate alternative name" lfa-lean,
  lfa-e-tac-no-pattern
  s" Tactic `rewrite` failed: Did not find an occurrence of the pattern" lfa-lean,
  lfa-e-tac-motive s" Tactic `rewrite` failed: motive is not type correct:" lfa-lean,
  lfa-e-tac-motive-dep s" Tactic `rewrite` failed: Motive is dependent:" lfa-lean,
  here lfa-e-tac-not-eq s" Invalid rewrite argument: Expected an equality or iff proof "
  lfa-lean, s" or definition name, but" lfa-more,
  here lfa-e-tac-mvar-pattern s" Invalid rewrite argument: The pattern to be substituted "
  lfa-lean, s" is a metavariable" lfa-more,
  lfa-e-tac-occurs s" Occurs check failed: Expression" lfa-lean,
  lfa-e-elab-mismatch s" Type mismatch" lfa-lean,
  lfa-e-elab-app-mismatch s" Application type mismatch" lfa-lean,
  lfa-e-forth-room
  s" out of room: a Forth stack, the dictionary or the heap, with its THROW code"
  lfa-full,
  0 outcome-invalid s" " lfa-message,

\ The catalogue record of a code; an unknown code gives the closing record.
: lfa-last? ( message -- flag ) lfa-message-code @ 0= ;
: lfa-find-in ( code message -- message' )
  begin dup lfa-last? 0= while 2dup lfa-message-code @ <> while
    lfa-message-next repeat then nip ;

\ ---- Codes a tactic file adds (tactic plug-in design 3.5): lfa-code: ( n
\ outcome c-addr u "name" -- ) defines the constant name as n with its
\ message, appended to a chain of records (a link cell, then the message)
\ after the catalogue, in load order; outcome lfa-lean for Lean's own
\ error (above). The load aborts on a code 0 or
\ below, or one registered anywhere already. The chain is set while the
\ modules load and read-only afterwards, as the catalogue is.
create lfa-codes-more 0 ,         \ the chain's first record, or 0
: lfa-link-end ( -- addr ) lfa-codes-more begin dup @ while @ repeat ;
: lfa-chained ( link -- message ) cell+ ;
: lfa-more-hit? ( code link -- flag ) lfa-chained lfa-message-code @ = ;
: lfa-more-find ( code -- message true | false )
  lfa-codes-more @ begin dup while 2dup lfa-more-hit? if nip lfa-chained true exit then
    @ repeat nip ;
: lfa-message-of ( code -- message )
  dup lfa-catalogue lfa-find-in dup lfa-last? 0= if nip exit then
  swap lfa-more-find if nip then ;
: lfa-code-new? ( n -- flag ) dup 0> swap lfa-message-of lfa-last? and ;
: lfa-code: ( n outcome c-addr u "name" -- )
  3 pick lfa-code-new? 0= abort" lfa-code: a code 0 or below, or registered already"
  2>r over constant here 0 , lfa-link-end ! 2r> lfa-message, ;
\ Every code's record, the catalogue's first, then the chain's: xt (
\ message -- ) for each.
: lfa-each-in ( xt message -- )
  begin dup lfa-last? 0= while 2dup 2>r swap execute 2r> lfa-message-next repeat 2drop ;
: lfa-each-chained ( xt -- )
  lfa-codes-more @ begin dup while 2dup 2>r lfa-chained swap execute 2r> @ repeat 2drop ;
: lf-author-each-message ( xt -- ) dup lfa-catalogue lfa-each-in lfa-each-chained ;
: lf-author-message ( code -- c-addr u ) lfa-message-of lfa-message-text ;
: lf-author-outcome ( code -- outcome ) lfa-message-of lfa-message-outcome @ ;
\ Whether code is Lean's own error (lfa-lean; an unknown code is not).
: lf-author-lean? ( code -- flag ) lfa-message-of lfa-message-lean @ ;

\ The error record: the first error of a run.
64 constant lfa-token-keep
begin-structure /lfa-err
  field: lfa-err-code        \ 0 while no error is recorded
  field: lfa-err-at          \ position of the token
  field: lfa-err-see         \ a second position, or -1
  field: lfa-err-number      \ a number the code defines (a Forth THROW code), or 0
  field: lfa-err-length      \ characters of the token kept
  field: lfa-err-cut         \ true when the detail could not be kept whole
  field: lfa-err-inline      \ characters of the detail that end the message's line
  field: lfa-err-final       \ true: no handler may take it back (lfa-final)
  lfa-token-keep +field lfa-err-token
end-structure
/lfa-err context-record: lfa-error
1 chars context-slab: lfa-detail   \ the lines printed after the message

: lfa-error-reset ( -- )
  lfa-error /lfa-err erase -1 lfa-error lfa-err-see ! lfa-detail slab-clear ;
: lf-author-code ( -- code ) lfa-error lfa-err-code @ ;
\ Record an error at position pos with token c-addr u, unless one is
\ recorded already.
: lfa-keep-token ( c-addr u -- )
  lfa-token-keep min dup lfa-error lfa-err-length ! lfa-error lfa-err-token swap move ;
: lfa-record ( c-addr u pos code -- )
  lf-author-code if 2drop 2drop exit then
  lfa-error tuck lfa-err-code ! lfa-err-at ! lfa-keep-token ;
\ The recorded error made final: a handler (a tactic's try, front/
\ tactic-run.fs's loop) never takes it back, as Lean never takes back an
\ error it logged (plan row TB2, blocks slice 1); nothing with none
\ recorded. lf-author-final? tells; the reset clears it.
: lfa-final ( -- ) lf-author-code 0<> lfa-error lfa-err-final ! ;
: lf-author-final? ( -- flag ) lfa-error lfa-err-final @ ;
\ A second position for the message, and a number.
: lfa-see! ( pos -- ) lfa-error lfa-err-see ! ;
: lfa-number! ( n -- ) lfa-error lfa-err-number ! ;
\ Detail text, appended; what the heap refuses is cut (noted, not kept).
: lfa-detail-cut ( -- ) true lfa-error lfa-err-cut ! ;
: lfa-detail+ ( c-addr u -- )
  dup lfa-detail slab-claim ok? if lfa-detail slab-at swap move exit then
  2drop drop lfa-detail-cut ;
\ The detail kept so far ends the message's own line (a message whose
\ Lean text names things in its first line: Invalid alternative name
\ `suc`: Expected `succ`); the rest goes on the lines after it.
: lfa-inline ( -- ) lfa-detail slab-count lfa-error lfa-err-inline ! ;

\ Stop the run with an error at the current token: lfa-fail; with a second
\ position: lfa-fail-see; lfa-must stops unless the flag is true.
: lfa-fail ( code -- ) >r lfa-token lfa-here r> lfa-record lf-author-throw throw ;
\ The same with a token and position of the caller's.
: lfa-fail-at ( c-addr u pos code -- ) lfa-record lf-author-throw throw ;
: lfa-fail-see ( pos code -- ) swap lfa-see! lfa-fail ;
: lfa-must ( flag code -- ) swap if drop else lfa-fail then ;

\ The error as a line of text: error CODE at line:col L:C (token `T`):
\ MESSAGE, then ; see line:col L:C when there is a second position, and
\ the number for a Forth exception.
\ A number in decimal; the name front/tactic-run.fs uses (the front batch
\ moves it to lib/decimal.fs's .decimal).
: lfa-.n ( n -- ) .decimal ;
: lfa-.pos ( pos -- ) ." line:col " lfa-pos> swap .decimal ." :" .decimal ;
: lfa-.token ( -- ) ."  (token `" lfa-error lfa-err-token lfa-error lfa-err-length @ type
  ." `)" ;
: lfa-.see ( -- ) lfa-error lfa-err-see @ dup 0< if drop exit then ." ; see " lfa-.pos ;
\ The number: a Forth exception's THROW code; a tactic's plan step.
: lfa-number@ ( -- n ) lfa-error lfa-err-number @ ;
: lfa-.plan ( -- ) ."  (plan FE1g-" lfa-number@ .decimal ." )" ;
: lfa-.number ( -- )
  lf-author-code case lfa-e-forth of ."  " lfa-number@ .decimal endof
    lfa-e-forth-room of ."  " lfa-number@ .decimal endof
    lfa-e-tac-run of lfa-.plan endof endcase ;
\ The detail on the lines after the message, and a note if it was cut.
: lfa-.cut ( -- ) lfa-error lfa-err-cut @ if cr ." (the rest could not be shown)" then ;
: lfa-inline# ( -- n ) lfa-error lfa-err-inline @ lfa-detail slab-count min ;
: lfa-.inline ( -- ) 0 lfa-detail slab-at lfa-inline# type ;
: lfa-.detail ( -- )
  lfa-inline# lfa-detail slab-since ?dup if cr lfa-inline# lfa-detail slab-at swap type
  then lfa-.cut ;
: lfa-.message ( -- ) lf-author-code lf-author-message type lfa-.inline ;
: lf-author-error. ( -- )
  lf-author-code 0= if ." no error" exit then
  ." error " lf-author-code .decimal ."  at " lfa-error lfa-err-at @ lfa-.pos lfa-.token
  ." : " lfa-.message lfa-.number lfa-.see lfa-.detail ;
