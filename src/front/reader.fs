\ The natural reader (ADR 0021 D8; plan task FE1a): the meanings of
\ LeanForth's words in natural form (author/form.fs), which build syntax
\ trees (syntax.fs) for the elaborator (plan FE1e) instead of kernel terms.
\ Nothing here elaborates: what needs elaboration stops the run as not
\ supported yet, at its token. The rules (design docs/design/FRONT_END.md
\ section 4.2):
\ - a name takes as many values from the stack as its type shows explicit
\   binders, and builds the application f a1 .. ak, arguments in Lean's
\   order (x y f is f x y); a library constant's count is its type's
\   telescope (lfn-library-arity, which the command line sets: the importer
\   stage holds the type); a variable's comes from its binder's type as
\   written: one per arrow and per forall over an explicit binder, then 0
\   for a variable, a sort, a relation or a constant at its head
\   (lfn-type-arity). A conclusion headed by a definition (≤ < ≠ ¬) is not
\   unfolded: more arguments are given with $ (owner, 2026-12-12). A count
\   not known stops the run (error 73): a constant of the text itself or
\   one the library cannot describe, a telescope ending in a beta redex,
\   let, projection or metadata, a binder type headed by an operator;
\ - a number is a numeral (Lean's OfNat), at its own position (form.fs);
\ - _ , ?_ and ?: NAME are holes (plan row TB2, batch 3b; syntax.fs's
\   syn-k-hole and syn-k-synthetic), each a value taking none;
\ - << a b >> (or ⟨ a b ⟩) is Lean's anonymous constructor ⟨a, b⟩ (plan
\   row TB2, batch 3c; syntax.fs's syn-k-anon), its items the complete
\   terms between the brackets, one value;
\ - ' NAME is the function NAME, applied to nothing; f a $ applies f to
\   one more argument (an application made by a name gets it as its next
\   argument, as Lean's id g x); @ NAME is Lean's @NAME: the name takes
\   one value per binder of its type, explicit or not (simp batch 8;
\   lfn-library-full for a library constant);
\ - the operator words are Lean's macros of a constant: + - * / % binop%,
\   = ≠ < > ≤ ≥ binrel%, ^ rightact%; ¬ ∧ ∨ ↔ ∣ are the constants Not, And,
\   Or, Iff and Dvd.dvd applied as names; <= >= /\ \/ <-> are Lean's ASCII
\   spellings of ≤ ≥ ∧ ∨ ↔; each word is checked against the printer's
\   notation table while loading (present/notation-table.fs);
\ - binder words take a type as written; forall (∀), fun (λ) and ∃
\   close the innermost one around a term, -> (→) is the arrow
\   (statement slice B, syntax.fs's syn-k-forall, syn-k-fun, syn-k-arrow);
\   := takes the statement; by right
\   after := opens a tactic proof; end NAME of a declaration keeps the
\   proof's node, runs the elaborator (lf-front-elaborate, which
\   front/elab-decl.fs sets; error 71 without it) and hands the result
\   over (handover.fs), and tactic words need the tactic engine (error 72).
\ Values are LeanForth values (author/values.fs) of a kind of their own,
\ each naming a syntax node. Untrusted: a tree is what was written; only
\ the kernel's check of the elaborated term decides anything.
\ Words: lf-front-statement ( -- node ) the statement of the declaration
\ being read, or -1; lf-front-by ( -- pos ) the position of its by, or -1;
\ lf-front-proof ( -- node ) its proof's node from end NAME on, or -1;
\ lfn-library-arity ( name -- arity true | false ), -1 a count not known, and
\ lfn-library-full (the same counting every binder), deferred words the
\ command line sets (cli/check-lf.fs).
\ State: one context record, lfn-decl (the declaration being read), in
\ the checker context (ADR 0009); the syntax store's (syntax.fs); the
\ notation words' table lfn-notations, written only while the modules
\ load (lfn-open refuses it after context-new) and read in place by
\ every context.

require ../lib/lib.fs
require ../lib/name-table.fs
require ../lib/text-run.fs
require ../lib/bytes.fs
require ../core/string-literals.fs
require ../present/notation-table.fs
require ../present/print-job.fs
require ../author/runner.fs
require ./syntax.fs
require ./handover.fs

begin-structure /lfn-decl
  field: lfn-decl-statement     \ the statement's node, or -1 before :=
  field: lfn-decl-by            \ position of by, or -1
  field: lfn-decl-proof         \ the proof's node at end NAME, or -1
  field: lfn-decl-at            \ position of an @ its name has not taken yet, or -1
end-structure
/lfn-decl context-record: lfn-decl
\ A declaration's trees and metavariables (front/mvars.fs) are its own.
: lfn-fresh ( -- )
  syn-reset lf-mctx-reset -1 lfn-decl lfn-decl-statement ! -1 lfn-decl lfn-decl-by !
  -1 lfn-decl lfn-decl-proof ! -1 lfn-decl lfn-decl-at ! ;
' lfn-fresh context-setup
' lfn-fresh is lfa-declaration-fresh
: lf-front-statement ( -- node ) lfn-decl lfn-decl-statement @ ;
: lf-front-by ( -- pos ) lfn-decl lfn-decl-by @ ;
: lf-front-proof ( -- node ) lfn-decl lfn-decl-proof @ ;

\ Nodes; a store the heap cannot grow stops the run (full).
: lfn-new ( kind pos -- node ) syn-new 0= if lfa-e-syntax-full lfa-fail then ;
: lfn-arg-new ( app -- ) syn-arg-new lfa-e-syntax-full lfa-must ;

\ Syntax values.
: lfn-value ( node -- value ) lfa-kind-syntax swap 0 lfa-item-new ;
\ A universe parameter's name taken as an operand is a node of its own
\ (statement slice A): only Sort and Type read it as a level
\ (front/level-syntax.fs); as a term it is Lean's unknown identifier.
: lfn-universe ( item -- node )
  syn-k-universe over lfa-item-at @ lfn-new swap lfa-item-second @ syn-a! ;
: lfn-syntax-item ( item -- node )
  dup lfa-item-kind @ lfa-kind-syntax = lfa-e-universe-term lfa-must lfa-item-first @ ;
: lfn-item ( item -- node )
  dup lfa-item-kind @ lfa-kind-name = if lfn-universe else lfn-syntax-item then ;
: lfn-numeral ( n -- node ) syn-k-num lfa-numeral-at lfn-new swap syn-a! ;
\ A value or a number taken from the stack, as a node.
: lfn>syntax ( cell -- node ) dup 0< if lfa-take lfn-item else lfn-numeral then ;
: lfn-two ( x y -- nx ny ) lfn>syntax >r lfn>syntax r> ;

\ How many explicit arguments a name takes (-1: not known); after @
\ (lfn-w-at), how many binders its type has, explicit or not
\ (lfn-library-full, which the command line sets too).
: lfn-at? ( -- flag ) lfn-decl lfn-decl-at @ 0< 0= ;
\ lfn-no-count, the default of both: no library is known.
: lfn-no-count ( name -- false ) drop false ;
defer lfn-library-arity ( name -- arity true | false )
' lfn-no-count is lfn-library-arity
defer lfn-library-full ( name -- arity true | false )
' lfn-no-count is lfn-library-full
: lfn-library-count ( name -- arity true | false )
  lfn-at? if lfn-library-full else lfn-library-arity then ;
\ A constant of the text itself, or one the library cannot describe, has
\ no count the reader knows (-1).
: lfn-const-arity ( decl -- n )
  dup lfa-library? 0= if drop -1 exit then
  lfa-decl-name lfn-library-count 0= if -1 then ;
\ The head of a type as written: 0 when it shows no more binders, a
\ variable, a sort, a relation (= ≠ < > ≤ ≥: a Prop, statement slice B)
\ or a constant, a definition such as Not too (owner, 2026-12-12: the
\ arguments the type shows, more with $); else -1, a head that needs
\ elaboration (an operator's macro, a hole). (Lean's ≠ and ¬ unfold to an
\ arrow: in Lean a hypothesis h : a ≠ b takes a value, h hab; here it
\ takes none, so h hab fails closed, an arity error 20, or 136 written
\ ' h hab $.)
: lfn-head-arity ( node -- n )
  syn-kind@ case
    syn-k-var of 0 endof  syn-k-sort of 0 endof
    syn-k-binrel of 0 endof  syn-k-const of 0 endof
    -1 swap endcase ;
\ A type as written: one argument per arrow and per forall over an
\ explicit binder (statement slice B), after @ over any binder, then its
\ head's count; -1 when that is unknown.
: lfn-explicit ( pi -- 0|1 ) syn-pi-kind@ lf-binder-default = lfn-at? or 1 and ;
: lfn-binders ( node -- n body )
  0 swap begin dup syn-pi? while dup lfn-explicit rot + swap syn-pi-body repeat ;
\ A type ascribed a type, (T : S), counts as T (statement slice C).
: lfn-app-head ( node -- head ) dup syn-kind@ syn-k-app = if syn-a@ then ;
: lfn-type-arity ( node -- n )
  syn-bare lfn-binders lfn-app-head lfn-head-arity dup 0< if nip else + then ;
: lfn-var-arity ( slot -- n ) lfa-binder lfa-binder-domain @ lfn-type-arity ;

\ A name, run: its node, at the name's position, and how many arguments
\ it takes. A variable's node holds its binder's name, which the
\ elaborator looks up in the local context as Lean does (statement slice
\ B): a binder closed inside a term frees its slot for the next one.
: lfn-ident-node ( item kind -- node )
  over lfa-item-at @ lfn-new swap lfa-item-first @ syn-a! ;
: lfn-var-type! ( node -- node ) dup syn-a@ lfa-binder lfa-binder-domain @ syn-b! ;
: lfn-var ( item -- node n )
  syn-k-var lfn-ident-node lfn-var-type! dup syn-a@ dup lfn-var-arity >r
  lfa-binder lfa-binder-name @ syn-a! r> ;
: lfn-ident ( item -- node n )
  dup lfa-item-kind @ lfa-kind-const =
  if syn-k-const lfn-ident-node dup syn-a@ lfn-const-arity exit then lfn-var ;
\ The application of node to the n values below it: a node and n
\ argument slots, filled from the last, which is on top.
: lfn-app-new ( node -- app ) syn-k-app over syn-at@ lfn-new swap syn-a! ;
: lfn-slots ( app n -- app ) over swap syn-slots lfa-e-syntax-full lfa-must ;
: lfn-take-arg ( v app i -- app ) rot lfn>syntax >r over swap r> syn-arg! ;
: lfn-fill ( v1 .. vn app n -- app ) ?dup if 0 swap 1- do i lfn-take-arg -1 +loop then ;
: lfn-args ( v1 .. vn node n -- app ) >r lfn-app-new r@ lfn-slots r> lfn-fill ;
\ n values must be above the frame (author/scopes.fs).
: lfn-check ( node n -- node n ) 2>r 2r@ nip lfa-args 2r> ;
\ After ' the name takes nothing; a count not known stops (73).
: lfn-apply ( node n -- value )
  lfa-untick if drop lfn-value exit then
  dup 0< 0= lfa-e-arity-unknown lfa-must
  ?dup if lfn-check lfn-args then lfn-value ;
\ After @ (Lean's @f, FE2_TERMS 2.1 rule 5): the name takes one value
\ per binder (lfn-at?), always as an application whose function is @f
\ (syntax.fs's syn-k-explicit, at @'s place), and the @ is taken.
: lfn-at-node ( node -- node' )
  syn-k-explicit lfn-decl lfn-decl-at @ lfn-new swap syn-a! -1 lfn-decl lfn-decl-at ! ;
: lfn-explicit-apply ( node n -- value )
  lfa-untick drop dup 0< 0= lfa-e-arity-unknown lfa-must
  swap lfn-at-node swap lfn-check lfn-args lfn-value ;
: lfn-name-apply ( node n -- value ) lfn-at? if lfn-explicit-apply else lfn-apply then ;
\ A name's value in natural form; a universe parameter alone stays one.
: lfn-universe-only? ( value -- flag )
  lfa-slot dup lfa-item-kind @ lfa-kind-name = swap lfa-item-first @ 0< and ;
: lfn-name ( value -- value' )
  dup lfn-universe-only? if lfa-tick-free exit then lfa-take lfn-ident lfn-name-apply ;
' lfn-name is lfa-name-natural

\ ' NAME: the next token, on this line, must be a name.
: lfn-peek ( -- c-addr u ) >in @ parse-name rot >in ! ;
: lfn-w-tick ( -- )
  lfn-peek dup 0<> lfa-e-no-name lfa-must lfa-number-like? 0= lfa-e-tick lfa-must
  lfa-here lfa-tick! ;
\ @ NAME: the same, and no syntax word, so the name word comes next and
\ takes it (a pending ', which any other word refuses, holds its place);
\ @ ' (Lean's @f with no argument, applied later) is not supported yet.
527 outcome-unsupported s" @ ' (Lean's @f with no argument) is not supported yet"
  lfa-code: lfn-e-at-tick
528 outcome-invalid s" @ takes the name right after it on the same line"
  lfa-code: lfn-e-at-name
: lfn-at-name? ( c-addr u -- flag )
  2dup lf-words lfa-has-word? 0= -rot lfa-number-like? 0= and ;
: lfn-w-at ( -- )
  lfn-peek dup 0<> lfa-e-no-name lfa-must 2dup s" '" compare lfn-e-at-tick lfa-must
  lfn-at-name? lfn-e-at-name lfa-must lfa-here dup lfa-tick! lfn-decl lfn-decl-at ! ;
\ f a $: one more argument; an application made by a name takes it as
\ its next one, keeping its position.
: lfn-copy-args ( old new -- new )
  over syn-b@ 0 ?do dup lfn-arg-new over i syn-arg over i rot syn-arg! loop nip ;
: lfn-extend ( app -- app' ) dup syn-a@ lfn-app-new lfn-copy-args ;
: lfn-function ( node -- app )
  dup syn-kind@ syn-k-app = if lfn-extend else lfn-app-new then ;
: lfn-arg-add ( app arg -- app ) over lfn-arg-new over dup syn-b@ 1- rot syn-arg! ;
: lfn-w-app ( f a -- t ) 2 lfa-args lfn-two >r lfn-function r> lfn-arg-add lfn-value ;


\ Notation words (slice S3a-ops; owner, 2026-11-12 and 2026-11-20,
\ docs/project/OWNER_DECISIONS.md): Lean's notations of a constant
\ (Init/Notation.lean, Init/Core.lean), each building what Lean's macro
\ builds. An operator takes two values and builds the macro (binop%,
\ binrel% or rightact%, syntax.fs) of its constant; a notation name
\ (¬ ∧ ∨ ↔ ∣) is the constant of exactly that full name (Lean's hygienic
\ And✝: never a namespace's or the text's other And) applied as a name
\ is. A word is spelt as its constant's row in the printer's notation
\ table (present/notation-table.fs) in Unicode or in ASCII, so Lean's own
\ ASCII notation (<= >= /\ \/ <->) is a second word of the same constant;
\ where Lean has none (≠ ¬ ∣) the constant's name is the typed form; and
\ one word is LeanForth's own, divides for Dvd.dvd (owner, 2026-11-20:
\ Lean's sign for it and the bar that starts a case look the same), which
\ no row of Lean's spells (lfn-own-name:). One
\ line gives a word its meaning (lfn-operator:, lfn-notation-name:): the
\ row is checked while loading (a missing or other spelling aborts), and
\ the natural meaning finds the word's entry by the token run. The words
\ are LF-WORDS's (author/words.fs, lfa-naturals: reserved for the
\ printer, error 58 in kernel-form text, where ^ is the universe word),
\ the only syntax list a run searches (author/groups.fs): Forth's own
\ - / <= >= are not shadowed outside a run, and \/ /\ are tokens of
\ their own, never the comment word \.
\ The table: per word, the macro's kind (0: a notation name), then the
\ constant's name. It is written only while the modules load, before any
\ context is made (lib/context.fs's context-sealed?): runs and workers
\ read it in place (review ops-symbols B1). Every writer goes through
\ lfn-open.
name-table: lfn-notations
: lfn-open ( -- ) context-sealed? abort" reader.fs: a notation word after context-new" ;
: lfn-entry-kind ( entry -- kind ) name-entry-data @ ;
: lfn-entry-const ( entry -- c-addr u ) name-entry-data cell+ count ;
\ The entry of the word being run: every word that runs these has one.
: lfn-entry ( -- entry ) lfa-token lfn-notations name-table-find ;
: lfn-operands ( lhs rhs node -- node ) swap syn-c! swap syn-b! ;
: lfn-op-node ( entry -- node )
  dup lfn-entry-kind lfa-here lfn-new swap lfn-entry-const lfa-intern syn-a! ;
: lfn-w-operator ( a b -- t )
  2 lfa-args lfn-two lfn-entry lfn-op-node lfn-operands lfn-value ;
: lfn-root-const ( c-addr u -- decl )
  lfa-const-named 0= if lfa-e-unknown-constant lfa-fail then ;
: lfn-const-at ( decl -- node n )
  syn-k-const lfa-here lfn-new swap syn-a! dup syn-a@ lfn-const-arity ;
: lfn-w-named ( v1 .. vn -- t )
  lfn-entry lfn-entry-const lfn-root-const lfn-const-at lfn-apply ;
\ Registering (load-time words). The next word, peeked, is checked
\ before anything is written: its constant's row (present/notation-
\ table.fs) spells it, in Unicode or ASCII, blanks trimmed; it is a
\ syntax word (author/words.fs); it is not in the table yet. Then its
\ entry is laid down and it gets its natural meaning, an operator's or a
\ name's, so a refused registration leaves nothing behind.
: lfn-spells? ( row mode -- flag ) lf-nt-sym text-trim lfn-peek compare 0= ;
: lfn-row-spells? ( row -- flag )
  dup lf-print-unicode lfn-spells? swap lf-print-ascii lfn-spells? or ;
: lfn-spelt ( c-addr u "word" -- c-addr u )
  2dup lf-nt-find dup if lfn-row-spells? then
  0= abort" reader.fs: a notation word its constant's row lacks" ;
: lfn-syntax-word ( "word" -- )
  lfn-peek lf-words lfa-has-word? 0= abort" reader.fs: not a syntax word" ;
: lfn-new-word ( "word" -- c-addr u )
  lfn-peek 2dup lfn-notations name-table-find abort" reader.fs: a notation word twice" ;
: lfn-checked ( c-addr u "word" -- c-addr u w-addr w-u )
  lfn-spelt lfn-syntax-word lfn-new-word ;
: lfn-lay ( c-addr u w-addr w-u kind -- ) >r lfn-notations name-entry r> , counted, ;
: lfn-entry, ( c-addr u kind "word" -- ) lfn-open >r lfn-checked r> lfn-lay ;
: lfn-operator: ( c-addr u kind "word" -- ) lfn-entry, ['] lfn-w-operator lfa-natural! ;
: lfn-notation-name: ( c-addr u "word" -- ) 0 lfn-entry, ['] lfn-w-named lfa-natural! ;
\ A word of LeanForth's own for a constant, one no row of Lean's spells:
\ a syntax word with no natural meaning yet (so no word's meaning is
\ replaced), not in the table yet, applied as the constant's name is.
: lfn-unmeant ( "word" -- )
  lfn-peek lfa-natural-later? 0= abort" reader.fs: a word with a meaning of its own" ;
: lfn-own-name: ( c-addr u "word" -- )
  lfn-open lfn-syntax-word lfn-unmeant lfn-new-word 0 lfn-lay
  ['] lfn-w-named lfa-natural! ;
\ The meanings. Lean: infixl:65 + -, infixl:70 * / %, infix:50 = < >,
\ unicode(" ≤ ", " <= "), unicode(" ≥ ", " >= ") (Init/Notation.lean:
\ 284-288, 375-378), infix:50 ≠ (Init/Core.lean:880); notation ¬ and
\ unicode(" ∧ ", " /\\ "), unicode(" ∨ ", " \\/ ") (Notation.lean:404-406),
\ infix:20 ↔ and <-> (Core.lean:196-197), infix:50 ∣ (Notation.lean:280);
\ ^ is rightact% HPow.hPow (Notation.lean:311; owner, 2026-11-20).
s" HAdd.hAdd" syn-k-binop lfn-operator: +    s" HSub.hSub" syn-k-binop lfn-operator: -
s" HMul.hMul" syn-k-binop lfn-operator: *    s" HDiv.hDiv" syn-k-binop lfn-operator: /
s" HMod.hMod" syn-k-binop lfn-operator: %    s" HPow.hPow" syn-k-rightact lfn-operator: ^
s" Eq" syn-k-binrel lfn-operator: =          s" Ne" syn-k-binrel lfn-operator: ≠
s" LT.lt" syn-k-binrel lfn-operator: <       s" GT.gt" syn-k-binrel lfn-operator: >
s" LE.le" syn-k-binrel lfn-operator: ≤       s" LE.le" syn-k-binrel lfn-operator: <=
s" GE.ge" syn-k-binrel lfn-operator: ≥       s" GE.ge" syn-k-binrel lfn-operator: >=
s" Not" lfn-notation-name: ¬       s" Dvd.dvd" lfn-notation-name: ∣
s" And" lfn-notation-name: ∧       s" And" lfn-notation-name: /\
s" Or" lfn-notation-name: ∨        s" Or" lfn-notation-name: \/
s" Iff" lfn-notation-name: ↔       s" Iff" lfn-notation-name: <->
s" Dvd.dvd" lfn-own-name: divides


\ Holes (plan row TB2, tactic batch 3b): _ is Lean's hole (a metavariable
\ unification fills, or a new goal where the tactic allows one), ?_ its
\ synthetic hole and ?: NAME the named one (Lean's ?NAME, a new goal
\ tagged NAME; ?: _ is ?_). Each is a value of its own node at its word's
\ place and takes none; front/elab-term.fs elaborates it.
: lfn-hole ( kind -- t ) lfa-here lfn-new lfn-value ;
: lfn-w-hole ( -- t ) syn-k-hole lfn-hole ;
: lfn-w-synthetic ( -- t ) syn-k-synthetic lfn-hole ;
\ A name's interned id (tactic-syntax.fs's too).
: lfn-name-id ( c-addr u -- name ) lfa-word-name lfa-intern ;
: lfn-hole-name ( c-addr u -- name|0 )
  2dup lfa-underscore? if 2drop 0 exit then lfn-name-id ;
: lfn-w-named-hole ( -- t )
  syn-k-synthetic lfa-here lfn-new lfa-name-token lfn-hole-name syn-a! lfn-value ;

\ Anonymous constructors (plan row TB2, tactic batch 3c; owner,
\ 2026-11-22, "Lists sit between bracket words"): << opens a list, an
\ author bracket (author/scopes.fs) whose items are complete terms one
\ after another, on as many lines as it needs; >> closes it as one value,
\ a node of kind syn-k-anon at <<'s place with the items, in order, as
\ its arguments (Lean's ⟨a, b⟩; front/elab-term.fs elaborates it). ⟨ and
\ ⟩ are the same two words in Lean's spelling. >> with no << open is 83;
\ a word that is never an item, end NAME or := before >> is 458 at <<.
: lfn-anon-closer ( -- closer ) c" >>" ;
: lfn-w-anon ( -- ) lfn-anon-closer lfa-bracket-open ;
: lfn-anon-node ( v1 .. vn n pos -- node )
  syn-k-anon swap lfn-new over lfn-slots swap lfn-fill ;
: lfn-w-anon-end ( v1 .. vn -- t )
  lfn-anon-closer lfa-e-tac-closer lfa-bracket-close lfn-anon-node lfn-value ;

\ Binders: the type as written.
: lfn-binder ( t kind -- ) ['] lfn>syntax lfa-binder-of ;
: lfn-w-explicit ( t -- ) 1 lfa-args lf-binder-default lfn-binder ;
: lfn-w-implicit ( t -- ) 1 lfa-args lf-binder-implicit lfn-binder ;
: lfn-w-strict ( t -- ) 1 lfa-args lf-binder-strict lfn-binder ;
: lfn-w-instance ( t -- ) 1 lfa-args lf-binder-instance lfn-binder ;

\ Binders inside terms (statement slice B; owner, 2026-12-02: postfix,
\ Lean's own symbols): forall (∀) and fun (λ) close the innermost binder
\ around the one value above it, as the kernel form's words do (author/
\ declarations.fs's lfa-closing), into a node of its kind whose binder
\ node keeps the binder's name, kind, type as written and place; the
\ variable's name and slot are freed. ∃ is Lean's macro
\ (Init/NotationExtra.lean:89-90, expandExplicitBinders): Exists applied
\ to the fun it closes, for an explicit binder only (Lean's ∃ takes no
\ other; else 524 at the binder's word); Lean's ASCII exists is no word
\ here (author/words.fs: it would hide Exists). -> (→) is Lean's arrow
\ of the two values below it, the domain first: a b c -> -> is a → (b → c).
524 outcome-invalid s" ∃ binds an explicit variable only, as Lean's ∃ x : T, p does"
  lfa-code: lfn-e-exists-binder
: lfn-binder-node ( binder -- node )
  syn-k-binder over lfa-binder-at @ lfn-new over lfa-binder-name @ syn-a!
  over lfa-binder-kind @ syn-b! swap lfa-binder-domain @ syn-c! ;
: lfn-around ( body kind -- node )
  lfa-here lfn-new lfa-innermost lfn-binder-node syn-b! swap syn-c! ;
: lfn-close ( v kind -- node ) swap lfn>syntax swap lfn-around lfa-binder-drop ;
: lfn-w-forall ( v -- t ) lfa-closing syn-k-forall lfn-close lfn-value ;
: lfn-w-fun ( v -- t ) lfa-closing syn-k-fun lfn-close lfn-value ;
: lfn-exists-binder ( -- )
  lfa-innermost dup lfa-binder-kind @ lf-binder-default = if drop exit then
  lfa-binder-at @ lfn-e-exists-binder lfa-fail-see ;
: lfn-w-exists ( v -- t )
  lfa-closing lfn-exists-binder syn-k-fun lfn-close lfn-value
  s" Exists" lfn-root-const lfn-const-at lfn-apply ;
: lfn-two-values ( a b -- lhs rhs ) 2 lfa-args lfn-two ;
: lfn-pair ( lhs rhs kind -- t ) lfa-here lfn-new lfn-operands lfn-value ;
: lfn-w-arrow ( a b -- t ) lfn-two-values syn-k-arrow lfn-pair ;

\ Type ascription and string literals (statement slice C; the owner's
\ spellings of 2026-12-02). e T : is Lean's (e : T), of the two values
\ below it, the term first (syntax.fs's syn-k-ascription; Lean's (e :),
\ with no type, has no spelling). s" text" is Lean's string literal
\ "text": the text after s" and one blank up to the next " (Forth's s"),
\ made a literal term at once (syntax.fs's syn-k-str). LeanForth's own
\ rule, not Lean's: the closing " must be on the same line (Lean's string
\ may go on over several lines; not supported yet, 525). A backslash,
\ which starts an escape in Lean's literal, is not supported yet (526),
\ so the text is always the literal's own characters.
525 outcome-unsupported
  s" a string literal that does not end on its line is not supported yet"
  lfa-code: lfn-e-string-end
526 outcome-unsupported s" a backslash escape in a string literal is not supported yet"
  lfa-code: lfn-e-string-escape
: lfn-w-ascribe ( e T -- t ) lfn-two-values syn-k-ascription lfn-pair ;
: lfn-escape-free ( c-addr u -- c-addr u )
  2dup [char] \ byte-scan nip 0= lfn-e-string-escape lfa-must ;
: lfn-string-text ( "text<">" -- c-addr u )
  [char] " lfn-e-string-end lfa-parse-closed lfn-escape-free ;
: lfn-string-node ( t -- node ) syn-k-str lfa-here lfn-new swap syn-a! ;
: lfn-w-string ( "text<">" -- t )
  lfn-string-text lf-str-new nip ok? lfa-e-terms-full lfa-must lfn-string-node lfn-value ;

\ := takes the statement, as in the kernel form (author/declarations.fs).
: lfn-w-define ( -- )
  lfa-define-check lfn>syntax lfn-decl lfn-decl-statement ! lfa-define-done ;
\ by: right after := (no value and no binder since), once.
: lfn-by-here? ( -- flag )
  lfa-above 0= lfa-inside? and lfa-params 0< 0= and lfa-depth lfa-params = and
  lf-front-by 0< and ;
: lfn-w-by ( -- ) lfn-by-here? lfa-e-by-here lfa-must lfa-here lfn-decl lfn-decl-by ! ;
\ end NAME of a declaration: the proof (or an axiom's statement) is in
\ place and kept as a node; then the elaborator (plan FE1e) and the
\ hand-over to the kernel (front/handover.fs), and the declaration is made.
: lfn-proof-shape ( above -- )
  lfa-proof-ready lf-front-by 0< if 1 = else 0= then lfa-e-proof lfa-must ;
: lfn-shape ( above -- )
  lfa-statement-only? if 1 = lfa-e-statement lfa-must else lfn-proof-shape then ;
: lfn-last ( above -- node ) if lfn>syntax else -1 then ;
: lfn-kept ( -- addr )
  lfa-statement-only? if lfn-decl lfn-decl-statement else lfn-decl lfn-decl-proof then ;
: lfn-keep ( node -- ) lfn-kept ! ;
: lfn-end-declaration ( above c-addr u -- )
  lfa-end-check dup lfn-shape lfn-last lfn-keep
  lf-front-elaborate lf-front-hand-over lfa-declared ;
: lfn-w-end ( -- ) lfa-end-head ['] lfn-end-declaration lfa-end-tail ;

\ The natural meanings (author/groups.fs, lfa-natural!).
' lfn-w-tick lfa-natural! '
' lfn-w-at lfa-natural! @
' lfn-w-app lfa-natural! $
' lfn-w-hole lfa-natural! _
' lfn-w-synthetic lfa-natural! ?_
' lfn-w-named-hole lfa-natural! ?:
' lfn-w-anon lfa-natural! <<
' lfn-w-anon lfa-natural! ⟨
' lfn-w-anon-end lfa-natural! >>
' lfn-w-anon-end lfa-natural! ⟩
' lfn-w-explicit lfa-natural! explicit:
' lfn-w-implicit lfa-natural! implicit:
' lfn-w-strict lfa-natural! strict-implicit:
' lfn-w-instance lfa-natural! instance:
' lfn-w-forall lfa-natural! forall
' lfn-w-forall lfa-natural! ∀
' lfn-w-fun lfa-natural! fun
' lfn-w-fun lfa-natural! λ
' lfn-w-exists lfa-natural! ∃
' lfn-w-arrow lfa-natural! ->
' lfn-w-arrow lfa-natural! →
' lfn-w-ascribe lfa-natural! :
' lfn-w-string lfa-natural! s"
' lfn-w-define lfa-natural! :=
' lfn-w-by lfa-natural! by
' lfn-w-end lfa-natural! end
