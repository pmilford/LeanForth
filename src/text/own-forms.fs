\ Which nodes of Lean's tree are forms of Lean's own, in which the reader writes signs of
\ its own accord, such as the : and the , of ∃ x : T, p: which words stand for them, no
\ text says. Untrusted: a form that is missing here makes `convert` leave a command as
\ Lean text, and a text refused.
\
\ A notation of a file can have a sign of Lean's too. `s with p` can be a value of one:
\ then ∑ x ∈ s with p, f x is another sum than the words say. Lean gives each notation a
\ name of its own, the kind of its nodes: so piece.fs asks of each such sign whether the
\ node that has it is one of these (`form-told`, `misplaced?`).
\
\   own-form? ( kind -- flag )   \ a Name, borrowed: it is built into Lean's parser, or a
\       module of Lean's or of a library here declares it; and if Lean made its name from
\       a notation (term_+_), it is in the table below. A notation that a file gives the
\       whole name of such a form is none: the file has declared it.
\   takes-on? ( kind -- flag )   \ f x y, and e |>.f x y: whatever values follow are its
\   forms: PREFIX NAME ..        \ a line of the table; - for no prefix
\
\ Example:  within `asking`,  stx 1 ctor-get own-form?   \ of ( a ) : true
\
\ State: none; the table is constant after loading. Cost: two look-ups in the environment
\ for each node, and for one of a notation a scan of the table.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./ask.fs
require ../lib/name-table.fs
require ../rt/array.fs
require ../bridge/add-decl.fs

bridge-open
import: form-module Lean.Environment.getModuleIdxFor? ( env name -- option )
import: form-header Lean.Environment.header ( env -- header )
text-open
lf-text-private set-current
name-table: own-forms
: forms: ( "prefix" "names" -- )
  parse-name begin parse-name dup while own-forms name-entry 2dup counted, repeat
  2drop 2drop ;
forms: - term#[_,] term__[_] term[_] term{_} term{_:_//_} termDepIfThenElse termIfThenElse
forms: - termExists_,_ termΣ'_,_ termΣ_,_ term_×'__1 term_×__1 term∃_,_
forms: AddMonoidAlgebra term__[_]
forms: Lean term∀__,_ term∃__,_
forms: Lean.Parser.Termination terminationBy
forms: Mathlib.Meta term{_|_}_1
forms: Mathlib.Notation term∃!_,_ term∃!__,_
forms: MonoidAlgebra term__[_]
forms: PiNotation termΠ__,_
forms: ProbabilityTheory term__[_]
forms: Qq termQ(__) termQ(__)_1
\ (Not Mathlib's term{_|_}: its { ( a , b ) | a < b } is the set of these pairs for some
\ a < b, not that of the pairs with a < b. Our words say term{_|_}_1.)
\ (R[M] is said by several of the same last name.)
: prefix-is? ( name c-addr u -- flag )
  2dup s" -" lfa-token= if 2drop scalar? else name-is? then ;
: form-is? ( kind entry -- kind flag )
  {: kind entry :}  kind name-last string-text entry name-entry-name lfa-token= if
    kind 0 ctor-get entry name-entry-data count prefix-is? else false then
  kind swap ;
: in-table? ( kind -- flag ) own-forms ['] form-is? name-table-seek nip 0<> ;
: of-notation? ( kind -- flag )   \ Lean makes such a name of the signs
  dup ends-in-text? 0= if drop false exit then
  name-last string-text s" term" string-prefix? ;

\ ---- Where a kind was declared.
name-table: libraries
libraries these-names Init Std Lean Mathlib Batteries Aesop Qq ProofWidgets Plausible
: root-text ( name -- c-addr u ) name-root name-last string-text ;
defer built-in-kind? ( kind -- flag )   \ cli/text.fs: Lean's parser has it from the start
: library-module? ( n -- flag )
  asked-env form-header {: header :}
  header header-modules swap array-get-core 0 ctor-get 0 ctor-get root-text
  libraries name-table-find 0<>  header dec ;
: declared? ( name -- flag )
  counted asked-env counted swap 0 constant-found option-take dup if dec true then ;
: of-library? ( kind -- flag )   \ or of no declaration, and built in
  dup asked-env swap form-module option-take ?dup if
    nip unbox library-module? else
    dup declared? if drop false else built-in-kind? then then ;
lf-text set-current
: own-form? ( kind -- flag )
  dup of-notation? if dup in-table? 0= if drop false exit then then
  ak ak-context @ dup if object? then if of-library? else drop true then ;
\ (a : A) → B a and Mathlib's (a : A) × B a; Lean's plain A → B is no such.
: dependent-text? ( c-addr u -- flag )
  2dup s" depArrow" lfa-token= if 2drop true exit then
  2dup s" __1" text-ends? if s" term_×" string-prefix? else 2drop false then ;
: dependent-form? ( kind -- flag )
  dup ends-in-text? 0= if drop false exit then
  dup name-last string-text dependent-text? if own-form? else drop false then ;
: takes-on? ( kind -- flag )
  dup s" Lean.Parser.Term.app" name-is? swap s" Lean.Parser.Term.pipeProj" name-is? or ;
text-close
bridge-close
base !   \ the BASE this file was loaded with
