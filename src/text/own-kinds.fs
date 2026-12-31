\ Which nodes of Lean's tree are of a kind that Lean or a library here has made. Lean
\ calls each notation by a name of its own, the kind of its nodes, and the tables that
\ write a tree as words (words.fs) go by the last part of it: `fun` for
\ Lean.Parser.Term.fun. A file can call a notation so too, Mine.fun, and mean something
\ else by it: for such a kind the tables have no row. Untrusted: a wrong answer here
\ leaves a command as Lean text, or writes and accepts one whose words tell of Lean's own
\ form with that name.
\
\   own-kind? ( kind -- flag )   \ a Name, borrowed: a module of Lean's or of one of the
\       libraries below declares it, or it is built into Lean's parser
\
\ Example:  within `asking`,  stx 1 ctor-get own-kind?   \ of ( a ) : true
\
\ State: none; the table is constant after loading. Cost: a look-up in the environment.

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
name-table: libraries
libraries these-names Init Std Lean Mathlib Batteries Aesop Qq ProofWidgets Plausible
: root-text ( name -- c-addr u ) name-root name-last string-text ;
: library-module? ( n -- flag )
  asked-env form-header {: header :}
  header header-modules swap array-get-core 0 ctor-get 0 ctor-get root-text
  libraries name-table-find 0<>  header dec ;
: declared? ( name -- flag )
  counted asked-env counted swap 0 constant-found option-take dup if dec true then ;
\ (A kind without a declaration can be the work of a parser that the file has by hand.)
defer built-in-kind? ( kind -- flag )   \ cli/text.fs: Lean's parser has it from the start
name-table: parsers-names   \ what it calls a list, a group, $x and the ( ) of $(v)
parsers-names these-names null group antiquot antiquotNestedExpr
: parsers-name? ( kind -- flag )
  name-last string-text parsers-names name-table-find 0<> ;
: undeclared-own? ( kind -- flag )
  dup declared? if drop false exit then
  dup parsers-name? if drop true else built-in-kind? then ;
: library-made? ( kind -- flag )
  dup asked-env swap form-module option-take ?dup if nip unbox library-module?
  else undeclared-own? then ;
: nothing-to-ask? ( -- flag ) ak ak-context @ dup if object? then 0= ;
lf-text set-current
: own-kind? ( kind -- flag )   \ (outside `asking` there is no environment to ask)
  nothing-to-ask? if drop true exit then
  dup ends-in-text? if library-made? else drop false then ;
text-close
bridge-close
base !   \ the BASE this file was loaded with
