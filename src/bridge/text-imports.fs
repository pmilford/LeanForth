\ Whether a finished file imports what its text says (ADR 0024 R10, ADR 0026 T2;
\ docs/development/BRIDGE.md, "The imports of the file's text"). Lean writes into the
\ module file the list of imports that the finished Environment names, and whoever
\ imports the file reads those modules. Lean code of the file can make that list, or
\ what the modules hold in memory, another than the one its declarations were checked
\ over. On the trust boundary.
\
\ Lean's import of the file's text is the first of the run and ends before the file's
\ first command (profile.fs's after-import): the header that it makes is held. The
\ finished file has it still when four arrays of the header are the very same objects:
\ the imports, the modules, their data and their regions. An object that is held is
\ never changed in place by Lean code, but by code that writes into memory. Lean keeps
\ two copies of the header, its kernel's and the one its writer takes the module file
\ from; Lean code can change either alone, so both are asked. The rest of the header
\ (the main module's name, which Lean sets after the import) is not.
\
\ Words (lf-bridge):
\   imports-noted ( -- )  before Lean's front end is run
\   text-imports? ( env kenv -- flag )  a final Environment and its kernel's (borrowed)
\       have the imports of the text; false when Lean's import of it failed
\   text-imports-free ( -- )
\
\ Example (cli/elab.fs):
\   imports-noted ... front-end ...   env kenv text-imports? 0= if ... fail then
\
\ State: one context record, ti: the header that is held.

base @ decimal
require ../lib/context.fs
require ./profile.fs
require ./recheck.fs   \ header-imports and the other fields

bridge-open
import: environment-header Lean.Environment.header   ( env -- header )
lf-bridge-private set-current
begin-structure /ti
  field: ti-first           \ the header of Lean's import of the text (held), or 0
end-structure
/ti context-record: ti
: same-reads? ( header1 header2 -- flag )
  {: h g :}
  h g ['] header-imports 2each =  h g ['] header-modules 2each = and
  h g ['] header-datas 2each = and  h g ['] header-regions 2each = and ;
\ (An import that failed gives an error, which Lean reports: no header.)
: first-noted ( r -- )
  dup obj-tag 1 <> if drop exit then
  0 ctor-get counted to-kernel-env
  dup kenv-header ?dup if counted ti ti-first ! then dec ;
: first-reads? ( header|0 -- flag )
  ti ti-first @ 2dup and if same-reads? else 2drop false then ;
: written-reads? ( env -- flag ) environment-header dup first-reads? swap dec ;
lf-bridge set-current
: text-imports-free ( -- ) ti ti-first held-go ;
' text-imports-free context-teardown
: imports-noted ( -- ) ['] first-noted after-import ;
: text-imports? ( env kenv -- flag )
  kenv-header first-reads? swap written-reads? and ;
bridge-close
base !
