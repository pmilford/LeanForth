\ Whether a finished file imports what its text says (ADR 0024 R10, ADR 0026 T2;
\ docs/development/BRIDGE.md, "The imports of the file's text"). Lean writes into the
\ module file the list of imports that the finished Environment names, and whoever
\ imports the file reads those modules. Lean code of the file can make that list, or
\ what the modules hold in memory, another than the one its declarations were checked
\ over. On the trust boundary.
\
\ Lean's import of the file's text is the first of the run and ends before the file's
\ first command; Lean marks its Environment to be kept for ever (add-decl.fs's file-kenv).
\ The finished file has its header still when four arrays of the header are the very same
\ objects: the imports, the modules, their data and their regions. A marked object is
\ never changed in place by Lean code, but by code that writes into memory. Lean keeps
\ two copies of the header, its kernel's and the one its writer takes the module file
\ from; Lean code can change either alone, so both are asked. The rest of the header
\ (the main module's name, which Lean sets after the import) is not.
\
\ Words (lf-bridge):
\   text-imports? ( env kenv -- flag )  a final Environment and its kernel's (borrowed)
\       have the imports of the text; false when Lean's import of it marked none
\
\ Example (cli/elab.fs):
\   ... front-end ...   env kenv text-imports? 0= if ... fail then
\
\ State: none.

base @ decimal
require ./recheck.fs

bridge-open
import: environment-header Lean.Environment.header   ( env -- header )
lf-bridge-private set-current
: same-reads? ( header1 header2 -- flag )
  {: h g :}
  h g ['] header-imports 2each =  h g ['] header-modules 2each = and
  h g ['] header-datas 2each = and  h g ['] header-regions 2each = and ;
: first-reads? ( header|0 -- flag )
  file-kenv dup if kenv-header then  2dup and if same-reads? else 2drop false then ;
: written-reads? ( env -- flag ) environment-header dup first-reads? swap dec ;
lf-bridge set-current
: text-imports? ( env kenv -- flag )
  kenv-header first-reads? swap written-reads? and ;
bridge-close
base !
