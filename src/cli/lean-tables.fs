\ The tables of Lean's Environment that decide what words mean, and whether a command
\ changed one (docs/user/LF_TEXT.md: "Can change what the words after it mean").
\ Untrusted: it decides a line of the report, never what is proved.
\
\ A value of Lean's never changes while someone else holds it: a changed table is another
\ object. So the tables of two Environments are held and compared by address, which finds
\ each change, whatever command or program made it and also a `local` one, at the cost of
\ a few calls. Two tables of one content count as a change.
\
\   tables-of ( env -- tables )   env borrowed: an Array (owned) of the tables as they are
\   table-changed ( tables1 tables2 -- c-addr u true | false )   the first that is another
\       object, by its word in the report: macros, elaborators, syntax, printers (how a
\       goal shows; the report's statements are printed without them), aliases (`export`),
\       defaults (the instances that Lean takes unasked)
\
\ Example:  env1 tables-of env2 tables-of table-changed if type then   \ prints macros
\
\ State: none after loading.

base @ decimal
require ./elab.fs
require ../lib/texts.fs

bridge-open
\ ( default ext env mode name -- state )
import: extension-state Lean.PersistentEnvExtension.getState._redArg
\ A table's constant, its word, and where its extension is: in field 1 of the constant, a
\ scoped extension; in that of field 2, an attribute's; or it is the constant itself.
texts-begin
texts+ Lean.Elab.macroAttribute Lean.Elab.Term.termElabAttribute
texts+ Lean.Elab.Command.commandElabAttribute Lean.Elab.Tactic.tacticElabAttribute
texts+ Lean.PrettyPrinter.Delaborator.delabAttribute
texts+ Lean.PrettyPrinter.Delaborator.appUnexpanderAttribute
texts+ Lean.Parser.parserExtension Lean.aliasExtension Lean.Meta.defaultInstanceExtension
texts-end constant table-constants
texts-begin texts+ macros elaborators elaborators elaborators printers printers syntax
texts+ aliases defaults
texts-end constant table-words
6 constant scoped-table   7 constant #scoped   9 constant #tables
\ Lean.EnvExtension.AsyncMode.local: what this Environment itself holds.
1 constant mode-local
: extension-of ( k -- ext )   \ borrowed
  dup table-constants texts-at elab-constant
  over scoped-table < if 2 ctor-get then  swap #scoped < if 1 ctor-get then ;
\ A scoped extension keeps a stack, one table for each open section, the newest first.
: newest-table ( stack -- table ) dup 0 ctor-get hd 0 ctor-get counted swap dec ;
: table-of ( env k -- table )
  tuck extension-of swap counted {: k ext env :}
  0 box ext env mode-local box 0 box extension-state  k #scoped < if newest-table then ;
: tables-of ( env -- tables )
  mk-empty-array #tables 0 do over i table-of array-push loop nip ;
: table-changed ( tables1 tables2 -- c-addr u true | false )
  {: old new :}  #tables 0 do
    old i array-get-core new i array-get-core <> if
      i table-words texts-at true unloop exit then loop  false ;
bridge-close
base !
