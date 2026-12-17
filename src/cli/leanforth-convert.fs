\ The command line's convert (converter slice 1b; docs/user/CONVERT.md):
\ convert --syntax DATA (--env EXPORT | --snapshot SNAP) [--elab-data ELAB]
\ [-o FILE.lf] [--decl NAME] FILE.lean writes each theorem of the Lean file
\ as LeanForth text (convert/forms.fs), to FILE.lf or stdout; the library
\ names the constants and counts their arguments, as the natural reader
\ does (cli/check-lf.fs's lfc-arity and lfc-full). Exit 0 when every
\ theorem converted, 2 when one did not (each is a comment line in the
\ text and a line on stderr), 4 at input it cannot read or a parse error,
\ or when --decl names no theorem, 3 when memory runs out. Sets
\ cli/leanforth.fs's deferred cli-convert-run; loaded by src/load/cli.fs.
\ Untrusted: the text is checked by `leanforth check`, by the kernel.
require ../lib/lib.fs
require ../lib/outcome.fs
require ./leanforth.fs
require ./check-lf.fs
require ./leanforth-parse.fs
require ../convert/command.fs
require ../front/name-data.fs
base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end

\ ---- The library's answers (convert/convert.fs's deferred words): a full
\ name's declaration, its explicit binders, and the head of a binder's
\ type, read from the stage's tier (core/compact-exprs.fs).
\ A name the text spells, interned to be sought (-1: none such, or not a
\ name); a full name store stops the theorem, as the memory running out.
: cvl-unnamed ( c-addr u -- -1 )
  2drop lf-author-code lfa-e-names-full = if c" the memory ran out" cv-stop-here then -1 ;
: cvl-name ( c-addr u -- n )
  lfa-error-reset ['] lfa-intern catch if cvl-unnamed else lfc-name then ;
: cvl-decl ( c-addr u -- d true | false ) cvl-name lfc-decl ;
:noname ( c-addr u -- n true | false ) cvl-decl if lfc-count true else false then ;
is cv-arity
:noname ( c-addr u -- n true | false ) cvl-decl if lfc-all true else false then ;
is cv-arity-all
\ What a full name is for the resolver: a constant's protection is the
\ elaboration data's (format 4.5, front/name-data.fs; unknown in older
\ data, and none without data), and so are the aliases of `export`.
: cvl-names? ( -- flag ) ck-stage elab-read-against? lf-names-data? and ;
: cvl-protection ( d -- kind )
  cvl-names? 0= if drop rn-unknown exit then
  elab-tag-protected elab-tagged? if rn-protected else rn-plain then ;
:noname ( c-addr u -- kind ) cvl-decl if cvl-protection else rn-none then ;
is cv-name-kind
: cvl-alias ( c-addr u d -- ) cvl-protection rn-alias ;
:noname ( c-addr u -- ) cvl-names? if ['] cvl-alias lf-alias-each else 2drop then ;
is cv-aliases
\ Lean's isNamespace for the opens (syntax/module.fs's parse-each-in):
\ the namespaces the library's constants make (AddDecl.lean:49-66,
\ registerNamePrefixes): each prefix of a constant's user name (a private
\ name's after its _private.M.0, privateToUserName), unless its last
\ part starts with _ or is a number, or the prefix has a number part.
\ Marked once a library per tier name in cvl-spaces (cli-convert-library
\ empties it). Not seen: a namespace only `namespace` commands make, and
\ one only private constants make that is no name of the library itself
\ (a part of none); an open of it then fails where Lean's does not.
1 chars context-slab: cvl-spaces
: cvl-str? ( n -- flag ) lfc-tier name-tag@ tag-name-str = ;
: cvl-up ( n -- n' ) lfc-tier name-prefix@ ;
: cvl-root ( n -- n' ) begin dup cvl-up dup while nip repeat drop ;
: cvl-all-str? ( n -- flag )
  begin dup while dup cvl-str? 0= if drop false exit then cvl-up repeat drop true ;
: cvl-private? ( n -- flag ) cvl-root dup cvl-str? if lfc-tier name-text@ s" _private"
  compare 0= else drop false then ;
: cvl-part ( prefix n -- n' ) \ n's last part after prefix, in the tier (-1: not there)
  lfc-tier name-text@ lfc-tier name-seek-str drop ;
: cvl-user ( n -- n' ) \ the parts after its last number part (-1: not in the tier)
  dup cvl-str? 0= if drop 0 exit then dup cvl-up recurse dup 0< if nip exit then
  swap cvl-part ;
: cvl-internal? ( n -- flag ) \ a last part Lean registers no namespace for
  dup cvl-str? 0= if drop true exit then lfc-tier name-text@ 1 min s" _" compare 0= ;
: cvl-mark ( n -- ) begin dup while 1 over cvl-spaces slab-at c! cvl-up repeat drop ;
: cvl-mark-user ( n -- ) \ the prefixes of n's user name
  dup cvl-internal? if drop exit then cvl-up dup cvl-private? if cvl-user then
  dup 0> if dup cvl-all-str? if cvl-mark exit then then drop ;
: cvl-marked ( -- ) \ once a library; the parse stops when the memory runs out
  ck-stage stage-by-name slab-count dup cvl-spaces slab-zeroed dup ok?
  if drop 0 ?do i lfc-decl if drop i cvl-mark-user then loop else ps-stop! drop then ;
: cvl-space-name ( c-addr u -- n ) \ the name store full: the parse stops
  ['] cvl-name catch dup cv-throw = if drop 2drop outcome-full ps-stop! -1 exit then
  throw ;
: cvl-space? ( c-addr u -- flag )
  cvl-spaces slab-count 0= if cvl-marked then cvl-space-name
  dup 0 cvl-spaces slab-count within if cvl-spaces slab-at c@ 0<> else drop false then ;
: cvl-head ( e -- n ) lfc-head dup lfc-tag tag-const = if lfc-tier expr-a@ else drop -1
  then ;
: cvl-domain ( e -- n ) lfc-tier expr-a@ cvl-head ;
: cvl-explicit? ( e -- flag ) lfc-tag tag-pi = ;
: cvl-next ( e -- e' ) lfc-tier expr-b@ ;
\ Lean's addLValArg (Elab/App.lean:1735-1778): the first binder of any
\ kind whose type's head is tier name n (typeMatchesBaseName); explicit,
\ its place among the explicit binders; else Lean passes the term by the
\ binder's name, which LeanForth does not write: a stop. Lean matches a
\ binder type it unfolds to n, at reducible and instances transparency (a
\ reducible or instance-reducible definition, GetUnfoldableConst.lean, or
\ a class's field, WHNF.lean's unfoldProjInst?): a binder before the
\ match headed by such a definition stops, and by any definition when
\ no elaboration data gives the statuses.
: cvl-unfolds-by? ( d -- flag ) \ with the elaboration data read
  dup elab-status elab-reducible elab-instance-reducible one-of2? if drop true exit then
  elab-projection-of if elab-projection-class? else false then ;
: cvl-unfolds? ( n -- flag )
  lfc-decl 0= if false exit then
  dup ck-stage staged-kind@ kind-def = 0= if drop false exit then
  ck-stage elab-read-against? if cvl-unfolds-by? else drop true then ;
: cvl-may-unfold ( -- ) \ a binder before the first of the type's that Lean may see as it
  c" dot notation past a binder whose type may unfold to the type's head" cv-stop-here ;
: cvl-count ( k e -- k' e ) dup cvl-explicit? if swap 1+ swap then ;
: cvl-explicits ( e -- k ) \ its explicit binders
  0 swap begin dup lfc-tier expr-pi? while cvl-count cvl-next repeat drop ;
: cvl-passed ( e -- e' ) \ a binder whose type's head is not the type's
  dup cvl-domain cvl-unfolds? if cvl-may-unfold then cvl-next ;
: cvl-binder ( n e -- e' true | false ) \ the first binder whose type's head is n
  begin dup lfc-tier expr-pi? while 2dup cvl-domain = if nip true exit then cvl-passed
  repeat 2drop false ;
: cvl-by-name ( -- ) \ an implicit binder, which Lean fills as (x := e)
  c" dot notation Lean passes by a binder's name" cv-stop-here ;
: cvl-found ( e0 e -- k true ) \ the explicit binders before e, an explicit one
  dup cvl-explicit? 0= if cvl-by-name then cvl-explicits swap cvl-explicits swap - true ;
: cvl-place ( n e -- k true | false ) tuck cvl-binder if cvl-found else drop false then ;
:noname ( f-addr f-u t-addr t-u -- k true | false )
  cvl-name >r cvl-decl if ck-stage staged-type@ r> swap cvl-place else r> drop false then
    ;
is cv-self
: cvl-default? ( n -- flag ) dup s" optParam" cvl-name = swap s" autoParam" cvl-name = or
  ;
\ An explicit binder from the k-th on whose type is optParam or autoParam.
: cvl-defaults ( k e -- flag )
  begin dup lfc-tier expr-pi? while dup cvl-explicit?
    if over if swap 1- swap else dup cvl-domain cvl-default? if 2drop true exit then then
    then
    cvl-next repeat 2drop false ;
:noname ( c-addr u k -- flag )
  >r cvl-decl if ck-stage staged-type@ r> swap cvl-defaults else r> drop false then ;
is cv-default?
\ The text of tier name n (string parts only), built in convert's names.
: cvl-spell ( n -- c-addr u )
  dup 0= if drop 0 0 exit then
  dup lfc-tier name-tag@ tag-name-str <> if drop c" a name with a number part"
    cv-stop-here then
  dup lfc-tier name-prefix@ recurse cv-keep rot lfc-tier name-text@ cv-join ;
:noname ( c-addr u -- c-addr' u' true | false )
  cvl-decl 0= if false exit then ck-stage staged-type@ lfc-tier expr-pi-end cvl-head
  dup 0< if drop false else cvl-spell true then ;
is cv-result

\ ---- The run: the syntax data, the library, the file, the text.
: cli-convert-snapshot ( -- outcome )
  cli-snapshot? 0= if outcome-ok exit then
  cli-layers cli-state opt-snapshot 2@ cli-asked-fuel ck-snapshot-import ;
: cli-convert-library ( -- outcome )
  0 cvl-spaces slab-cut lfc-fresh cli-library-file lfc-env! cli-elab-file lfc-elab-file!
  cli-convert-snapshot dup ok? if drop cli-checked? lfc-library-ready then ;
: cli-convert-put ( c-addr u -- ) cli-state run-convert-fid @ write-file throw ;
: cli-convert-tell ( c-addr u -- ) stderr write-line throw ;
: cli-convert-sink ( -- outcome ) \ -o FILE, or stdout
  cli-state opt-out 2@ dup 0= if 2drop ['] type cv cv-sink ! outcome-ok exit then
  w/o create-file if drop outcome-full exit then cli-state run-convert-fid !
  ['] cli-convert-put cv cv-sink ! outcome-ok ;
: cli-convert-close ( -- )
  cli-state opt-out @ if cli-state run-convert-fid @ close-file drop then ;
: cvl-said ( c-addr u -- ) ." error: " type cr ;
: cvl-malformed ( c-addr u -- code ) cvl-said exit-malformed ;
: cvl-failed ( outcome c-addr u -- code ) cvl-said outcome>code ;
: cli-no-decl ( -- code ) \ --decl named no theorem
  ." error: no theorem named " cli-state opt-decl 2@ type cr exit-malformed ;
: cli-converted ( outcome -- code ) \ the exit status
  dup ok? 0= if outcome>code exit then drop convert-counts
  cli-state opt-decl @ over 0= and if 2drop drop cli-no-decl exit then
  drop nip if exit-undecided else exit-accepted then ;
\ The text converted with the stores' room raised and given back after
\ the stores are emptied, as check does (check-lf.fs's lfc-rooms, lfc-back):
\ every name a lookup interns stays for the run, past the names' setting.
: cvl-roomy ( c-addr u -- outcome )
  lfc-rooms dup ok? if drop convert-text else nip nip then lfc-empty lfc-rooms-back
  outcome-and ;
: cvl-unwritable ( c-addr u outcome -- code ) \ -o FILE not made: as an input not read
  drop 2drop s" cannot write the text" cvl-malformed ;
: cli-convert-hooks ( -- ) \ the reports, the namespaces, the one declaration
  ['] cli-convert-tell cv cv-tell ! ['] cvl-space? cv cv-spaces !
  cli-state opt-decl 2@ cv cv-decl 2! ;
: cli-convert-text ( c-addr u -- code )
  2dup utf8-valid? 0= if 2drop s" the Lean file is not UTF-8" cvl-malformed exit then
  cli-convert-sink dup ok? 0= if cvl-unwritable exit then
  drop cli-convert-hooks cvl-roomy cli-convert-close cli-converted ;
: cli-convert-file ( -- code )
  0 cli-file text-file-whole dup ok? 0= if nip nip cli-lean-unread exit then
  drop over >r cli-convert-text r> free drop ;
: cli-convert-syntax ( -- code ) \ the library read: the syntax data, then the file
  cli-syntax-file grammar-read
  dup ok? if drop cli-convert-file else cli-syntax-unread then
  grammar-free ;
: cli-convert-ready ( -- code )
  cli-convert-library dup ok? 0= if s" cannot read the library" cvl-failed exit then
  drop cli-convert-syntax ;
: cli-no-library? ( -- flag ) cli-library-file nip 0= cli-snapshot? 0= and ;
:noname ( -- code )
  cli-syntax-file nip 0= if s" convert needs --syntax DATA" cvl-malformed exit then
  cli-no-library?
  if s" convert needs --env EXPORT or --snapshot SNAP" cvl-malformed exit then
  cli-convert-ready ;
is cli-convert-run

base !   \ the BASE this file was loaded with
