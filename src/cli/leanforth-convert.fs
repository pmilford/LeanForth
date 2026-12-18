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
require ../lib/find.fs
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
\ Why f's named arguments are not placed (convert/named.fs): Lean's
\ binder names come only with format 4.5's data (front/name-data.fs; the
\ export's may be another constant's); Lean elaborates an application of
\ an eliminator otherwise (shouldElabAsElim, Elab/App.lean:1322-1328: a
\ recursor, or elab-app.fs's ea-elim-tag: elab_as_elim, casesOn, recOn,
\ brecOn); and Lean's main loop goes on past f's own binders into the
\ ones whnfForall finds in f's result, filling an implicit one
\ (fTypeIsForall, 238-249; processImplicitArg, 882-887), where @ takes
\ f's own only. So f's conclusion must be a sort or an inductive type
\ applied, which no unfolding makes a pi; a definition (Subrelation,
\ LE.le, Not), a bound variable or any other head stops (review of
\ batches 1g-1h, H1).
: cvl-head ( e -- n ) lfc-head dup lfc-tag tag-const = if lfc-tier expr-a@ else drop -1
  then ;
: cvl-elim-tag? ( d k -- d flag ) ea-elim-tag over swap elab-tagged? ;
: cvl-eliminator? ( d -- flag )
  dup ck-stage staged-kind@ kind-recursor = if drop true exit then
  4 ['] cvl-elim-tag? find-index dup if nip then ;
: cvl-inductive? ( n -- flag ) \ tier name n an inductive type
  lfc-decl if ck-stage staged-kind@ kind-type = else false then ;
: cvl-rigid? ( d -- flag ) \ its conclusion a sort or an inductive type applied
  ck-stage staged-type@ lfc-tier expr-pi-end
  dup lfc-tag tag-sort = if drop true else cvl-head cvl-inductive? then ;
: cvl-named-why ( d -- why | 0 )
  dup cvl-eliminator? if drop c" a named argument to an eliminator" exit then
  cvl-rigid? 0= c" a named argument to a function whose result may unfold to binders"
  and ;
:noname ( c-addr u -- why | 0 )
  cvl-names? 0= if 2drop cvn-unnamed exit then
  cvl-decl if cvl-named-why else 0 then ;
is cv-named-why
\ Lean's isNamespace for the opens (syntax/module.fs's parse-each-in):
\ the namespaces the library's constants make (AddDecl.lean:49-66,
\ registerNamePrefixes): each prefix of a constant's user name (a private
\ name's after its _private.M.0, privateToUserName), unless its last
\ part starts with _ or is a number, or the prefix has a number part.
\ Marked once a library in cvl-spaces, a bit per tier name (lib/bits.fs;
\ cli-convert-library
\ empties it). Not seen: a namespace only `namespace` commands make, and
\ one only private constants make that is no name of the library itself
\ (a part of none); an open of it then fails where Lean's does not.
1 cells context-slab: cvl-spaces
: cvl-bits ( -- a-addr ) 0 cvl-spaces slab-at ;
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
: cvl-mark ( n -- ) begin dup while dup cvl-bits bit-on cvl-up repeat drop ;
: cvl-mark-user ( n -- ) \ the prefixes of n's user name
  dup cvl-internal? if drop exit then cvl-up dup cvl-private? if cvl-user then
  dup 0> if dup cvl-all-str? if cvl-mark exit then then drop ;
: cvl-marked ( -- ) \ once a library; the parse stops when the memory runs out
  ck-stage stage-by-name slab-count dup bits>cells cvl-spaces slab-zeroed dup ok?
  if drop 0 ?do i lfc-decl if drop i cvl-mark-user then loop else ps-stop! drop then ;
: cvl-space-name ( c-addr u -- n ) \ the name store full: the parse stops
  ['] cvl-name catch dup cv-throw = if drop 2drop outcome-full ps-stop! -1 exit then
  throw ;
: cvl-space? ( c-addr u -- flag )
  cvl-spaces slab-count 0= if cvl-marked then cvl-space-name
  dup 0 cvl-spaces slab-count cell-bits * within if cvl-bits bit@ else drop false then ;
: cvl-domain ( e -- n ) lfc-tier expr-a@ cvl-head ;
: cvl-explicit? ( e -- flag ) lfc-tag tag-pi = ;
: cvl-next ( e -- e' ) lfc-tier expr-b@ ;
\ Lean's addLValArg (Elab/App.lean:1735-1778): the first binder of any
\ kind whose type matches tier name n (typeMatchesBaseName, below);
\ explicit, its place among the explicit binders; else Lean passes the
\ term by the binder's name, which LeanForth does not write: a stop.
\ typeMatchesBaseName (Elab/App.lean:1712-1725), at reducible and
\ instances transparency: a type matches n when its head is n, else when
\ it does after whnfCore and one unfoldDefinition? step (WHNF.lean:
\ 844-928), a reducible or instance-reducible definition's value
\ (GetUnfoldableConst.lean). Walked on the head alone, building no term:
\ the expression in hand has an environment, the closures of its bound
\ variables, innermost first (a node of cvl-envs: an expression, its
\ environment, the next node; 0 none); the arguments not yet taken wait
\ in cvl-args, the first on top, each with its environment. A bound
\ variable past its environment is a binder of the telescope, an fvar
\ nothing unfolds. The answer: 1 it matches, 0 it does not, -1 Lean may
\ see it otherwise than this walk (whnfCore at a projection, a let, a
\ recursor, a quotient or a matcher; a smart unfolding; a class's field,
\ unfoldProjInst?; a definition with no status in the data; more than
\ cvl-walk-most steps): a binder before the match that answers -1 stops.
begin-structure /cvl-node
  field: cvl-node-e   field: cvl-node-env   field: cvl-node-next
end-structure
/cvl-node context-slab: cvl-envs
2 cells context-slab: cvl-args
begin-structure /cvw
  field: cvw-base   field: cvw-env   field: cvw-answer   \ the answer: 2 while it walks
end-structure
/cvw context-record: cvw
256 constant cvl-walk-most
: cvl-answer ( x r -- x ) cvw cvw-answer ! ;
: cvl-no ( x -- x ) 0 cvl-answer ;
: cvl-unsure ( x -- x ) -1 cvl-answer ;
: cvl-arg+ ( e -- e' ) \ an application: its argument waits, its function next
  dup lfc-tier expr-b@ cvw cvw-env @ cvl-args slab-2push cv-room lfc-tier expr-a@ ;
: cvl-node ( env -- addr ) 1- cvl-envs slab-at ;
: cvl-nth ( i env -- env' ) \ i nodes on; 0 past the list
  swap 0 ?do dup 0= if leave then cvl-node cvl-node-next @ loop ;
: cvl-bvar ( e -- e' ) \ its closure; a binder of the telescope matches nothing
  lfc-tier expr-a@ cvw cvw-env @ cvl-nth ?dup 0= if 0 cvl-no exit then
  cvl-node dup cvl-node-env @ cvw cvw-env ! cvl-node-e @ ;
: cvl-bind ( e env next -- node ) \ a new node over next
  cvl-envs slab-claim-one cv-room tuck cvl-node-next ! tuck cvl-node-env !
  tuck cvl-node-e ! drop cvl-envs slab-count ;
: cvl-lam ( e -- e' ) \ beta: its variable bound to the first argument
  cvl-args slab-count 0= if cvl-no exit then
  cvl-args slab-2pop cvw cvw-env @ cvl-bind cvw cvw-env ! lfc-tier expr-b@ ;
: cvl-kind ( d -- kind ) ck-stage staged-kind@ ;
: cvl-iota? ( d -- flag ) cvl-kind kind-recursor kind-quot one-of2? ;
: cvl-has? ( d xt -- flag ) execute dup if nip then ;
: cvl-opaque? ( d -- flag ) \ whnfCore's matcher, a smart unfolding, no statuses
  dup ['] elab-matcher-of cvl-has? swap ['] elab-sunfold-of cvl-has? or
  ck-stage elab-read-against? 0= or ;
: cvl-reducible? ( d -- flag )
  elab-status elab-reducible elab-instance-reducible one-of2? ;
: cvl-class-field? ( d -- flag )
  elab-projection-of if elab-projection-class? else false then ;
: cvl-def ( d -- e' ) \ its value, closed, when Lean unfolds it
  dup cvl-reducible? if ck-stage staged-value@ 0 cvw cvw-env ! exit then
  cvl-class-field? if 0 cvl-unsure else 0 cvl-no then ;
: cvl-unfold ( d -- e' )
  dup cvl-kind kind-def = 0= if cvl-iota? if 0 cvl-unsure else 0 cvl-no then exit then
  dup cvl-opaque? if cvl-unsure exit then cvl-def ;
: cvl-const ( e -- e' )
  lfc-tier expr-a@ dup cvw cvw-base @ = if 1 cvl-answer exit then
  lfc-decl if cvl-unfold else 0 cvl-no then ;
\ The step of each tag (core/compact-exprs.fs: 1 bvar .. 20 mdata), a
\ table laid down at load and only read: a sort, a Pi (9 .. 12) and a
\ literal (16, 17) have nothing to unfold; whnfCore may see a let (13,
\ 14, 18), a projection (15), an fvar or mdata otherwise than this walk.
align here
  ' cvl-bvar , ' cvl-no , ' cvl-const , ' cvl-arg+ ,
  ' cvl-lam , ' cvl-lam , ' cvl-lam , ' cvl-lam ,
  ' cvl-no , ' cvl-no , ' cvl-no , ' cvl-no ,
  ' cvl-unsure , ' cvl-unsure , ' cvl-unsure , ' cvl-no , ' cvl-no , ' cvl-unsure ,
  ' cvl-unsure , ' cvl-unsure ,
dup here swap - cell / tag-mdata = tag-bvar 1 = and tag-pi 9 = and
tag-nat 16 = and tag-let-body 18 = and 0=
[if] .( leanforth-convert.fs: one step per tag, in order) cr abort [then]
constant cvl-steps
: cvl-step-of ( tag -- xt ) \ another tag than the table's: unsure
  1- dup tag-mdata u< if cells cvl-steps + @ else drop ['] cvl-unsure then ;
: cvl-step ( e -- e' ) dup lfc-tag cvl-step-of execute ;
: cvl-walked ( -- r ) cvw cvw-answer @ dup 2 = if drop -1 then ;
: cvl-matches ( n e -- r ) \ typeMatchesBaseName of the type e for n
  swap cvw cvw-base ! 0 cvw cvw-env ! 2 cvw cvw-answer ! 0 cvl-envs slab-cut
  0 cvl-args slab-cut cvl-walk-most 0 do cvl-step cvw cvw-answer @ 2 < if leave then loop
  drop cvl-walked ;
: cvl-may-unfold ( -- ) \ a binder before the first of the type's that Lean may see as it
  c" dot notation past a binder whose type may unfold to the type's head" cv-stop-here ;
: cvl-count ( k e -- k' e ) dup cvl-explicit? if swap 1+ swap then ;
: cvl-explicits ( e -- k ) \ its explicit binders
  0 swap begin dup lfc-tier expr-pi? while cvl-count cvl-next repeat drop ;
: cvl-binder ( n e -- e' true | false ) \ the first binder whose type matches n
  begin dup lfc-tier expr-pi? while 2dup lfc-tier expr-a@ cvl-matches
    dup 0< if cvl-may-unfold then if nip true exit then cvl-next repeat 2drop false ;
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
