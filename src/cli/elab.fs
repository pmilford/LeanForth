\ bin/leanforth elab [--lean-path DIR]... [--seeds DIR] [-D NAME=VALUE]...
\ [--strict-axioms] [--json] [--times] [--compare FILE.olean] FILE.lean:
\ a Lean file elaborated by Lean 4.35.0's own front
\ end, run as Forth words (src/il, from the seeds), its declarations checked by
\ LeanForth's kernel as Lean's code adds them (bridge/add-decl.fs), each with every
\ imported constant it needs, and the report (docs/user/ELAB.md). The front end is
\ untrusted. A declaration is reported as accepted only when the kernel's own slot of it
\ is accepted in this run; its axioms and the imported constants it rests on are read
\ from the kernel's slots.
\
\ What is reported, after Lean's own messages:
\   - every declaration the kernel accepted that the file's final environment holds, and
\     each `example`; those the elaborator made (names such as foo.match_1) only counted;
\   - every unsafe or partial declaration that passed Lean's relaxed check (ADR 0023):
\     `relaxed`, never accepted, as it proves nothing; Lean's kernel takes it, so the
\     status stays as it is. The helpers the elaborator made (f._unsafe_rec, of a
\     recursive f) are only counted;
\   - every declaration refused, also when Lean's code went on after the refusal;
\   - every constant of the final environment that no accepted slot holds (the end audit:
\     Lean code can put a constant into its map without asking the kernel);
\   - how many imported constants were checked in this run, and how many were not.
\ The exit status is cli/tally.fs's most severe code of these: a refusal's own; an audited
\ constant 2; with --strict-axioms, as `check` has it, an accepted declaration that
\ depends on an axiom outside the allowlist or on sorry 6 (else it is marked NOT PROVED,
\ no more, and Lean's own 0 stands); Lean's error messages 1 when nothing was refused; 5
\ when a check stopped the kernel's session. An attempt that Lean's kernel refuses too (it
\ is wrong), in a file for which Lean reports no error, is only noted: Lean's code went on
\ without it. A refusal of LeanForth's own (not supported, a limit, a false import) always
\ keeps its code, since the run may then no longer be Lean's; so does an example's. So 0
\ is given only when Lean reported no error, every constant of the final environment and
\ every example is accepted (and with --strict-axioms rests on no such axiom) or is unsafe
\ or partial and `relaxed`, and nothing was refused for a reason of LeanForth's own. Each
\ thing that makes the status not 0 has a line that names it.
\ A file with a `module` header is checked twice, as Lean gives it imports without their
\ proofs: while it is elaborated, for Lean's code, and then once more over the imports'
\ real constants (bridge/recheck.fs). All that is reported is read from the second check.
\ A file that ends the process itself (IO.Process.exit) gives 2, never its own status.
\
\ Options: --seeds DIR is the folder of init.seed, std.seed and lean.seed
\ (docs/development/SEED.md; LEANFORTH_SEEDS without it); --lean-path DIR, the folder of
\ the module files an import reads, is the launcher's (scripts/leanforth-run.sh);
\ -D sets an option of Lean's, as `lean` has it; --strict-axioms gives 6 when something is
\ not proved; --times adds where the time went, after all else, and --compare whether the
\ file's constants are those of the module file that Lean made of it (bridge/compare.fs),
\ before the summary: 7 when they are not and nothing else gives a status. Neither has a
\ part in a verdict. --json
\ prints Lean's messages as `lean --json` does and the report as one JSON object a line
\ (schemas/elab-report-0.1.schema.json).
\
\ Entry: elab-run ( -- n ) the command line run; the exit status plus 100.
\ State: one context record, el; the tally's (cli/tally.fs), the refusals of add-decl.fs.

base @ decimal
require ../lib/slab.fs
require ../lib/bytes.fs    \ minus?: an option
require ../lib/find.fs
require ../lib/decimal.fs
require ../lib/json-write.fs
require ../lib/module.fs
require ../core/axiom-allowlist.fs
require ../rt/io.fs
require ../rt/tasks.fs
require ../rt/interp.fs
require ./tally.fs
require ../bridge/add-decl.fs
require ../bridge/recheck.fs
require ../bridge/compare.fs
require ../bridge/times.fs
require ../il/run.fs
require ../il/program.fs

\ ---- The words of `run` this command shares: the seeds loaded and initialised, the stop.
lf-il-private order+
: elab-loader ( -- rn ) new-run ;
: elab-seed ( c-addr u rn -- ) load-one ;
: elab-ready ( rn -- ) ready lean-code-seal ;
: elab-stop ( n -- ) stop ;
: elab-code? ( code -- n true | code false )   \ a status that elab-stop threw
  run-throw-base over - dup 1 8 within if nip true else drop false then ;
: missing-word? ( code -- flag ) rt-missing-throw = ;
: uncompiled? ( code -- flag )   \ the THROW of Lean code that has no words
  dup ir-refused-throw = swap [rt] rt-no-interpreter = or ;
\ The value (borrowed) of a compiled constant, which a word of the bridge's imports is
\ not.
: constant-info? ( info | 0 -- flag ) dup if info-kind @ info-constant = then ;
: elab-constant ( c-addr u -- x )
  info-text dup constant-info? 0= if
    s" the seeds lack a constant" exit-malformed run-fail then constant-value ;
previous

bridge-open
import: read-file IO.FS.readBinFile
import: io-error-text IO.Error.toString
import: input-context Lean.Parser.mkInputContext._redArg
import: header-read Lean.Parser.parseHeader
import: module-syntax? Lean.Elab.HeaderSyntax.isModule
import: option-set _private.Lean.Shell.0.Lean.setConfigOption
import: path-from-env Lean.addSearchPathFromEnv
import: initializers-on Lean.enableInitializersExecution
import: run-frontend Lean.Elab.runFrontend
import: user-name Lean.privateToUserName
import: internal-name? Lean.Name.isInternalDetail
lf-bridge-private set-current
begin-structure /el
  field: el-json            \ true: --json
  field: el-defines         \ the -D options' texts, an Array of Strings, or 0
  2 cells +field el-seeds   \ the seeds' folder
  2 cells +field el-file    \ FILE.lean
  field: el-own             \ --compare: the final environment's own constants, an Array
  2 cells +field el-olean   \ --compare's module file, or nothing
  2 2* cells +field el-checked   \ of each check: imported constants, the file's own
  field: el-final           \ the final Environment, or 0
  field: el-env             \ its kernel environment, or 0
  field: el-module          \ true: the file has a `module` header
  field: el-shown           \ accepted declarations reported
  field: el-made            \ accepted ones the elaborator made, counted only
  field: el-relaxed         \ unsafe and partial ones that passed Lean's relaxed check
  field: el-refused         \ declarations refused
  field: el-noted           \ wrong attempts Lean went on without
  field: el-found           \ accepted and relaxed ones in the final environment
  field: el-audited         \ and by that environment's own map
  field: el-unlisted        \ of one slot: its axioms outside the allowlist
  field: el-elaborating     \ true from Lean's front end to the report's first line
  field: el-listed          \ names printed so far in a list
  field: el-operations      \ operations of the runtime's refused
  field: el-why             \ why the run stopped early, a String, or 0
  field: el-ended           \ true: the summary was given
  /slab +field el-marks     \ per slot: true once reached
  /slab +field el-todo      \ slots reached, their dependencies not yet
end-structure
/el context-record: el
: json? ( -- flag ) el el-json @ ;
\ Lean's messages end and the report begins, once a run: its lines, an error's too, are
\ those after the last such line, whatever the file printed before.
: .begin ( -- )
  el el-elaborating @ json? 0= and if cr ." ---- LeanForth's report ----" cr then
  false el el-elaborating ! ;
\ The run stops early, with the status n, for a reason that the report gives (.stop).
: why! ( s -- ) el el-why held-go el el-why ! ;
: fail ( c-addr u n -- ) >r msg-new why! r> elab-stop ;

\ ---- The command line.
: usage ( -- )
  s" usage: elab [--lean-path DIR] [--seeds DIR] [-D NAME=VALUE]" msg-new
  s"  [--strict-axioms] [--json] [--times] [--compare FILE.olean] FILE.lean" msg+
  string-text exit-malformed fail ;
: value-arg ( -- c-addr u ) next-arg dup 0= if usage then ;
\ The text after -D, in the same argument or the next, as `lean` takes it.
: define-arg ( c-addr u -- )
  2 /string dup 0= if 2drop value-arg then
  el el-defines @ 0= if mk-empty-array el el-defines ! then msg-new el el-defines held+ ;
\ An option without a value, done.
: flag-option ( c-addr u -- true | c-addr u false )
  2dup s" --json" compare 0= if 2drop true el el-json ! true exit then
  2dup s" --strict-axioms" compare 0= if 2drop true cli-strict-axioms! true exit then
  2dup s" --times" compare 0= if 2drop times-on true exit then false ;
: one-option ( c-addr u -- )
  2dup s" -D" string-prefix? if define-arg exit then  flag-option ?exit
  2dup s" --compare" compare 0= if 2drop value-arg el el-olean 2! exit then
  s" --seeds" compare if usage then value-arg el el-seeds 2! ;
: file-arg ( c-addr u -- ) el el-file 2@ nip if usage then el el-file 2! ;
: command-line ( -- )
  begin next-arg dup while 2dup minus? if one-option else file-arg then repeat 2drop
  el el-file 2@ nip 0= if usage then ;
: compare? ( -- flag ) el el-olean 2@ nip 0<> ;
\ Said before the file is elaborated, not minutes after.
: ?olean ( -- )
  compare? 0= if exit then  el el-olean 2@ file-status nip 0= if exit then
  s" --compare: there is no file " msg-new el el-olean 2@ msg+ string-text
  exit-malformed fail ;

\ ---- The seeds.
texts-begin texts+ /init.seed /std.seed /lean.seed
texts-end constant seed-files
: seed-path ( k -- s ) el el-seeds 2@ msg-new swap seed-files texts-at msg+ ;
: seeds-loaded ( -- )
  el el-seeds 2@ nip 0= if
    s" no seeds: give --seeds DIR (docs/development/SEED.md)" exit-malformed fail then
  elab-loader 3 0 do i seed-path string-text 2 pick elab-seed loop elab-ready ;

\ ---- The file, elaborated.
: file-name ( -- s ) el el-file 2@ msg-new ;
: io-failed ( r code -- )
  swap 0 ctor-get counted io-error-text why! elab-stop ;
: io-value ( r code -- x )
  over io-result-is-ok if drop io-result-take-value else io-failed then ;
: file-text ( -- s )
  file-name io-mk-world read-file exit-malformed io-value decode-lossy-utf8 ;
\ Whether the header has the word `module`, by the parser and the text that the front end
\ reads it with: the two cannot differ. (It says what is wrong with a header, and stops.)
: module-header? ( s -- flag ) {: s :}
  s counted file-name 1 s string-text nip box input-context
  io-mk-world header-read exit-fault io-value 0 ctor-get module-syntax? 0<> ;
\ The options `lean` starts with: the command line's (runFrontend adds Lean's defaults).
: defined ( o s -- o' ) counted io-mk-world option-set exit-malformed io-value ;
: options ( -- o )
  s" Lean.Options.empty" elab-constant counted
  el el-defines @ ?dup if ['] defined array-each then ;
\ The main module's name, as Lean.moduleNameOfFileName makes it from the file's path below
\ the current folder: its folders and its name without the ending. _stdin, as `lean` says,
\ for a file elsewhere, and (unlike it) for a path with a part . or .. inside; a symbolic
\ link is not followed (Gforth cannot read one).
: here-path ( -- s )
  {: | folder[ 4096 ] :} folder[ 4096 get-dir msg-new s" /" msg+ ;
: below ( c-addr u folder-addr folder-u -- c-addr' u' )
  {: f n :} 2dup f n string-prefix? if n /string then ;
: below-here ( c-addr u -- c-addr' u' )
  begin 2dup s" ./" string-prefix? while 2 /string repeat  here-path string-text below ;
: next-part ( c-addr u -- rest-addr rest-u part-addr part-u )
  {: a u :} a u [char] / after-char  a u [char] / before-char ;
: no-part? ( c-addr u -- flag )
  {: a u :} u 0=  a u s" ." compare 0= or  a u s" .." compare 0= or ;
: without-ending ( c-addr u -- c-addr u' )
  2dup dotted-parent nip ?dup if nip then ;
: named-part ( c-addr u name -- name' ) {: a u name :} name a u name-dot name dec ;
: path-name ( c-addr u -- name | 0 )
  0 box {: name :}
  begin next-part 2dup no-part? if 2drop 2drop name dec 0 exit then
    2over nip while name named-part to name repeat
  without-ending name named-part nip nip ;
: main-name ( -- name | 0 ) el el-file 2@ below-here path-name ;
: main-module ( -- name ) main-name ?dup 0= if s" _stdin" dotted then ;
: search-path ( -- )
  0 box io-mk-world path-from-env exit-malformed io-value
  s" Lean.searchPathRef" elab-constant swap st-ref-put drop ;
1025 constant trust-level   \ lean's: believer + 1
\ runFrontend: no .olean or .ilean written, no plug-ins, statistics, set-up or snapshots.
: front-end ( s -- r )
  options file-name main-module trust-level 0 box 0 box json? 1 and
  mk-empty-array mk-empty-array 0 0 box 0 box 0 box 0 box io-mk-world run-frontend ;
\ (option-held would not do: nothing else holds the environment.)
: final! ( opt -- )
  dup scalar? if drop exit then
  0 ctor-get counted dup el el-final ! counted to-kernel-env el el-env ! ;
\ A `module` file's private names hold its module's name: _stdin would not be Lean's.
: ?main-name ( -- )
  el el-module @ 0= if exit then  main-name ?dup if dec exit then
  s" run a file with a `module` header from its package's folder, by its path below it"
  exit-malformed fail ;
: elaborated ( -- )
  file-text dup module-header? dup el el-module ! exported-pass ?main-name
  io-mk-world initializers-on drop search-path  true el el-elaborating !
  io-refused-clear  front-end exit-fault io-value finalize-task-manager final! ;
\ How many constants a check had: kept, as the second check closes the first's session.
: library# ( xt -- n )   \ xt ( d -- flag ): the imported constants' slots it is true of
  {: xt :} 0 lf-input-count 0 ?do
    i ks-library? if i xt execute if 1+ then then loop ;
: any-slot ( d -- true ) drop true ;
: checked# ( -- imported own )
  kss-open? 0= if 0 0 exit then
  ['] any-slot library#  0 [: ( n d cinfo -- n' ) 2drop 1+ ;] ks-each ;
: checked! ( check -- ) {: k :} checked# k 2* cells el el-checked + cell-pair! ;
\ A file with a `module` header, checked once more over its imports' real constants
\ (bridge/recheck.fs); only that check's slots are reported.
: twice? ( -- flag )
  el el-module @ el el-final @ 0<> and kss-open? and ks-broken? 0= and ;
: second-check ( -- outcome )
  false exported-pass  times-second
  el el-final @ el el-env @ ['] recheck during-imported  1 checked! ;
: ?rechecked ( -- )
  twice? 0= if exit then  second-check dup ok? if drop exit then
  outcome>code {: code :} recheck-why string-text code fail ;

\ ---- What a declaration rests on: the library slots its slot reaches, blocks whole.
: reached? ( d -- flag ) el el-marks slab-at @ ;
: reach-one ( d -- )
  dup reached? if drop exit then
  true over el el-marks slab-at ! el el-todo slab-push ?room ;
: same-block? ( first d -- flag )
  dup lf-input-count < if lf-env-first-of = else 2drop false then ;
: reach ( d -- )
  lf-env-first-of dup begin 2dup same-block? while dup reach-one 1+ repeat 2drop ;
: marks-new ( -- ) lf-input-count el el-marks cells-zeroed 0 el el-todo cells-zeroed ;
: imported# ( d -- n )
  marks-new reach
  begin el el-todo slab-count while el el-todo slab-pop ['] reach ks-deps repeat
  ['] reached? library# ;

\ ---- The axioms of a slot, each xt ( d -- ) once; an accepted slot's are always
\ readable.
: axioms-each ( d xt -- ) lf-env-axiom-deps ok? 0= if axioms-unread throw then ;
: unlisted+ ( d -- ) lf-env-unlisted? if 1 el el-unlisted +! then ;
: proved? ( d -- flag ) 0 el el-unlisted ! ['] unlisted+ axioms-each el el-unlisted @ 0= ;

\ ---- Names.
\ A name's text: an example's, and a private name without its module.
: spelled ( name -- c-addr u ) s" " msg-new swap msg-name+ string-text ;
\ Lean's own names for helpers (foo.match_1); a private name is the user's.
: made? ( name -- flag )
  dup example? if drop false else counted user-name internal-name? 0<> then ;
: shown ( name -- c-addr u )
  dup example? if drop s" example" else counted user-name spelled then ;
: slot-name ( d -- c-addr u )
  ks-owner dup 0= if axioms-unread throw then info-name shown ;

\ ---- The report: a line for each declaration, as text or as a JSON object.
4 0 json-writer: jw
\ A text of the file's in a text line, escaped as in JSON: no name can start a line.
: .text ( c-addr u -- ) ['] type jw jw-start jw jw-escaped ;
: j-open ( -- ) ['] type jw jw-start jw jw-open-object ;
: j-close ( -- ) jw jw-close-object jw jw-end ok? 0= if exit-fault cli-code! then cr ;
: j-text ( c-addr u key-addr key-u -- ) jw jw-key jw jw-string ;
: j-n ( n key-addr key-u -- ) jw jw-key jw jw-n ;
: j-axiom ( d -- ) slot-name jw jw-string ;
: j-axioms ( d -- )
  s" axioms" jw jw-key jw jw-open-array ['] j-axiom axioms-each jw jw-close-array ;
: j-accepted ( d -- )
  j-open dup slot-name s" declaration" j-text  s" accepted" s" verdict" j-text
  s" proved" jw jw-key dup proved? jw jw-bool
  dup j-axioms imported# s" importedConstants" j-n j-close ;
: j-refused ( reason-addr reason-u verdict-addr verdict-u name-addr name-u -- )
  j-open s" declaration" j-text s" verdict" j-text s" reason" j-text j-close ;
: .axiom ( d -- )
  el el-listed @ if ." , " then 1 el el-listed +! slot-name .text ;
: .unlisted ( d -- ) dup lf-env-unlisted? if .axiom else drop then ;
: .axioms ( d xt -- )
  0 el el-listed ! axioms-each el el-listed @ 0= if ." none" then ;
: t-accepted ( d -- )
  dup slot-name .text
  dup proved? if ." : accepted; axioms: " dup ['] .axiom .axioms
  else ." : accepted; NOT PROVED: depends on " dup ['] .unlisted .axioms then
  ." ; uses " imported# .decimal ."  imported constants, all checked in this run" cr ;
: j-relaxed ( class d -- )
  j-open slot-name s" declaration" j-text  s" relaxed" s" verdict" j-text
  lf-safety-unsafe = if s" unsafe" else s" partial" then s" class" j-text j-close ;
: t-relaxed ( class d -- ) slot-name .text ." : " lf-relaxed-text type cr ;
: t-refused ( reason-addr reason-u verdict-addr verdict-u name-addr name-u -- )
  .text ." : " type ." : " .text cr ;
\ The JSON word or the text word, as the command line asks.
: reported ( i*x json-xt text-xt -- ) json? if drop else nip then execute ;
: .accepted ( d -- ) ['] j-accepted ['] t-accepted reported ;
: .refused ( reason-addr reason-u verdict-addr verdict-u name-addr name-u -- )
  ['] j-refused ['] t-refused reported ;

\ ---- The declarations: those accepted that the final environment holds, and the
\ examples.
: in-final? ( cinfo -- flag ) el el-env @ swap ks-finds? ;
: accepted-one ( d cinfo -- )
  over proved? dup 0= if 1 cli-not-proved +! cli-not-proved-code then
  swap info-name made? and
  if drop 1 el el-made +! else 1 el el-shown +! .accepted then ;
\ One that passed Lean's relaxed check.
: relaxed-one ( d class cinfo -- )
  1 el el-relaxed +!
  info-name made? if 2drop else swap ['] j-relaxed ['] t-relaxed reported then ;
: held-one ( d cinfo -- )
  over lf-env-relaxed ?dup if swap relaxed-one else accepted-one then ;
: final-one ( d cinfo -- )
  dup in-final? dup if 1 el el-found +! then
  over info-name example? or if held-one else 2drop then ;
\ (undecided: a part of Lean that LeanForth does not check yet, no fault of the file's.)
: verdict-text ( code -- c-addr u )
  dup exit-rejected = if drop s" rejected" exit then
  exit-undecided = if s" not supported yet by LeanForth" else s" not checked" then ;
: refused-line ( refusal verdict-addr verdict-u -- ) {: r a u :}
  r refusal-text @ string-text a u r refusal-name @ shown .refused ;
: refused-one ( refusal -- )
  1 el el-refused +!  dup refusal-code @ dup cli-code! verdict-text refused-line ;
\ An attempt that Lean's kernel refuses too, Lean reporting no error (or not known to,
\ when the run stopped early): noted, no more.
: lean-errors? ( -- flag ) el el-env @ el el-why @ or 0= ;
: noted? ( refusal -- flag )
  dup refusal-lean? swap refusal-name @ example? 0= and lean-errors? 0= and ;
: noted-one ( refusal -- )
  1 el el-noted +!  s" wrong as written" refused-line ;
\ Lean's code repeats an add that was refused: said once (but for the examples, which all
\ have one name). One with Lean's check and one without it are two: only the first is
\ Lean's own refusal.
: same-refusal? ( refusal1 refusal2 -- flag ) {: r1 r2 :}
  r1 refusal-code @ r2 refusal-code @ =  r1 refusal-name @ example? 0= and
  r1 refusal-checked @ r2 refusal-checked @ = and
  r1 refusal-name @ r2 refusal-name @ name-eq 0<> and
  r1 refusal-text @ string-text r2 refusal-text @ string-text compare 0= and ;
: repeated? ( k -- flag ) {: k :}
  false k 0 ?do i refusal@ k refusal@ same-refusal? or loop ;
: refused-all ( -- )
  refusals 0 ?do i repeated? 0= if
    i refusal@ dup noted? if noted-one else refused-one then then loop ;
\ An operation that the runtime does not have (rt/io.fs): the code that asked for it got
\ an error Lean does not give, and went on from there.
: operation-text ( -- c-addr u )
  s" LeanForth refused it to the file's code, whose run may differ from Lean's" ;
: j-operation ( c-addr u -- )
  j-open s" operation" j-text  s" not supported yet by LeanForth" s" verdict" j-text
  operation-text s" reason" j-text j-close ;
: t-operation ( c-addr u -- )
  type ." : not supported yet by LeanForth: " operation-text type cr ;
: operation-refused ( c-addr u -- )
  1 el el-operations +!  exit-undecided cli-code!
  ['] j-operation ['] t-operation reported ;
: all-refused ( -- ) refused-all ['] operation-refused io-refused-each ;

\ ---- The end audit: every constant of the final environment that is not an imported one
\ is an object the session inserted. Lean's constants are an SMap: map1 of the imports,
\ map2 (a PersistentHashMap, whose one field is its root) of the file; still in stage 1,
\ all of them are in map1, which nothing here can tell apart: a fault.
: unchecked-one ( cinfo -- )
  1 el el-refused +! exit-undecided cli-code!
  >r s" Lean code put it into the environment without LeanForth's kernel" s" not checked"
  r> info-name shown .refused ;
: audited ( cinfo -- )
  dup ks-inserted? if drop 1 el el-audited +! exit then
  dup recheck-refused? if drop else unchecked-one then ;
\ A node: an array of entries (tag 0), each a key and value (tag 0), a node (tag 1) or
\ empty (a scalar), or the keys and the values of one hash (tag 1).
defer node-each ( xt node -- xt )   \ xt ( cinfo -- )
: entry-each ( xt entry -- xt )
  dup scalar? if drop exit then
  dup obj-tag if 0 ctor-get node-each else 1 ctor-get over execute then ;
:noname ( xt node -- xt )
  dup obj-tag if 1 ctor-get [: ( xt cinfo -- xt ) over execute ;]
  else 0 ctor-get ['] entry-each then array-each ;
is node-each
: map-size ( SMap -- n ) 0 ctor-get 0 ctor-get dup scalar? if unbox else drop 0 then ;
: constants ( -- SMap ) el el-env @ 0 ctor-get ;
: own-each ( xt -- ) constants 1 ctor-get node-each drop ;   \ the file's own constants
: unreadable ( -- )
  s" the file's final environment is not one this command can check" exit-fault fail ;
: audit-all ( -- )
  constants 2 cells ctor-get-uint8 if unreadable then
  ['] audited own-each
  el el-audited @ el el-found @ <> if unreadable then ;

\ ---- --compare: how the file's constants compare with those of Lean's module file.
texts-begin
texts+ equal otherBinders otherProof different onlyHere onlyInLean
texts-end constant cmp-keys
texts-begin
s" equal" text, s" equal but for binders or hints" text,
s" same statement, other proof" text, s" different" text,
s" only here" text, s" only in Lean's" text,
texts-end constant cmp-texts
: j-name ( name -- ) spelled jw jw-string ;
: j-how ( how loose? -- )
  over cmp-keys texts-at jw jw-key  compared  jw jw-open-object
  swap s" constants" j-n  s" first" jw jw-key jw jw-open-array
  ['] j-name array-each  jw jw-close-array jw jw-close-object ;
: j-hows ( loose? key-addr key-u -- ) {: loose? a u :}
  a u jw jw-key jw jw-open-object  #cmp 0 do i loose? j-how loop  jw jw-close-object ;
: j-comparison ( -- ) j-open el el-olean 2@ s" comparedWith" j-text ;
: j-compared ( -- )
  j-comparison  s" same" jw jw-key compared-same? jw jw-bool
  false s" checked" j-hows  true s" unsafeOrPartial" j-hows  j-close ;
: j-uncompared ( c-addr u -- ) j-comparison s" notCompared" j-text j-close ;
: .comparison ( -- ) ." compared with " el el-olean 2@ .text ;
: .cmp-name ( k name -- k' )   \ the first is number 0
  over if ." , " then spelled .text 1+ ;
\ Names, of n (past names-most only the first are kept).
: .names ( n names -- )
  ."  (" 0 over ['] .cmp-name array-each nip  over < if ." , ..." then drop ." )" ;
: .how ( how loose? -- )
  {: how loose? :} how cmp-texts texts-at type ." : "
  how loose? compared over .decimal
  over 0= how cmp-equal = or if 2drop else .names then ;
: .hows ( loose? -- ) {: loose? :}
  #cmp 0 do i if ." ; " then i loose? .how loop cr ;
: loose# ( -- n ) 0 #cmp 0 do i true compared drop + loop ;
: t-compared ( -- )
  .comparison ." : the file's constants are " compared-same? 0= if ." not " then
  ." all Lean's" cr  ."   " false .hows
  loose# if ."   unsafe and partial, apart: " true .hows then ;
: t-uncompared ( c-addr u -- ) ." not " .comparison ." : " .text cr ;
: uncompared ( c-addr u -- ) ['] j-uncompared ['] t-uncompared reported ;
: own-list ( -- cinfos )
  mk-empty-array el el-own !  [: ( cinfo -- ) counted el el-own held+ ;] own-each
  el el-own @ ;
: compared-all ( -- )
  own-list main-module el el-olean 2@ msg-new compare-with 0= if
    exit-malformed cli-code!  compare-why string-text uncompared exit then
  compared-same? 0= if exit-not-leans cli-code! then
  ['] j-compared ['] t-compared reported ;
: ?compared ( -- ) compare? if compared-all then ;
: ?no-comparison ( -- )
  compare? if s" Lean reported errors" uncompared then ;
\ ---- The summary and the status.
: counts ( -- checked all ) ['] any-slot library# constants map-size ;
\ (A constant checked that the file cannot see is none of those it could reach.)
: unreached ( -- n ) counts swap - recheck-hidden# + ;
: j-counts ( -- )
  unreached s" importedNotChecked" j-n  counts drop s" importedChecked" j-n
  el el-module @ if recheck-hidden# s" importedHidden" j-n then ;
: j-totals ( -- )
  el el-shown @ s" accepted" j-n  el el-made @ s" acceptedAuxiliary" j-n
  cli-not-proved @ s" notProved" j-n  el el-relaxed @ s" relaxed" j-n
  el el-refused @ s" refused" j-n  el el-noted @ s" wrongAttempts" j-n ;
: j-report ( -- )
  j-open s" leanforth-elab-report" s" format" j-text s" 0.1" s" version" j-text ;
: j-summary ( flag -- )   \ flag: Lean reported errors
  j-report s" leanErrors" jw jw-key dup jw jw-bool  j-totals 0= if j-counts then
  cli-worst @ s" status" j-n j-close  true el el-ended ! ;
: t-accepted# ( -- )
  ." accepted: " el el-shown @ .decimal ."  declarations"
  cli-not-proved @ ?dup if ." , " .decimal ."  of them NOT PROVED" then ;
: t-made# ( -- )
  el el-made @ ?dup if ."  and " .decimal ."  more the elaborator made for them" then ;
: t-declared ( -- )
  t-accepted# t-made#
  el el-relaxed @ ?dup if ." ; relaxed (they prove nothing): " .decimal then
  ." ; refused: " el el-refused @ .decimal
  el el-noted @ ?dup if ." ; wrong attempts Lean went on without: " .decimal then cr ;
: t-counts ( -- )
  ." imported constants: " counts drop .decimal ."  reached and checked in this run"
  el el-module @ if
    ." , " recheck-hidden# .decimal ."  of them hidden from this file" then
  ." ; the other " unreached .decimal ."  were not reached and not checked" cr ;
: t-summary ( -- ) t-declared t-counts cli-not-proved-noted  true el el-ended ! ;
: j-ended ( -- ) false j-summary ;
: summary ( -- ) ['] j-ended ['] t-summary reported ;
\ Lean reported errors: nothing is accepted.
: t-errors ( -- )
  ." not accepted: Lean reported errors (above); no declaration counts as accepted" cr
  cli-worst @ exit-undecided = if
    ." LeanForth does not support part of this file yet; that can be what caused them" cr
  then  true el el-ended ! ;
: j-errors ( -- ) true j-summary ;
: errors ( -- )
  el el-refused @ el el-operations @ or 0= if exit-rejected cli-code! then
  ?no-comparison  ['] j-errors ['] t-errors reported ;
: ?broken ( -- )
  ks-broken? if
    s" the kernel's session stopped: nothing counts as accepted" exit-fault fail then ;
\ (Without the view no slot can be read: axioms-each then throws, never says accepted.)
: accepted-all ( -- )
  kss-open? if lf-env-view drop then  ['] final-one ks-each audit-all ?compared summary ;
: report ( -- )
  .begin all-refused ?broken  el el-env @ if accepted-all else errors then ;

\ ---- The command.
\ --times: a line for each part, whatever became of the file, after all else.
texts-begin
texts+ seeds imports leanCode importedConstants ownConstants
texts+ importedConstantsAgain ownConstantsAgain rest
texts-end constant times-keys
texts-begin
s" the seeds" text, s" the imports" text, s" Lean's code" text,
s" imported constants checked" text, s" the file's own checked" text,
s" imported constants, second check" text, s" the file's own, second check" text,
s" the rest" text,
texts-end constant times-texts
\ The k-th line's part: the rest last. How many constants it checked, or -1.
: line-part ( k -- part ) 1+ #times-parts mod ;
: part-checked# ( part -- n )
  dup part-imported < if drop -1 else part-imported - cells el el-checked + @ then ;
\ The second check's parts only for a file with one.
: line? ( k -- flag )
  line-part part-own > if el el-module @ else true then ;
: ms ( us -- n ) 500 + 1000 / ;
: j-line ( k -- )
  dup line-part jw jw-open-object
  swap times-keys texts-at s" part" j-text
  dup times-part swap ms s" cpuMs" j-n ms s" wallMs" j-n
  part-checked# dup 0< if drop else s" constants" j-n then  jw jw-close-object ;
: j-times ( -- )
  j-open s" times" jw jw-key jw jw-open-array
  #times-parts 0 do i line? if i j-line then loop  jw jw-close-array j-close ;
: .pair ( cpu wall -- ) swap 0 us>seconds type ."  s, " 0 us>seconds type ."  s" ;
: t-line ( k -- )
  ."   " dup times-texts texts-at type ." : "  line-part dup times-part .pair
  part-checked# dup 0< if drop else ."  (" .decimal ."  constants)" then cr ;
: both+ ( n1 n2 m1 m2 -- n1+m1 n2+m2 ) {: m1 m2 :} m2 + swap m1 + swap ;
: total ( -- cpu wall ) 0 0 #times-parts 0 do i times-part both+ loop ;
: t-times ( -- )
  ." times, processor and wall:" cr
  #times-parts 0 do i line? if i t-line then loop ."   in all: " total .pair cr ;
: ?times ( -- ) times? 0= if exit then  times-lap ['] j-times ['] t-times reported ;

\ A file that ends the process itself: what it did after is Lean's to say.
: ended ( u8 -- ) drop s" the file ended the process itself" exit-undecided fail ;
\ (The constants are counted for --times also when the elaboration stopped.)
: first-check ( -- )
  [: ['] elaborated part-lean during ;] catch  0 checked!  throw ;
\ The file of el elaborated, checked and reported; a status that is not 0 is thrown.
: elab-file ( -- )
  ['] ended io-exit!  first-check
  ?rechecked  0 io-exit!  report  cli-worst @ ?dup if elab-stop then ;
: elab-cli ( -- )
  s" LEANFORTH_SEEDS" getenv el el-seeds 2! cli-start command-line
  ?olean ['] seeds-loaded part-seeds during elab-file ;
\ ---- A run that stops early: why, and the status.
\ A THROW that is no status: a runtime word not written yet, Lean code of the file or of
\ an import that LeanForth cannot compile, a wait that one thread cannot end, an exception
\ of Lean's that nothing caught, or a fault.
: undecided ( s -- n )
  s" not supported yet by LeanForth: " msg-new over string-text msg+ why! dec
  exit-undecided ;
: word-missing ( -- n )
  s" the file runs Lean code that needs the runtime word '" msg-new
  rt-last-missing msg+ s" ', which is not written yet" msg+ undecided ;
: deadlocked? ( code -- flag ) [rt] rt-deadlock = ;
: deadlock ( -- n )
  s" a task waits for what only a task waiting below it can finish (a deadlock" msg-new
  s"  on LeanForth's one thread, where Lean uses several)" msg+ undecided ;
: uncompiled ( -- n )
  s" the file runs Lean code that LeanForth cannot compile" msg-new undecided ;
: uncaught ( code -- n )
  s" uncaught exception: " msg-new swap caught-text string-text msg+
  s" ; nothing of the file is reported" msg+ why! exit-fault ;
: fault ( -- n )
  s" internal fault; nothing of the file is reported" msg-new why! exit-fault ;
: status-of-throw ( code -- n )
  elab-code? if exit then  dup missing-word? if drop word-missing exit then
  dup uncompiled? if drop uncompiled exit then
  dup deadlocked? if drop deadlock exit then
  dup rt-exception = if uncaught else drop fault then ;
\ What the kernel had accepted until then. A file with a `module` header has only its
\ first check then, which gives no verdict. (No slot of a stopped session is read.)
: partial? ( n -- flag )
  exit-undecided = kss-open? and ks-broken? 0= and el el-module @ 0= and ;
: j-stopped ( partial? -- )
  j-report el el-why @ ?dup if string-text else s" the seeds could not be loaded" then
  s" stopped" j-text  j-totals
  if ['] any-slot library# s" importedChecked" j-n then
  cli-worst @ s" status" j-n j-close ;
: t-stopped ( partial? -- )
  0= if exit then
  ." stopped early: this is what was checked until then, not the whole file" cr t-declared
  ." imported constants: " ['] any-slot library# .decimal
  ."  reached and checked in this run" cr ;
: .why ( -- )
  .begin json? if exit then
  el el-why @ ?dup if ." error: " string-text type cr then ;
: stop-uncompared ( -- ) compare? if s" the run stopped early" uncompared then ;
: .stop ( n -- )
  dup cli-code!  .why  dup exit-undecided = if all-refused stop-uncompared then
  partial? dup if lf-env-view drop ['] held-one ks-each then
  ['] j-stopped ['] t-stopped reported ;
\ (A fault in that report is said, and is the status.)
: stopped ( code -- n )
  status-of-throw el el-ended @ if exit then
  ['] .stop catch if drop fault .stop then  cli-worst @ ;
lf-bridge set-current
: elab-run ( -- n ) ['] elab-cli catch ?dup if stopped else 0 then ?times 100 + ;
bridge-close
base !
