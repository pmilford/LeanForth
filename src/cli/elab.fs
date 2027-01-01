\ bin/leanforth elab [--lean-path DIR]... [--seeds DIR | --own-seeds DIR]
\ [-D NAME=VALUE]...
\ [--strict-axioms] [--trust-imports] [--json] [--times] [--compare FILE.olean]
\ [-o FILE.olean] [--package NAME] [-o FILE.lf [--write-over]]
\ [--kept [--jobs N] | --no-kept | --final [--jobs N] [--rested-on LIST]] FILE.lean:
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
\   - every constant that the public part of the file's module, which other `module` files
\     import, would have otherwise than the kernel checked it (ADR 0024 R9): refused, with
\     what rests on it;
\   - a file whose code changed what it imports (ADR 0024 R10): nothing of it counts;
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
\ With --trust-imports (ADR 0026) there is no second check: what the imports hide is
\ believed (bridge/believed.fs). Such a run never gives 0 (6 at best), never says
\ `accepted` without `on trust`, counts what it believed and is never compared.
\ A file that ends the process itself (IO.Process.exit) gives 2, never its own status.
\
\ Options: --seeds DIR is the folder of init.seed, std.seed and lean.seed
\ (docs/development/SEED.md; LEANFORTH_SEEDS without it). Their bytes are compared with
\ the SHA-256s that LeanForth has (il/seed-pins.fs, ADR 0040): with others the run goes
\ on, and its report says so first, never says a bare `accepted`, and has "seeds" in the
\ JSON; --own-seeds DIR says that they are meant. --final takes no others.
\ --lean-path DIR, the folder of the module files an import reads, is the launcher's
\ (scripts/leanforth-run.sh);
\ -D sets an option of Lean's, as `lean` has it; --strict-axioms gives 6 when something is
\ not proved; --times adds where the time went, after all else, and --compare whether the
\ file's constants are those of the module file that Lean made of it (bridge/compare.fs),
\ before the summary: 7 when they are not and nothing else gives a status. Neither has a
\ part in a verdict. -o writes the module file as Lean does (cli/elab-output.fs), once all
\ verdicts are known and only for a status of 0 or 7; --package names the package that
\ Lake would. --json
\ prints Lean's messages as `lean --json` does and the report as one JSON object a line
\ (schemas/elab-report-0.1.schema.json).
\ --all LIST, many files in one run, is cli/elab-all.fs's, by the deferred all-option and
\ elab-all. It runs a file in two halves, in two copies of this process: elab-first-half
\ runs Lean's code and hands over what it declared (bridge/units.fs), elab-second-half
\ checks that and reports; elab-first-goes-on is a first half within a first
\ half. --packed MARK, for a file that elab --all --separate starts,
\ prints the report as JSON after a line that begins with MARK; no user needs it. Nor
\ --closed DIR: that run's folder of outputs, closed to the file's code
\ (folder-closed.fs).
\ --final, the final run of one file, is cli/final-run.fs's, by the deferred elab-final:
\ it too checks the file by those two halves.
\
\ --kept, proofs of the imports kept between runs, is cli/elab-kept.fs's, by elab-kept.
\
\ Entry: elab-run ( -- n ) the command line run; the exit status plus 100.
\ State: one context record, el; the tally's (cli/tally.fs), the refusals of add-decl.fs.

base @ decimal
require ../lib/slab.fs
require ../lib/marks.fs
require ../lib/bytes.fs    \ minus?: an option
require ../lib/bytes-used.fs
require ../lib/dates.fs
require ../lib/find.fs
require ../lib/decimal.fs
require ../lib/json-write.fs
require ../lib/fields.fs
require ../lib/process.fs
require ../lib/module.fs
require ../core/axiom-allowlist.fs
require ../rt/io.fs
require ../rt/tasks.fs
require ../rt/interp.fs
require ./tally.fs
require ./checker-way.fs
require ../bridge/add-decl.fs
require ../bridge/ask.fs
require ../bridge/recheck.fs
require ../bridge/settled.fs
require ../bridge/units.fs
require ../bridge/kept.fs
require ../bridge/units-check.fs
require ../bridge/units-compare.fs
require ../bridge/believed.fs
require ../bridge/text-imports.fs
require ../bridge/compare.fs
require ../bridge/paired.fs
require ../bridge/times.fs
require ../bridge/load-ahead.fs
require ./elab-output.fs
require ./folder-closed.fs
require ../il/run.fs
require ../il/program.fs

\ ---- The words of `run` this command shares: the seeds loaded and initialised, the stop.
lf-il-private order+
: elab-loader ( -- rn ) new-run ;
: elab-seed ( i*x xt c-addr u rn -- j*x ) load-looked ;   \ xt ( i*x digest -- j*x )
: elab-indexed ( xt c-addr u rn -- why | 0 ) load-by-index ;
: elab-ready ( rn -- ) ready lean-code-seal ;
: elab-bodies-made ( rn -- ) rn-ld @ load-all ;   \ compiled now, not when first run
: elab-stop ( n -- ) stop ;
: elab-body-status ( outcome -- n ) body-status ;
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
import: read-bytes IO.FS.readBinFile
import: input-context Lean.Parser.mkInputContext._redArg
import: header-read Lean.Parser.parseHeader
import: module-syntax? Lean.Elab.HeaderSyntax.isModule
import: syntax-imports Lean.Elab.HeaderSyntax.imports
import: messages-error? Lean.MessageLog.hasErrors
import: option-set _private.Lean.Shell.0.Lean.setConfigOption
import: path-from-env Lean.addSearchPathFromEnv
import: initializers-on Lean.enableInitializersExecution
import: run-frontend Lean.Elab.runFrontend
import: user-name Lean.privateToUserName
import: internal-name? Lean.Name.isInternalDetail
import: make-module-data Lean.mkModuleData
lf-bridge-private set-current
begin-structure /el
  field: el-json            \ true: --json
  field: el-defines         \ the -D options' texts, an Array of Strings, or 0
  2 cells +field el-seeds   \ the seeds' folder
  2 cells +field el-file    \ FILE.lean
  2 cells +field el-name    \ its module's dotted name when its path does not say it
  field: el-build           \ true: a file of `build`, judged by another process
  field: el-paths           \ xt ( -- list ): Lean's search path, or 0: LEAN_PATH's
  field: el-closer          \ xt ( -- ): closes names to the file's code, or 0: names-shut
  field: el-usage           \ xt ( -- s ): the command's own usage, or 0
  field: el-warm            \ true: bin/leanforth warm (cli/warm.fs)
  field: el-own             \ --compare: the final environment's own constants, an Array
  2 cells +field el-olean   \ --compare's module file, or nothing
  field: el-convert         \ true: the command is `convert`, which needs -o
  field: el-check           \ true: it is `check FILE.lf`, always a final run
  field: el-over            \ --write-over: -o writes over any file
  2 cells +field el-out     \ -o's file, for the LeanForth text of FILE.lean, or nothing
  field: el-loader          \ the seeds' loader (elab-bodies-made)
  field: el-seeds-whole \ the seeds are not read by their index (seeds-read)
  field: el-own-seeds       \ true: --own-seeds named their folder
  field: el-seeds-are       \ what the comparison with the known ones said (seeds-word)
  field: el-all             \ true: --all, a list of files (cli/elab-all.fs)
  field: el-text            \ the file's text, when it was read before, or 0
  field: el-handed          \ true: the report is on what another process handed over
  2 cells +field el-mark    \ --packed: the line that begins the report
  field: el-plain           \ true: between the marks the report is text (--final)
  field: el-final-run       \ true: --final (cli/final-run.fs)
  2 cells +field el-rested  \ --rested-on's file, or nothing
  field: el-kept            \ true: --kept, asked for or by default (cli/elab-kept.fs)
  field: el-kept-named      \ true: asked for by name
  field: el-no-kept         \ true: --no-kept
  field: el-short           \ the report in a few words, another process's, a String, or 0
  2 2* cells +field el-checked   \ of each check: imported constants, the file's own
  field: el-final           \ the final Environment, or 0
  field: el-env             \ its kernel environment, or 0
  field: el-public          \ the public part of its module file, or 0
  field: el-module          \ true: the file has a `module` header
  field: el-header-wrong    \ true: with an error, which the front end reports
  field: el-header          \ its header, a Syntax, read before any code of the file runs
  field: el-trust           \ true: --trust-imports
  field: el-loaders         \ --loaders N: 1 more than N, or 0
  field: el-threaded        \ true: --no-machine-code
  field: el-shown           \ accepted declarations reported
  field: el-made            \ accepted ones the elaborator made, counted only
  field: el-relaxed         \ unsafe and partial ones that passed Lean's relaxed check
  field: el-refused         \ declarations refused
  field: el-noted           \ wrong attempts Lean went on without
  field: el-audited         \ the file's own constants that the final environment has
  /memo +field el-met       \ those constants, by address
  field: el-elaborating     \ true from Lean's front end to the report's first line
  field: el-begun           \ true once the report has begun
  field: el-told            \ true: Lean ended the file, so its messages were printed
  field: el-unlisted        \ unlisted axioms of one that rests on trust
  field: el-listed          \ names printed so far in a list
  field: el-operations      \ operations of the runtime's refused
  field: el-cause           \ the first of them and why, a String, or 0
  field: el-bare            \ answers told as lacking binder names
  field: el-why             \ why the run stopped early, a String, or 0
  field: el-ended           \ true: the summary was given
  /marks +field el-marks    \ the slots reached
  /slab +field el-todo      \ slots reached, their dependencies not yet
  2 cells +field el-walked  \ whose they are: 1 + the slot, and its environment; or 0 0
  field: el-imported        \ how many of them are the imports'
  /slab +field el-axioms    \ those of them that are axioms, in slot order
  field: el-over-kept       \ true: the module file told of rests on kept proofs
  field: el-proofs          \ those whose proof was checked earlier (kept.fs)
  field: el-row-axioms      \ and the axioms that these use, axiom-allowlist.fs's bits
end-structure
/el context-record: el
: packed? ( -- flag ) el el-mark 2@ nip 0<> ;
: of-a-list? ( -- flag ) el el-all @ packed? or ;
\ The report as JSON. (Lean's messages only by --json.)
: json? ( -- flag ) el el-json @ packed? el el-plain @ 0= and or ;
: final-run? ( -- flag ) el el-final-run @ ;
\ All that makes a run a final one, for --final and for check: behind cli-start, which
\ would undo the strict counting. The constants reach the kernel as text (session.fs).
: final-run! ( -- ) true el el-final-run !  true cli-strict-axioms!  true ks-text! ;
\ (--final with one file, and not a list.)
: final-one? ( -- flag ) final-run? el el-all @ 0= and ;
\ --kept, and one file whose own report is printed as its check made it.
: keeps? ( -- flag ) el el-kept @ ;
: one-file? ( -- flag ) el el-all @ 0= final-run? keeps? or and ;
: trusting? ( -- flag ) el el-trust @ el el-module @ and ;
\ The seeds beside the ones that LeanForth is made for (il/seed-pins.fs), the worst last.
0 constant seeds-unread   1 constant seeds-known   2 constant seeds-own
3 constant seeds-other
texts-begin s" not read" text, texts+ known own other
texts-end constant seeds-words
: seeds-word ( -- c-addr u ) el el-seeds-are @ seeds-words texts-at ;
: seeds-noted ( n -- ) el el-seeds-are @ max el el-seeds-are ! ;
\ (What the report of another process says: elab --all --separate.)
: seeds-told ( c-addr u -- )
  {: | said[ 2 cells ] :}  said[ 2!
  said[ ['] text-at= seeds-words texts-index 0 max seeds-noted ;
: seeds-strange? ( -- flag ) el el-seeds-are @ seeds-known > ;
: seeds-unnamed? ( -- flag ) el el-seeds-are @ seeds-other = ;
\ Whether `accepted` may stand alone: every import checked, and Lean's own code read the
\ file.
: vouched? ( -- flag ) trusting? seeds-strange? or 0= ;
: .own-seeds ( -- )
  ." OWN SEEDS (--own-seeds): Lean's code, which reads the file, is not that of the "
  ." seeds that this LeanForth was made for" ;
: .other-seeds ( -- )
  ." OTHER SEEDS: the files with Lean's code, which reads the file, are not those that "
  ." this LeanForth was made for (scripts/make-seeds.sh --lean makes them; --own-seeds "
  ." DIR says that they are your own)" ;
: .seeds-said ( -- )
  seeds-strange? 0= if exit then
  el el-seeds-are @ seeds-own = if .own-seeds else .other-seeds then
  ." : what is accepted below may be another statement than the one in the file" cr ;
\ What the report says of --trust-imports, before anything else.
: .trusted ( -- )
  ." TRUSTED IMPORTS (--trust-imports): what the imports hide was not checked; this is "
  ." not a full check" cr ;
: .final-run ( -- )
  ." FINAL RUN (--final): each file checked with all that it uses of its imports, in a "
  ." process that ran no code of the file; nothing taken on trust; the declarations are "
  ." those that the file's code handed over" cr ;
: .trust-unused ( -- )
  ." --trust-imports changes nothing: the file has no `module` header, and is checked "
  ." as without it" cr ;
: .code-mode ( -- )
  code-mode-note dup 0= json? or if 2drop else type cr then ;
\ The last line of every report with verdicts: how the checker that gave them ran.
: .way-line ( -- ) .checker-way cr ;
: .trust ( -- )
  .code-mode  el el-trust @ json? 0= and 0= if exit then
  trusting? if .trusted else .trust-unused then ;
\ Lean's messages end and the report begins, once a run: its lines, an error's too, are
\ those after the last such line, whatever the file printed before. (With --json an empty
\ line: the file may have left its last line open. What it left in a file's buffer, which
\ can be /dev/stdout's, is written first. With --packed always its line.)
: .begin ( -- )
  el el-elaborating @ packed? or 0= if exit then
  false el el-elaborating !  true el el-begun !
  io-flush-all  cr packed? if el el-mark 2@ type cr exit then
  json? if cr else ." ---- LeanForth's report ----" cr .seeds-said then  .trust ;
\ The run stops early, with the status n, for a reason that the report gives (.stop).
: why! ( s -- ) el el-why held-go el el-why ! ;
: fail ( c-addr u n -- ) >r msg-new why! r> elab-stop ;
\ Lean's tasks ran inside a check, or were to (rt/tasks.fs's unswitched): the kernel's
\ records may be another declaration's, so no verdict is given, whoever caught the THROW.
: disturbed ( -- n )
  s" internal fault: another task was to run while the kernel was at work; nothing of the"
  msg-new s"  file counts" msg+ why! exit-fault ;
: ?undisturbed ( -- ) pin-broken? if disturbed elab-stop then ;
: cut-short? ( -- flag ) el el-why @ 0<> ;

\ ---- The command line.
: warm-usage ( -- s )
  s" usage: warm [--lean-path DIR] [--seeds DIR | --own-seeds DIR]" msg-new
  s"  [-D NAME=VALUE] [--strict-axioms] [--package NAME] [--max-seconds N]" msg+
  s"  [--max-memory MB] [--jobs N] [--loaders N] [--no-machine-code] START.lean" msg+ ;
: usage-options ( -- )
  s"  [-D NAME=VALUE] [--strict-axioms] [--trust-imports] [--json] [--times]" msg+
  s"  [--compare FILE.olean] [-o FILE.olean] [--package NAME] [--loaders N]" msg+
  s"  [--no-machine-code]" msg+ ;
: elab-usage ( -- s )
  s" usage: elab [--lean-path DIR] [--seeds DIR | --own-seeds DIR]" msg-new
  usage-options  s"  [-o FILE.lf [--write-over]]" msg+
  s"  [--kept [--jobs N] | --no-kept | --final [--jobs N] [--rested-on LIST]]" msg+
  s"  FILE.lean" msg+ ;
: check-usage ( -- s )
  s" usage: check [--lean-path DIR] [--seeds DIR] [-D NAME=VALUE] [--json]" msg-new
  s"  [--compare FILE.olean] [--package NAME] [--jobs N] [--loaders N]" msg+
  s"  [--rested-on LIST] [--no-machine-code] FILE.lf" msg+ ;
: build-usage ( -- s )
  s" usage: build [--seeds DIR | --own-seeds DIR] [-D NAME=VALUE]" msg-new
  s"  [--limit N] [--jobs N]" msg+
  s"  [--max-seconds N] [--max-memory MB] [--free MB] [--final]" msg+
  s"  [--strict-axioms] [--json] [--no-machine-code] --source DIR -o DIR MODULE" msg+ ;
: own-usage ( -- s )
  el el-build @ if build-usage else el el-warm @ if warm-usage else elab-usage then then ;
: usage ( -- )
  el el-usage @ ?dup if execute else own-usage then  string-text exit-malformed fail ;
: lf-file? ( -- flag ) el el-file 2@ s" .lf" text-ends? ;
\ A file or a list is there, not both; and for check it is a LeanForth text.
: ?the-file ( -- )
  el el-file 2@ nip 0<> el el-all @ 0<> = if usage then
  el el-check @ lf-file? 0= and if usage then ;
: value-arg ( -- c-addr u ) next-arg dup 0= if usage then ;
\ The text after -D, in the same argument or the next, as `lean` takes it.
: define+ ( c-addr u -- )
  el el-defines @ 0= if mk-empty-array el el-defines ! then msg-new el el-defines held+ ;
: define-arg ( c-addr u -- ) 2 /string dup 0= if 2drop value-arg then define+ ;
\ Whether an argument is an option that a value or nothing follows: then it is done with.
: option-is ( c-addr u c-addr2 u2 -- true | c-addr u false )
  {: a u b v :}  a u b v compare 0= if true else a u false then ;
\ An option without a value, done.
: kept-option ( c-addr u -- true | c-addr u false )
  s" --no-kept" option-is if true el el-no-kept ! true exit then
  s" --kept" option-is if true el el-kept ! true el el-kept-named ! true else false then ;
: run-flag ( c-addr u -- true | c-addr u false )
  kept-option if true exit then
  s" --trust-imports" option-is if true el el-trust ! true exit then
  s" --write-over" option-is if true el el-over ! true exit then
  s" --times" option-is if times-on true else false then ;
: threaded-option ( c-addr u -- true | c-addr u false )
  s" --no-machine-code" option-is dup if true el el-threaded ! then ;
: flag-option ( c-addr u -- true | c-addr u false )
  s" --json" option-is if true el el-json ! true exit then
  threaded-option if true exit then
  s" --strict-axioms" option-is if true cli-strict-axioms! true else run-flag then ;
defer all-option ( c-addr u -- true | c-addr u false )   \ cli/elab-all.fs's
\ -o: a LeanForth text (cli/text-out.fs) for `convert` and by the ending .lf, else the
\ module file (cli/elab-output.fs).
: out-option ( c-addr u -- )
  2dup s" .lf" text-ends? el el-convert @ or if el el-out 2! else output! then ;
: path-option ( c-addr u -- true | c-addr u false )
  s" --compare" option-is if value-arg el el-olean 2! true exit then
  s" --rested-on" option-is if value-arg el el-rested 2! true exit then
  s" -o" option-is if value-arg out-option true else false then ;
: closed-arg ( c-addr u -- )
  folder-held 0= if s" --closed: this folder cannot be used" exit-malformed fail then ;
\ How many workers read the module files (bridge/load-ahead.fs): --loaders, else
\ LEANFORTH_LOADERS, else four, at which most of the gain is made; 0: none.
4 constant loaders-usual
: loaders-number ( c-addr u -- n )
  field-number 0= if s" the number of loaders is no number" exit-malformed fail then ;
: loaders ( -- n )
  el el-loaders @ ?dup if 1- exit then
  s" LEANFORTH_LOADERS" getenv dup if loaders-number else 2drop loaders-usual then ;
: loaders-arg ( -- ) value-arg loaders-number 1+ el el-loaders ! ;
: loaders-option ( c-addr u -- true | c-addr u false )
  s" --loaders" option-is dup if loaders-arg then ;
: value-option ( c-addr u -- true | c-addr u false )
  path-option if true exit then  loaders-option if true exit then
  s" --closed" option-is if value-arg closed-arg true exit then
  s" --packed" option-is if value-arg el el-mark 2! true exit then
  s" --package" option-is if value-arg package! true else false then ;
\ (Of several the last one counts.)
: seeds-from ( own? -- ) el el-own-seeds !  value-arg el el-seeds 2! ;
: seeds-option ( c-addr u -- true | c-addr u false )
  s" --own-seeds" option-is if true seeds-from true exit then
  s" --seeds" option-is if false seeds-from true else false then ;
: one-option ( c-addr u -- )
  2dup s" -D" string-prefix? if define-arg exit then  flag-option ?exit  all-option ?exit
  value-option ?exit  seeds-option ?exit  usage ;
: file-arg ( c-addr u -- ) el el-file 2@ nip if usage then el el-file 2! ;
: compare? ( -- flag ) el el-olean 2@ nip 0<> ;
\ "All constants are Lean's" beside unchecked imports would read as a full check.
: ?untrusted ( compared? -- )
  el el-trust @ and 0= if exit then
  s" --compare is not given with --trust-imports: its result would read as a full check"
  exit-malformed fail ;
\ FILE.lf, or with --all the folder below which the texts of a list go.
: text-file ( -- c-addr u ) el el-out 2@ ;
: to-lf? ( -- flag ) el el-out @ 0<> ;   \ the name's length
: ?malformed ( flag c-addr u -- ) {: a u :} if a u exit-malformed fail then ;
: ?to-lf-kept ( -- )
  to-lf? keeps? and el el-all @ 0= and
  s" -o FILE.lf is not given with --kept, but with a list: --all" ?malformed ;
: ?to-lf ( -- )
  to-lf? final-run? and s" -o FILE.lf is not given with --final" ?malformed  ?to-lf-kept
  el el-convert @ to-lf? 0= and
  s" convert needs -o FILE.lf, or -o FOLDER with --all" ?malformed ;
: ?no-part ( c-addr u why-addr why-u -- )
  {: a u why n :}  a u over-part 0<> why n ?malformed ;
\ What believes its imports is no check: it writes no module file. (A file of a list is
\ asked about there: elab-all.fs's ?outputs.)
: ?-o ( -- )
  el el-trust @
  s" -o is not given with --trust-imports: the file would not be fully checked" ?malformed
  packed? ?exit  el el-olean 2@ s" -o: --compare reads this file" ?no-part
  el el-file 2@ s" -o: this is the Lean file itself" ?no-part ;
: args-taken ( -- )
  begin next-arg dup while 2dup minus? if one-option else file-arg then repeat 2drop ;
: command-line ( -- )
  el el-check @ if final-run! then  args-taken
  ?the-file  compare? ?untrusted  ?to-lf
  el el-rested 2@ nip 0<> final-one? 0= and if usage then
  output? if ?-o then  loaders drop ;   \ (LEANFORTH_LOADERS is a number)
defer ?text-file ( -- )  ' noop is ?text-file   \ is FILE.lf one that can be written?
\ Said before the file is elaborated, not minutes after.
: ?olean ( -- )
  compare? 0= if exit then  el el-olean 2@ file-status nip 0= if exit then
  s" --compare: there is no file " msg-new el el-olean 2@ msg+ string-text
  exit-malformed fail ;

: ?output ( -- )
  output? 0= if exit then  output-refused nip 0= if exit then
  s" -o: cannot write " msg-new output-file msg+ s" : " msg+ output-refused msg+
  string-text exit-malformed fail ;

\ The number that a text's second word is, and what follows it: a process that another one
\ started has that one's run number in its mark (elab-all.fs's item-mark), any other its
\ own process's.
: number-after ( c-addr u -- c-addr' u' n flag )   \ "N REST"
  {: a u :}  a u bl after-char  a u bl before-char field-number dup 0= if 0 swap then ;
: marked-run ( -- n ) el el-mark 2@ bl after-char number-after and nip nip ;
: output-numbered ( -- ) packed? if marked-run else [rt] io-process-get-pid then
  output-run! ;

\ ---- The seeds.
: seed-path ( k -- s ) el el-seeds 2@ msg-new swap seed-texts texts-at msg+ ;
: seed-name ( k -- c-addr u ) seed-path string-text ;
\ Each is compared with the known one, before a record of it is read.
: seed-not-final ( k -- )
  seeds-other seeds-noted
  s" --final: a final run takes only the seeds that this LeanForth was made for, and "
  msg-new  swap seed-path tuck string-text msg+ swap dec  s"  is another file" msg+ why!
  exit-malformed elab-stop ;
: seed-strange ( k -- )
  final-run? if seed-not-final else drop then
  el el-own-seeds @ if seeds-own else seeds-other then seeds-noted ;
: seed-compared ( k digest -- ) over seed-pinned? if drop else seed-strange then ;
\ By the index beside them (ADR 0036), or whole: a final run, and one that would compile
\ every body anyway (elab-all.fs), take no notice of the index; another says why not.
: whole-said ( why -- )
  packed? if drop exit then
  index-why s" leanforth: the seeds are read whole, which takes longer: " err-labelled ;
: seed-whole ( rn k -- rn )
  {: rn k :}  k ['] seed-compared k seed-name rn elab-seed  rn ;
\ (The system's hash socket is shut: Lean's code that runs next finds nothing open.)
: seeds-whole ( rn -- ) seeds# 0 do i seed-whole loop drop  hasher-shut ;
: index-tried ( rn -- why | 0 ) >r ['] seed-name seeds# seed-name r> elab-indexed ;
: seeds-by-index ( rn -- )
  {: rn :}  rn index-tried ?dup if whole-said rn seeds-whole then ;
\ A list whose files have a process each: a file's own says nothing, as that would stand
\ among what the file printed, so the one that starts them says it, once.
: index-told ( -- )
  final-run? el el-seeds 2@ nip 0= or if exit then
  elab-loader index-tried ?dup if whole-said then ;
\ (Known only when all three were compared, and none was strange.)
: seeds-read ( rn -- )
  final-run? el el-seeds-whole @ or if seeds-whole else seeds-by-index then
  seeds-known seeds-noted ;
: seeds-loaded ( -- )
  el el-seeds 2@ nip 0= if
    s" no seeds: give --seeds DIR (docs/development/SEED.md)" exit-malformed fail then
  elab-loader dup el el-loader !  dup seeds-read elab-ready ;

\ With -o: whether the process that started this one gives the verdict, and so puts the
\ module file into place or not (--packed, and the first half of a check in two).
: output-elsewhere? ( -- flag ) output? packed? el el-handed @ 0<> or and ;
: output-here? ( -- flag ) output? output-elsewhere? 0= and ;

\ ---- The file, elaborated.
: file-name ( -- s ) el el-file 2@ msg-new ;
: io-failed ( r code -- )
  swap 0 ctor-get counted error-text why! elab-stop ;
: io-value ( r code -- x )
  over io-result-is-ok if drop io-result-take-value else io-failed then ;
: text-from-file ( -- s )
  file-name io-mk-world read-bytes exit-malformed io-value {: bytes :}
  el el-file 2@ bytes sarray-cptr bytes sarray-size bytes-used  bytes decode-lossy-utf8 ;
: file-text ( -- s ) el el-text @ ?dup if counted else text-from-file then ;
\ Read once for all that asks for it: a pipe, as of <( COMMAND ), gives its bytes to one
\ reading alone, and the file's own code can change the file.
: text-once ( -- ) el el-text @ 0= if text-from-file el el-text ! then ;
\ The header, a syntax, by the parser and the text that the front end reads it with: the
\ two cannot differ. (It says what is wrong with a header, and stops.)
: header-parsed ( s -- r ) {: s :}   \ the syntax, and the parser's state and messages
  s counted file-name 1 s string-text nip box input-context
  io-mk-world header-read exit-fault io-value ;
: header-syntax ( s -- stx ) header-parsed 0 ctor-get ;
: header-wrong? ( r -- flag ) 1 ctor-get 1 ctor-get counted messages-error? 0<> ;
: header-read! ( s -- )
  header-parsed dup header-wrong? el el-header-wrong !
  0 ctor-get dup counted module-syntax? 0<> el el-module !  el el-header held! ;
\ As Lean reads them, Init among them but for a `prelude`. (Only of a header without an
\ error: Lean's code panics at a broken import.)
: imports-of-header ( -- imports ) el el-header @ counted 1 syntax-imports ;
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
: main-name ( -- name | 0 )
  el el-name 2@ dup if dotted exit then 2drop  el el-file 2@ below-here path-name ;
: main-module ( -- name ) main-name ?dup 0= if s" _stdin" dotted then ;
: search-path! ( list -- ) s" Lean.searchPathRef" elab-constant swap st-ref-put drop ;
: env-paths ( -- list ) 0 box io-mk-world path-from-env exit-malformed io-value ;
: search-path ( -- )   \ of `build` its own folder alone (cli/build.fs)
  el el-paths @ ?dup 0= if ['] env-paths then execute search-path! ;
1025 constant trust-level   \ lean's: believer + 1
\ runFrontend: with -o a module file; no .ilean, plug-ins, statistics or snapshots.
: module-setup ( -- opt )
  package? 0= if 0 box exit then
  main-module s" Lean.instInhabitedModuleSetup.default" elab-constant setup-option ;
: front-end ( s -- r )
  options file-name main-module trust-level output-option 0 box el el-json @ 1 and
  mk-empty-array mk-empty-array 0 module-setup 0 box 0 box 0 box io-mk-world
  run-frontend ;
\ An error that Lean's front end itself ends with is a fault here, but one of its writer
\ (a function in an extension's state): `lean` ends with 1 then.
: front-end-code ( -- code ) saves-held-failed? if exit-rejected else exit-fault then ;
\ (option-held would not do: nothing else holds the environment.)
: final! ( opt -- )
  dup scalar? if drop exit then
  0 ctor-get counted dup el el-final ! counted to-kernel-env el el-env ! ;
\ The public part of the module file that Lean's writer would make of the file, by Lean's
\ own function (ADR 0024 R9): what a `module` file that imports it reads. (The extensions'
\ entries, which its caller gives it, say nothing of a constant: none.)
\ Code of the file runs in there (env.find? asks the predicates of reserved names, which a
\ file can add to), so it is made while the file's code is let run, before the report.
0 constant exported-level   \ OLeanLevel.exported
: no-entries ( -- opt )
  mk-empty-array mk-empty-array mk-empty-array 0 ctor-3 option-some ;
: public! ( -- )
  el el-module @ 0= if exit then
  el el-final @ counted exported-level no-entries io-mk-world make-module-data
  exit-fault io-value el el-public ! ;
\ What `initialize` leaves in the module file that Lean's writer would make of a LeanForth
\ text, for --compare: made here for the same reason. Where the writer fails, nothing.
2 constant whole-level   \ OLeanLevel.private
: written-data ( -- r )
  el el-final @ counted whole-level 0 box io-mk-world make-module-data ;
: inits! ( -- )
  compare? lf-file? and 0= if exit then
  written-data dup io-result-is-ok 0= if dec exit then
  io-result-take-value dup init-entries inits-told dec ;
\ Whether the file is a module its text says, read before any code of it runs. Lean's
\ writer and setExporting ask a copy of that in the final Environment, the bridge the one
\ in the kernel's Environment: Lean code can change either.
: said-so? ( header -- flag ) header-module? el el-module @ = ;
: ?own-header ( -- )
  el el-final @ environment-header dup said-so? swap dec
  el el-env @ kenv-header said-so? and if exit then
  s" the file's code changed what its own header says of `module`: nothing of it counts"
  exit-undecided fail ;
\ A `module` file's private names hold its module's name: _stdin would not be Lean's.
: ?main-name ( -- )
  el el-module @ 0= if exit then  main-name ?dup if dec exit then
  s" run a file with a `module` header from its package's folder, by its path below it"
  exit-malformed fail ;
\ (What the names of a file with no `module` header mean matters only when its
\ declarations are handed over. Its imports are then taken
\ unchecked, but whole, since this process gives no verdict: ADR 0029 K6a.)
: begin-pass ( module? -- )
  dup trusting? and if drop lone-pass exit then
  dup exported-pass  0= el el-handed @ el el-build @ or and if named-pass then ;
\ (An import's code runs first, its initialisers: the kept proofs are closed to it too,
\ and stay so in this process.)
: names-shut ( -- ) ['] writes-shut? io-closed! ;
: names-closed ( -- )   \ to the file's code; `build` answers for its folder besides
  el el-closer @ ?dup 0= if ['] names-shut then execute ;
: run-begun ( -- )   \ all but the front end, which runs the file's code
  names-closed
  io-mk-world initializers-on drop search-path  true el el-elaborating !
  output? if el el-module @ output-begin then  io-refused-clear kernel-bare-clear ;
\ What Lean's printer makes of each declaration, for the report: it runs the file's code
\ too. (Of a LeanForth text: cli/statement.fs.)
defer statements-made ( -- )  ' noop is statements-made
\ In a process that reports what another one declared: the statements that this one made
\ and gave to texts-told are handed-texts now (bridge/units.fs).
defer statements-handed ( -- )  ' noop is statements-handed
\ -o: the LeanForth text made of the file is written (cli/text-out.fs).
defer writing-begun ( -- )  ' noop is writing-begun
defer text-out ( -- )  ' noop is text-out
: ?final-told ( -- ) el el-final @ if ?own-header public! inits! statements-made then ;
\ What Lean needs before the file's text, the module files of its imports among it; done
\ already in a process that goes on from the imports of this very header
\ (cli/warm-attempt.fs).
\ (In a list's copy they lie there already, cli/elab-all.fs's modules-kept, and in one of
\ `build`, which reads no other.)
: imports-loaded ( -- )
  regions-kept# el el-build @ or if exit then
  imports-of-header el el-module @ loaders load-ahead ;
: imports-begun ( -- )
  text-once  file-text header-read!  el el-module @ begin-pass ?main-name run-begun
  el el-header-wrong @ 0= if ['] imports-loaded part-imports during then ;
defer imports-made? ( -- flag )  ' false is imports-made?
: (elaborated) ( -- )
  imports-made? 0= if imports-begun then
  file-text front-end front-end-code io-value  true el el-told !
  finalize-task-manager final!  ?final-told  text-out
  ?none-waits  output-elsewhere? if output-left then ;
\ In a run over many files the process says after it what became of the text, for the
\ process that made it.
defer text-line ( -- )  ' noop is text-line
: elaborated ( -- ) writing-begun  ['] (elaborated) catch text-line throw ;
\ How many constants a check had: kept, as the second check closes the first's session.
: library# ( xt -- n )   \ xt ( d -- flag ): the imported constants' slots it is true of
  0 swap [: ( n xt d -- n' xt )
    dup ks-library? if over execute if swap 1+ swap then else drop then ;]
  ks-slots-each drop ;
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
\ (With --trust-imports the first check's slots stay, those of hidden proofs marked.)
: imports-judged ( -- outcome )
  trusting? if el el-final @ el el-env @ imports-believed else second-check then ;
\ The modules that Lean's writer would name are those that the file's text imports (ADR
\ 0024 R10). When a check cannot read the modules any more, that is asked for why.
: text-imports-now? ( -- flag ) el el-final @ el el-env @ text-imports? ;
: imports-changed ( -- )
  s" the file's code changed or reloaded what the file imports: nothing of it counts"
  exit-undecided fail ;
: ?imports-changed ( -- ) text-imports-now? 0= if imports-changed then ;
: ?rechecked ( -- )
  twice? 0= if exit then  imports-judged dup ok? if drop exit then
  trusting? 0= if ?imports-changed then
  outcome>code {: code :} recheck-why string-text code fail ;

\ No memory for a list of what a declaration rests on ends the report as a resource limit.
: ?listed ( outcome -- )
  dup ok? if drop exit then  full-or-fault exit-limit <> if axioms-unread throw then
  s" no memory left to list the axioms; nothing of the file counts" exit-limit fail ;

\ Two locks of ADR 0024's assumed imports, each asked before a declaration's line is told:
\ the session has none, and no slot that the declaration rests on is one. (The first
\ check's session, the only one that has them, is closed before a line is told.)
: lock-text ( -- s ) s" internal fault: an import was taken unchecked (" msg-new ;
: assumed-fault ( s -- )
  s" ); nothing of the file counts" msg+ why! exit-fault elab-stop ;
: ?none-assumed ( -- )
  ks-assumed# if lock-text s" the session" msg+ assumed-fault then ;
: ?judged ( d -- ) ks-assumed? if lock-text s" a slot" msg+ assumed-fault then ;

\ ---- What a declaration rests on: the slots its own reaches, blocks whole.
: reached? ( d -- flag ) el el-marks mark-on? ;
: reach-one ( d -- )
  dup reached? if drop exit then  dup ?judged
  dup el el-marks mark-on  el el-todo slab-push ?room ;
: reach ( d -- ) lf-env-first-of ['] reach-one ks-block-each ;
: none-reached ( -- )
  0 0 el el-walked 2!  0 el el-imported !  0 el el-proofs !  0 el el-row-axioms !
  lf-input-count el el-marks marks-start ?listed
  0 el el-todo cells-zeroed  0 el el-axioms cells-zeroed ;
\ The row of an import's theorem that the kernel has by its statement. With none nobody
\ knows its axioms, so nothing of the file counts.
: row-known ( d -- row )
  slot-row dup 0= if
    s" internal fault: a proof was believed that no earlier check is known of" msg-new
    why! exit-fault elab-stop then ;
\ (Such a theorem is no axiom of the file's.)
: proof-reached ( d -- )
  1 el el-proofs +!  row-known row-axioms el el-row-axioms lf-or! ;
\ (No accepted slot rests on a relaxed one: the kernel's look-up sees to that. One found
\ here all the same is a fault, and nothing of the file counts.)
: as-axiom-told ( d -- )   \ if it is one
  dup lf-axd-axiom? if el el-axioms slab-push ?listed else drop then ;
: reached-told ( d -- )
  dup reached? 0= if drop exit then
  dup lf-env-relaxed if axioms-unread throw then
  dup ks-library? if 1 el el-imported +! then
  dup ks-stated? if proof-reached else as-axiom-told then ;
: slots-reached ( d -- )
  none-reached reach
  begin el el-todo slab-count while el el-todo slab-pop ['] reach ks-deps repeat ;
\ (The walk only reads the kernel's slots and fills this module's tables, so one full
\ check of the input serves it: lf-env-steady.)
: slots-told ( d -- ) slots-reached  ['] reached-told ks-slots-each ;
: slots-walk ( d -- ) ['] slots-told lf-env-steady ;
\ (A declaration's line asks several things of one slot: one walk is for all.)
: walk-key ( d -- d+1 id ) 1+ lf-env-id ;
: slots-walked ( d -- )
  dup walk-key el el-walked 2@ d= if drop exit then
  dup slots-walk  walk-key el el-walked 2! ;
: imported# ( d -- n ) slots-walked el el-imported @ ;
: proofs# ( d -- n ) slots-walked el el-proofs @ ;

\ How many of the slots that were reached last are believed.
: believed-reached# ( -- n )
  [: ( d -- flag ) dup reached? swap believed? and ;] library# ;

\ ---- The axioms of a slot, each xt ( i*x d -- j*x ) once, in slot order; an accepted
\ slot's are always readable. (Not the kernel's lf-env-axiom-deps, which makes a table of
\ all slots: a process that goes on in a library's session has hundreds of thousands, and
\ uses few.)
: axiom-given ( i*x xt a-addr -- j*x xt ) @ swap dup >r execute r> ;
: axioms-under ( i*x d xt -- j*x outcome )
  over lf-env-accepted nip ok? 0= if 2drop outcome-invalid exit then
  swap slots-walked  ['] axiom-given el el-axioms slab-each drop  outcome-ok ;
: axioms-each ( i*x d xt -- j*x ) axioms-under ?listed ;
\ The kernel's own bits decide whether a slot is proved, as for `check`. The axioms named
\ must be those of the same bits: a list that says otherwise is a fault, no verdict. With
\ --trust-imports an axiom that hides an import's proof is not counted (believed.fs), and
\ no theorem given by its statement (kept.fs): those bits then have it as an axiom, so the
\ walk decides.
: unlisted? ( d -- flag ) dup lf-env-unlisted? swap believed? 0= and ;
: unlisted+ ( d -- ) unlisted? if 1 el el-unlisted +! then ;
: seen-proved? ( d -- flag )
  0 el el-unlisted ! ['] unlisted+ axioms-each el el-unlisted @ 0= ;
\ The axioms that the proofs of an earlier run use and no slot of d's shows, by name.
: row-bits ( d -- bits )
  slots-walked  0 [: ( bits a-addr -- bits' ) @ decl-axioms or ;] el el-axioms slab-each
  invert el el-row-axioms @ and ;
: row-axioms-each ( d xt -- )   \ xt ( c-addr u -- )
  {: xt :}  row-bits  8 1 do
    dup i and ?dup if lf-axiom-name xt execute then  i +loop drop ;
: proved? ( d -- flag )
  dup proofs# if seen-proved? exit then
  dup ['] axioms-under decl-axioms-agree ?listed
  trusting? if seen-proved? else decl-axioms lf-env-unproved 0= then ;

\ ---- Names.
\ A name's text: an example's, and a private name without its module.
: spelled ( name -- c-addr u ) s" " msg-new swap msg-name+ string-text ;
\ Whether a LeanForth text declares the name itself (cli/statement.fs).
defer user-named? ( name -- flag )
\ Lean's own names for helpers (foo.match_1); a private name is the user's.
: made? ( name -- flag )
  dup example? over user-named? or if drop false exit then
  counted user-name internal-name? 0<> ;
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
: j-axiom ( d -- ) dup believed? if drop else slot-name jw jw-string then ;
: j-axioms ( d -- )
  trusting? if s" axiomsSeen" else s" axioms" then jw jw-key
  jw jw-open-array  dup ['] j-axiom axioms-each
  [: jw jw-string ;] row-axioms-each  jw jw-close-array ;
\ What the declaration says, after its verdict (cli/statement.fs): a line, or fields.
defer .statement ( d -- )  ' drop is .statement
defer j-statement ( d -- )  ' drop is j-statement
\ What the whole file says beside its declarations, before the counts.
defer .text-notes ( -- )  ' noop is .text-notes
defer j-text-notes ( -- )  ' noop is j-text-notes
\ What the kernel took, in the words of the run: never a bare "accepted" for one that
\ trusted its imports.
: accepted-text ( -- c-addr u )
  trusting? if s" accepted on trust" exit then
  seeds-strange? 0= if s" accepted" exit then
  el el-seeds-are @ seeds-own = if s" accepted with own seeds"
  else s" accepted with other seeds" then ;
\ In a run cut short what rests on `sorry` or another axiom is not called accepted: Lean
\ writes a `sorry` for each error, and those errors were not printed.
: slot-verdict ( d -- c-addr u )
  proved? cut-short? 0= or if accepted-text else s" not proved" then ;
: j-imported ( n -- )
  s" importedConstants" j-n
  trusting? if believed-reached# s" importedBelieved" j-n then
  el el-proofs @ ?dup if s" importedKept" j-n then ;
: j-accepted ( d -- )
  j-open dup slot-name s" declaration" j-text  dup slot-verdict s" verdict" j-text
  s" proved" jw jw-key dup proved? vouched? and jw jw-bool
  dup j-statement  dup j-axioms imported# j-imported j-close ;
: j-reason ( reason-addr reason-u verdict-addr verdict-u name-addr name-u -- )
  j-open s" declaration" j-text s" verdict" j-text s" reason" j-text ;
: j-refused ( reason-addr reason-u verdict-addr verdict-u name-addr name-u -- )
  j-reason j-close ;
\ That text before the first name of a list, a comma before each other.
: .before ( c-addr u -- ) el el-listed @ if 2drop s" , " then type  1 el el-listed +! ;
: .named ( d c-addr u -- ) .before slot-name .text ;
: .axiom ( d -- ) dup believed? if drop else s" " .named then ;
: .row-axiom ( c-addr u -- ) s" " .before .text ;
: .unlisted ( d -- ) dup lf-env-unlisted? if .axiom else drop then ;
\ The axioms of the allowlist that a NOT PROVED declaration rests on as well.
: .also ( d -- ) dup lf-env-unlisted? if drop else s" ; also on " .named then ;
: .also-row ( c-addr u -- ) s" ; also on " .before .text ;
: .none ( -- ) el el-listed @ 0= if ." none" then ;
: .rests ( d xt row-xt -- )   \ the axioms of the slots, then of the rows
  {: d xt row-xt :}  0 el el-listed !  d xt axioms-each  d row-xt row-axioms-each ;
: .not-proved ( d -- d )
  ." : " cut-short? 0= if accepted-text type ." ; " then
  ." NOT PROVED: depends on " dup ['] .unlisted ['] 2drop .rests .none
  dup ['] .also ['] .also-row .rests ;
: .proved ( d -- d )
  ." : " accepted-text type ." ; axioms" trusting? if ."  seen" then ." : "
  dup ['] .axiom ['] .row-axiom .rests  .none ;
: .some-kept ( -- )
  el el-imported @ el el-proofs @ tuck - .decimal ."  checked in this run, "
  .decimal ."  proofs kept from earlier checks" ;
: .how-checked ( -- )   \ those that imported# has just reached
  el el-proofs @ if .some-kept exit then
  trusting? if believed-reached# .decimal ."  of them believed, not checked"
  else ." all checked in this run" then ;
: t-accepted ( d -- )
  dup slot-name .text  dup proved? if .proved else .not-proved then
  ." ; uses " dup imported# .decimal ."  imported constants, " .how-checked cr
  .statement ;
: j-relaxed ( class d -- )
  j-open slot-name s" declaration" j-text  s" relaxed" s" verdict" j-text
  lf-safety-unsafe = if s" unsafe" else s" partial" then s" class" j-text j-close ;
: t-relaxed ( class d -- ) slot-name .text ." : " lf-relaxed-text type cr ;
: t-reason ( reason-addr reason-u verdict-addr verdict-u name-addr name-u -- )
  .text ." : " type ." : " .text ;
: t-refused ( reason-addr reason-u verdict-addr verdict-u name-addr name-u -- )
  t-reason cr ;
\ The JSON word or the text word, as the command line asks.
: reported ( i*x json-xt text-xt -- ) json? if drop else nip then execute ;
: .accepted ( d -- ) ['] j-accepted ['] t-accepted reported ;
: .refused ( reason-addr reason-u verdict-addr verdict-u name-addr name-u -- )
  ['] j-refused ['] t-refused reported ;

\ ---- An axiom in place of a refused declaration. After a refusal Lean's addDecl adds
\ the name as an axiom of the same type or, where it cannot, one of the declaration's
\ names with the type `sorryAx Prop true` (AddDecl.lean's addAsAxiom). The kernel takes
\ the axiom: the declaration was refused all the same, and that slot is never called
\ accepted.
: refusal-named? ( name k -- name flag ) refusal@ refusal-names @ over swap member? ;
: refused-name? ( cinfo -- flag )
  info-name refusals ['] refusal-named? any? nip ;
: sorry-type? ( e -- flag )
  dup app-args# 2 <> if drop false exit then
  dup app-arg s" Bool.true" const-of? swap get-app-fn s" sorryAx" const-of? and ;
: stand-in? ( cinfo -- flag )
  dup cinfo-kind kind-axiom <> refusals 0= or if drop false exit then
  dup refused-name? swap cinfo-val val-type sorry-type? or ;
\ (One of the name may be the file's own, older than the refusal.)
: stand-in-text ( cinfo -- c-addr u )
  refused-name? if s" an axiom with the name of a declaration the kernel refused"
  else s" an axiom that Lean put in place of a declaration the kernel refused" then ;
: stand-in-one ( cinfo -- ) {: cinfo :}
  cli-not-proved-code
  cinfo stand-in-text s" not proved" cinfo info-name shown .refused ;

\ ---- The declarations: those accepted that the final environment holds, and the
\ examples.
: in-final? ( cinfo -- flag )
  el el-handed @ if unit-final? else el el-env @ swap ks-finds? then ;
: accepted-one ( d cinfo -- )
  over proved? {: ok? :}
  ok? 0= if 1 cli-not-proved +! cli-not-proved-code then
  info-name made? ok? and if drop 1 el el-made +! exit then
  ok? cut-short? 0= or if 1 el el-shown +! then .accepted ;
\ One that passed Lean's relaxed check. (It proves nothing and lists no axioms: it is
\ walked for the lock alone.)
: relaxed-one ( d class cinfo -- )
  1 el el-relaxed +!  info-name made? {: d class made :}  d slots-reached
  made 0= if class d ['] j-relaxed ['] t-relaxed reported then ;
: held-one ( d cinfo -- )
  ?none-assumed  dup stand-in? if nip stand-in-one exit then
  over lf-env-relaxed ?dup if swap relaxed-one else accepted-one then ;
\ (undecided: a part of Lean that LeanForth does not check yet, no fault of the file's.)
: verdict-text ( code -- c-addr u )
  dup exit-rejected = if drop s" rejected" exit then
  exit-undecided = if s" not supported yet by LeanForth" else s" not checked" then ;
: public-text ( name -- s )   \ of the constant itself, which the public part misshows
  s" the public part of its module, which other modules import, has " msg-new
  swap stray-lacking? if s" a constant of this name that the finished file lacks"
  else s" another constant of this name" then msg+ ;
\ Why an accepted slot is not what the finished file says (bridge/settled.fs), a String,
\ or 0. (No file holds an example, nor what was added for it alone; but Lean code can put
\ a theorem of that name there.)
: slot-text ( d xt -- s ) swap slot-lean-name {: xt name :} name xt execute name dec ;
: misshown-text ( d cinfo -- s | 0 )   \ itself, or what it rests on
  info-name dup misshown? if nip public-text exit then drop
  misshown-under dup 0< if drop 0 else ['] published-text slot-text then ;
: lacking-text ( d cinfo -- s | 0 )
  dup info-name example? swap in-final? 0= and if drop 0 exit then
  dropped-under dup 0< if drop 0 else ['] dropped-text slot-text then ;
: unsettled ( d cinfo -- s | 0 ) {: d c :}
  d changed-under dup 0< 0= if ['] changed-text slot-text exit then drop
  d c misshown-text ?dup if exit then
  d foreign-under dup 0< 0= if ['] foreign-text slot-text exit then drop
  d c lacking-text ;
: unsettled-name ( s name -- ) {: s name :}
  1 el el-refused +!  exit-undecided cli-code!
  s string-text exit-undecided verdict-text name shown .refused  s dec ;
: unsettled-one ( d cinfo s -- d ) swap info-name unsettled-name ;
: stray-one ( name -- ) dup public-text swap unsettled-name ;
\ One that proves nothing (relaxed, or Lean's axiom for a refused one) claims nothing, but
\ the public part can show it as one that does.
: claims? ( d cinfo -- flag )
  dup info-name misshown? if 2drop true exit then
  stand-in? swap lf-env-relaxed or 0= ;
: listed-one ( d cinfo -- )
  2dup claims? 0= if held-one exit then
  2dup unsettled ?dup if unsettled-one drop else held-one then ;
: final-one ( d cinfo -- )
  dup in-final? over info-name example? or if listed-one else 2drop then ;
\ A refusal's line names all that the declaration declares: none of it was taken.
: refused-with ( refusal -- names ) refusal-names @ dup scalar? 0= if tl then ;
: j-refusal ( reason-addr reason-u verdict-addr verdict-u name-addr name-u names -- )
  {: names :} j-reason  names scalar? if j-close exit then
  s" refusedWith" jw jw-key jw jw-open-array
  names [: ( name -- ) shown jw jw-string ;] list-each  jw jw-close-array j-close ;
\ The k-th text of a list, from 0.
: .item ( k c-addr u -- k' ) {: k a u :} k if ." , " then a u .text k 1+ ;
: t-refusal ( reason-addr reason-u verdict-addr verdict-u name-addr name-u names -- )
  {: names :} t-reason  names scalar? if cr exit then
  ."  (refused with it: " 0 names [: shown .item ;] list-each drop ." )" cr ;
: refused-line ( refusal verdict-addr verdict-u -- ) {: r a u :}
  r refusal-text @ string-text a u r refusal-name @ shown  r refused-with
  ['] j-refusal ['] t-refusal reported ;
\ An attempt that Lean's kernel refuses too, Lean reporting no error: noted, no more. In
\ a run cut short nobody knows what Lean made of it: it is refused, and the status stays
\ that of the stop.
: wrong-for-lean? ( refusal -- flag )
  dup refusal-lean? swap refusal-name @ example? 0= and ;
: no-errors? ( -- flag )   \ Lean reported none
  el el-handed @ if handed-finished? else el el-env @ 0<> then ;
: noted? ( refusal -- flag ) wrong-for-lean? no-errors? and ;
: refused-one ( refusal -- )
  1 el el-refused +!  dup refusal-code @
  over wrong-for-lean? cut-short? and 0= if dup cli-code! then verdict-text refused-line ;
: noted-one ( refusal -- )
  1 el el-noted +!  s" wrong as written" refused-line ;
\ Lean's code repeats an add that was refused: said once (but for the examples, which all
\ have one name). One with Lean's check and one without it are two: only the first is
\ Lean's own refusal.
: same-refusal? ( refusal1 refusal2 -- flag ) {: r1 r2 :}
  r1 refusal-code @ r2 refusal-code @ =  r1 refusal-name @ example? 0= and
  r1 refusal-checked @ r2 refusal-checked @ = and
  r1 refusal-names @ r2 refusal-names @ name-lists= and
  r1 refusal-text @ string-text r2 refusal-text @ string-text compare 0= and ;
: repeats? ( k i -- k flag ) refusal@ over refusal@ same-refusal? ;
: repeated? ( k -- flag ) dup ['] repeats? any? nip ;
: refused-all ( -- )
  refusals 0 ?do i repeated? 0= if
    i refusal@ dup noted? if noted-one else refused-one then then loop ;
\ An operation that the runtime does not have (rt/io.fs): the code that asked for it got
\ an error Lean does not give, and went on from there.
: operation-text ( -- c-addr u )
  s" LeanForth refused it to the file's code, whose run may differ from Lean's" ;
\ Its line, why ( -- c-addr u ) the reason.
: j-operation ( c-addr u why verdict-addr verdict-u -- )
  {: why v n :}  j-open s" operation" j-text  v n s" verdict" j-text
  why execute s" reason" j-text j-close ;
: j-unsupported ( c-addr u why -- ) s" not supported yet by LeanForth" j-operation ;
: t-unsupported ( c-addr u why -- )
  {: why :} type ." : not supported yet by LeanForth: " why execute type cr ;
\ Told: the run may not be Lean's. The first of them is kept for .in-short.
: cause-kept ( c-addr u why -- )
  {: why :} el el-cause @ if 2drop exit then
  msg-new s" : " msg+ why execute msg+ el el-cause ! ;
: differs-noted ( c-addr u why -- )
  1 el el-operations +!  exit-undecided cli-code!  cause-kept ;
: differs ( c-addr u why -- )
  3dup differs-noted  ['] j-unsupported ['] t-unsupported reported ;
\ The file's code would have written to the kept proofs, or to the folder that this run
\ writes to (folder-closed.fs): it was told that it may not.
: closed-what ( -- c-addr u )
  any-shut? if s" a change to the kept proofs or in the folder that this run writes to"
  else s" a change to the kept proofs" then ;
: closed-text ( -- c-addr u )
  s" no code of a file may write, rename or remove them; the run may differ from Lean's" ;
: j-closed ( c-addr u why -- ) s" refused" j-operation ;
: t-closed ( c-addr u why -- ) {: why :} type ." : refused: " why execute type cr ;
: closed-told ( -- )
  io-closed-tried? 0= if exit then  closed-what ['] closed-text
  3dup differs-noted  ['] j-closed ['] t-closed reported ;
: operation-refused ( c-addr u -- ) ['] operation-text differs ;
\ An answer that lacks no more than binder names and infos is right by Lean's ==, so the
\ status stays; the file's code can look at them all the same.
: bare-verdict ( -- c-addr u ) s" answered without binder names" ;
: bare-text ( -- c-addr u )
  s" its binders can have other names and kinds than Lean's (x, or an equal one's)" ;
: j-bare ( c-addr u -- )
  j-open s" operation" j-text  bare-verdict s" verdict" j-text
  bare-text s" reason" j-text j-close ;
: .bare ( c-addr u -- ) type ." : " bare-verdict type ." : " bare-text type ;
: t-bare ( c-addr u -- ) .bare cr ;
: bare-told ( c-addr u -- ) 1 el el-bare +!  ['] j-bare ['] t-bare reported ;
\ One that may lack an mdata node or the mark of a `have`, or an error that can be another
\ than Lean's, is not known to be right: the run may differ.
: lost-text ( -- c-addr u )
  s" its answer or its error can be another than Lean's: the run may differ" ;
: lost-told ( c-addr u -- ) ['] lost-text differs ;
\ Lean's kernel takes the most bytes that a number may have from the shell (128 MiB
\ without it, type_checker.cpp's read_nat_size_env), LeanForth's does not: value is what
\ stands there.
: nat-size-text ( -- c-addr u )
  s" LeanForth's kernel keeps to Lean's default size of a number: the run may differ" ;
: nat-size-told ( value-addr value-u -- )
  {: a u :}  u 0=  a u s" 134217728" compare 0=  or if exit then
  s" LEAN_NAT_MAX_SIZE" ['] nat-size-text differs ;
: all-refused ( -- )
  refused-all closed-told
  ['] operation-refused io-refused-each  ['] lost-told kernel-lost-each
  ['] bare-told kernel-bare-each  s" LEAN_NAT_MAX_SIZE" getenv nat-size-told ;

\ ---- The end audit: every constant of the final environment that is not an imported one
\ is an object the session inserted. (bridge/settled.fs gives them; when it cannot tell
\ them from the imports, that is a fault.)
: why-unchecked ( beside? -- reason-addr reason-u verdict-addr verdict-u )
  if s" the finished file has another constant of this name"
    s" not supported yet by LeanForth" exit then
  s" Lean code put it into the environment without LeanForth's kernel" s" not checked" ;
: unchecked-one ( name beside? -- )
  1 el el-refused +! exit-undecided cli-code!
  swap {: name :}  why-unchecked name shown .refused ;
\ (One that the session inserted can stand beside an import of its name, which is then
\ what the environment has: it was declared in another environment.)
: finished? ( cinfo -- flag )
  dup ks-inserted? if el el-env @ swap ks-finds? else drop false then ;
: audited ( cinfo -- )
  dup finished? over recheck-refused? or if drop exit then
  dup info-name swap ks-inserted? unchecked-one ;
: map-size ( SMap -- n ) 0 ctor-get 0 ctor-get dup scalar? if unbox else drop 0 then ;
: constants ( -- SMap ) el el-env @ 0 ctor-get ;
: own-each ( xt -- ) el el-env @ own-constants-each ;
: unreadable ( -- )
  s" the file's final environment is not one this command can check" exit-fault fail ;
\ Before a line of the report is printed: each slot that the final environment has is one
\ of the file's own constants there.
: found+ ( n d cinfo -- n' ) nip el el-env @ swap ks-finds? if 1+ then ;
\ (Lean writes a module file from the file's own map alone. One there twice would make up
\ for one that only the imports' map has.)
: once! ( cinfo -- ) 0 el el-met memo-claim ?room  dup @ if unreadable then  true swap ! ;
: finished+ ( cinfo -- ) dup finished? if once!  1 el el-audited +! else drop then ;
: ?readable ( -- )
  el el-env @ own-constants? 0= if unreadable then
  1 1 el el-met memo-init ?room  ['] finished+ own-each  el el-met memo-free
  0 ['] found+ ks-each el el-audited @ <> if unreadable then ;
\ (Handed over: every constant that the file ended with is one a unit declares, or named.)
: ?handed-readable ( -- )
  handed-unowned array-size units-final# + handed-own# <> if unreadable then ;
: handed-unchecked ( name -- ) dup handed-beside? unchecked-one ;
: audit-all ( -- )
  el el-handed @ if handed-unowned ['] handed-unchecked array-each
  else ['] audited own-each then ;

\ ---- --compare: how the file's constants compare with those of Lean's module file.
texts-begin
texts+ equal otherBinders otherProof different onlyHere onlyInLean renumbered noted
texts+ quoted placed renamed
texts-end constant cmp-keys
texts-begin
s" equal" text, s" equal but for binders or hints" text,
s" same statement, other proof" text, s" different" text,
s" only here" text, s" only in Lean's" text,
s" equal but for numbers in names that Lean makes up" text,
s" equal but for a position note" text,
s" equal but for a made-up number in a name that is quoted in it" text,
s" equal but for the place of a panic" text,
s" equal but for a made-up number in its own name" text,
texts-end constant cmp-texts
: j-name ( name -- ) spelled jw jw-string ;
: j-how ( how loose? -- )
  over cmp-keys texts-at jw jw-key  compared  jw jw-open-object
  swap s" constants" j-n  s" first" jw jw-key jw jw-open-array
  ['] j-name array-each  jw jw-close-array jw jw-close-object ;
: j-hows ( loose? key-addr key-u -- ) {: loose? a u :}
  a u jw jw-key jw jw-open-object  #cmp 0 do i loose? j-how loop  jw jw-close-object ;
\ A LeanForth text is another text than the Lean file: other parentheses, for one, and
\ Lean counts those in the names it makes up; and other places of what it notes the place
\ of. For a Lean file such a difference is a fault.
: leans? ( -- flag ) lf-file? if compared-alike? else compared-same? then ;
\ (A final run's report goes into a list that is the same on every machine: no path.)
: compared-file ( -- c-addr u ) el el-olean 2@ final-run? if file-part then ;
: j-comparison ( -- ) j-open compared-file s" comparedWith" j-text ;
: j-import-texts ( leans? key-addr key-u -- )
  jw jw-key jw jw-open-array
  compared-imports [: string-text jw jw-string ;] array-each  jw jw-close-array ;
: j-imports ( -- )
  jw jw-open-object  false s" onlyHere" j-import-texts
  true s" onlyInLean" j-import-texts  jw jw-close-object ;
: j-inits ( -- )   \ only where the lists differ
  compared-inits inits-one = if exit then  s" initialize" jw jw-key
  compared-inits inits-other = if s" other" else s" notCompared" then jw jw-string ;
: j-compared ( -- )
  j-comparison  s" same" jw jw-key leans? jw jw-bool
  imports-same? 0= if s" imports" jw jw-key j-imports then
  imports-relisted? if s" importsListedOtherwise" jw jw-key true jw jw-bool then
  j-inits  false s" checked" j-hows  true s" unsafeOrPartial" j-hows  j-close ;
: j-uncompared ( c-addr u -- ) j-comparison s" notCompared" j-text j-close ;
: .comparison ( -- ) ." compared with " compared-file .text ;
\ Names, of n (past names-most only the first are kept).
: .names ( n names -- )
  ."  (" 0 over [: spelled .item ;] array-each nip  over < if ." , ..." then drop ." )" ;
: .import-texts ( leans? -- )
  compared-imports dup array-size dup .decimal
  if ."  (" 0 swap [: string-text .item ;] array-each drop ." )" else drop then ;
: .relisted ( -- )
  ."   the imports are those of Lean's file, listed otherwise (order, or one twice): "
  ." a file that imports this one can find other instances first" cr ;
: .imports ( -- )   \ only where the lists differ
  imports-relisted? if .relisted then  imports-same? if exit then
  ."   the imports are not those of Lean's file: only here: " false .import-texts
  ." ; only in Lean's: " true .import-texts cr ;
: .inits-how ( how -- )
  inits-other = if ." is not Lean's: another function fills a constant, or another order"
  else ." could not be read, and is not compared" then ;
: .inits ( -- )   \ only where the lists differ
  compared-inits dup inits-one = if drop exit then
  ."   what @[init] and initialize leave " .inits-how cr ;
: .how ( how loose? -- )
  {: how loose? :} how cmp-texts texts-at type ." : "
  how loose? compared over .decimal
  over 0= how cmp-equal = or if 2drop else .names then ;
\ (The classes from the renumbered on are named only where there are some.)
: how-shown? ( how loose? -- flag )
  over cmp-renumbered < 0= if compared drop 0<> else 2drop true then ;
: .hows ( loose? -- ) {: loose? :}
  #cmp 0 do i loose? how-shown? if i if ." ; " then i loose? .how then loop cr ;
: loose# ( -- n ) 0 #cmp 0 do i true compared drop + loop ;
: but-for+ ( n how c-addr u -- n' )   \ n: how many were told before
  {: n how a u :}  how compared# 0= if n exit then
  n if ."  and" else ." , but" then  a u type  n 1+ ;
: for-names+ ( n -- n' )
  cmp-renumbered s"  for numbers in names that Lean makes up" but-for+
  cmp-noted s"  for position notes" but-for+
  cmp-quoted s"  for such numbers in quoted names" but-for+ ;
: .but-for ( -- )   \ what a text's constants differ in
  0 for-names+  cmp-placed s"  for the places of panics" but-for+
  cmp-renamed s"  for made-up numbers in their own names" but-for+ drop ;
: t-compared ( -- )
  .comparison ." : the file's constants are " leans? 0= if ." not " then  ." all Lean's"
  leans? compared-same? 0= and if .but-for then
  cr  .imports  .inits  ."   " false .hows
  loose# if ."   unsafe and partial, apart: " true .hows then ;
: t-uncompared ( c-addr u -- ) ." not " .comparison ." : " .text cr ;
: uncompared ( c-addr u -- ) ['] j-uncompared ['] t-uncompared reported ;
: own-list ( -- cinfos )
  mk-empty-array el el-own !  [: ( cinfo -- ) counted el el-own held+ ;] own-each
  el el-own @ ;
\ (Handed over, the file's constants are lines and no objects.)
: ?renamed ( flag -- flag )   \ flag: they were compared; of a text
  dup lf-file? and 0= if exit then
  el el-handed @ if handed-inits else told-inits then compare-renamed ;
: compared-with ( imports -- flag )
  el el-handed @ 0= if own-list swap then  main-module el el-olean 2@ msg-new
  el el-handed @ if units-compare-with else compare-with then  ?renamed ;
: compared-now ( -- flag ) imports-of-header ['] compared-with ['] dec finally ;
: compared-all ( -- )
  compared-now 0= if
    exit-malformed cli-code!  compare-why string-text uncompared exit then
  leans? 0= if exit-not-leans cli-code! then
  ['] j-compared ['] t-compared reported ;
: ?compared ( -- ) compare? if compared-all then ;
: ?no-comparison ( -- )
  compare? if s" Lean reported errors" uncompared then ;
\ ---- -o: the module file, when nothing any more can give the file another status.
: j-output ( flag -- )   \ flag: written
  j-open output-file s" moduleFile" j-text  s" written" jw jw-key jw jw-bool ;
: j-part ( n c-addr u -- )
  jw jw-open-object  s" file" j-text  s" bytes" j-n  jw jw-close-object ;
\ Old parts that were put aside: their new names.
: j-olds ( -- )
  output-olds @ 0= if exit then  s" putAside" jw jw-key jw jw-open-array
  output-olds [: string-text jw jw-string ;] held-each  jw jw-close-array ;
: t-olds ( -- )
  output-olds [: ."   an old part was put aside as " string-text .text cr ;] held-each ;
: j-written ( -- )
  true j-output  el el-over-kept @ if s" overKept" jw jw-key true jw jw-bool then
  s" parts" jw jw-key jw jw-open-array
  ['] j-part output-each  jw jw-close-array  j-olds j-close ;
\ (As `lean` leaves it, an older file of that name stays: said, as it can be taken for
\ new.)
: j-unwritten ( c-addr u -- )
  false j-output  s" reason" j-text  s" olderThere" jw jw-key output-there? jw jw-bool
  j-olds j-close ;
: t-part ( n c-addr u -- ) ."   " .text ." : " .decimal ."  bytes" cr ;
: t-written ( -- )
  ." module file written: " output-file .text cr  ['] t-part output-each  t-olds ;
: t-unwritten ( c-addr u -- )
  ." module file not written: " output-file .text ." : " .text
  output-there? if ."  (an older one is still there)" then cr  t-olds ;
: not-written ( c-addr u -- ) ['] j-unwritten ['] t-unwritten reported ;
: ?no-output ( c-addr u -- ) output-here? if not-written exit then  2drop ;
\ The statuses that a finished check may end with and still write: all accepted, also when
\ --compare found other constants than Lean's (what differs is then to be looked at).
: writes? ( -- flag ) cli-worst @ dup 0= swap exit-not-leans = or ;
\ (With seeds that nobody named the best status is 6, and that is why.)
: unwhole-why ( status -- c-addr u )
  exit-not-proved = seeds-unnamed? and
  if s" made with other seeds (--own-seeds DIR says that they are your own)"
  else s" not everything was accepted" then ;
: output-now ( -- )
  output-placed ?dup if cli-code! string-text not-written exit then
  ['] j-written ['] t-written reported ;
: ?written ( -- )
  output-here? 0= if exit then
  writes? if output-now else cli-worst @ unwhole-why not-written then ;

\ ---- The summary and the status.
: reached# ( -- n ) ['] any-slot library# ;
: believed# ( -- n ) ['] believed? library# ;
\ The unsafe and partial ones, for the file's own unsafe code; they prove nothing.
: relaxed# ( -- n ) [: ( d -- flag ) lf-env-relaxed 0<> ;] library# ;
: j-reached# ( n -- )
  s" importedChecked" j-n  relaxed# ?dup if s" importedRelaxed" j-n then ;
: t-relaxed# ( -- )
  relaxed# ?dup if
    ." , " .decimal ."  of them unsafe or partial (relaxed: they prove nothing)" then ;
: counts ( -- checked all ) reached# constants map-size ;
\ (A constant checked that the file cannot see is none of those it could reach.)
: unreached ( -- n ) counts swap - recheck-hidden# + ;
\ Those whose statement was checked in this run and the proof in an earlier one, and the
\ first and the last day of that.
: kept# ( -- n ) ['] ks-stated? library# ;
: day-of ( first last d -- first' last' )
  dup ks-stated? 0= if drop exit then
  row-known row-day {: first last day :}  first day min  last day max ;
: kept-days ( -- first last ) max-n 0 ['] day-of ks-slots-each ;
\ (Of those, the ones that this run's library process checked before: cli/elab-all.fs.)
: .before# ( -- ) ks-before# s" importedCheckedBefore" j-n ;
: j-why-unused ( c-addr u -- ) dup if s" keptNotUsed" j-text else 2drop then ;
: j-not-kept ( -- ) kept-why j-why-unused ;
: j-kept ( -- )
  j-not-kept
  kept-whole# ?dup if s" proofsAskedFor" j-n then
  kept# ?dup 0= if exit then  s" importedKept" j-n
  kept-days swap day>text s" keptFrom" j-text  day>text s" keptTo" j-text ;
: j-counts ( -- )   \ (how many there are is not handed over)
  el el-handed @ if reached# kept# - j-reached# j-kept .before# exit then
  unreached s" importedNotChecked" j-n  counts drop believed# - j-reached#
  el el-module @ if recheck-hidden# s" importedHidden" j-n then
  trusting? if believed# s" importedBelieved" j-n then ;
\ (A tool that counts what was accepted counts nothing of a run that trusted its imports,
\ nor of one with strange seeds: these have names of their own.)
: j-apart# ( shown-addr shown-u made-addr made-u -- )
  {: a u b v :}  0 s" accepted" j-n  el el-shown @ a u j-n
  0 s" acceptedAuxiliary" j-n  el el-made @ b v j-n ;
: j-accepted# ( -- )
  el el-shown @ s" accepted" j-n  el el-made @ s" acceptedAuxiliary" j-n ;
: j-taken# ( -- )
  trusting? if s" acceptedOnTrust" s" acceptedOnTrustAuxiliary" j-apart# exit then
  seeds-strange? 0= if j-accepted# exit then
  s" acceptedWithSeeds" s" acceptedWithSeedsAuxiliary" j-apart# ;
: j-totals ( -- )
  j-taken#
  cli-not-proved @ s" notProved" j-n  el el-relaxed @ s" relaxed" j-n
  el el-refused @ s" refused" j-n  el el-noted @ s" wrongAttempts" j-n ;
: j-code# ( -- )
  bodies-refused @ s" machineCodeRefused" j-n
  code-words @ s" machineCodeWords" j-n
  words-without-room @ s" machineCodeWordsNoRoom" j-n ;
: j-code ( -- )
  s" machineCode" jw jw-key machine-code? jw jw-bool
  machine-code? 0= if exit then
  s" checkerMachineCode" jw jw-key checker-native? jw jw-bool  j-code# ;
: j-report ( -- )
  j-open s" leanforth-elab-report" s" format" j-text s" 0.1" s" version" j-text
  s" final" jw jw-key final-run? jw jw-bool  seeds-word s" seeds" j-text
  el el-trust @ if s" importsTrusted" jw jw-key trusting? jw jw-bool then  j-code ;
: j-summary ( flag -- )   \ flag: Lean reported errors
  j-report s" leanErrors" jw jw-key dup jw jw-bool
  j-text-notes  j-totals 0= if j-counts then
  cli-worst @ s" status" j-n j-close  true el el-ended ! ;
: t-made# ( -- )
  el el-made @ ?dup if ."  and " .decimal ."  more the elaborator made for them" then ;
\ In a run cut short what is not proved is not among the accepted, whose helpers are told
\ first.
: t-unproved# ( -- )
  cli-not-proved @ ?dup 0= if exit then
  cut-short? if ." ; NOT PROVED: " .decimal exit then
  ." , " .decimal ."  of them NOT PROVED" ;
: t-accepted# ( -- )
  accepted-text type ." : " el el-shown @ .decimal ."  declarations"
  cut-short? if t-made# t-unproved# else t-unproved# t-made# then ;
\ (Lean's functions that the generator of machine code gave back: slower, not wrong.)
: t-refused-code ( -- )
  bodies-refused @ ?dup if ." machine code refused, run as Forth: " .decimal
    ."  of Lean's functions" cr then ;
: t-declared ( -- )
  t-accepted#
  el el-relaxed @ ?dup if ." ; relaxed (they prove nothing): " .decimal then
  ." ; refused: " el el-refused @ .decimal
  el el-noted @ ?dup if ." ; wrong attempts Lean went on without: " .decimal then cr ;
: t-believed ( -- )
  ." imported constants: " counts drop dup .decimal ."  reached; " believed# tuck -
  .decimal ."  checked as the file sees them" t-relaxed#
  ." , " .decimal ."  believed, not checked" cr ;
: t-reached ( n -- )
  ." imported constants: " .decimal ."  reached and checked in this run" ;
: .days ( first last -- )
  over day>text type  2dup = if 2drop else ."  to " day>text type drop then
  ."  (UTC)" ;
: t-some-kept ( -- )
  ." imported constants: " reached# dup .decimal ."  reached; " kept# tuck - .decimal
  ."  checked in this run; of " .decimal ."  theorems the statement was checked now and "
  ." the proof in earlier checks, " kept-days .days t-relaxed# cr ;
: t-not-kept ( -- )
  kept-why dup if ." kept proofs not used: " type cr else 2drop then ;
: t-asked-for ( -- )
  kept-whole# ?dup if
    ." kept proofs that the kernel asked for, checked again: " .decimal cr then ;
: t-development ( -- ) ." development run: " ;
: t-to-final ( -- ) ." . For the final check: elab --final FILE" cr ;
: t-kept ( -- )   \ after the counts
  t-not-kept  t-asked-for  kept# ?dup if
    t-development .decimal ."  kept proofs were believed" t-to-final then ;
: t-handed ( -- )
  kept# if t-some-kept else reached# t-reached t-relaxed# cr then t-kept ;
\ (How many the file did not reach is not handed over.)
: t-counts ( -- )
  el el-handed @ if t-handed exit then
  counts drop t-reached  el el-module @ if
    ." , " recheck-hidden# .decimal ."  of them hidden from this file" then  t-relaxed#
  ." ; the other " unreached .decimal ."  were not reached and not checked" cr ;
\ (The note is of a status that a run that trusts its imports never gives.)
: t-summary ( -- )
  .text-notes  t-refused-code  t-declared
  trusting? if t-believed else t-counts cli-not-proved-noted then
  .way-line
  true el el-ended ! ;
: j-ended ( -- ) false j-summary ;
: summary ( -- ) ['] j-ended ['] t-summary reported ;
\ Lean reported errors: nothing is accepted.
: .not-accepted ( -- )
  ." not " accepted-text type ." : Lean reported errors (above); no declaration counts"
  ."  as " accepted-text type cr ;
: t-errors ( -- )
  .not-accepted
  cli-worst @ exit-undecided = if
    ." LeanForth does not support part of this file yet; that can be what caused them" cr
  then  true el el-ended ! ;
: j-errors ( -- ) true j-summary ;
: errors ( -- )
  el el-refused @ el el-operations @ or 0= if exit-rejected cli-code! then
  ?no-comparison  s" Lean reported errors" ?no-output
  ['] j-errors ['] t-errors reported ;
: ?broken ( -- )
  ks-broken? if
    s" the kernel's session stopped: nothing counts as accepted" exit-fault fail then ;
\ A file without the header: its imports beside what their modules hold. (Never after pass
\ 2: mp-start lets go of the files that it read, whose constants the session still holds.
\ Without a session there was no pass 2.)
: ?paired ( -- )
  el el-module @ kss-open? and if exit then
  el el-final @ el el-env @ imports-paired ok? 0= if ?imports-changed unreadable then ;
\ What is asked of the imports' slots, by how they were checked.
: import-rule ( -- xt )
  el el-module @ 0= if ['] imports-whole exit then
  trusting? if ['] imports-shown else ['] imports-real then ;
: all-settled ( -- )
  el el-handed @ if units-settle exit then
  ?paired  el el-env @ import-rule el el-public @ settle 0= if unreadable then ;
\ (Without the view no slot can be read: axioms-each then throws, never says accepted.
\ Without a session no declaration was checked, but the public part can have constants.)
: accepted-all ( -- )
  kss-open? if lf-env-view drop then  all-settled
  el el-handed @ if ?handed-readable else ?readable then
  ['] final-one ks-each  ['] stray-one strays-each  audit-all
  ?compared ?written summary ;
\ (A second lock: no verdict in a run that did not compare the seeds.)
: ?seeds-compared ( -- )
  el el-seeds-are @ ?exit
  s" internal fault: the seeds were not compared with the known ones" exit-fault fail ;
\ (What rests on trust is no full check, nor is what seeds that nobody named made of the
\ file: 6 at best, whatever it holds.)
: in-doubt? ( -- flag ) trusting? seeds-unnamed? or ;
: report ( -- )
  ?seeds-compared  .begin  in-doubt? if exit-not-proved cli-code! then
  ?undisturbed all-refused ?broken  no-errors? if accepted-all else errors then ;

\ (Asked last, so that what the checks rejected is told and gives the status.)
: text-imports-kept? ( -- flag )
  el el-handed @ if handed-text-imports? else text-imports-now? then ;
: ?text-imports ( -- )
  no-errors? if text-imports-kept? else true then ?exit  imports-changed ;

\ ---- The command.
\ --times: a line for each part, whatever became of the file, after all else.
texts-begin
texts+ seeds imports leanCode importedConstants ownConstants
texts+ importedConstantsAgain ownConstantsAgain rest
texts-end constant times-keys
texts-begin
s" the seeds" text, s" the imports" text, s" Lean's code" text,
s" imported constants" text, s" the file's own" text,
s" imported constants, second check" text, s" the file's own, second check" text,
s" the rest" text,
texts-end constant times-texts
\ The k-th line's part: the rest last. How many constants it checked, or -1.
: line-part ( k -- part ) 1+ #times-parts mod ;
: part-checked# ( part -- n )
  dup part-imported < if drop -1 else part-imported - cells el el-checked + @ then ;
\ The second check's parts only for a file with one.
: line? ( k -- flag )
  line-part part-own > if el el-module @ trusting? 0= and else true then ;
: ms ( us -- n ) 500 + 1000 / ;
: j-line ( k -- )
  dup line-part jw jw-open-object
  swap times-keys texts-at s" part" j-text
  dup times-part swap ms s" cpuMs" j-n ms s" wallMs" j-n
  part-checked# dup 0< if drop else s" constants" j-n then  jw jw-close-object ;
\ The module files that workers read ahead, and how many of them Lean asked for.
: j-ahead ( -- )
  s" filesAhead" jw jw-key jw jw-open-object
  loaded# s" ready" j-n  loaded-used# s" taken" j-n  jw jw-close-object ;
: t-ahead ( -- )
  loaded# ?dup 0= if exit then
  ."   module files read by workers: " .decimal ." , used: " loaded-used# .decimal cr ;
: j-times ( -- )
  j-open s" times" jw jw-key jw jw-open-array
  #times-parts 0 do i line? if i j-line then loop  jw jw-close-array  j-ahead j-close ;
: .pair ( cpu wall -- ) swap 0 us>seconds type ."  s, " 0 us>seconds type ."  s" ;
: t-line ( k -- )
  ."   " dup times-texts texts-at type ." : "  line-part dup times-part .pair
  part-checked# dup 0< if drop else ."  (" .decimal ."  constants)" then cr ;
: both+ ( n1 n2 m1 m2 -- n1+m1 n2+m2 ) {: m1 m2 :} m2 + swap m1 + swap ;
: total ( -- cpu wall ) 0 0 #times-parts 0 do i times-part both+ loop ;
: t-times ( -- )
  ." times, processor and wall:" cr
  #times-parts 0 do i line? if i t-line then loop ."   in all: " total .pair cr  t-ahead ;
: ?times ( -- ) times? 0= if exit then  times-lap ['] j-times ['] t-times reported ;

\ A file that ends the process itself: what it did after is Lean's to say.
: code-ended ( u8 -- ) drop s" the file ended the process itself" exit-undecided fail ;
\ (The constants are counted for --times also when the elaboration stopped.)
: first-check ( -- )
  [: ['] elaborated part-lean during ;] catch  0 checked!  throw ;
\ The file of el elaborated, checked and reported; a status that is not 0 is thrown.
: elab-file ( -- )
  ['] code-ended io-exit!  first-check
  ?rechecked  ?text-imports  0 io-exit!  report  cli-worst @ ?dup if elab-stop then ;
defer elab-all ( -- )
defer elab-final ( -- )   \ cli/final-run.fs's
defer elab-kept ( -- )    \ cli/elab-kept.fs's
defer kept-default ( -- ) \ the same's: what a run without a switch does
defer ?plain-options ( -- )   \ cli/final-run.fs's: none that this way has no use for
: elab-one ( -- )
  ?plain-options ?olean ?text-file output-numbered ?output
  ['] seeds-loaded part-seeds during elab-file ;
: elab-cli ( -- )
  s" LEANFORTH_SEEDS" getenv el el-seeds 2! cli-start command-line
  kept-default
  keeps? if elab-kept exit then  final-one? if elab-final exit then
  el el-all @ if elab-all else elab-one then ;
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
  s" tasks wait and no task is left to run that could end a wait (a deadlock;" msg-new
  s"  Lean may end where none waits for the task)" msg+ undecided ;
: crowded? ( code -- flag ) [rt] rt-many-waits = ;
: crowded ( -- n )
  s" too many tasks wait at once for LeanForth to give each its stacks" msg-new why!
  exit-limit ;
: uncompiled ( -- n )
  s" the file runs Lean code that LeanForth cannot compile" msg-new undecided ;
\ (After a fault, or a list of axioms that has no room, no count speaks of what was told
\ before it.)
: uncounted ( -- )
  0 el el-shown !  0 el el-made !  0 el el-relaxed !  0 el el-refused !
  0 el el-noted !  0 cli-not-proved ! ;
\ A body of the seeds that cannot be read, found when the run first needed it (il/load.fs
\ names it on standard error): the seeds are at fault, and nothing of the file counts.
: bad-seed ( outcome -- n )
  s" a seed file has a body that is malformed or too large; nothing of the file counts"
  msg-new why!  elab-body-status ;
: uncaught ( code -- n )
  s" uncaught exception: " msg-new swap caught-text string-text msg+
  s" ; nothing of the file counts" msg+ why! exit-fault ;
: fault ( -- n )
  s" internal fault; nothing of the file counts" msg-new why! exit-fault ;
\ A stopped kernel session says nothing any more, in a run that stops as in one that ends.
: ?session-stopped ( n -- n' )
  dup exit-undecided = ks-broken? and 0= if exit then
  drop el el-why @ counted
  s" ; and the kernel's session stopped: nothing counts as accepted" msg+
  why! exit-fault ;
: told-apart? ( code -- n true | code false )   \ what the run cannot do
  dup deadlocked? if drop deadlock true exit then
  dup crowded? if drop crowded true exit then
  false ;
: status-of-throw ( code -- n )
  elab-code? if exit then  dup missing-word? if drop word-missing exit then
  dup uncompiled? if drop uncompiled exit then
  told-apart? if exit then
  seed-thrown if bad-seed exit then  dup rt-exception = if uncaught else drop fault then ;
\ A disturbed check goes before all others: its records are not to be read.
: status-of-stop ( code -- n ) pin-broken? if drop disturbed else status-of-throw then ;
\ What the kernel had accepted until then. A file with a `module` header has only its
\ first check then, which gives no verdict; one stopped when it was done (?own-header,
\ ?text-imports) counts for nothing. (Nor is a slot of a stopped session read:
\ ?session-stopped.)
: partial? ( n -- flag )
  exit-undecided = kss-open? and  el el-module @ no-errors? or 0= and ;
\ A name that was refused and then added otherwise (not an example's: they share one):
\ in a run cut short only the refusal is told, as the file's last word on the name is not
\ known.
: withheld? ( cinfo -- flag )
  dup refused-name? swap dup stand-in? swap info-name example? or 0= and ;
: stopped-one ( d cinfo -- ) dup withheld? if 2drop else held-one then ;
: j-told ( -- ) s" leanErrorsShown" jw jw-key el el-told @ jw jw-bool ;
: stop-text ( -- c-addr u )
  el el-why @ ?dup if string-text else s" the seeds could not be loaded" then ;
: j-stopped ( partial? -- )
  j-report stop-text s" stopped" j-text  j-told  j-totals
  if reached# j-reached# then
  cli-worst @ s" status" j-n j-close ;
: t-untold ( -- )
  el el-told @ if exit then
  ." Lean's own messages were not printed: its errors, if any, are not known" cr ;
: t-cut-short ( -- )
  ." stopped early: this is what was checked until then, not the whole file" cr t-untold ;
: t-stopped ( partial? -- )
  0= if exit then  t-cut-short t-declared
  ." imported constants: " ['] any-slot library# .decimal
  ."  reached and checked in this run" t-relaxed# cr .way-line ;
\ (Once the report has begun a new line is begun: a fault may have cut one off.)
: .why ( -- )
  el el-begun @ if cr else .begin then  json? if exit then
  el el-why @ ?dup if ." error: " string-text type cr then ;
\ (Of a file that trusts its imports: what rests on them has no verdict before its end.)
: ?trust-stopped ( n -- )
  exit-undecided <> trusting? 0= or json? or if exit then
  ." stopped early: only what was refused until then is told" cr  t-untold t-declared ;
: stop-uncompared ( -- ) compare? if s" the run stopped early" uncompared then ;
: stopped-ones ( -- ) lf-env-view drop ['] stopped-one ks-each ;
: stop-unwritten ( -- ) s" the run stopped early" ?no-output ;
: stop-refused ( n -- )
  exit-undecided = if all-refused stop-uncompared then ;
: .stop ( n -- )
  dup exit-undecided <> if uncounted then  dup cli-code!  .why
  dup stop-refused  stop-unwritten  dup ?trust-stopped  partial? dup if stopped-ones then
  ['] j-stopped ['] t-stopped reported ;
\ (A fault in that report is said, and is the status.)
: stopped ( code -- n )
  status-of-stop el el-ended @ if exit then  ?session-stopped
  ['] .stop catch if drop fault .stop then  cli-worst @ ;
\ ---- A report for another process: the line of --packed, the report's JSON lines, and
\ last that line's text again with the status and the report in a few words.
: stopped-mark ( -- c-addr u ) s" stopped: " ;   \ final-run.fs knows such a run by it
: .stopped ( -- ) stopped-mark type stop-text .text ;
: .not-leans ( -- )   \ the lines that alone can make the status 2
  el el-operations @ ?dup if
    ." ; not supported, or can differ from Lean: " .decimal
    ." , the first: " el el-cause @ string-text .text then ;
: .own-short ( -- )
  cut-short? el el-told @ 0= or if .stopped exit then
  no-errors? 0=
  if ." Lean reported errors; no declaration counts as accepted" .not-leans exit then
  t-accepted# ." ; refused: " el el-refused @ .decimal .not-leans ;
: .in-short ( -- ) el el-short @ ?dup if string-text type else .own-short then ;
\ (The status does not show that an answer lacks binder names: the line itself, then.)
: also-bare ( c-addr u -- ) ." ; " .bare ;
: .also-bare ( -- ) el el-bare @ if ['] also-bare kernel-bare-each then ;
: .packed-end ( -- )
  el el-mark 2@ type space cli-worst @ .decimal space .in-short .also-bare cr ;
: ?packed-end ( -- ) packed? if .packed-end then ;
: run-ended ( code -- n ) dup if stopped then ?packed-end ;
: reported-run ( xt -- n ) catch run-ended ;

\ ---- The two halves of a check whose verdict another process gives (cli/elab-all.fs; ADR
\ 0025, D1). The first runs the file's code and hands over what it declares; the second,
\ in a process that ran none of it, checks that and reports.
: unwritten ( -- )   \ (the words of a second check that cannot begin, ?rechecked)
  ?imports-changed
  recheck-why ?dup if string-text cl-outcome outcome>code fail then  unreadable ;
:noname ( -- n ) bodies-refused @ ; is bodies-now
: handed-over ( slab -- )
  {: slab :}  elaborated ?undisturbed ?broken  el el-env @ if ?paired ?readable then
  el el-final @ el el-env @ el el-public @ slab units-write 0= if unwritten then ;
: handed-stop-over ( slab code -- )
  over slab-clear  status-of-stop ?session-stopped {: slab n :}
  el el-why @ n el el-told @ slab units-stopped ;
lf-bridge set-current
: elab-imports ( -- ) file-text header-syntax 1 syntax-imports mp-imports-only ;
lf-bridge-private set-current
: handed-checked ( xt -- )
  el el-module @ units-check {: outcome :}  outcome ok? if exit then
  recheck-why string-text outcome outcome>code fail ;
\ The text of the first half, read; and that half's stop, which is this one's too.
: ?handed ( c-addr u -- )
  units-read ?exit
  s" the file's process did not say all that it declares" exit-fault fail ;
: ?handed-stop ( -- )
  handed-stop dup 0= if 2drop exit then
  swap counted why! handed-told? el el-told ! elab-stop ;
: bodies-handed ( -- ) handed-bodies bodies-refused +! ;
: handed-report ( c-addr u xt -- )
  {: xt :}  ?handed  handed-notes!  bodies-handed  statements-handed
  true el el-elaborating !  ?handed-stop  file-text header-read!
  true el el-told !  handed-finished? if xt handed-checked then  ?text-imports
  report  cli-worst @ ?dup if elab-stop then ;
lf-bridge set-current
\ In a process that goes on from one whose own first half began (warm's attempts): what
\ was counted in bodies-refused since then is handed over too.
: elab-first-goes-on ( slab -- )
  {: slab :}  true el el-handed !  ['] code-ended io-exit!
  slab ['] handed-over catch ?dup if nip slab swap handed-stop-over then
  io-flush-all ;
\ (What was counted before the two halves, the second one tells.)
: elab-first-half ( slab -- ) 0 bodies-refused !  elab-first-goes-on ;
\ xt ( -- ) reads the modules that the file imports (elab-imports), by mp-imports.
: elab-second-half ( c-addr u xt -- n )
  true el el-handed !  ['] handed-report catch dup if nip nip nip then run-ended ;
\ What the caller of leanforth has open is no business of the file's code: the launcher's
\ first word closes it (as a copy does, lib/copies.fs), but what a word of the command
\ line names, /dev/fd/N or /proc/self/fd/N, as the shell does for <( COMMAND ).
: fd-named ( c-addr u -- n | -1 )
  2dup s" /dev/fd/" string-prefix? if 8 /string else
    2dup s" /proc/self/fd/" string-prefix? if 14 /string else drop 0 then then
  field-number 0= if -1 then ;
: asked-fd? ( x fd -- flag )
  nip false argc @ 0 ?do over i arg fd-named = or loop nip ;
: caller-shut ( -- ) process-copies? if 0 ['] asked-fd? fds-shut-but then ;
defer ?text-told ( n -- n' )  ' noop is ?text-told   \ -o: what became of the text
: elab-run ( -- n ) ['] elab-cli reported-run ?text-told ?times 100 + ;
\ bin/leanforth convert FILE.lean -o FILE.lf: the same, and -o must be there.
: convert-run ( -- n ) true el el-convert !  elab-run ;
\ bin/leanforth check FILE.lf: elab --final of the text (docs/user/COMMAND_LINE.md).
: text-check-run ( -- n )
  true el el-check !  ['] check-usage el el-usage !  elab-run ;
bridge-close
base !
