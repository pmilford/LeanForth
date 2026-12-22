\ bin/leanforth elab [--lean-path DIR]... [--seeds DIR] [--json] FILE.lean: a Lean file
\ elaborated by Lean 4.35.0's own front end, run as Forth words (src/il, from the seeds),
\ its declarations checked by LeanForth's kernel as Lean's code adds them
\ (bridge/add-decl.fs), each with every imported constant it needs, and the report
\ (docs/user/ELAB.md). The front end is untrusted. A declaration is reported as accepted
\ only when the kernel's own slot of it is accepted in this run; its axioms and the
\ imported constants it rests on are read from the kernel's slots.
\
\ What is reported, after Lean's own messages:
\   - every declaration the kernel accepted that the file's final environment holds, and
\     each `example`; those the elaborator made (names such as foo.match_1) only counted;
\   - every declaration refused, also when Lean's code went on after the refusal;
\   - every constant of the final environment that no accepted slot holds (the end audit:
\     Lean code can put a constant into its map without asking the kernel);
\   - how many imported constants were checked in this run, and how many were not.
\ The exit status is cli/tally.fs's most severe code of these: a refusal's own; an audited
\ constant 2; an accepted declaration that depends on an axiom outside the allowlist 6
\ (sorry too); Lean's error messages 1 when nothing was refused (a refusal shows as such a
\ message, so the file's other errors then do not change the status: 0 is never given); 5
\ when a check stopped the kernel's session. So 0 is given only when Lean reported no
\ error, nothing was refused, the audit found nothing and nothing rests on such an axiom.
\ A file with a `module` header is refused (2): Lean gives it imports without their proofs.
\ A file that ends the process itself (IO.Process.exit) gives 2, never its own status.
\
\ Options: --seeds DIR is the folder of init.seed, std.seed and lean.seed
\ (docs/development/SEED.md; LEANFORTH_SEEDS without it); --lean-path DIR, the folder of
\ the module files an import reads, is the launcher's (scripts/leanforth-run.sh); --json
\ prints Lean's messages as `lean --json` does and the report as one JSON object a line
\ (schemas/elab-report-0.1.schema.json).
\
\ Entry: elab-run ( -- n ) the command line run; the exit status plus 100.
\ State: one context record, el; the tally's (cli/tally.fs), the refusals of add-decl.fs.

base @ decimal
require ../lib/slab.fs
require ../lib/decimal.fs
require ../lib/json-write.fs
require ../lib/module.fs
require ../core/axiom-allowlist.fs
require ./tally.fs
require ../bridge/add-decl.fs
require ../il/run.fs

\ ---- The words of `run` this command shares: the seeds loaded and initialised, the stop.
lf-il-private order+
: elab-loader ( -- rn ) new-run ;
: elab-seed ( c-addr u rn -- ) load-one ;
: elab-ready ( rn -- ) ready lean-code-seal ;
: elab-stop ( n -- ) stop ;
: elab-status ( code -- n ) status ;
previous

bridge-open
import: read-file IO.FS.readBinFile
import: io-error-text IO.Error.toString
import: header-of Lean.parseImports'
import: module-of-file Lean.moduleNameOfFileName
import: path-from-env Lean.addSearchPathFromEnv
import: path-ref Lean.searchPathRef
import: initializers-on Lean.enableInitializersExecution
import: options-empty Lean.Options.empty
import: option-async Lean.Elab.async
import: option-or Lean.Option.setIfNotSet._at_.Lean.Elab.runFrontend.spec_0
import: run-frontend Lean.Elab.runFrontend
import: user-name Lean.privateToUserName
import: internal-name? Lean.Name.isInternalDetail
lf-bridge-private set-current
begin-structure /el
  field: el-json            \ true: --json
  2 cells +field el-seeds   \ the seeds' folder
  2 cells +field el-file    \ FILE.lean
  field: el-env             \ the final Environment's kernel environment, or 0
  field: el-made            \ accepted declarations the elaborator made
  field: el-shown           \ accepted declarations shown
  field: el-rejected  field: el-unchecked
  /slab +field el-marks     \ per slot: a byte, true once reached
  /slab +field el-todo      \ slots reached, their dependencies not yet
end-structure
/el context-record: el
: json? ( -- flag ) el el-json @ ;
: fail ( c-addr u n -- ) >r ." error: " type cr r> elab-stop ;
: no-options ( -- 0box ) 0 box ;

\ ---- The command line.
: usage ( -- )
  s" usage: leanforth elab [--lean-path DIR] [--seeds DIR] [--json] FILE.lean"
  exit-malformed fail ;
: value-arg ( -- c-addr u ) next-arg dup 0= if usage then ;
: one-option ( c-addr u -- )
  2dup s" --json" compare 0= if 2drop true el el-json ! exit then
  s" --seeds" compare if usage then value-arg el el-seeds 2! ;
: file-arg ( c-addr u -- ) el el-file 2@ nip if usage then el el-file 2! ;
: option? ( c-addr u -- flag ) 1 min s" -" compare 0= ;
: command-line ( -- )
  s" LEANFORTH_SEEDS" getenv el el-seeds 2!
  begin next-arg dup while 2dup option? if one-option else file-arg then repeat 2drop
  el el-file 2@ nip 0= if usage then ;

\ ---- The seeds.
texts-begin texts+ /init.seed /std.seed /lean.seed
texts-end constant seed-files
: seed-path ( k -- s ) el el-seeds 2@ msg-new rot seed-files texts-at msg+ ;
: seeds-loaded ( -- )
  el el-seeds 2@ nip 0= if
    s" no seeds: give --seeds DIR (docs/development/SEED.md)" exit-malformed fail then
  elab-loader 3 0 do i seed-path string-text 2 pick elab-seed loop elab-ready ;

\ ---- The file, elaborated.
: file-name ( -- s ) el el-file 2@ msg-new ;
: world ( -- 0box ) 0 box ;
: io-failed ( r code -- )
  ." error: " swap 0 ctor-get counted io-error-text string-text type cr elab-stop ;
: io-value ( r code -- x ) over io-result-is-ok if drop io-result-take-value else io-failed then ;
: file-text ( -- s ) file-name world read-file exit-malformed io-value decode-lossy-utf8 ;
\ Lean.ModuleHeader's isModule; a header Lean cannot read is left to the front end.
: module-header? ( s -- flag )
  counted file-name world header-of dup io-result-is-ok
  if 0 ctor-get 1 cells ctor-get-uint8 0<> else drop false then ;
: ?module ( s -- s )
  dup module-header? if s" a file with a `module` header is not supported yet: Lean gives it "
    msg-new s" its imports without their proofs" msg+ string-text exit-undecided fail then ;
\ The options `lean` starts with, but every declaration added in the command's own task.
: options ( -- o ) options-empty counted option-async counted 0 option-or ;
: main-module ( -- name )
  file-name no-options world module-of-file dup io-result-is-ok
  if io-result-take-value else drop s" _stdin" dotted then ;
: search-path ( -- )
  0 box world path-from-env exit-malformed io-value path-ref swap world st-ref-set drop ;
1025 constant trust-level   \ lean's: believer + 1
\ runFrontend: no .olean or .ilean written, no plug-ins, statistics, set-up or snapshots.
: front-end ( s -- r )
  options file-name main-module trust-level no-options no-options json? 1 and
  mk-empty-array mk-empty-array 0 no-options no-options no-options no-options world
  run-frontend ;
: final-kenv ( opt -- kenv | 0 ) option-held dup if to-kernel-env then ;
: elaborated ( -- )
  file-text ?module world initializers-on drop search-path
  front-end exit-fault io-value finalize-task-manager final-kenv el el-env ! ;

\ ---- What a declaration rests on: the library slots its slot reaches, blocks whole.
: marked? ( d -- flag ) el el-marks slab-at c@ 0<> ;
: reach-one ( d -- )
  dup marked? if drop exit then 1 over el el-marks slab-at c! el el-todo slab-push ?room ;
: same-block? ( first d -- flag )
  dup lf-input-count < if lf-env-first-of = else 2drop false then ;
: reach ( d -- )
  lf-env-first-of dup begin 2dup same-block? while dup reach-one 1+ repeat 2drop ;
: reach-deps ( d -- )
  lf-env lf-env-slot dup lf-slot-count @ 0 ?do i over lf-dep-at reach loop drop ;
: marks-new ( -- )
  el el-marks slab-free 1 dup slab-limit-max el el-marks slab-init ?room
  lf-input-count el el-marks slab-zeroed ?room ;
: library-marked ( -- n )
  0 lf-input-count 0 ?do i marked? if i ks-library? if 1+ then then loop ;
: imported# ( d -- n )
  marks-new reach begin el el-todo slab-count while el el-todo slab-pop reach-deps repeat
  library-marked ;

\ ---- The report: a line for each declaration, as text or as a JSON object.
4 0 json-writer: el-writer
: jw ( -- writer ) el-writer ;
: j-open ( -- ) ['] type jw jw-start jw jw-open-object ;
: j-close ( -- ) jw jw-close-object jw jw-end drop cr ;
: j-text ( c-addr u key-addr key-u -- ) jw jw-key jw jw-string ;
: j-n ( n key-addr key-u -- ) jw jw-key jw jw-n ;
: j-flag ( flag key-addr key-u -- ) jw jw-key jw jw-bool ;
: example? ( name -- flag ) s" " msg-new swap msg-name+ string-text s" _example" compare 0= ;
\ A name as the file writes it: an example's, a private one without its module.
: shown ( name -- c-addr u )
  dup example? if drop s" example" exit then
  counted user-name s" " msg-new swap msg-name+ string-text ;
: comma ( n -- ) if ." , " then ;
\ xt ( k name-addr name-u flag -- ) on each axiom slot d rests on, flag: not allowlisted.
variable axiom#
defer axiom-do ( c-addr u flag -- )
