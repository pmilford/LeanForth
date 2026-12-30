\ Whole runs of elab with seeds that LeanForth does not know (ADR 0040), with the
\ double of Lean's front end and the three small seeds: their pins are changed, not they.
\ Included in elab.fs after elab-runs.fs and elab-warm-runs.fs, whose words are used. With
\ the real seeds: tests/elab/elab_seeds.py; warm's are in elab-warm-runs.fs.
' settled is before-run
: own-named ( -- ) true el el-own-seeds ! ;
: said-strange? ( word-addr word-u -- flag )   \ the report's second line begins with it
  s\" ---- LeanForth's report ----\n" 2swap s+ told? ;

\ ---- One file, with each of the three seeds; the known ones say nothing.
: good-run ( -- n f1 f2 f3 )
  s" good.lean" begun{ arg+ ran$  s" OTHER SEEDS: " said-strange?
  s\" \naccepted with other seeds: 3 declarations; refused: 0\n" told?  s" : accepted;" told? ;
T{ good-run -> 0 false false true }T
T{ 0 ' good-run strangely  1 ' good-run strangely  2 ' good-run strangely
   -> 6 true true false 6 true true false 6 true true false }T
T{ good-run -> 0 false false true }T
: own-run ( -- n f1 f2 f3 )
  s" good.lean" begun{ own{ arg+ ran$  s" OWN SEEDS (--own-seeds): " said-strange?
  s\" \naccepted with own seeds: 3 declarations; refused: 0\n" told?  s" OTHER SEEDS" told? ;
T{ 2 ' own-run strangely -> 0 true true false }T
T{ own-run -> 0 false false false }T   \ (its own folder, and the known seeds)
\ As JSON: no line says accepted alone, nor that something is proved.
: json-run ( c-addr u -- n seeds? )   \ and whether the report has that word of the seeds
  2>r s" good.lean" begun{ s" --json" arg+ arg+ ran$
  s\" \"final\":false,\"seeds\":\"" 2r> s+ s\" \"," s+ told? ;
: json-bare? ( -- f1 f2 ) s\" \"verdict\":\"accepted\"" told?  s\" \"proved\":true" told? ;
T{ s" known" json-run json-bare? -> 0 true true true }T
T{ s" other" 0 ' json-run strangely json-bare?  s\" \"verdict\":\"accepted with other seeds\"" told?
   -> 6 true false false true }T
\ --kept: the hash is the one that was made for whose proofs they are.
: kept-run ( -- n f ) s" good.lean" kept{ ran$  s" OTHER SEEDS: " said-strange? ;
T{ kept-run  1 ' kept-run strangely -> 0 false 6 true }T

\ ---- The final run takes none but the known ones, whoever names them.
: final-run ( -- n f1 f2 f3 )
  s" good.lean" final{ ran$  s" and tests/cli/elab-seeds/std.seed is another file" told?
  s" accepted" told?  s" said by the file" told? ;
T{ final-run 1 ' final-run strangely -> 0 false true true 4 true false false }T
: final-own ( -- n f ) s" good.lean" final{ own{ s" --final is not given with --own-seeds" refused-as ;
T{ final-own  1 ' final-own strangely -> 4 true 4 true }T
T{ s" good.lean" listed{ s" --final" arg+ own{ s" --final is not given with --own-seeds" refused-as -> 4 true }T

\ (Its JSON says so too, also when the first seeds were right.)
: final-json ( -- n f1 f2 )
  s" good.lean" final{ s" --json" arg+ ran$  s\" \"seeds\":\"other\"" told?  s\" \"seeds\":\"known\"" told? ;
T{ 1 ' final-json strangely -> 4 true false }T
\ Lean's code finds the socket of the system's hash shut.
: ?hash-shut ( -- ) hsh hsh-kept @ if 9 process-end then ;
' ?hash-shut is by-name'
T{ s" good.lean" begun{ arg+ ran$ -> 0 }T
' noop is by-name'

\ ---- A list: each file's report and the list's own.
: list-run ( -- n f1 f2 )
  s\" good.lean\nwrong.lean" listed{ ran$  s" OTHER SEEDS: " said-strange?
  s\" good.lean: accepted with other seeds: 3 declarations" told? ;
T{ list-run  0 ' list-run strangely -> 1 false false 1 true true }T
: list-json ( -- n f1 f2 )
  s" good.lean" listed{ s" --json" arg+ ran$  s\" \"final\":false,\"seeds\":\"other\",\"machineCode\"" told?
  s\" \"final\":false,\"seeds\":\"other\",\"libraryConstants\"" told? ;
T{ list-json  0 ' list-json strangely -> 0 false false 6 true true }T
\ No file of the list is checked a second time for that status.
: again-run ( -- n f )
  s\" good.lean\ngood.lean" listed{ ran$  s" files checked again with all their imports: 0" told? ;
T{ again-run  0 ' again-run strangely -> 0 true 6 true }T
\ A module file is not written then, and the reason is said.
: written-run ( -- n f1 f2 )
  s" good.lean" begun{ s" -o" arg+ s" elab-seeds-out" scratch-file arg+ arg+ ran$
  s" module file not written" told?  s" made with other seeds" told? ;
T{ 0 ' written-run strangely -> 6 true true }T
\ With --separate each file's process compares, and gets the option.
s" LEANFORTH_LAUNCHER" s" tests/cli/elab-all-launcher.sh" 1 setenv drop
: apart{ ( c-addr u -- ) listed{ s" --separate" arg+ ;
T{ s\" strange.lean\ngood.lean" apart{ ran$  s" OTHER SEEDS: " said-strange? -> 0 true }T
T{ s\" good.lean\nstrange.lean" apart{ ran$  s" OTHER SEEDS: " said-strange?
   s" good.lean" apart{ ran$  s" SEEDS" told? -> 0 true 0 false }T
T{ s" strange.lean" apart{ own{ s" --json" arg+ ran$
   s\" \"final\":false,\"seeds\":\"own\",\"files\":1" told? -> 0 true }T
s" LEANFORTH_LAUNCHER" unsetenv drop

\ ---- Seeds that are cut short or gone: no verdict, and what is known of them.
s\" lfseed 2 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc cut\nM Cut.A 0\n" bad-init$ written
: bad-run ( -- n ) s" good.lean" begun{ s" --json" arg+ s" --seeds" arg+ bad-seeds$ arg+ arg+ ran$ ;
T{ bad-run  s\" \"seeds\":\"other\"" told?  s\" \"stopped\":\"" told?  s\" \"accepted\":0" told?
   -> 4 true true true }T
bad-init$ delete-file throw
T{ bad-run  s\" \"seeds\":\"not read\"" told?  s\" \"accepted\":0" told? -> 4 true true }T

' noop is before-run
