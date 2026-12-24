\ Unit tests of the second check that goes on in the library's session (ADR 0025, stage B):
\ bridge/library-plan.fs, taken.fs and units-check.fs together. The first part is
\ recheck.fs's tests whole, each file checked over a library checked before.
: by-hand-over ( -- ) ;
: by-library ( -- ) ;
include recheck-cases.fs
cr runs @ . .( files, ) stood @ . .( stood, ) went-on @ . .( went on in the session)
T{ stood @ 20 > went-on @ 20 > -> true true }T

\ ---- What a slot of the library may stand for in one file, when other files of the run
\ import other constants of the same names. The world is P: A an axiom, hidA : A an axiom,
\ hidT : A := hidA; the file's t : A := hidT. X is a module that the file does not import,
\ and what X's importers need was checked first.
: over-Base ( mod -- imports ) import-of 1 exprs  s" Base" nm import-of array-push ;
: X-known ( cinfos -- ) mk-empty-array swap 0 md-of  s" X" nm swap mp-known ;
: X-planned ( -- ) s" X" nm over-Base planned ;
: P-planned ( -- ) s" P" nm over-Base planned ;
: run-of ( modules-xt plans-xt -- ) is more-plans is more-modules ;
: t-world ( -- ) real-hidT as-hidT  s" t" by-hidT adds ;
: good-file ( -- outcome code ) t-world ends s" t" verdict ;
: owner-of ( c-addr u -- cinfo | 0 ) nm ks-library-of ;
: in-module# ( c-addr u number -- cinfo | 0 ) >r nm r> mp-find-in 0= if 0 then ;
: P's? ( c-addr u -- flag ) 2dup owner-of -rot 0 in-module# = ;
: all-P's? ( -- flag ) s" A" P's? s" hidA" P's? s" hidT" P's? and and ;
: taken# ( -- n ) ks-before# kss-base# - ;
\ Whether the library's way gave the answer of the last file, without falling back.
variable stood-before
: stood? ( -- flag ) stood @ stood-before @ <>  stood @ stood-before ! ;
: file ( -- outcome code flag n ) stood? drop good-file stood? taken# ;

\ With nothing else in the run: all three are taken.
T{ file all-P's? -> outcome-ok 0 true 3 true }T
\ X has another A, and a hidA over it: none of X's is used.
: X-other-A ( -- )
  s" True'" prop 0 ax ci  s" A" prop s" True'" cst 1 def ci  s" hidA" A 0 ax ci  3 exprs X-known ;
' X-other-A ' X-planned run-of
T{ file all-P's? s" t" axioms# -> outcome-ok 0 true 0 true 2 }T
\ X has P's very A, and a hidA of its own: A is taken, hidA is not.
: X-shares-A ( -- ) a-info counted  s" hidA" A 0 ax ci  2 exprs X-known ;
' X-shares-A ' X-planned run-of
T{ file all-P's? -> outcome-ok 0 true 1 true }T
\ X has a theorem of hidT's name and statement that rests on another axiom, cheat: the file
\ has P's, and P's axioms. (hidA, which X does not have, is taken.)
variable X's-hidT
: cheating ( -- cinfo1 cinfo2 ) s" cheat" A 0 ax ci  s" hidT" A s" cheat" cst thm ci dup X's-hidT ! ;
: X-other-T ( -- ) a-info counted cheating 3 exprs X-known ;
' X-other-T ' X-planned run-of
T{ file all-P's? s" t" axioms# s" cheat" owner-of -> outcome-ok 0 true 2 true 2 0 }T
\ X's hidT is another object and the very same theorem, its proof too, over P's own A and
\ hidA (as when X and P import both): it is taken, with all it rests on.
hidA constant P's-hidA   variable same-T
: X-same-T ( cinfo -- )   \ X has A, that hidA, and hidT over it
  s" hidT" A s" hidA" cst thm ci dup same-T !  a-info counted -rot 3 exprs X-known ;
: P-over ( hidT -- )
  >r world{ P main-P a-info ref P's-hidA ref r> 3 md-part module+  s" t" by-hidT adds ;
: same-file ( -- outcome code flag n )
  stood? drop  real-hidT P-over ends s" t" verdict stood? taken# ;
: X-same ( -- ) P's-hidA counted X-same-T ;
' X-same ' X-planned run-of
T{ same-file s" hidT" owner-of same-T @ = s" t" axioms# -> outcome-ok 0 true 3 true 2 }T
\ Not when what it rests on is another constant there, though an equal axiom: only A is taken.
: X-differs-below ( -- ) s" hidA" A 0 ax ci X-same-T ;
' X-differs-below ' X-planned run-of
T{ same-file s" hidT" owner-of same-T @ = -> outcome-ok 0 true 1 false }T
\ The file has a theorem hidT of its own, which rests on the import's by way of w: the
\ import's is hidden from it, though its slot is X's object. Refused, as without a library.
: w ( -- cinfo ) s" w" A s" hidT" cst thm ci ;
: loop-file ( -- outcome code )
  world{ P a-info ref P's-hidA ref s" w" A 0 ax ci 3 md-part
  a-info ref P's-hidA ref real-hidT w 4 md-part module+
  s" hidT" A s" w" cst thm adds  ends s" hidT" verdict ;
' noop ' noop run-of
T{ loop-file -> outcome-ok 1 }T
' X-same ' X-planned run-of
T{ loop-file -> outcome-ok 1 }T
\ A file that imports P and then Q, which has that theorem. P's was checked first. Which of
\ the two Lean's environment names is the one checked, as without a library: P's is taken, or
\ Q's is checked anew (a slot taken for its name alone would give the file P's axioms).
: P-Q-world ( home -- )
  real-hidT as-hidT  s" Q" nm seen-hidT 1 md-part  cheating 2 md-part module+
  s" hidT" home-is  s" t" by-hidT adds ;
: P-or-Q ( home -- outcome code flag cinfo )
  stood? drop P-Q-world ends s" t" verdict stood? s" hidT" owner-of ;
: same-alone? ( -- flag ) s" hidT" owner-of alone drop s" hidT" owner-of = ;
' noop ' P-planned run-of
T{ 0 P-or-Q s" hidT" 0 in-module# = taken# same-alone? -> outcome-ok 0 true true 3 true }T
T{ 1 P-or-Q X's-hidT @ = taken# same-alone? -> outcome-ok 0 true true 2 true }T   \ (A and cheat)

\ ---- A lying process: the file imports P, and its text says that its hidT was X's, an equal
\ theorem that the run has but the file does not import. Refused, as without a library.
/slab context-record: lie
: lie+ ( c-addr u -- ) lie slab-append throw ;
: +address ( x -- c-addr u ) s"  " msg-new swap msg-u+ s\" \n" msg+ string-text ;
\ The text with its first `from` replaced by `to`.
: replaced ( c-addr u from-addr from-u to-addr to-u -- c-addr' u' )
  {: a u f fu t tu :}  lie slab-free 1 1 28 lshift lie slab-init throw
  a u f fu search 0= abort" not in the text" {: r ru :}
  a u ru - lie+ t tu lie+ r fu + ru fu - lie+  lie slab-data copied ;
: hidT-lied ( c-addr u -- c-addr' u' )
  s" hidT" nm env @ swap scan-env +address  X's-hidT @ +address  replaced ;
: P's-lie ( -- ) out$ hidT-lied units-read 0= abort" no text" ;
: X's-lie ( -- )
  out$ hidT-lied s\" s 0 P\n" s\" s 0 X\n" replaced units-read 0= abort" no text" ;
' X-other-T ' X-planned run-of
: lied ( xt -- outcome code flag )
  is text-again  t-world kenv' dup handed drop over-library s" t" verdict
  s" t" s" which was not this file's import when it was elaborated" why? ;
T{ ' P's-lie lied -> outcome-ok 2 true }T
T{ ' X's-lie lied -> outcome-ok 2 true }T
' out-again is text-again

\ ---- Whole, or not at all: a library that began over another Eq than the file has is not
\ used, and says why; without it the file is good.
: Eq-world ( -- ) none quotient hidD over-Plain  s" e" type0 s" hidD" cst 1 def adds ;
: X-with-Eq ( -- ) none quotient consts-of X-known ;
: X-alone ( -- ) s" X" nm import-of 1 exprs planned ;
' X-with-Eq ' X-alone run-of
T{ Eq-world kenv' dup handed drop over-library recheck-why string-text
   s" the file's imports have another Eq or quotient than this run's library" compare
   -> outcome-unsupported 0 }T
T{ Eq-world ends s" e" verdict -> outcome-ok 0 }T
' noop ' noop run-of

\ ---- The plan. Without Eq among the imports no session begins.
: X-index ( cinfos -- )
  library-close mp-closure 0 ['] 2drop ['] 2drop mp-start X-known mp-index-all ;
: one-of ( mod e -- md )   \ a module over mod whose constant has the type e
  s" u" rot 0 ax ci 1 exprs {: cs :} import-of 1 exprs cs 0 md-of ;
: X-user ( c-addr u -- md ) cst s" X" nm swap one-of ;
T{ hidA 1 exprs X-index  s" hidA" X-user 0 library-plan kss-open? -> false false }T
\ With it one does, and goes on for the next module; one that is in no view is not planned.
: Eq-A-hidT ( -- cinfos )
  none quotient consts-of  a-info counted array-push  hidA array-push  real-hidT array-push ;
variable steps
: step-seen ( -- ) kss-ready? if 1 steps +! then ;
T{ Eq-A-hidT X-index  0 steps !  s" Quot" X-user ' step-seen library-plan steps @ lf-input-count kss-base# -
   -> true 0 0 }T
\ After each step the caller is asked, and after the plan no more.
T{ s" hidT" X-user ' step-seen library-plan steps @ lf-input-count kss-base# - -> true 3 3 }T
T{ s" hidT" X-user ' step-seen library-plan steps @ library-refused# library-broken? -> true 3 0 false }T
T{ s" Nowhere" nm prop one-of 0 library-plan kss-open? -> false true }T
\ One that a file needs and the kernel refuses is counted, and the plan goes on.
: with-false ( -- cinfos ) Eq-A-hidT  s" no" prop s" hidA" cst thm ci array-push ;
T{ with-false X-index  s" no" X-user 0 library-plan library-refused#  s" hidT" X-user 0 library-plan
   s" hidT" owner-of 0<>  s" no" owner-of -> true 1 true true 0 }T
\ A constant of the module's own that another of it uses is not looked for in the imports.
: own-user ( -- md )   \ v : u, u : Prop
  s" X" nm import-of 1 exprs  s" u" prop 0 ax ci  s" v" s" u" cst 0 ax ci 2 exprs 0 md-of ;
T{ Eq-A-hidT X-index  own-user 0 library-plan library-refused# library-taken# kss-base# - -> true 0 0 }T
\ An Eq that is not Lean's: no session is kept, as every file has its own small base then.
: false-Eq ( -- cinfos ) s" Eq" prop 0 ax ci s" Quot" prop 0 ax ci hidA 3 exprs ;
T{ false-Eq X-index  s" hidA" X-user 0 library-plan kss-open? library-broken? -> false false false }T
\ A slot of a name that the library has not noted is nobody's.
T{ Eq-A-hidT X-index  s" hidT" X-user 0 library-plan  kss-base# slot-real?
   ks ks-before nmap-free kss-base# slot-real? -> true false false }T
\ Nor is a constant that the library knows and for which no step was noted.
T{ Eq-A-hidT X-index  s" hidT" X-user 0 library-plan  s" stray" prop 0 ax ci known!  ks-go-on
   s" stray" nm ks-step-before  s" hidT" nm ks-step-before nip nip -> true false true }T
\ A check that threw between two constants of a module: the plan ends there. This process
\ checks nothing more, and no file goes on in its session.
: two-users ( -- md )
  s" X" nm import-of 1 exprs  s" u" s" A" cst 0 ax ci  s" v" s" hidT" cst 0 ax ci 2 exprs 0 md-of ;
T{ Eq-A-hidT X-index  two-users ' lf-env-spend library-plan  kss-open? library-broken?
   s" A" owner-of 0<> s" hidT" owner-of  library-entered ok? cl-again -> true true true true 0 false }T
library-close
T{ lf-env-spend library-broken? s" A" X-user 0 library-plan -> true false }T
cr .( tests/bridge/units-library.fs: done) cr bye
