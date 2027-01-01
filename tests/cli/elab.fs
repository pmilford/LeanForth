\ Unit tests of bin/leanforth elab (src/cli/elab.fs): its command line, the report as text and
\ as JSON, the end audit and, first, the exit status: 0 only when Lean reported no error,
\ nothing was refused, the final environment holds nothing the kernel did not accept, and
\ nothing rests on an axiom outside the allowlist. Lean's front end is replaced by a double
\ that adds the declarations of `file` through the real add path (bridge/add-decl.fs) and gives
\ `final` back; the real one is tests/elab/elab_corpus.py's. Gforth 1.0 (>string-execute).
include ../support/scratch.fs
include ../support/heap-watch.fs
\ The n-th flush of a file (stdout's do not count) finds a full disk, or is interrupted by a
\ THROW; the same of a rename: refused, or interrupted.
variable full-at  variable broken-at  variable stuck-at  variable cut-at
full-at off  broken-at off  stuck-at off  cut-at off
: due? ( a-addr -- flag ) dup @ 0= if drop false exit then  -1 over +!  @ 0= ;
: flush-file ( fid -- ior )
  dup 0= over stdout = or if flush-file exit then
  full-at due? if drop -540 exit then  broken-at due? -28 and throw  flush-file ;
: rename-file ( c-addr u c-addr2 u2 -- ior )
  stuck-at due? if 2drop 2drop -513 exit then  cut-at due? -28 and throw  rename-file ;
include ../bridge/support.fs
\ The shell's LEAN_NAT_MAX_SIZE is the test's: shell-size. Its seeds are not asked for: with
\ an index beside them Lean's own constants would stand for the doubles.
2variable shell-size   0 0 shell-size 2!
\ And its LEANFORTH_LOADERS: shell-loaders.
2variable shell-loaders   0 0 shell-loaders 2!
: getenv ( c-addr u -- c-addr' u' )
  2dup s" LEANFORTH_SEEDS" compare 0= if 2drop 0 0 exit then
  2dup s" LEAN_NAT_MAX_SIZE" compare 0= if 2drop shell-size 2@ exit then
  2dup s" LEANFORTH_LOADERS" compare 0= if 2drop shell-loaders 2@ else getenv then ;
require ../../src/load/elab.fs   \ the command as bin/leanforth loads it
require ../support/pin-seeds.fs
require ../support/store-faults.fs

\ The system's rename that replaces nothing, by the one above.
: placed-here ( c-addr u c-addr2 u2 -- errno | 0 )
  2dup file-status nip 0= if 2drop 2drop 17 else rename-file dup if -512 swap - then then ;
lf-lib order+  ' placed-here ' name-placed replace-word  previous
lf-bridge-private order+  lf-il order+
wordlist dup order+ set-current   \ the doubles' names, then the test's own first
include ../bridge/module-double.fs
include ../bridge/final-double.fs
wordlist dup order+ set-current
\ ---- The double of the front end.
variable final   defer file ( -- )   \ env is module-double.fs's
variable header   variable strict?
variable header-bad   \ true: the parser reports an error in the header
variable parsed-to   variable parsed-crlf   \ how the header was to be read
variable parsed-imports   \ the header's imports, or 0 for none
defer header-read'   ' noop is header-read'   \ done when they are asked for
defer path-read'   ' noop is path-read'       \ done when LEAN_PATH is
variable main   variable opts   \ what runFrontend was given
variable olean   variable setup-given   \ its oleanFileName? and setup?, with -o
defer writes   ' noop is writes   \ what Lean's writer does then (elab-output.fs)
variable printer-fails   \ Lean's printer gives an error, and below 0 this THROW
variable printed-text    \ what it gives else, a String
variable printing'   variable printing-env'   \ the kernel's Environment it is made from, and it
variable printing-options'   \ its options
variable used-names'     \ the constants of every type, an Array of names
variable imported'       \ the constants that the imports' Environment has, a List of names
variable typed'          \ the type of each constant that an Environment has, or 0: Prop
variable mistyped'       \ true: Lean's check of a term gives an error
variable printed'        \ the kind of the expression that Lean's printer got last
\ A private name is _private.NAME here.
: private? ( name -- flag )
  name-pre dup scalar? if drop false else name-last string-text s" _private" compare 0= then ;
\ The public part of the file's module: what the kernel's map gives for each of its names, but for
\ `publics`, which stand in place of those of their names or beside them.
variable publics   \ a List of ConstantInfos
variable kept-public
variable writer-header   \ the header that the finished file's Environment has, or 0
defer text-imported ( -- )
: header-length ( s -- n )   \ (a line `import? ...` is one that the parser cannot read)
  string-text  2dup s" import?" string-prefix? if -59 throw then  2dup s" import" string-prefix? if 10 before-char nip 1+ else 2drop 0 then ;
\ What Lean's front end asks its function for a text for, and what that came to
\ (elab-warm-runs.fs).
defer processed ( -- )   ' noop is processed
defer final-command ( -- option )   ' false is final-command
defer in-writer ( -- )   \ code of the file that Lean's writer runs
variable whole-written   \ xt ( -- r ): what Lean's writer gives for the whole module file
: in-publics? ( cinfo -- flag )
  cinfo-nm publics @ [: ( n c -- n c | n 0 ) dup cinfo-nm 2 pick name-eq 0= if drop 0 then ;] list-first nip 0<> ;
: public-consts ( -- a )
  mk-empty-array kept-public !
  [: ( cinfo -- ) dup in-publics? if drop exit then
    el el-env @ swap cinfo-nm scan-env ref kept-public held+ ;] own-each
  publics @ [: ( cinfo -- ) ref kept-public held+ ;] list-each  kept-public @ ;
: public-md ( -- md ) mk-empty-array public-consts 1 md-of ;
\ A file that is not there; one that is not there any more for a process with a mark.
: unread? ( c-addr u -- flag )
  2dup s" gone.lean" compare 0= -rot s" once.lean" compare 0= el el-mark 2@ nip 0<> and or ;
get-current lean-code set-current
: IO.FS.readBinFile ( name w -- r )
  drop string-text unread?
  if s" no such file" mk-string 18 ctor-1 1 ctor-1 else 1 0 0 alloc-sarray 0 ctor-1 then ;
\ (The input is its text and the header's answer, a syntax boxed: `header` says whether it
\ has the word `module`, and twice the length of a first line `import ...` is added. The
\ parser's state is where that line ends.)
: Lean.Parser.mkInputContext._redArg ( s name crlf? end -- ctx )
  parsed-to ! parsed-crlf ! drop ;
: Lean.Parser.parseHeader ( ctx w -- r )
  drop header-length {: n :}  n 2* header @ 0<> 1 and + box
  n box 0 ctor-1 0 box 0 ctor-2  0 ctor-2 0 ctor-1 ;
: Lean.MessageLog.hasErrors ( log -- u8 ) drop header-bad @ 1 and ;
: Lean.Elab.HeaderSyntax.isModule ( stx -- u8 ) unbox 1 and ;
: Lean.Language.Lean.waitForFinalCmdState? ( snap -- option ) drop final-command ;
: Lean.Syntax.unsetTrailing ( stx -- stx ) ;
: Lean.Syntax.eqWithInfo ( stx stx' -- u8 ) = 1 and ;
: Lean.Elab.HeaderSyntax.imports ( stx init? -- imports )
  2drop header-read' parsed-imports @ ?dup if counted else mk-empty-array then ;
: _private.Lean.Shell.0.Lean.setConfigOption ( o s w -- r )   \ the texts, newest first
  drop dup string-text s" bad" compare 0=
  if nip 18 ctor-1 1 ctor-1 else swap list-cons 0 ctor-1 then ;
: Lean.addSearchPathFromEnv ( sp w -- r ) path-read' drop 0 ctor-1 ;
: Lean.enableInitializersExecution ( w -- u ) ;
\ (The import of the file's text: it ends before the file begins; here what `file` makes
\ of the modules is taken for it, unless `file` itself says `text-imported` before.)
: Lean.Elab.runFrontend ( 16 args -- r )
  drop drop drop drop  setup-given !  drop drop drop drop drop  olean ! drop
  main ! drop opts ! drop  processed file text-imported writes final @ 0 ctor-1 ;
\ Lean's writer: the public part, asked for by its number and without entries; or all of it,
\ for what `initialize` leaves (whole-written, xt ( -- r )).
: Lean.mkModuleData ( env level opt w -- r )
  drop  over 2 = if 2drop dec whole-written perform exit then
  0 ctor-get 1 ctor-get array-size or abort" not the public part alone"  in-writer
  dec public-md ref 0 ctor-1 ;
\ (Its own copy of the header is the kernel's here, unless `writer-header` holds another.)
: Lean.Environment.header ( env -- header )
  writer-header @ ?dup if nip else base-of 5 ctor-get then dup inc ;
: Lean.privateToUserName ( name -- name )
  dup private? if name-last string-text nm then ;
: Lean.Name.isInternalDetail ( name -- u8 )   \ (one that ends in a number: no)
  dup name-last scalar? if drop 0 exit then
  dup private? swap name-last string-text s" match_1" compare 0= or 1 and ;
\ Lean's printer (of LeanForth texts, src/cli/statement.fs): one text for all, or an error; the
\ Environment that it gets and its options are kept.
: Lean.Environment.ofKernelEnv ( kenv -- env ) dup printing' !  0 box whole-env ;
\ (The Environment that prints has every constant.)
: Lean.Environment.find? ( env name u8 -- option )
  drop swap tx tx-imports @ <> if drop true else imported' @
  [: ( n m -- n m | n 0 ) 2dup name-eq 0= if drop 0 then ;] list-first nip then
  if s" x" typed' @ ?dup if counted else prop then 0 ax ci option-some else 0 box then ;
\ A class is a constant C, or Lean's OfNat; declared instances are ok and instOfNatNat.
: Lean.isClass ( env name -- u8 )
  nip dup s" C" last-part? swap s" OfNat" last-part? or 1 and ;
: Lean.Meta.isInstanceCore ( env name -- u8 )
  nip dup s" ok" last-part? swap s" instOfNatNat" last-part? or 1 and ;
: Lean.Meta.check._boxed ( e level context state core cstate w -- r ) abort" not run here" ;
\ (As the real one may, it makes a promise: the task manager must run.)
: Lean.PPContext.runMetaM._redArg ( context action w -- r )
  drop dec drop  [ lf-rt >order ] io-promise-new [ previous ] dec  mistyped' @ if s" no" mk-string 18 ctor-1 1 ctor-1 else 0 box 0 ctor-1 then ;
: Lean.Expr.getUsedConstants ( e -- names ) dec used-names' @ counted ;
: Lean.PrettyPrinter.ppExprLegacy ( env mctx lctx opts e w -- r )
  drop dup ptr-tag printed' ! dec  printing-options' !  2drop printing-env' !  printer-fails @
  printer-fails @ true < if printer-fails @ throw then
  if s" no" mk-string 18 ctor-1 1 ctor-1 else printed-text @ counted 3 ctor-1 0 ctor-1 then ;   \ (Format.text)
set-current
bridge-bind
get-order  lf-il-private order+
: constant! ( x c-addr u -- )
  info-make {: x info :} info cell-make x info info-cell @ ! info-constant info info-kind ! ;
0 box s" Lean.Options.empty" constant!
0 box st-mk-ref s" Lean.searchPathRef" constant!
0 box s" Lean.instInhabitedMetavarContext" constant!  0 box s" Lean.LocalContext.empty" constant!
set-order

: one-of ( name -- list ) dup inc 0 box list-cons ;
: truth ( -- decl ) s" p" type0 prop 1 def ;
\ ---- Files: words that add declarations to env, and the final environment made of it.
\ The import of the file's text: Lean marks the Environment that it makes, unless one is
\ marked; an import that fails marks none, and there is no second.
variable import-fails   import-fails off
variable not-asked   \ what stands for the Environment until the import, or 0 after it
: nothing-imported ( -- ) 0 box file!  runtime-first-marked not-asked ! ;
: imported-kenv ( -- kenv )
  0 box 0 box 0 box 0 box 0 box header' 2 6 0 alloc-ctor
  5 field! 4 field! 3 field! 2 field! 1 field! 0 field! ;
:noname ( -- )
  runtime-first-marked not-asked @ <> if exit then  not-asked off
  import-fails @ 0= if imported-kenv file! then ; is text-imported
\ (The import is over before the first declaration, as in Lean, where the first check asks
\ the modules that it read: with --trust-imports.)
: add ( decl -- )
  el el-trust @ if text-imported then
  >r env @ dup inc 0 0 r> 0 box add-decl
  dup obj-tag if 0 ctor-get env ! else drop then ;
: ended ( own stage1 -- ) env @ swap environment as-env option-some final ! ;
: ends ( stage1 -- ) env @ swap ended ;
: newest-of ( list n -- list' )
  dup 0= if 2drop 0 box exit then
  over tl swap 1- recurse swap hd dup inc swap list-cons ;
: ends-with ( n -- ) env @ swap newest-of 0 ended ;   \ n of them the file's own
: failed ( -- ) 0 box final ! ;
: fresh ( xt -- )
  is file world{ nothing-imported  0 box publics !  0 writer-header !  ['] noop is in-writer  header @ 0= if full-view' then
  compare-free ks-close recheck-free refusals-free el /el erase cli-start  seeds-known seeds-noted
  s" f.lean" el el-file 2! strict? @ cli-strict-axioms! ;
: ran ( -- n ) ['] elab-file catch ?dup if stopped else 0 then ;
: elab-of ( xt -- n c-addr u ) fresh ['] ran >string-execute ;   \ the status, what is printed
: holds ( c-addr u c-addr2 u2 -- flag ) search nip nip ;
: status-of ( xt -- n ) elab-of 2drop ;
: by-json ( xt c-addr u -- n flag )
  2>r fresh true el el-json ! ['] ran >string-execute 2r> holds ;
\ The status of a file, and whether its report holds a text.
: says ( xt c-addr u -- n flag ) 2>r elab-of 2r> holds ;
strict? on

\ ---- The exit status, the refusals first. A wrong attempt in a file without an error of
\ Lean's is a note; any refusal of LeanForth's own keeps its code, whatever Lean went on to.
: wrong ( -- ) s" w" A A thm add failed ;
T{ ' wrong s" w: rejected: " says -> 1 true }T
: wrong-hidden ( -- ) ax-A add s" w" A A thm add 0 ends ;
T{ ' wrong-hidden s" w: wrong as written: " says -> 6 true }T
: wrong-only ( -- ) s" w" prop prop thm add 0 ends ;
T{ ' wrong-only s" accepted: 0 declarations; refused: 0; wrong attempts Lean went on without: 1" says
   -> 0 true }T
\ A declaration LeanForth's own kernel does not take: u : Type with u.mk : Prop -> u, and
\ metadata around that arrow, where Lean looks for one.
: marked-ctor ( name c-addr u -- ctor )
  2>r dup ref 2r> nm. swap 0 box expr-mk-const prop swap all
  0 box swap expr-mk-mdata 0 ctor-2 ;
: type-of ( name -- ind )
  dup ref s" mk" marked-ctor 0 box list-cons  type0 swap 0 3 0 alloc-ctor 2 field! 1 field! 0 field! ;
: gap ( name -- decl )
  0 box swap 0 box swap type-of 0 box list-cons
  6 3 1 alloc-ctor 2 field! 1 field! 0 field! 1 swap 3 cells u8-field! ;
: gap+ ( c-addr u -- ) nm gap add ;
: dropped ( -- ) s" u" gap+ 0 ends ;
T{ ' dropped s" u: not supported yet by LeanForth: " says -> 2 true }T
\ What uses it is not rejected either, though Lean lacks the constant; what uses one that was
\ rejected is.
: over-dropped ( -- ) s" u" gap+  s" x" s" u" cst prop thm add  failed ;
T{ ' over-dropped s\" \nx: not supported yet by LeanForth: it uses 'u', which LeanForth has not checked\n" says
   -> 2 true }T
\ Nor is what Lean's code puts in its place, over a sorryAx that a `prelude` file lacks: an
\ axiom of its name. In place of one that was rejected it is what Lean would say of it.
: stand-in ( name -- ) none s" sorryAx" cst cval 0 axiom-val 0 decl add ;
: stand-in-for ( c-addr u -- ) nm stand-in ;
: in-place ( -- ) s" u" gap+  s" u" stand-in-for  failed ;
T{ ' in-place s\" \nu: not supported yet by LeanForth: Lean's stand-in for a declaration that LeanForth has not checked\n" says
   ' in-place s" rejected" says -> 2 true 2 false }T
: u.rec ( -- name ) s" u" nm s" rec" nm. ;
: rec-in-place ( -- )   \ the recursor's too, and what uses it
  s" u" gap+  u.rec stand-in  s" x" u.rec 0 box expr-mk-const prop thm add  failed ;
T{ ' rec-in-place s\" \nu.rec: not supported yet by LeanForth: Lean's stand-in for" says
   ' rec-in-place s\" \nx: not supported yet by LeanForth: it uses 'u.rec', which LeanForth has not checked\n" says
   ' rec-in-place s" rejected" says -> 2 true 2 true 2 false }T
: other-recs ( -- )   \ of a type that nothing refused, and another member's name
  s" u" gap+  s" v" nm s" rec" nm. stand-in  s" u" nm s" red" nm. stand-in  failed ;
T{ ' other-recs s\" \nv.rec: rejected: it uses an unknown constant" says
   ' other-recs s\" \nu.red: rejected: it uses an unknown constant" says -> 1 true 1 true }T
: in-place-wrong ( -- ) wrong  s" w" stand-in-for  failed ;
T{ ' in-place-wrong s\" \nw: rejected: it uses an unknown constant" says -> 1 true }T
: over-wrong ( -- ) wrong s" x" s" w" cst prop thm add failed ;
T{ ' over-wrong s\" \nx: rejected: it uses an unknown constant" says -> 1 true }T
\ An add for which Lean's code asks for no check (debug.skipKernelTC) is checked like any
\ other; what is refused then keeps its code, in a file without an error of Lean's too.
: unasked-add ( decl -- )
  env @ dup inc swap add-decl-without-checking
  dup obj-tag 1 = if 0 ctor-get env ! else drop then ;
: unasked ( -- ) s" y" type0 prop 1 def unasked-add 0 ends ;
T{ ' unasked s" y: accepted; axioms: none" says -> 0 true }T
: unasked-wrong ( -- ) s" y" prop prop 1 def unasked-add 0 ends ;
T{ ' unasked-wrong s" y: rejected: " says -> 1 true }T
: by-import ( -- )
  s" bad" prop s" B" cst thm decl-val 2 cinfo-new
  s" B" prop 0 ax decl-val 0 cinfo-new 0 box list-cons list-cons env !  imported
  s" ub" prop s" bad" cst 1 def add 0 box env ! 0 ends ;
T{ ' by-import s" ub: rejected: it uses the imported 'bad'" says -> 1 true }T
\ A helper refused as not supported, the declaration itself accepted.
: helper ( -- ) s" p" nm s" match_1" nm. gap add truth add 0 ends ;
T{ ' helper s" p.match_1: not supported yet by LeanForth: " says -> 2 true }T
\ A wrong example is never only a note.
: wrong-example ( -- ) s" _example" prop prop thm add 0 ends ;
T{ ' wrong-example s" example: rejected: " says -> 1 true }T
\ Lean's code repeats an add: said once.
: again ( -- ) 2 0 do s" u" gap+ loop s" v" gap+ 0 ends ;
T{ ' again s" accepted: 0 declarations; refused: 2" says -> 2 true }T
\ Refused with Lean's check, then without it: the second is no refusal of Lean's.
: again-unasked ( -- ) s" y" prop prop 1 def dup dup inc add unasked-add 0 ends ;
T{ ' again-unasked s" y: rejected: " says -> 1 true }T
T{ ' again-unasked s" refused: 1; wrong attempts Lean went on without: 1" says -> 1 true }T
\ Refused again for another reason, or two examples refused for one: each said.
: again-else ( -- )
  s" u" gap+ s" u" prop A 1 def add 0 ends ;
T{ ' again-else s" accepted: 0 declarations; refused: 1; wrong attempts Lean went on without: 1" says
   -> 2 true }T
: again-unlike ( -- )
  s" u" gap+  s" B" prop 0 ax decl-val 0 cinfo-new 0 box list-cons
  s" bad" prop s" B" cst thm decl-val 2 cinfo-new swap list-cons env !
  s" u" prop s" bad" cst 1 def add 0 box env ! 0 ends ;
T{ ' again-unlike s" accepted: 0 declarations; refused: 2" says -> 1 true }T
\ The same with one status for both: the reason alone tells the second from a repeat.
: again-reason ( -- )
  s" u" prop A 1 def add  s" B" prop 0 ax decl-val 0 cinfo-new 0 box list-cons
  s" bad" prop s" B" cst thm decl-val 2 cinfo-new swap list-cons env !
  s" u" prop s" bad" cst 1 def add 0 box env ! 0 ends ;
T{ ' again-reason s" accepted: 0 declarations; refused: 1; wrong attempts Lean went on without: 1" says
   -> 1 true }T
\ Both refused by Lean's rules, each for its own reason: two notes.
: again-by-lean ( -- ) s" u" prop A 1 def add  s" u" type0 prop thm add  0 ends ;
T{ ' again-by-lean s" refused: 0; wrong attempts Lean went on without: 2" says -> 0 true }T
: examples-wrong ( -- ) 2 0 do s" _example" prop prop thm add loop 0 ends ;
T{ ' examples-wrong s" accepted: 0 declarations; refused: 2" says -> 1 true }T
: errors-only ( -- ) failed ;
T{ ' errors-only s" not accepted: Lean reported errors" says -> 1 true }T
: unsupported ( -- ) s" u" gap+ failed ;
T{ ' unsupported s" u: not supported yet by LeanForth: its recursors were not built: 'u.mk' has metadata" says -> 2 true }T
T{ ' unsupported s" LeanForth does not support part of this file yet" says -> 2 true }T
\ Unsafe and partial declarations that pass Lean's relaxed check (ADR 0023): said so, never
\ accepted, and no reason for another status than Lean's; the elaborator's helpers counted.
: relaxed-two ( -- ) s" U" prop 1 ax add s" u" prop s" U" cst 0 def add truth add 0 ends ;
T{ ' relaxed-two s\" \nU: relaxed (unsafe); proves nothing\n" says -> 0 true }T
T{ ' relaxed-two s\" \nu: relaxed (unsafe); proves nothing\n" says -> 0 true }T
T{ ' relaxed-two s" accepted: 1 declarations; relaxed (they prove nothing): 2; refused: 0" says -> 0 true }T
T{ ' relaxed-two s" u: accepted" says -> 0 false }T
: relaxed-partial ( -- ) s" q" type0 prop 2 def add 0 ends ;
T{ ' relaxed-partial s\" \nq: relaxed (partial); proves nothing\n" says -> 0 true }T
: relaxed-helper ( -- ) s" p" nm s" match_1" nm. {: n :}
  n n one-of type0 cval prop 1 regular n one-of 2 defn-val 1 decl add truth add 0 ends ;
T{ ' relaxed-helper s" match_1" says -> 0 false }T
T{ ' relaxed-helper s" accepted: 1 declarations; relaxed (they prove nothing): 1; refused: 0" says -> 0 true }T
\ A theorem that uses one is wrong for Lean too.
: relaxed-used ( -- ) ax-A add s" U" A 1 ax add s" bad" A s" U" cst thm add failed ;
T{ ' relaxed-used s" bad: rejected: " says -> 1 true }T
\ Two refusals: the more severe status.
: two ( -- ) s" u" gap+ s" w" prop prop thm add failed ;
T{ ' two s" w: rejected" says -> 1 true }T
\ An axiom outside the allowlist: not proved, status 6; the axiom itself too.
: by-axiom ( -- ) ax-A add thm-t add 0 ends ;
T{ ' by-axiom s" t: accepted; NOT PROVED: depends on A; uses " says -> 6 true }T
\ The kernel's bits decide, not the axioms named; where the two disagree the run is a fault
\ and nothing is called accepted: bits changed after the check, in a slot that names no axiom
\ and in one that names A (bit 8: an axiom outside the allowlist; 1: propext).
: bits! ( bits -- ) ks-slot lf-env lf-env-slot lf-slot-axioms ! ;
: unnamed ( -- ) truth add 8 bits! 0 ends ;
: unnamed-listed ( -- ) truth add 1 bits! 0 ends ;
: named-only ( -- ) ax-A add thm-t add 0 bits! 0 ends ;
T{ ' unnamed s\" \nerror: internal fault; nothing of the file counts\n" says
   ' unnamed s" p: accepted" says -> 5 true 5 false }T
T{ ' unnamed-listed s" p: accepted" says -> 5 false }T
T{ ' named-only s" t: accepted" says  ' named-only s\" \"proved\":true" by-json -> 5 false 5 false }T
\ A theorem that rests only on an axiom of the allowlist, stated as Lean states it over
\ Lean's own Nonempty, is proved: status 0 with --strict-axioms too.
: us ( -- list ) s" u" one ;
: su ( -- e ) s" u" param sort ;
: at-level ( name l -- e ) 0 box list-cons expr-mk-const ;
: non-empty ( e l -- e' ) s" Nonempty" nm swap at-level swap app ;
: intro ( -- ctor ) s" Nonempty" nm s" intro" nm.  su 0 bv 1 bv s" u" param non-empty all all 0 ctor-2 ;
: nonempty-decl ( -- decl )
  s" Nonempty" nm su prop all intro 0 box list-cons 0 3 0 alloc-ctor 2 field! 1 field! 0 field!
  0 box list-cons us 1 box rot
  6 3 1 alloc-ctor 2 field! 1 field! 0 field! 0 swap 3 cells u8-field! ;
: choice-nm ( -- name ) s" Classical" nm s" choice" nm. ;
: choice ( -- decl )
  choice-nm us su 0 bv s" u" param non-empty 1 bv all all cval 0 axiom-val 0 decl ;
: by-choice ( -- ) nonempty-decl add choice add  0 ends ;
\ Beside an axiom outside the list it is not named as what is not proved. (elab's session has
\ Nonempty.intro twice, so that the statement could not be judged again.)
: by-both ( -- )
  nonempty-decl add choice add ax-A add
  s" c" A zero non-empty A all  choice-nm zero at-level A app thm add  0 ends ;
T{ ' by-choice s" choice: accepted; axioms: Classical.choice; uses " says -> 0 true }T
T{ ' by-both s" c: accepted; NOT PROVED: depends on A; also on Classical.choice; uses " says -> 6 true }T
\ No memory for the list of axioms, or for anything else of the report: each allocation from
\ the file's last declaration on refused in turn. Never status 0 then, and at least once the
\ resource limit, with the reason and without a count of what was told before it.
variable refuse-at   variable limits#   variable zeros#
\ (by-both: the list of the allowed axioms is refused memory too.)
: short ( -- ) by-both refuse-at @ heap-refusals ! ;
: short-seen ( n c-addr u -- ) {: n a u :}
  heap-refusals @ 0= n 0= and if 1 zeros# +! then
  a u s\" \nerror: no memory left to list the axioms; nothing of the file counts" holds
  n exit-limit = and if 1 limits# +! then ;
: shorts ( -- limits? zeros )
  0 limits# ! 0 zeros# !  0 begin 1+ dup refuse-at !  ['] short elab-of short-seen
  heap-refusals @ 0= 0 heap-refusals ! while repeat drop  limits# @ 0> zeros# @ ;
T{ shorts -> true 0 }T
\ Of forty axioms the list grows while they are told: those told before it had no room are
\ not counted either.
: forty ( -- ) 40 0 do i 0 <# # # [char] x hold #> prop 0 ax add loop ;
: short-forty ( -- ) forty 0 ends refuse-at @ heap-refusals ! ;
: short-json ( k -- n c-addr u )
  refuse-at ! ['] short-forty fresh true el el-json !
  ['] ran >string-execute  0 heap-refusals ! ;
: short-counted? ( -- told? counted? )   \ over the runs that ended with the limit
  false false 0 begin 1+ dup short-json rot {: told counted k a u n :}
    told  counted  n exit-limit = if
      a u s\" \"accepted\":0" holds 0= or  swap a u s\" \"declaration\":" holds or swap then
  k dup 60 = until drop ;
T{ short-counted? -> true false }T
\ In a namespace: an example Lean does not keep, by its last part; a private declaration and a
\ helper that rest on an axiom, each with its own line.
: deep-thm ( name -- decl ) {: n :}
  n none A A all cval A 0 bv lam n one-of thm-val 2 decl ;
: by-example ( -- )
  ax-A add env @ dup inc s" N" nm s" _example" nm. deep-thm add env ! 0 ends ;
T{ ' by-example s" example: accepted; NOT PROVED: depends on A" says -> 6 true }T
: by-private ( -- ) ax-A add s" _private" nm s" hid" nm. deep-thm add 0 ends ;
T{ ' by-private s" hid: accepted; NOT PROVED: depends on A" says -> 6 true }T
: by-helper ( -- ) ax-A add s" t" nm s" match_1" nm. deep-thm add 0 ends ;
T{ ' by-helper s" t.match_1: accepted; NOT PROVED: depends on A" says -> 6 true }T
: private-good ( -- ) s" _private" nm s" hid" nm. {: n :}
  n none type0 cval prop 1 regular n one-of 1 defn-val 1 decl add 0 ends ;
T{ ' private-good s" hid: accepted; axioms: none" says -> 0 true }T
\ A name cannot start a line of the report, whose first line is fixed.
: forger ( -- ) s\" x\nFermat: accepted" type0 prop 1 def add 0 ends ;
T{ ' forger s\" x\\nFermat: accepted" says -> 0 true }T
T{ ' forger s\" \n---- LeanForth's report ----\n" says -> 0 true }T
\ A constant put into the final map without the kernel: 2, by name.
: smuggled ( -- )
  s" s" A A thm decl-val 2 cinfo-new env @ list-cons env ! 0 ends ;
T{ ' smuggled s" s: not checked: Lean code put it into" says -> 2 true }T
\ Constants still in stage 1: nothing can tell them from imports.
: stage1 ( -- ) truth add 1 ends ;
T{ ' stage1 status-of -> 5 }T
T{ ' stage1 s" p: accepted" says -> 5 false }T   \ nothing is called accepted before the audit

\ ---- Accepted: definitions with no axiom; an example, which the final environment lacks; a
\ declaration backtracked over is not reported; one the elaborator made is counted.
: good ( -- ) truth add s" q" type0 prop 1 def add
  env @ dup inc s" _example" type0 prop 1 def add env ! 0 ends ;
T{ ' good s" p: accepted; axioms: none; uses 1 imported constants" says -> 0 false }T
T{ ' good s" p: accepted; axioms: none; uses 0 imported constants, all checked in this run" says
   -> 0 true }T
T{ ' good s" example: accepted" says -> 0 true }T
T{ ' good s" accepted: 3 declarations; refused: 0" says -> 0 true }T
T{ ' good s" imported constants: 0 reached and checked in this run; the other 900 were" says
   -> 0 true }T
: made ( -- ) truth add
  s" p" nm s" match_1" nm. dup dup inc 0 box list-cons {: n all :}
  n none type0 cval prop 1 regular all 1 defn-val 1 decl add
  env @ dup inc s" lost" type0 prop 1 def add env ! 0 ends ;
T{ ' made s" accepted: 1 declarations and 1 more the elaborator made for them" says -> 0 true }T
T{ ' made s" lost" says -> 0 false }T
\ Imported constants a declaration needs: in the environment, not added by the file.
: imports ( -- )
  s" imp" type0 prop 1 def decl-val 1 cinfo-new 0 box list-cons env !  imported
  s" u" type0 s" imp" nm 0 box expr-mk-const 1 def add 1 ends-with ;
T{ ' imports s" u: accepted; axioms: none; uses 1 imported constants" says -> 0 true }T
T{ ' imports s" imported constants: 1 reached and checked in this run; the other 899" says -> 0 true }T
\ An unsafe and a partial one, for the file's own unsafe declaration: checked in Lean's relaxed
\ mode, and counted apart (ADR 0027).
: loose-imports ( -- )
  s" ia" prop 1 ax ci env @ list-cons s" ip" type0 prop 2 def ci swap list-cons env !  imported
  s" lu" s" ip" cst s" ia" cst 0 def add  truth add 2 ends-with ;
T{ ' loose-imports s\" \nlu: relaxed (unsafe); proves nothing\n" says
   ' loose-imports s\" \nimported constants: 2 reached and checked in this run, 2 of them unsafe or partial (relaxed: they prove nothing); the other 898 were not reached and not checked\n" says
   -> 0 true 0 true }T
T{ ' loose-imports s\" ,\"importedChecked\":2,\"importedRelaxed\":2," by-json
   ' imports s" importedRelaxed" by-json -> 0 true 0 false }T
\ An accepted slot that rests on a relaxed one, which the kernel never makes (here the import's
\ slot is changed behind its back), is a fault, and nothing counts.
: loosened ( d -- )
  lf-env lf-env-slot outcome-rejected over lf-slot-outcome !
  lf-safety-unsafe swap lf-slot-relaxed ! ;
: imports-loosened ( -- ) imports kss-base# loosened ;
T{ ' imports-loosened s\" \nu: accepted" says  ' imports-loosened s" nothing of the file counts" says
   -> 5 false 5 true }T
\ Two of them, one resting on the other: each counted once.
: def-of ( c-addr u value -- decl ) >r type0 r> 1 def ;
: imports2 ( -- )
  s" i1" prop def-of decl-val 1 cinfo-new
  s" i2" s" i1" cst def-of decl-val 1 cinfo-new 0 box list-cons list-cons env !  imported
  s" u" s" i1" cst s" i2" cst all def-of add 1 ends-with ;
T{ ' imports2 s" u: accepted; axioms: none; uses 2 imported constants" says -> 0 true }T
\ What was walked in one session is not taken for the slot of that number in the next.
: walked-key ( -- d+1 id ) 0 slots-walked  el el-walked 2@ ;
: other-session ( -- n )   \ the count of its slot 0, beside the key and a count of the session before
  walked-key  ['] imports elab-of 2drop drop  el el-walked 2!  99 el el-imported !  0 imported# ;
T{ ' imports elab-of 2drop drop  0 imported#  other-session = -> true }T
T{ walked-key el el-walked 2!  99 el el-imported !  0 imported# -> 99 }T
\ The walk holds the kernel's stamp (lf-env-steady) for itself alone: nothing is held after
\ it, also when it throws, and an input broken then is seen by the next question.
: viewed-after ( xt -- outcome ) elab-of 2drop drop  lf-env-view ;
: walk-thrown ( d -- code ) ['] slots-walk catch nip ;
: axioms-asked ( d -- outcome ) ['] drop axioms-under ;
T{ ' imports viewed-after  0 slots-walk lf-env-held@ -> outcome-ok 0 }T
T{ 0 slots-walk  0 axioms-asked  term-seal-flip 0 axioms-asked term-seal-flip  0 axioms-asked
   -> outcome-ok outcome-invalid outcome-ok }T
T{ ' imports-loosened viewed-after  kss-base# 1+ walk-thrown lf-env-held@
   -> outcome-ok axioms-unread 0 }T
\ Two axioms: both named, in the order met.
: by-two ( -- )
  ax-A add s" B" prop 0 ax add s" ab" prop A s" B" cst all 1 def add 0 ends ;
T{ ' by-two s" NOT PROVED: depends on A, B; uses " says -> 6 true }T
\ Its slot unreadable once its axioms are listed (the input, the environment's pool or its
\ serial broken): the question that compares the list with the slot's own bits throws. It
\ took them for 0, "no axiom", which an empty list agrees with, and 0 is "proved".
: last-slot ( -- d ) lf-input-count 1- ;
: pool-flip ( -- ) lf-env lf-env-pool seal-flip ;
: serial-flip ( -- ) lf-env-serial dup @ invert swap ! ;
variable breaks
: none-listed ( d xt -- outcome ) 2drop breaks @ execute outcome-ok ;
: agree-broken ( xt -- code )   \ xt breaks, and mends when run again
  breaks !  last-slot ['] none-listed ['] decl-axioms-agree catch nip nip breaks @ execute ;
T{ ' by-two viewed-after last-slot proved? -> outcome-ok false }T
T{ ' term-seal-flip agree-broken  ' pool-flip agree-broken  ' serial-flip agree-broken
   -> axioms-unread axioms-unread axioms-unread }T
T{ last-slot ' none-listed ' noop breaks ! decl-axioms-agree  last-slot proved?
   -> outcome-invalid false }T
\ A constant twice in the final map: the audit's counts disagree, nothing is said for it.
: twice ( -- ) truth add env @ hd dup inc env @ list-cons env ! 0 ends ;
T{ ' twice s" is not one this command can check" says  ' twice s" p: accepted" says -> 5 true 5 false }T
\ Nor does one there twice make up for one that only the imports' map has (Lean writes the
\ module file from the file's own map).
: lost-one ( -- )
  truth add  s" q" type0 prop 1 def add
  env @ hd dup inc dup dup inc 0 box list-cons list-cons 0 ended ;
T{ ' lost-one s" is not one this command can check" says  ' lost-one s" accepted" says
   -> 5 true 5 false }T
\ Nor one that only the imports' map has, with nothing to make up for it.
T{ [: truth add 0 ends-with ;] s" is not one this command can check" says -> 5 true }T
\ A slot of which no constant is known, here after the session, is nothing that the file has.
T{ ' good status-of  0 slot-constant  0 env @ hd same-in? -> 0 0 false }T
\ ---- What the kernel checked is what the finished file says (bridge/settled.fs): every
\ constant that an accepted declaration rests on, all the way down, is the file's at its end.
\ C is A -> A while a file adds something over it; the file goes back, and puts it there again.
variable before   variable kept
: claim ( value -- ) >r s" C" prop r> 1 def add ;
: true-claim ( -- ) A A all claim ;
: over-true ( xt -- )
  ax-A add  env @ dup inc before !  true-claim  execute
  env @ hd dup inc kept !  before @ env ! ;
: put-back ( -- ) kept @ env @ list-cons env ! ;
: proves ( c-addr u type -- ) A 0 bv lam thm add ;
: c+ ( -- ) s" c" s" C" cst proves ;
: other-claim ( -- ) ['] c+ over-true  A claim  put-back  0 ends ;
T{ ' other-claim s\" \nc: not supported yet by LeanForth: it uses 'C', which was another constant when it was elaborated\n" says
   -> 2 true }T
T{ ' other-claim s" c: accepted" says  ' other-claim s\" \nC: accepted" says -> 2 false 2 true }T
T{ ' other-claim s" accepted: 2 declarations, 2 of them NOT PROVED; refused: 1" says -> 2 true }T
T{ ' other-claim s\" {\"declaration\":\"c\",\"verdict\":\"not supported yet by LeanForth\",\"reason\":" by-json
   -> 2 true }T
\ The same constant made again is the same; one that is not there at all is not.
: same-claim ( -- ) ['] c+ over-true  true-claim  put-back  0 ends ;
T{ ' same-claim s\" \nc: accepted; NOT PROVED: depends on A" says -> 6 true }T
: no-claim ( -- ) ['] c+ over-true  put-back  0 ends ;
T{ ' no-claim s\" \nc: not supported yet by LeanForth: it uses 'C', which is not in the finished file\n" says
   -> 2 true }T
\ One level further down: D is C in both, equal as it stands, over another C.
: d+ ( -- ) s" D" prop s" C" cst 1 def add ;
: over-d ( -- ) d+ s" c" s" D" cst proves ;
: deeper ( -- ) ['] over-d over-true  A claim d+ put-back  0 ends ;
T{ ' deeper s\" \nc: not supported yet by LeanForth: it uses 'C', which was another" says -> 2 true }T
T{ ' deeper s\" \nD: accepted" says -> 2 true }T
\ A theorem whose statement changed.
: h+ ( -- ) s" h" A A all proves  s" c" A A all s" h" cst thm add ;
: other-statement ( -- ) ['] h+ over-true  s" h" A A A all all A A 1 bv lam lam thm add  put-back  0 ends ;
T{ ' other-statement s\" \nc: not supported yet by LeanForth: it uses 'h', which was another" says -> 2 true }T
\ An example over a constant added for it alone is checked over that one; the file must not
\ have another of the name. An axiom of Lean's, and one that proves nothing, claim nothing.
: example+ ( -- ) s" _example" s" C" cst proves ;
: example-alone ( -- ) ['] example+ over-true  0 ends ;
: example-other ( -- ) ['] example+ over-true  A claim  0 ends ;
T{ ' example-alone s\" \nexample: accepted; NOT PROVED: depends on A" says -> 6 true }T
T{ ' example-other s\" \nexample: not supported yet by LeanForth: it uses 'C', which was" says -> 2 true }T
: unsafe-over ( -- ) s" x" prop s" C" cst 0 def add ;
: unsafe-other ( -- ) ['] unsafe-over over-true  A claim  put-back  0 ends ;
T{ ' unsafe-other s\" \nx: relaxed (unsafe); proves nothing\n" says -> 6 true }T
\ An imported constant that the finished file has another of.
: other-import ( -- )
  s" imp" type0 prop 1 def decl-val 1 cinfo-new 0 box list-cons env !
  s" u" type0 s" imp" nm 0 box expr-mk-const 1 def add
  env @ hd dup inc  s" imp" type0 prop prop all 1 def decl-val 1 cinfo-new 0 box list-cons
  list-cons env !  1 ends-with ;
T{ ' other-import s\" \nu: not supported yet by LeanForth: it uses 'imp', which was another" says -> 2 true }T
\ ---- An environment that the file's code makes for itself (importModules): its imports are
\ other objects. One equal to what was checked under the name counts as that; another is not
\ supported, and never called rejected.
: imports-one ( value -- )   \ env: the one import, imp := value
  >r s" imp" type0 r> 1 def decl-val 1 cinfo-new 0 box list-cons env !  imported ;
: uses-imp ( c-addr u -- ) type0 s" imp" cst 1 def add ;
: env+ ( cinfo -- ) env @ list-cons env ! ;
: newest ( -- cinfo ) env @ hd dup inc ;
: two-envs ( value -- )   \ u over imp := Prop, u2 over a second imp, which the file ends with
  prop imports-one s" u" uses-imp newest kept !
  imports-one s" u2" uses-imp kept @ env+  2 ends-with ;
: equal-imports ( -- ) prop two-envs ;
T{ ' equal-imports s" accepted: 2 declarations; refused: 0" says -> 0 true }T
T{ ' equal-imports s" imported constants: 1 reached and checked in this run" says -> 0 true }T
: other-imports ( -- ) prop prop all two-envs ;
T{ ' other-imports s\" \nu2: not supported yet by LeanForth: it uses the imported 'imp': LeanForth has checked another constant of that name, of another environment" says
   ' other-imports s" rejected" says -> 2 true 2 false }T
T{ ' other-imports s\" \nu: not supported yet by LeanForth: it uses 'imp', which was another" says -> 2 true }T
\ The one that the finished file has was never met itself: it is compared all the same.
: only-second ( -- )
  prop imports-one s" u" uses-imp newest  prop imports-one env+  1 ends-with ;
T{ ' only-second s\" \nu: accepted; axioms: none; uses 1" says -> 0 true }T
\ A name that the other environment imports and the file declares itself, in either order: the
\ kernel's session has one of them, so nothing more is judged, and that is what is said.
: clash-says ( xt c-addr u -- n flag flag )
  2 pick -rot says rot s" rejected" says nip 0= ;
: declared-after ( -- )
  prop imports-one s" u" uses-imp  0 box env !  s" imp" type0 prop 1 def add 0 ends ;
T{ ' declared-after s\" \nimp: not supported yet by LeanForth: LeanForth has checked the constant 'imp' of another environment that" clash-says
   -> 2 true true }T
: own-imp ( value -- ) 0 box env !  >r s" imp" type0 r> 1 def add ;
: declared-before ( -- )
  prop own-imp  env @ dup inc before !  prop imports-one s" u" uses-imp
  before @ env !  truth add 0 ends ;
T{ ' declared-before s\" \np: not supported yet by LeanForth: LeanForth has checked the constant 'imp' of" clash-says
   -> 2 true true }T
\ One declared in another environment and put in beside an import of its name, which stays
\ what the environment has: it is listed, and the file has a report.
: shadows ( -- )
  prop prop all own-imp newest kept !  prop imports-one s" u" uses-imp
  kept @ newest 0 box list-cons list-cons 0 ended ;
T{ ' shadows s\" \nimp: not supported yet by LeanForth: the finished file has another constant of this name" says
   ' shadows s\" \nu: accepted; axioms: none" says -> 2 true 2 true }T

\ ---- The public part of the file's module, which another `module` file imports, as Lean's
\ writer would make it (ADR 0024 R9): a constant that it has otherwise than the kernel checked
\ it is refused, with what rests on it.
1 header !
: published ( cinfo -- ) publics @ list-cons publics ! ;
: p-other ( -- cinfo ) s" p" type0 prop prop all 1 def ci ;
: p-axiom ( type unsafe -- ) >r >r s" p" r> r> ax ci published ;
: p-q-r ( -- )
  truth add  s" q" type0 s" p" cst 1 def add  s" r" type0 prop 1 def add ;
: two-faced ( -- ) p-q-r p-other published 0 ends ;
T{ ' two-faced s\" \np: not supported yet by LeanForth: the public part of its module, which other modules import, has another constant of this name\n" says
   -> 2 true }T
T{ ' two-faced s\" \nq: not supported yet by LeanForth: it uses 'p', which the public part of its module gives as another constant\n" says
   -> 2 true }T
T{ ' two-faced s\" \nr: accepted" says  ' two-faced s" accepted: 1 declarations; refused: 2" says
   -> 2 true 2 true }T
T{ ' two-faced s\" {\"declaration\":\"p\",\"verdict\":\"not supported yet by LeanForth\",\"reason\":" by-json
   -> 2 true }T
\ As Lean itself hides a body: an axiom of the same type. Of another type, or unsafe: refused.
: hidden ( -- ) p-q-r type0 0 p-axiom 0 ends ;
: retyped ( -- ) p-q-r prop 0 p-axiom 0 ends ;
: unsafely ( -- ) p-q-r type0 1 p-axiom 0 ends ;
T{ ' hidden s" accepted: 3 declarations; refused: 0" says -> 0 true }T
T{ ' retyped s" accepted: 1 declarations; refused: 2" says -> 2 true }T
T{ ' unsafely s" accepted: 1 declarations; refused: 2" says -> 2 true }T
\ An unsafe declaration proves nothing, but not when the public part has it as a safe axiom.
: loose ( unsafe -- ) s" p" type0 prop 0 def add  type0 swap p-axiom 0 ends ;
: loose-safe ( -- ) 0 loose ;   : loose-unsafe ( -- ) 1 loose ;
T{ ' loose-safe s\" \np: not supported yet by LeanForth: the public part of its module" says
   ' loose-safe s" relaxed" says -> 2 true 2 false }T
T{ ' loose-unsafe s\" \np: relaxed (unsafe); proves nothing\n" says -> 0 true }T
\ The axiom that Lean put in place of a refused declaration, the same.
: stood-in ( -- ) s" p" prop prop thm add  s" p" prop 0 ax add  type0 0 p-axiom 0 ends ;
T{ ' stood-in s\" \np: not supported yet by LeanForth: the public part of its module" says -> 2 true }T
\ A constant that the finished file does not have, and one of an import's name.
: more ( -- ) p-q-r s" e" prop 0 ax ci published 0 ends ;
T{ ' more s\" \ne: not supported yet by LeanForth: the public part of its module, which other modules import, has a constant of this name that the finished file lacks\n" says
   -> 2 true }T
T{ ' more s" accepted: 3 declarations; refused: 1" says -> 2 true }T
: import-too ( -- )
  prop imports-one  truth add  s" imp" type0 prop prop all 1 def ci published  1 ends-with ;
T{ ' import-too s\" \nimp: not supported yet by LeanForth: the public part of its module, which other modules import, has another constant of this name\n" says
   ' import-too s\" \np: accepted" says -> 2 true 2 true }T
\ Also in a file that declares nothing, where no session of the kernel was opened.
: only-stray ( -- ) s" e" prop 0 ax ci published 0 ends ;
T{ ' only-stray s\" \ne: not supported yet by LeanForth: the public part of its module" says
   ' only-stray s" accepted: 0 declarations; refused: 1" says -> 2 true 2 true }T
\ Asked also when the kernel's session has refused something before, last of all.
: after-refusal ( -- ) s" e" prop 0 ax ci published  prop prop all two-envs ;
T{ ' after-refusal s\" \ne: not supported yet by LeanForth: the public part of its module" says -> 2 true }T
\ A part that cannot be read: nothing is judged. A file that Lean writes in one part has none.
: part-malformed ( -- ) p-q-r s" t" A A thm decl-val 9 ctor-1 published 0 ends ;
T{ ' part-malformed s" is not one this command can check" says  ' part-malformed s" accepted" says
   -> 5 true 5 false }T
: one-part ( -- ) p-q-r p-other published 0 ends ;
0 header !
T{ ' one-part s" accepted: 3 declarations; refused: 0" says -> 0 true }T
1 header !
\ Each copy of the header says what the file's text says of `module`, the writer's and the
\ kernel's, or nothing of the file counts, with a header and without.
: writer-says ( -- ) header' writer-header ! ;   \ as the module double's Environment is flagged
: spoiled ( xt -- flag flag n )   \ said and nothing accepted; the status
  >r r@ s\" \nerror: the file's code changed what its own header says of `module`: nothing" says nip
  r> s" accepted" says 0= swap ;
: writer-off ( -- ) p-q-r 0 ends  full-view' writer-says exported-view' ;
: kernel-off ( -- ) writer-says full-view' p-q-r 0 ends ;
: writer-on ( -- ) exported-view' writer-says full-view' p-q-r 0 ends ;
: kernel-on ( -- ) full-view' writer-says exported-view' truth add 0 ends ;
T{ ' writer-off spoiled  ' kernel-off spoiled -> true true 2 true true 2 }T
0 header !
T{ ' writer-on spoiled  ' kernel-on spoiled -> true true 2 true true 2 }T
T{ ' writer-on s\" \n{\"format\":\"leanforth-elab-report\",\"version\":\"0.1\",\"final\":false,\"seeds\":\"known\",\"machineCode\":false,\"stopped\":\"the file's code changed" by-json -> 2 true }T
1 header !
\ Code of the file that Lean's writer runs (a predicate of reserved names) runs before the
\ report's first line, and with --json before its empty line; how it ends the run is said.
: ends-itself ( -- ) 0 io-exit ;
: raises ( -- ) s" the interpreter stopped" msg-new raise ;
: spy ( -- ) ." s: accepted; axioms: none" cr ;
: spied ( -- ) p-q-r 0 ends ['] spy is in-writer ;
T{ ' spied s\" axioms: none\n\n---- LeanForth's report ----\np: accepted" says -> 0 true }T
T{ ' spied s\" axioms: none\n\n\n{\"declaration\":\"p\"" by-json -> 0 true }T
: writer-quits ( -- ) p-q-r 0 ends ['] ends-itself is in-writer ;
T{ ' writer-quits s\" \n---- LeanForth's report ----\nerror: the file ended the process itself" says -> 2 true }T
: writer-raises ( -- ) p-q-r 0 ends ['] raises is in-writer ;
T{ ' writer-raises s\" \n---- LeanForth's report ----\nerror: uncaught exception: the interpreter stopped" says
   ' writer-raises s" accepted" says -> 5 true 5 false }T
0 header !
\ What the file's code left in the buffer of a file still open is written before the report,
\ since that file can be /dev/stdout.
s" elab-late.txt" scratch-own-file 2constant late-file
: late-size ( -- n ) late-file r/o open-file throw dup file-size throw drop swap close-file throw ;
: late ( -- ) late-file w/o create-file throw s" late" rot write-file throw  truth add 0 ends ;
T{ late-file w/o create-file throw close-file throw  ' late s" accepted: 1" says late-size -> 0 true 4 }T
late-file delete-file throw
\ The finished file's map gives another import's constant under the name: both were checked.
: import+ ( c-addr u value -- ) type0 swap 1 def decl-val 1 cinfo-new env+ ;
: uses-both ( -- )
  0 box env !  s" i1" prop import+  s" i2" prop prop all import+  imported
  s" u" type0 s" i1" cst 1 def add  s" u2" type0 s" i2" cst 1 def add  2 ends-with ;
: under-other-name ( -- )
  uses-both  s" i1" nm forged-as !  env @ s" i2" nm scan-env forged ! ;
T{ ' uses-both s" accepted: 2 declarations; refused: 0" says
   ' under-other-name s\" \nu: not supported yet by LeanForth: it uses 'i1', which was another" says  0 forged !
   -> 0 true 2 true }T
\ The same of an import that the file names only through another one.
: below ( -- )
  0 forged !  0 box env !  s" imp" prop import+  s" imp2" s" imp" cst import+  imported
  s" w" type0 s" imp2" cst 1 def add  1 ends-with ;
: forges ( c-addr u value -- )   \ the finished file has another constant of that name
  >r 2dup type0 r> 1 def decl-val 1 cinfo-new forged !  nm forged-as ! ;
: below-changed ( -- ) below  s" imp" prop prop all forges ;
T{ ' below s" accepted: 1 declaration" says
   ' below-changed s\" \nw: not supported yet by LeanForth: it uses 'imp', which was another constant when" says  0 forged !
   -> 0 true 2 true }T
\ An import that Lean code replaced before it was used, and left so: the finished file agrees
\ with what was checked, but whoever imports the file gets what the module holds. The same of
\ one that no module holds. (Two equal theorems of two modules are one, as for Lean.)
: replaced-import ( -- )
  prop imports-one  0 box env !  s" imp" prop prop all import+  s" u" uses-imp  1 ends-with ;
T{ ' replaced-import s\" \nu: not supported yet by LeanForth: it uses 'imp', which is not what its module holds\n" says
   -> 2 true }T
: of-no-module ( -- )
  prop imports-one  s" new" prop import+  s" w" type0 s" new" cst 1 def add  1 ends-with ;
T{ ' of-no-module s\" \nw: not supported yet by LeanForth: it uses 'new', which is not what its module holds\n" says
   -> 2 true }T
: thm+ ( value -- )   \ theorem it : forall p : Prop, p -> p := value
  >r s" it" prop 0 bv 1 bv all all r> thm decl-val 2 cinfo-new env+ ;
: id-proof ( -- e ) prop 0 bv 0 bv lam lam ;
: other-proof ( -- e ) prop 0 bv  1 bv 0 bv lam 0 bv app  lam lam ;
: other-proofs ( -- )
  0 box env !  id-proof thm+ imported  0 box env !  other-proof thm+
  s" v" prop 0 bv 1 bv all all s" it" cst thm add  1 ends-with ;
T{ ' other-proofs s\" \nv: accepted; axioms: none" says -> 0 true }T
\ The modules and what Lean read of them do not pair: nothing is judged.
: unpaired ( -- ) imports  s" M2" nm 1 mk-empty-array mk-empty-array 0 md-of listed+  1 ends-with ;
T{ ' unpaired s" is not one this command can check" says  ' unpaired s" u: accepted" says
   -> 5 true 5 false }T
\ What the kernel makes of a string literal, "a" = String.ofList [Char.ofNat 97], counts as
\ used, though no declaration names Char.ofNat: c : Q "a" := q, q : Q (String.ofList [ch]) by
\ Char.ofNat := fun _ => ch. (d, of the same literal, is judged by its own slot.)
: ax+ ( n type -- ) none swap cval 0 axiom-val 0 cinfo-new env+ ;
: Ch ( -- e ) s" Char" cst ;
: list-u ( l e -- e' ) >r s" List" nm swap 0 box list-cons expr-mk-const r> app ;
: Chs ( -- e ) zero Ch list-u ;
: ax-u+ ( n type -- )
  s" u" one swap cval 0 axiom-val 0 cinfo-new env+ ;
: lu ( -- l ) s" u" param ;
: type-u ( -- e ) lu succ sort ;
: cons. ( c-addr u -- n ) s" List" nm -rot nm. ;
: at0 ( n -- e ) zero 0 box list-cons expr-mk-const ;
: one-ch ( -- e )   \ [ch]
  s" cons" cons. at0 Ch app s" ch" cst app  s" nil" cons. at0 Ch app app ;
: ofNat! ( e -- )   \ Char.ofNat := fun _ => e
  s" Nat" cst swap lam  s" Char" nm s" ofNat" nm. own {: v n ns :}
  n none s" Nat" cst Ch all cval v 1 regular ns 1 defn-val 1 cinfo-new env+ ;
: Q ( e -- e' ) s" Q" cst swap app ;
: strings ( -- )
  0 box env !  s" Nat" nm type0 ax+  s" Char" nm type0 ax+  s" String" nm type0 ax+
  s" List" nm type-u type-u all ax-u+
  s" nil" cons.  type-u lu 0 bv list-u all ax-u+
  s" cons" cons.  type-u 0 bv lu 1 bv list-u lu 2 bv list-u all all all ax-u+
  s" ch" nm Ch ax+  s" ch2" nm Ch ax+  s" ch" cst ofNat!
  s" String" nm s" ofList" nm. Chs s" String" cst all ax+
  s" Q" nm s" String" cst prop all ax+
  s" q" nm s" String" nm s" ofList" nm. 0 box expr-mk-const one-ch app Q ax+  imported ;
: q-of ( c-addr u -- ) s" a" str-lit Q s" q" cst thm add ;
: literal ( -- ) strings s" c" q-of s" d" q-of  2 ends-with ;
: literal-changed ( -- )
  literal  env @  0 box env !  s" ch2" cst ofNat!  newest forged !  env !
  s" Char" nm s" ofNat" nm. forged-as ! ;
T{ ' literal s\" \nc: accepted; NOT PROVED: depends on" says -> 6 true }T
T{ ' literal-changed s\" \nc: not supported yet by LeanForth: it uses 'Char.ofNat', which was another" says
   ' literal-changed s\" \nd: not supported yet by LeanForth: it uses 'Char.ofNat', which was another" says  0 forged !
   -> 2 true 2 true }T
\ A theorem of that name that the finished file does hold is no example any more.
: example-kept ( -- ) ['] example+ over-true  put-back  0 ends ;
T{ ' example-kept s\" \nexample: not supported yet by LeanForth: it uses 'C', which is not in" says -> 2 true }T
\ Another way round: the file's own C comes first; then, from before it, another C is put in
\ without the kernel, whose slot is as an import's, and c is checked over that one. Both C are
\ constants the kernel took. (No C is an import's: the final one was inserted.)
: raw+ ( decl -- ) decl-val 1 cinfo-new env @ list-cons env ! ;
: no-proof ( -- e ) prop 0 bv all ;
: id-type ( -- e ) prop 0 bv 1 bv all all ;
: other-branch ( -- )
  truth add  env @ dup inc before !  no-proof claim  env @  before @ env !
  s" C" prop id-type 1 def raw+  s" c" s" C" cst prop 0 bv 0 bv lam lam thm add
  env @ hd dup inc kept !  env ! put-back 0 ends ;
T{ ' other-branch s\" \nc: not supported yet by LeanForth: it uses 'C', which was another" says -> 2 true }T
\ Nor is one that the closure met and could not write: the second C of two put in so.
: d-over-c ( -- ) s" d" s" C" cst prop 0 bv 0 bv lam lam thm add ;
: met-only ( -- )
  truth add  env @ dup inc before !
  s" C" prop id-type 1 def raw+  s" c" s" C" cst prop 0 bv 0 bv lam lam thm add
  env @ hd dup inc kept !  before @ env !  s" C" prop no-proof 1 def raw+  d-over-c
  put-back  0 ends ;
T{ ' met-only s\" \nc: not supported yet by LeanForth: it uses 'C', which was another" says nip -> true }T
\ A block counts as one: v does not name C, its constructor does. (v alone is put back.)
: v-over-c ( -- decl )   \ inductive v : Prop | a : C -> v
  s" v" nm prop  s" v" nm s" a" nm. s" C" cst s" v" cst all 0 ctor-2  0 box list-cons
  0 3 0 alloc-ctor 2 field! 1 field! 0 field!  0 box list-cons
  0 box 0 box rot 6 3 1 alloc-ctor 2 field! 1 field! 0 field! 0 swap 3 cells u8-field! ;
: v+ ( -- )   \ v, not its constructor, is the one put back
  ax-A add  env @ dup inc before !  true-claim  v-over-c add
  env @ s" v" nm scan-env dup inc kept !  before @ env ! ;
: over-block ( -- ) v+  A claim  put-back  0 ends ;
T{ ' over-block s\" \nv: not supported yet by LeanForth: it uses 'C', which was another" says -> 2 true }T
: prop-named ( value n -- )   \ def n : Prop := value
  {: v n :} n none prop cval v 1 regular n one-of 1 defn-val 1 decl add ;
\ So does the other way: v is the file's own, its constructor another constant there.
: other-ctor ( -- ) v+  true-claim  A s" v" nm s" a" nm. prop-named  put-back  0 ends ;
T{ ' other-ctor s\" \nv: not supported yet by LeanForth: it uses 'v.a', which was another" says -> 2 true }T
\ A constant of a block needs the whole block: v alone is named, its constructor, its recursor and the C that
\ only the constructor names are counted too.
: imports-block ( -- )
  s" C" type0 prop 1 def add  v-over-c add  ks-close  imported   \ (a session over them as imports)
  s" u" prop s" v" cst 1 def add 1 ends-with ;
T{ ' imports-block s" u: accepted; axioms: none; uses 4 imported constants" says -> 0 true }T
\ A name that ends in a number is found.
: C.1 ( -- n ) s" C" nm 1 box name-mk-num ;
: numbered ( value -- ) C.1 prop-named ;
: c1+ ( -- ) A A all numbered  s" c" C.1 0 box expr-mk-const proves ;
: other-number ( -- ) ax-A add  env @ dup inc before !  c1+  env @ hd dup inc kept !
  before @ env !  A numbered  put-back  0 ends ;
T{ ' other-number s\" \nc: not supported yet by LeanForth: it uses 'C.1', which was another" says -> 2 true }T
\ An empty file.
: empty ( -- ) 0 ends ;
T{ ' empty s" accepted: 0 declarations; refused: 0" says -> 0 true }T

\ A name is an example's by its last part, never the anonymous or a numbered one.
T{ 0 box example? s" _example" nm 1 nm# example? s" N" nm s" _example" nm. example?
   -> false false true }T
\ ---- What no file gives: an axiom of the allowlist among the unlisted ones is not named; a
\ slot with no axioms to read, or no constant, is a fault; the other verdict; a map's size
\ past a cell; a report line that is no JSON object.
T{ ' good status-of [: kss-base# .unlisted ;] >string-execute nip -> 0 0 }T
T{ 999 ' drop ' axioms-each catch nip nip 0 ' slot-name catch nip -> axioms-unread axioms-unread }T
T{ exit-limit verdict-text s" not checked" compare -> 0 }T
T{ -1 cell-to-nat 0 box 0 ctor-2 0 ctor-1 map-size -> 0 }T
T{ cli-start [: j-open s" k" jw jw-key j-close ;] >string-execute 2drop cli-worst @ -> exit-fault }T

\ ---- Without --strict-axioms, as `check`: Lean's 0, each such line marked, a note. Nothing
\ else changes.
strict? off
T{ ' by-axiom s" t: accepted; NOT PROVED: depends on A; uses " says -> 0 true }T
T{ ' by-axiom s" accepted: 2 declarations, 2 of them NOT PROVED; refused: 0" says -> 0 true }T
T{ ' by-axiom s" note: NOT PROVED declarations keep Lean's exit status; --strict-axioms" says
   -> 0 true }T
T{ ' by-helper s" t.match_1: accepted; NOT PROVED: depends on A" says -> 0 true }T
T{ ' by-example s" example: accepted; NOT PROVED: depends on A" says -> 0 true }T
T{ ' dropped status-of ' wrong-example status-of ' smuggled status-of -> 2 1 2 }T
strict? on
T{ ' by-axiom s" note: " says -> 6 false }T
\ ---- As JSON: one object a line.
T{ ' good s\" {\"declaration\":\"p\",\"verdict\":\"accepted\",\"proved\":true,\"axioms\":[],\"importedConstants\":0}" by-json
   -> 0 true }T
T{ ' relaxed-two s\" {\"declaration\":\"u\",\"verdict\":\"relaxed\",\"class\":\"unsafe\"}" by-json -> 0 true }T
T{ ' relaxed-partial s\" {\"declaration\":\"q\",\"verdict\":\"relaxed\",\"class\":\"partial\"}" by-json -> 0 true }T
T{ ' relaxed-two s\" \"accepted\":1,\"acceptedAuxiliary\":0,\"notProved\":0,\"relaxed\":2,\"refused\":0" by-json -> 0 true }T
T{ ' by-axiom s\" \"proved\":false,\"axioms\":[\"A\"]" by-json -> 6 true }T
T{ ' wrong s\" {\"declaration\":\"w\",\"verdict\":\"rejected\",\"reason\":" by-json -> 1 true }T
T{ ' good s\" \"accepted\":3,\"acceptedAuxiliary\":0,\"notProved\":0,\"relaxed\":0,\"refused\":0,\"wrongAttempts\":0,\"importedNotChecked\":900,\"importedChecked\":0,\"status\":0}" by-json
   -> 0 true }T
T{ ' errors-only s\" \"version\":\"0.1\",\"final\":false,\"seeds\":\"known\",\"machineCode\":false,\"leanErrors\":true,\"accepted\":0,\"acceptedAuxiliary\":0,\"notProved\":0,\"relaxed\":0,\"refused\":0,\"wrongAttempts\":0,\"status\":1}" by-json -> 1 true }T

\ ---- --compare: beside a module file that Lean made of another file. After the verdicts,
\ before the summary; 7 only when nothing else gives a status; no verdict changes.
: plain-olean ( -- c-addr u ) s" tests/bridge/fixtures/PlainModule.olean" ;
: beside ( xt -- n c-addr u ) fresh plain-olean el el-olean 2! ['] ran >string-execute ;
: compared-says ( xt c-addr u -- n flag ) 2>r beside 2r> holds ;
T{ ' good s\" compared with tests/bridge/fixtures/PlainModule.olean: the file's constants are not all Lean's\n  equal: 0; equal but for binders or hints: 0; same statement, other proof: 0; different: 0; only here: 2 (" compared-says
   -> 7 true }T
T{ ' good s" p: accepted; axioms: none" compared-says -> 7 true }T
T{ ' good s\" \naccepted: 3 declarations; refused: 0" compared-says -> 7 true }T
T{ ' good s" ; only in Lean's: " compared-says -> 7 true }T
\ Lean's own file (def A : Type := Prop) made again: all equal and status 0; made as an abbrev,
\ not. Whatever else gives a status keeps it.
: plain ( -- ) s" A" type0 prop 1 def add 0 ends ;
: plain-abbrev ( -- )
  s" A" nm none type0 cval prop 1 box s" A" nm 0 box list-cons 1 defn-val 1 decl add  0 ends ;
T{ ' plain s\" \ncompared with tests/bridge/fixtures/PlainModule.olean: the file's constants are all Lean's\n  equal: 1; equal but for binders or hints: 0; same statement, other proof: 0; different: 0; only here: 0; only in Lean's: 0\naccepted: 1 declarations" compared-says
   -> 0 true }T
\ The same constant over other imports than the module file's (which has none) is not Lean's.
: importing-m ( xt -- )   \ xt while the header has `import M`
  mk-empty-array s" M" nm import-of array-push parsed-imports !  execute  parsed-imports @ dec  parsed-imports off ;
: other-imports-told ( -- n flag )
  ['] plain s\" the file's constants are not all Lean's\n  the imports are not those of Lean's file: only here: 1 (import M); only in Lean's: 0\n  equal: 1; " compared-says ;
T{ ' other-imports-told
   importing-m -> 7 true }T
T{ ' plain-abbrev s" not all Lean's" compared-says
   ' plain-abbrev s" equal: 0; equal but for binders or hints: 1 (A); same" compared-says
   -> 7 true 7 true }T
\ Constants equal but for the numbers in names that Lean makes up: Lean's for a .lf file, and
\ not for a Lean file; one that differs more is not Lean's in either.
: tallied ( how c-addr u -- )   \ one constant h that compares so, of file c-addr u
  plain-olean el el-olean 2!  el el-file 2!  tallies-new
  s" h" nm dup rot false swap tally-name+ dec ;
: tallied-says ( how c-addr u c-addr2 u2 -- flag leans? )
  2>r tallied ['] t-compared >string-execute 2r> holds leans? ;
T{ cmp-renumbered s" a.lf" s\" are all Lean's, but for numbers in names that Lean makes up\n" tallied-says
   cmp-renumbered s" a.lf" s\" ; only in Lean's: 0; equal but for numbers in names that Lean makes up: 1 (h)\n" tallied-says
   cmp-renumbered s" a.lean" s" are not all Lean's" tallied-says
   cmp-noted s" a.lf" s\" are all Lean's, but for position notes\n" tallied-says
   cmp-noted s" a.lf" s\" ; only in Lean's: 0; equal but for a position note: 1 (h)\n" tallied-says
   cmp-noted s" a.lean" s" are not all Lean's" tallied-says
   cmp-near s" a.lf" s" are not all Lean's" tallied-says
   cmp-proof s" a.lf" s" are not all Lean's" tallied-says
   cmp-different s" a.lf" s" are not all Lean's" tallied-says
   cmp-here s" a.lf" s" are not all Lean's" tallied-says
   cmp-lean s" a.lf" s" are not all Lean's" tallied-says
   cmp-equal s" a.lf" s\" are all Lean's\n" tallied-says
   -> true true true true true false true true true true true false true false true false true false true false true false true true }T
: both-tallied ( -- c-addr u )
  cmp-renumbered s" a.lf" tallied  s" k" nm dup false cmp-noted tally-name+ dec  ['] t-compared >string-execute ;
T{ both-tallied s\" are all Lean's, but for numbers in names that Lean makes up and for position notes\n" holds -> true }T
T{ cmp-quoted s" a.lf" s\" ; only in Lean's: 0; equal but for a made-up number in a name that is quoted in it: 1 (h)\n" tallied-says
   cmp-quoted s" a.lf" s\" are all Lean's, but for such numbers in quoted names\n" tallied-says
   cmp-quoted s" a.lean" s" are not all Lean's" tallied-says
   -> true true true true true false }T
T{ cmp-placed s" a.lf" s\" ; only in Lean's: 0; equal but for the place of a panic: 1 (h)\n" tallied-says
   cmp-placed s" a.lf" s\" are all Lean's, but for the places of panics\n" tallied-says
   cmp-placed s" a.lean" s" are not all Lean's" tallied-says
   -> true true true true true false }T
\ Of more names than are kept, "..." says so.
: some-names ( n -- c-addr u )
  mk-empty-array s" p" nm array-push s" q" nm array-push
  dup >r ['] .names >string-execute r> dec ;
T{ 2 some-names s"  (p, q)" compare 3 some-names s"  (p, q, ...)" compare -> 0 0 }T
T{ ' by-axiom beside 2drop ' wrong-example beside 2drop ' dropped beside 2drop -> 6 1 2 }T
\ The imports are asked for to read their files ahead, and to compare them; never of a header
\ with an error: Lean's code panics at it.
variable imports-asked
: asked-with ( xt -- n )   \ how often, in a run of xt beside a module file
  imports-asked off  [: 1 imports-asked +! ;] is header-read'
  beside 2drop drop  ['] noop is header-read'  imports-asked @ ;
T{ ' plain asked-with  ' errors-only asked-with -> 2 1 }T
header-bad on
T{ ' errors-only asked-with -> 0 }T
header-bad off
\ The same imports, listed otherwise: a remark in both forms, and no other status.
: relisted ( xt -- n c-addr u ) plain-olean el el-olean 2!  tallies-new  cp cp-relisted on  >string-execute 0 -rot ;
T{ ' t-compared relisted s\" all Lean's\n  the imports are those of Lean's file, listed otherwise (order, or one twice): a file that imports this one can find other instances first\n  equal: 0" holds -> 0 true }T
T{ ' j-compared relisted s\" \"same\":true,\"importsListedOtherwise\":true,\"checked\":" holds -> 0 true }T
\ What @[init] and initialize leave: only of a text, and only where it is not Lean's list.
: inits-told-as ( how name-addr name-u xt -- n c-addr u )
  {: how a u xt :}  a u el el-file 2!  tallies-new  how cp cp-inits-how !  xt >string-execute 0 -rot ;
T{ inits-one s" a.lf" ' t-compared inits-told-as s\" all Lean's\n  equal: 0" holds
   inits-other s" a.lf" ' t-compared inits-told-as s\" not all Lean's\n  what @[init] and initialize leave is not Lean's: another function fills a constant, or another order\n  equal: 0" holds
   inits-unread s" a.lf" ' t-compared inits-told-as s\" not all Lean's\n  what @[init] and initialize leave could not be read, and is not compared\n  equal: 0" holds
   -> 0 true 0 true 0 true }T
T{ inits-one s" a.lf" ' j-compared inits-told-as s\" \"same\":true,\"checked\":" holds
   inits-other s" a.lf" ' j-compared inits-told-as s\" \"same\":false,\"initialize\":\"other\",\"checked\":" holds
   inits-unread s" a.lf" ' j-compared inits-told-as s\" \"same\":false,\"initialize\":\"notCompared\",\"checked\":" holds
   -> 0 true 0 true 0 true }T
\ (It is asked of a text alone: a Lean file has no list, and that is no fault of it.)
T{ s" a.lf" el el-file 2!  tallies-new  true ?renamed compared-inits
   tallies-new  false ?renamed compared-inits
   s" a.lean" el el-file 2!  tallies-new  true ?renamed compared-inits -> true inits-unread false inits-one true inits-one }T
\ Of a text whose declarations another process handed over, that one's list is asked, not this one's.
: no-inits ( -- entries ) mk-empty-array array-of-one mk-empty-array array-push ;
: inits-asked ( handed? -- how )   \ this one has none, the other and Lean's an empty one
  0 inits-told  no-inits un un-inits !  s" a.lf" el el-file 2!  el el-handed !
  tallies-new  no-inits cp cp-inits held!  true ?renamed drop  compared-inits  un un-inits held-go  el el-handed off ;
T{ false inits-asked  true inits-asked -> inits-unread inits-one }T
\ The list is taken from the module file that Lean's writer makes of the text, and only then; where
\ the writer fails there is none.
: written-inits ( -- md )   \ one constant x that initialize fills, and the builtin list empty
  0 box mk-empty-array mk-empty-array mk-empty-array
  mk-empty-array s" Lean.regularInitAttr" dotted  s" x" nm s" initFn" nm 0 ctor-2 array-of-one  0 ctor-2 array-push
  0 5 1 alloc-ctor 4 field! 3 field! 2 field! 1 field! 0 field! ;
: inits-of ( c-addr u xt compare? -- entries | 0 )   \ of this file, with that writer
  0 inits-told  0 box el el-final !  if plain-olean else 0 0 then el el-olean 2!
  whole-written !  el el-file 2!  inits!  told-inits ;
: writer-done ( -- r ) written-inits 0 ctor-1 ;
: writer-failed ( -- r ) s" no" mk-string 18 ctor-1 1 ctor-1 ;
T{ s" a.lf" ' writer-done true inits-of dup array-size swap 0 array-get-core 0 array-get-core hd name-last string-text s" x" compare
   s" a.lf" ' writer-failed true inits-of  s" a.lean" ' writer-done true inits-of  s" a.lf" ' writer-done false inits-of -> 2 0 0 0 0 }T
0 inits-told
T{ ' relaxed-two s\" \n  unsafe and partial, apart: equal: 0; equal but for binders or hints: 0; same statement, other proof: 0; different: 0; only here: 2 (u, U); only in Lean's: 0\n" compared-says -> 7 true }T
T{ ' good s" unsafe and partial, apart" compared-says -> 7 false }T
T{ ' errors-only s" not compared with tests/bridge/fixtures/PlainModule.olean: Lean reported errors"
   compared-says -> 1 true }T
T{ ' good s" compared with" says -> 0 false }T
: json-beside ( xt c-addr u -- n flag )
  2>r fresh plain-olean el el-olean 2! true el el-json ! ['] ran >string-execute 2r> holds ;
T{ ' plain s\" {\"comparedWith\":\"tests/bridge/fixtures/PlainModule.olean\",\"same\":true,\"checked\":{\"equal\":{\"constants\":1,\"first\":[\"A\"]},\"otherBinders\":{\"constants\":0,\"first\":[]},\"otherProof\":{\"constants\":0,\"first\":[]},\"different\":{\"constants\":0,\"first\":[]},\"onlyHere\":{\"constants\":0,\"first\":[]},\"onlyInLean\":{\"constants\":0,\"first\":[]},\"renumbered\":{\"constants\":0,\"first\":[]},\"noted\":{\"constants\":0,\"first\":[]},\"quoted\":{\"constants\":0,\"first\":[]},\"placed\":{\"constants\":0,\"first\":[]},\"renamed\":{\"constants\":0,\"first\":[]}},\"unsafeOrPartial\":{\"equal\":{\"constants\":0,\"first\":[]},\"otherBinders\":{\"constants\":0,\"first\":[]},\"otherProof\":{\"constants\":0,\"first\":[]},\"different\":{\"constants\":0,\"first\":[]},\"onlyHere\":{\"constants\":0,\"first\":[]},\"onlyInLean\":{\"constants\":0,\"first\":[]},\"renumbered\":{\"constants\":0,\"first\":[]},\"noted\":{\"constants\":0,\"first\":[]},\"quoted\":{\"constants\":0,\"first\":[]},\"placed\":{\"constants\":0,\"first\":[]},\"renamed\":{\"constants\":0,\"first\":[]}}}\n" json-beside
   ' plain s\" \"status\":0}" json-beside ' plain-abbrev s\" \"same\":false," json-beside
   -> 0 true 0 true 7 true }T
: other-imports-json ( -- n flag )
  ['] plain s\" \"same\":false,\"imports\":{\"onlyHere\":[\"import M\"],\"onlyInLean\":[]},\"checked\":{\"equal\":{\"constants\":1," json-beside ;
T{ ' other-imports-json
   importing-m -> 7 true }T
T{ ' good s\" {\"comparedWith\":\"tests/bridge/fixtures/PlainModule.olean\",\"same\":false,\"checked\":{\"equal\":{\"constants\":0,\"first\":[]},\"otherBinders\":{\"constants\":0,\"first\":[]},\"otherProof\":" json-beside -> 7 true }T
T{ ' good s\" \"onlyHere\":{\"constants\":2,\"first\":[\"q\",\"p\"]},\"onlyInLean\":{\"constants\":" json-beside -> 7 true }T
T{ ' good s\" \"unsafeOrPartial\":{\"equal\":{\"constants\":0," json-beside -> 7 true }T
T{ ' good s\" \"status\":7}" json-beside -> 7 true }T
T{ ' errors-only s\" \"notCompared\":\"Lean reported errors\"}" json-beside -> 1 true }T
\ A file that is no module file: 4, the verdicts said all the same.
: beside-text ( xt -- n c-addr u ) fresh s" tests/cli/elab.fs" el el-olean 2! ['] ran >string-execute ;
T{ ' good beside-text s" not compared with tests/cli/elab.fs: " holds -> 4 true }T
T{ ' good beside-text s" p: accepted" holds -> 4 true }T

: to-times-off ( x -- ) tm tm-on ! ;
\ ---- --times: a line for each part, after all else and whatever became of the file; no
\ verdict or status changes; the second check's parts only for a file with one.
: with-times ( -- n ) times-on ['] elab-file catch ?dup if stopped else 0 then ?times ;
\ Each digit of a text made 0: how long a part took is the machine's (a busy one needs more
\ than half a millisecond for nothing), that it took under 10 seconds is not. The numbers
\ themselves are compared below, from values set by hand.
: zeros ( c-addr u -- c-addr u )
  2dup bounds ?do i c@ decimal-digit? if [char] 0 i c! then loop ;
: timed ( xt -- n c-addr u ) fresh ['] with-times >string-execute  0 to-times-off ;
s" 0" shell-loaders 2!   \ (starting them takes time)
T{ ' good timed zeros s\" \ntimes, processor and wall:\n  the seeds: 0.000 s, 0.000 s\n  the imports: 0.000 s, 0.000 s\n  Lean's code: " holds -> 0 true }T
0 0 shell-loaders 2!
T{ ' imports timed s"  s (1 constants)" holds -> 0 true }T
T{ ' good timed s"   the file's own: " holds -> 0 true }T
T{ ' good timed s"  s (3 constants)" holds -> 0 true }T
T{ ' good timed s" second check" holds -> 0 false }T
T{ ' wrong timed s"   in all: " holds -> 1 true }T
T{ ' ends-itself timed s"   in all: " holds -> 2 true }T
T{ ' good s" times" says -> 0 false }T
\ Every line, its times, counts and the sum, from values set by hand: processor 1.0 and wall
\ 2.0 s for part 0, 1.1 and 2.1 for the next, and so on; the checks' constants 5, 6 and 7, 8;
\ the second check's lines only with one.
: part! ( k -- ) >r r@ 100000 * dup 1000000 + swap 2000000 +
  r> tm tm-watch [ lf-lib-private >order ] sw-charge [ previous ] cell-pair! ;
: counts! ( -- ) 4 0 do i 5 + i cells el el-checked + ! loop ;
: by-hand ( module? xt -- c-addr u ) swap
  el el-module !  counts!  0 la la-files !  tm /tm erase  #times-parts 0 do i part! loop
  >string-execute  tm /tm erase  el /el erase ;
: hand-times ( module? -- c-addr u ) ['] t-times by-hand ;
: first-lines ( -- )
  ." times, processor and wall:" cr
  ."   the seeds: 1.100 s, 2.100 s" cr ."   the imports: 1.200 s, 2.200 s" cr
  ."   Lean's code: 1.300 s, 2.300 s" cr
  ."   imported constants: 1.400 s, 2.400 s (5 constants)" cr
  ."   the file's own: 1.500 s, 2.500 s (6 constants)" cr ;
: second-lines ( -- )
  ."   imported constants, second check: 1.600 s, 2.600 s (7 constants)" cr
  ."   the file's own, second check: 1.700 s, 2.700 s (8 constants)" cr ;
: last-lines ( -- )
  ."   the rest: 1.000 s, 2.000 s" cr ."   in all: 10.800 s, 18.800 s" cr ;
: hand-lines ( module? -- c-addr u )
  [: first-lines if second-lines then last-lines ;] >string-execute ;
T{ true hand-times true hand-lines compare  false hand-times false hand-lines compare -> 0 0 }T
\ The same as JSON.
: hand-json ( module? -- c-addr u ) ['] j-times by-hand ;
: first-objects ( -- )
  .\" {\"times\":[{\"part\":\"seeds\",\"cpuMs\":1100,\"wallMs\":2100}"
  .\" ,{\"part\":\"imports\",\"cpuMs\":1200,\"wallMs\":2200}"
  .\" ,{\"part\":\"leanCode\",\"cpuMs\":1300,\"wallMs\":2300}"
  .\" ,{\"part\":\"importedConstants\",\"cpuMs\":1400,\"wallMs\":2400,\"constants\":5}"
  .\" ,{\"part\":\"ownConstants\",\"cpuMs\":1500,\"wallMs\":2500,\"constants\":6}" ;
: second-objects ( -- )
  .\" ,{\"part\":\"importedConstantsAgain\",\"cpuMs\":1600,\"wallMs\":2600,\"constants\":7}"
  .\" ,{\"part\":\"ownConstantsAgain\",\"cpuMs\":1700,\"wallMs\":2700,\"constants\":8}" ;
: last-objects ( -- )
  .\" ,{\"part\":\"rest\",\"cpuMs\":1000,\"wallMs\":2000}]"
  .\" ,\"filesAhead\":{\"ready\":0,\"taken\":" loaded-used# .decimal ." }}" cr ;
: hand-objects ( module? -- c-addr u )
  [: first-objects if second-objects then last-objects ;] >string-execute ;
T{ true hand-json true hand-objects compare  false hand-json false hand-objects compare -> 0 0 }T
\ Lean's code runs in its part.
variable ran-in
: notes-part ( -- ) tm tm-watch [ lf-lib-private >order ] sw-part [ previous ] @ ran-in !  0 ends ;
T{ ' notes-part timed 2drop ran-in @ part-lean = -> 0 true }T
: json-times ( -- n ) true el el-json ! with-times ;
: timed-json ( xt -- n c-addr u ) fresh ['] json-times >string-execute  0 to-times-off ;
T{ ' imports timed-json s\" {\"times\":[{\"part\":\"seeds\",\"cpuMs\":" holds -> 0 true }T
T{ ' imports timed-json s\" {\"part\":\"importedConstants\",\"cpuMs\":" holds -> 0 true }T
T{ ' imports timed-json s\" ,\"constants\":1},{\"part\":\"ownConstants\"," holds -> 0 true }T
T{ ' imports timed-json s" ownConstantsAgain" holds -> 0 false }T

\ ---- Files that end otherwise: the report's first line stands before the error too, so that
\ one the file printed itself is never the last.
T{ ' ends-itself s" the file ended the process itself" says -> 2 true }T
: interprets ( -- ) rt-no-interpreter throw ;
T{ ' interprets s" not supported yet by LeanForth: the file runs Lean code" says -> 2 true }T
: refuses-ir ( -- ) [ lf-il >order ] ir-refused-throw [ previous ] throw ;
T{ ' refuses-ir status-of -> 2 }T
\ A body of the seeds that cannot be read, found when it is first needed.
: spoiled ( -- ) [ lf-il >order ] outcome-invalid seed-fail [ previous ] ;
: too-deep-body ( -- ) [ lf-il >order ] outcome-full seed-fail [ previous ] ;
T{ ' spoiled s" error: a seed file has a body that is malformed or too large; nothing" says
   -> 4 true }T
T{ ' too-deep-body status-of -> 3 }T
: deadlocks ( -- ) [ lf-rt >order ] rt-deadlock [ previous ] throw ;
T{ ' deadlocks s" error: not supported yet by LeanForth: tasks wait and no task is left to run that could end a wait" says -> 2 true }T
: crowds ( -- ) [ lf-rt >order ] rt-many-waits [ previous ] throw ;
T{ ' crowds s" error: too many tasks wait at once for LeanForth" says -> 3 true }T
T{ ' raises s" uncaught exception: the interpreter stopped; nothing" says -> 5 true }T
T{ ' raises s\" \n---- LeanForth's report ----\nerror: uncaught exception" says -> 5 true }T
T{ ' ends-itself s\" \n---- LeanForth's report ----\nerror: the file ended" says -> 2 true }T
: faults ( -- ) -9 throw ;
T{ ' faults s" internal fault" says -> 5 true }T
T{ ' good status-of parsed-to @ unbox parsed-crlf @ -> 0 0 1 }T   \ the whole text, as Lean does

\ ---- A run that stops early for a reason of LeanForth's gives 2, says why, and reports what the
\ kernel had checked until then: accepted, not proved, relaxed, refused; never of a faulted run.
\ What Lean made of a refusal, and its own errors, are not known then, and it says so.
lf-il order+  s" word-of-no-runtime" rt-need  s" word-of-no-runtime" rt-xt drop constant no-word  previous
: needs-word ( -- )
  truth add  ax-A add  s" U" prop 1 ax add  s" u" gap+  s" w" prop prop thm add  no-word execute ;
T{ ' needs-word s\" error: not supported yet by LeanForth: the file runs Lean code that needs the runtime word 'word-of-no-runtime', which is not written yet\n" says -> 2 true }T
T{ ' needs-word s\" \np: accepted; axioms: none; uses 0 imported" says -> 2 true }T
T{ ' needs-word s\" \nA: NOT PROVED: depends on A; uses" says -> 2 true }T
T{ ' needs-word s" A: accepted" says -> 2 false }T
\ So are the imports that an unsafe one used.
: loose-stops ( -- ) loose-imports no-word execute ;
T{ ' loose-stops s\" \nimported constants: 2 reached and checked in this run, 2 of them unsafe or partial (relaxed: they prove nothing)\n" says
   ' loose-stops s\" \"importedChecked\":2,\"importedRelaxed\":2,\"status\":2}" by-json -> 2 true 2 true }T
T{ ' needs-word s\" \nU: relaxed (unsafe)" says -> 2 true }T
T{ ' needs-word s\" \nu: not supported yet" says -> 2 true }T
T{ ' needs-word s\" \nw: rejected: " says  ' needs-word s" wrong" says -> 2 true 2 false }T
T{ ' needs-word s\" \nstopped early: this is what was checked until then, not the whole file\nLean's own messages were not printed: its errors, if any, are not known\naccepted: 1 declarations; NOT PROVED: 1; relaxed (they prove nothing): 1; refused: 2\nimported constants: 0 reached and checked in this run\n" says -> 2 true }T
T{ ' needs-word s\" ,\"leanErrorsShown\":false,\"accepted\":1,\"acceptedAuxiliary\":0,\"notProved\":1,\"relaxed\":1,\"refused\":2,\"wrongAttempts\":0,\"importedChecked\":0,\"status\":2}\n" by-json -> 2 true }T
\ A refusal for an import LeanForth's kernel rejects stays the more severe.
: by-import-stops ( -- ) by-import no-word execute ;
T{ ' by-import-stops status-of -> 1 }T
: truth-then ( xt -- ) truth add execute ;
: ends-late ( -- ) ['] ends-itself truth-then ;
: deadlocks-late ( -- ) ['] deadlocks truth-then ;
: interprets-late ( -- ) ['] interprets truth-then ;
: faults-late ( -- ) ['] faults truth-then ;
: raises-late ( -- ) ['] raises truth-then ;
: spoiled-late ( -- ) ['] spoiled truth-then ;
T{ ' ends-late s\" \np: accepted" says  ' deadlocks-late s\" \np: accepted" says
   ' interprets-late s\" \np: accepted" says  ' faults-late s\" p: accepted" says
   ' raises-late s\" p: accepted" says -> 2 true 2 true 2 true 5 false 5 false }T
\ Bits and named axioms that disagree are a fault there too.
: unnamed-late ( -- ) truth add 8 bits! ends-itself ;
T{ ' unnamed-late s\" \nerror: internal fault; nothing of the file counts\n" says
   ' unnamed-late s" p: accepted" says -> 5 true 5 false }T
\ Before anything was added there is no session to read.
T{ ' ends-itself s" accepted" says -> 2 false }T
\ A fault in that report itself (the newest constant without its name): said, and 5, never 2.
2variable spoiled   \ a constant's first field: what it was, where
: spoil ( cinfo -- ) ctor-obj-cptr dup @ over spoiled 2!  8 swap ! ;
: mended ( -- ) spoiled 2@ ! ;
: spoils ( -- ) truth add  env @ hd spoil  no-word execute ;
T{ ' spoils s\" \nerror: internal fault; nothing of the file counts\n" says mended -> 5 true }T
T{ ' spoils s" p: accepted" says mended -> 5 false }T
T{ ' spoils s\" \"stopped\":\"internal fault; nothing of the file counts\"" by-json mended -> 5 true }T
\ The line the fault cut off is ended first, and no count speaks of what was told before it.
: spoils-second ( -- )
  truth add  s" q" type0 prop 1 def add  env @ hd spoil  no-word execute ;
T{ ' spoils-second s\" p: accepted" says mended -> 5 true }T
T{ ' spoils-second s\" \"accepted\":0,\"acceptedAuxiliary\":0,\"notProved\":0,\"relaxed\":0,\"refused\":0,\"wrongAttempts\":0,\"status\":5}" by-json mended -> 5 true }T

\ ---- A task that was to run while the kernel was at work (rt/tasks.fs's unswitched): no verdict
\ at all, also when Lean's code went on, the THROW caught, and whatever ended the run then.
lf-rt order+ lf-rt-private order+
: waits-inside ( -- ) [: promised-task task-get drop ;] unswitched ;
: unpin ( n flag -- n flag ) false pin-broken ! ;
previous previous
: wrong-w ( -- ) s" w" prop prop thm add ;
: disturbed-now ( -- ) truth add wrong-w waits-inside ;
: disturbed-on ( -- ) truth add wrong-w ['] waits-inside catch drop ;
: disturbed-ends ( -- ) disturbed-on 0 ends ;
: disturbed-fails ( -- ) disturbed-on failed ;
: disturbed-stops ( -- ) disturbed-on no-word execute ;
: disturbed-exits ( -- ) disturbed-on ends-itself ;
: disturbed? ( xt -- n flag )
  s" error: internal fault: another task was to run while the kernel was at work; nothing of the file counts" says unpin ;
T{ ' disturbed-now disturbed?  ' disturbed-ends disturbed?  ' disturbed-fails disturbed?
   ' disturbed-stops disturbed?  ' disturbed-exits disturbed?
   -> 5 true 5 true 5 true 5 true 5 true }T
T{ ' disturbed-ends s" p: accepted" says unpin  ' disturbed-ends s" w: wrong as written" says unpin
   ' disturbed-ends s" accepted: 0 declarations" says unpin -> 5 false 5 false 5 false }T
T{ ' disturbed-fails s" w: rejected" says unpin -> 5 false }T
T{ ' disturbed-ends s\" \"accepted\":0,\"acceptedAuxiliary\":0,\"notProved\":0,\"relaxed\":0,\"refused\":0,\"wrongAttempts\":0,\"status\":5}" by-json unpin -> 5 true }T
\ Nor may one still wait when Lean is done, in a file with one check either.
: waiting! ( n -- ) [ lf-rt-private >order ] waiters ! [ previous ] ;
: leaves-waiter ( -- ) truth add 0 ends  1 waiting! ;
T{ ' leaves-waiter disturbed?  0 waiting!  ' leaves-waiter s" p: accepted" says unpin  0 waiting!
   -> 5 true 5 false }T
T{ ' disturbed-stops s" p: accepted" says unpin  ' good status-of -> 5 false 0 }T

\ ---- An axiom that Lean puts in place of a refused declaration: the kernel takes the axiom,
\ but the refused name is never called accepted, whether the run ends or stops.
: replaced ( -- ) wrong-w  s" w" prop 0 ax add ;
: replaced-stops ( -- ) replaced no-word execute ;
: replaced-ends ( -- ) replaced 0 ends ;
: replaced-fails ( -- ) replaced failed ;
T{ ' replaced-stops s" w: accepted" says  ' replaced-ends s" w: accepted" says
   ' replaced-fails s" w: accepted" says -> 2 false 6 false 1 false }T
T{ ' replaced-stops s\" \nw: rejected: " says -> 2 true }T
T{ ' replaced-stops s\" \nw: not proved: an axiom with the name of a declaration the kernel refused\n" says -> 2 true }T
T{ ' replaced-stops s\" \naccepted: 0 declarations; refused: 1\n" says -> 2 true }T
T{ ' replaced-stops s\" {\"declaration\":\"w\",\"verdict\":\"accepted\"" by-json -> 2 false }T
T{ ' replaced-stops s\" {\"declaration\":\"w\",\"verdict\":\"rejected\",\"reason\":" by-json -> 2 true }T
T{ ' replaced-stops s\" \"accepted\":0,\"acceptedAuxiliary\":0,\"notProved\":0,\"relaxed\":0,\"refused\":1,\"wrongAttempts\":0" by-json -> 2 true }T
T{ ' replaced-ends s\" \nw: not proved: an axiom with the name of" says -> 6 true }T
T{ ' replaced-ends s" accepted: 0 declarations; refused: 0; wrong attempts" says -> 6 true }T
\ What rests on it is not proved, and named so.
: rests-on-it ( -- ) wrong-w  ax-A add  s" w" A 0 ax add
  s" v" A s" w" cst thm add  no-word execute ;
T{ ' rests-on-it s\" \nv: NOT PROVED: depends on A, w; uses" says  ' rests-on-it s\" v: accepted" says
   -> 2 true 2 false }T
\ In place of one that LeanForth does not support, and of an example.
: gap-replaced ( -- ) s" u" gap+  s" u" prop 0 ax add ;
: gap-stops ( -- ) gap-replaced no-word execute ;
: gap-ends ( -- ) gap-replaced 0 ends ;
T{ ' gap-stops s" u: accepted" says  ' gap-ends s" u: accepted" says -> 2 false 2 false }T
T{ ' gap-stops s\" \nu: not supported yet" says -> 2 true }T
: example-replaced ( -- )
  s" _example" prop prop thm add  s" _example" prop 0 ax add ;
: example-stops ( -- ) example-replaced no-word execute ;
: example-ends ( -- ) example-replaced 0 ends ;
T{ ' example-stops s" example: accepted" says  ' example-ends s" example: accepted" says
   -> 1 false 1 false }T
\ Another example, a good one, has the same name: it is still told.
: good-example-stops ( -- )
  s" _example" prop prop thm add  s" _example" type0 prop 1 def add  no-word execute ;
T{ ' good-example-stops s\" \nexample: accepted; axioms: none" says -> 1 true }T
\ Refused, then added again and taken: a file that ends holds the second; in a run cut short
\ only the refusal is told.
: again-good ( -- ) s" y" prop prop 1 def add  s" y" type0 prop 1 def add ;
: again-good-ends ( -- ) again-good 0 ends ;
: again-good-stops ( -- ) again-good no-word execute ;
T{ ' again-good-ends s\" \ny: accepted; axioms: none" says -> 0 true }T
T{ ' again-good-stops s" y: accepted" says  ' again-good-stops s\" \ny: rejected: " says
   -> 2 false 2 true }T
\ Several refusals: each name refused is withheld, not the last one's alone.
: two-refused-stops ( -- )
  wrong-w  s" z" prop prop thm add  s" w" type0 prop 1 def add  no-word execute ;
T{ ' two-refused-stops s" w: accepted" says  ' two-refused-stops s\" \nw: rejected: " says
   -> 2 false 2 true }T
\ A group refused: its line names all of it, and each of the names counts as refused. The
\ second is added again and taken.
: group ( val val' -- decl ) 0 box list-cons list-cons 5 ctor-1 ;
: safe-group ( c-addr u c-addr2 u2 -- )
  2>r prop A 1 def decl-val  2r> prop A 1 def decl-val  group add ;
: group-again ( -- ) ax-A add  s" m" s" n" safe-group  s" n" type0 prop 1 def add ;
: group-stops ( -- ) group-again no-word execute ;
: group-ends ( -- ) group-again 0 ends ;
T{ ' group-stops s\" \nm: rejected: invalid mutual definition, declaration is not tagged as unsafe/partial (refused with it: n)\n" says
   -> 2 true }T
T{ ' group-stops s" n: accepted" says  ' group-ends s\" \nn: accepted" says -> 2 false 6 true }T
T{ ' group-ends s" (refused with it: n)" says -> 6 true }T
T{ ' group-stops s\" unsafe/partial\",\"refusedWith\":[\"n\"]}\n" by-json -> 2 true }T
T{ ' replaced-stops s" refusedWith" by-json -> 2 false }T
\ Two groups that differ in their second name alone are two refusals.
: groups ( -- ) ax-A add  s" m" s" n" safe-group  s" m" s" o" safe-group  0 ends ;
T{ ' groups s" refused: 0; wrong attempts Lean went on without: 2" says -> 6 true }T
\ An inductive type's constructors are refused with it.
: with-ctors ( -- decl )   \ inductive v | a (_ : Prop) | b, a as u.mk: not supported
  s" v" nm type0  s" v" nm s" a" marked-ctor  s" v" nm s" b" nm. s" v" cst 0 ctor-2
  0 box list-cons list-cons  0 3 0 alloc-ctor 2 field! 1 field! 0 field!  0 box list-cons
  0 box 0 box rot 6 3 1 alloc-ctor 2 field! 1 field! 0 field! 1 swap 3 cells u8-field! ;
: ctors-refused ( -- ) with-ctors add 0 ends ;
T{ ' ctors-refused s"  (refused with it: v.a, v.b)" says -> 2 true }T
\ The file's own axiom, older than the refusal of another of its name.
: own-axiom ( -- ) ax-A add  s" A" prop prop thm add  0 ends ;
T{ ' own-axiom s\" \nA: not proved: an axiom with the name of a declaration the kernel refused\n" says -> 6 true }T
\ Lean's other axiom, for a declaration whose own type will not do: its type is
\ `sorryAx Prop true`, its name perhaps another of a block's. Only after a refusal, and only so.
: sorry-of ( c-addr u -- type )   \ sorryAx Prop Bool.NAME
  2>r s" sorryAx" cst prop app s" Bool" nm 2r> nm. 0 box expr-mk-const app ;
: sorry-axiom ( c-addr u -- cinfo ) sorry-of >r s" g" r> 0 ax ci ;
T{ ' good status-of s" true" sorry-axiom stand-in? -> 0 false }T
T{ ' wrong status-of s" true" sorry-axiom stand-in? s" false" sorry-axiom stand-in? -> 1 true false }T
T{ s" true" sorry-axiom stand-in-text
   s" an axiom that Lean put in place of a declaration the kernel refused" compare -> 0 }T
T{ s" g" s" sorryAx" cst 0 ax ci stand-in?  s" g" prop 0 ax ci stand-in?
   s" g" s" true" sorry-of prop thm ci stand-in? -> false false false }T
T{ s" g" A 0 bv app 0 bv app 0 ax ci stand-in?  s" g" A 0 bv app A app 0 ax ci stand-in?
   -> false false }T
\ `theorem bad : 1 = 2 := rfl` is added with `sorry`, and Lean's error was not printed.
: with-sorry ( -- )
  s" sorryAx" A 0 ax decl-val 0 cinfo-new 0 box list-cons
  ax-A decl-val 0 cinfo-new swap list-cons env !
  s" bad" A s" sorryAx" cst thm add ;
: sorry-stops ( -- ) with-sorry ends-itself ;
T{ ' sorry-stops s\" \nbad: NOT PROVED: depends on A, sorryAx" says  ' sorry-stops s" bad: accepted" says
   -> 2 true 2 false }T
T{ ' sorry-stops s\" {\"declaration\":\"bad\",\"verdict\":\"not proved\",\"proved\":false,\"axioms\":[" by-json
   -> 2 true }T
T{ ' sorry-stops s\" \"accepted\":0,\"acceptedAuxiliary\":0,\"notProved\":1," by-json -> 2 true }T
\ Stopped when Lean had ended the file (by a task left to its end): its errors were shown.
: told-then-stops ( -- ) truth add  true el el-told !  no-word execute ;
T{ ' told-then-stops s" Lean's own messages" says -> 2 false }T
T{ ' told-then-stops s\" \"leanErrorsShown\":true,\"accepted\":1," by-json -> 2 true }T
\ A fault inside a line, at the name of an axiom: the summary object has a line of its own.
: spoils-line ( -- ) with-sorry  env @ tl hd spoil  no-word execute ;
T{ ' spoils-line s\" \"axioms\":[\n{\"format\":\"leanforth-elab-report\"" by-json mended -> 5 true }T
T{ ' spoils-line s\" depends on \nerror: internal fault; nothing" says mended -> 5 true }T

\ In a run cut short a helper that rests on an axiom has a line of its own, and those that do
\ not are counted with the accepted.
: by-helper-stops ( -- )
  ax-A add s" t" nm s" match_1" nm. deep-thm add
  truth add  s" p" nm s" match_1" nm. {: n :}
  n none type0 cval prop 1 regular n one-of 1 defn-val 1 decl add  no-word execute ;
T{ ' by-helper-stops s\" \nt.match_1: NOT PROVED: depends on A" says -> 2 true }T
T{ ' by-helper-stops s" accepted: 1 declarations and 1 more the elaborator made for them; NOT PROVED: 2; refused: 0" says -> 2 true }T
T{ ' by-helper-stops s\" \"accepted\":1,\"acceptedAuxiliary\":1,\"notProved\":2" by-json -> 2 true }T
\ The second check of a `module` file stopped: Lean had ended the file, so it went on without.
T{ ' wrong-only status-of drop  s" why" msg-new why!  0 refusal@ noted? cut-short? -> true true }T
\ A stop once Lean had ended the file: its messages were shown. No count is left after status
\ 5, whatever stopped the run: an environment that cannot be read, a broken session.
T{ ' stage1 s\" \"leanErrorsShown\":true,\"accepted\":0," by-json -> 5 true }T
: zero-counts ( -- c-addr u )
  s\" \"accepted\":0,\"acceptedAuxiliary\":0,\"notProved\":0,\"relaxed\":0,\"refused\":0,\"wrongAttempts\":0,\"status\":5}\n" ;
: twice-refused ( -- ) wrong-w  s" U" prop 1 ax add  ax-A add  twice ;
T{ ' twice zero-counts by-json  ' twice-refused zero-counts by-json -> 5 true 5 true }T

\ ---- One summary, whatever the status: a run that ended is not reported a second time.
: many ( c-addr u c-addr2 u2 -- n )   \ how often the second text is in the first
  {: a u :} 0 >r begin a u search while r> 1+ >r u /string repeat 2drop r> ;
: summaries ( xt -- n )
  fresh true el el-json ! ['] ran >string-execute s\" \"format\":" many nip ;
T{ ' good summaries ' wrong summaries ' unsupported summaries ' ends-late summaries
   ' faults-late summaries ' spoils-second summaries mended -> 1 1 1 1 1 1 }T
T{ ' unsupported elab-of s" u: not supported yet" many  ' dropped elab-of s" accepted: 0" many
   -> 2 1 2 1 }T

\ With --json the summary object is always the last line, with the reason and the status.
T{ ' ends-late s\" {\"format\":\"leanforth-elab-report\",\"version\":\"0.1\",\"final\":false,\"seeds\":\"known\",\"machineCode\":false,\"stopped\":\"the file ended the process itself\",\"leanErrorsShown\":false,\"accepted\":1," by-json -> 2 true }T
T{ ' ends-itself s\" \"wrongAttempts\":0,\"status\":2}\n" by-json -> 2 true }T
\ No line says "accepted" or "relaxed" over a session that has an import assumed (ADR 0024): a fault, in
\ a run that ends and in one cut short. Two locks, each alone: the session's count, and the mark on a
\ slot that the declaration rests on.
: assumed-in ( -- ) 1 ks ks-assumed ! ;
: marked-in ( -- ) lf-input-count kss-base# ?do i assumed! loop ;
: by-count ( -- c-addr u )
  s" error: internal fault: an import was taken unchecked (the session); nothing of the file counts" ;
: by-mark ( -- c-addr u )
  s" error: internal fault: an import was taken unchecked (a slot); nothing of the file counts" ;
: over-assumed ( -- ) good assumed-in ;   : over-marked ( -- ) good marked-in ;
: late-assumed ( -- ) truth add assumed-in  0 io-exit ;
: late-marked ( -- ) truth add marked-in  0 io-exit ;
T{ ' over-assumed by-count says  ' over-marked by-mark says -> 5 true 5 true }T
T{ ' over-assumed s" : accepted" says  ' over-marked s" : accepted" says
   ' late-assumed s" : accepted" says  ' late-marked s" : accepted" says
   -> 5 false 5 false 5 false 5 false }T
T{ ' over-assumed zero-counts by-json  ' over-marked zero-counts by-json
   ' late-assumed zero-counts by-json  ' late-marked zero-counts by-json
   -> 5 true 5 true 5 true 5 true }T
: relaxed-assumed ( -- ) relaxed-two assumed-in ;   : relaxed-marked ( -- ) relaxed-two marked-in ;
T{ ' relaxed-assumed by-count says  ' relaxed-marked by-mark says
   ' relaxed-assumed s" : relaxed" says  ' relaxed-marked s" : relaxed" says
   -> 5 true 5 true 5 false 5 false }T
\ What the file printed without an end of line does not reach the first line of the report.
: leaves-open ( -- ) ." {forged" good ;
T{ ' leaves-open s\" {forged\n\n{\"declaration\":\"p\"" by-json -> 0 true }T
T{ ' faults-late s\" \"stopped\":\"internal fault; nothing of the file counts\",\"leanErrorsShown\":false,\"accepted\":0," by-json -> 5 true }T
T{ ' raises s\" \"stopped\":\"uncaught exception: the interpreter stopped; nothing" by-json -> 5 true }T
T{ ' ends-itself s" error:" by-json -> 2 false }T
\ The comparison is not made.
T{ ' needs-word s\" \"notCompared\":\"the run stopped early\"}" json-beside -> 2 true }T
T{ ' faults s" notCompared" json-beside -> 5 false }T

\ ---- An operation the runtime refuses is reported though the file's code catches the error, and
\ gives 2 also when it does not; one refused before the file is elaborated is no matter of its.
: asks ( -- ) 5 box io-process-spawn drop 5 box io-process-spawn drop 5 box io-realpath drop ;
: catches ( -- ) asks truth add 0 ends ;
T{ ' catches s\" \nIO.Process.spawn: not supported yet by LeanForth: LeanForth refused it to the file's code, whose run may differ from Lean's\nIO.FS.realPath: not" says -> 2 true }T
T{ ' catches s\" \np: accepted" says -> 2 true }T
T{ ' catches s\" {\"operation\":\"IO.FS.realPath\",\"verdict\":\"not supported yet by LeanForth\",\"reason\":\"LeanForth refused" by-json -> 2 true }T
T{ ' good s" IO.Process" says -> 0 false }T
: uncaught-refusal ( -- ) asks failed ;
T{ ' uncaught-refusal s" LeanForth does not support part of this file yet" says -> 2 true }T
: asks-then-stops ( -- ) asks no-word execute ;
T{ ' asks-then-stops s\" \nIO.FS.realPath: not supported" says -> 2 true }T
T{ asks ' good status-of -> 0 }T
\ An answer of the kernel without binder names: said, the status as it was; not when it is of an
\ earlier file.
: asks-type ( e -- ) env @ dup inc 0 box rot kernel-check dec ;
\ (Of a let around a function: Lean keeps the let in the type when that uses its variable.)
: asks-let ( fun -- ) >r s" x" nm type0 prop r> 0 expr-mk-let asks-type good ;
: asks-fun ( -- ) 0 bv 0 bv lam asks-let ;   : asks-named ( -- ) prop 0 bv lam asks-let ;
: asks-prop ( -- ) prop asks-type good ;
T{ ' asks-fun s\" \nLean.Kernel.check: answered without binder names: its binders can have" says -> 0 true }T
T{ ' asks-fun s\" {\"operation\":\"Lean.Kernel.check\",\"verdict\":\"answered without binder names\"," by-json
   -> 0 true }T
T{ ' asks-named s" Lean.Kernel.check" says -> 0 false }T
T{ ' asks-prop s" Lean.Kernel.check" says ' good s" Lean.Kernel.check" says -> 0 false 0 false }T
\ One that may lack an mdata of a constant (md := mdata Prop -> Prop), or an error that is
\ not Lean's: said, and 2.
: asks-lost ( -- )
  s" md" type0 0 box prop expr-mk-mdata prop all 1 def add  env @ dup inc 0 box s" md" cst kernel-whnf dec good ;
T{ ' asks-lost s\" \nLean.Kernel.whnf: not supported yet by LeanForth: its answer or its error can be another than Lean's: the" says -> 2 true }T
: asks-refused ( -- ) prop s" gone" cst expr-mk-app asks-type good ;
\ (Lean's own error, with its terms: nothing to say.)
: asks-exactly ( -- ) prop prop expr-mk-app asks-type good ;
T{ ' asks-exactly s" Lean.Kernel.check" says -> 0 false }T
T{ ' asks-refused s\" \nLean.Kernel.check: not supported yet by LeanForth: its answer or its error can be another than Lean's: the" says -> 2 true }T
\ The shell's LEAN_NAT_MAX_SIZE, when it asks for another size than Lean's default.
: sized ( c-addr u -- ) shell-size 2! good ;
: sized-8 ( -- ) s" 8" sized ;   : sized-same ( -- ) s" 134217728" sized ;   : unsized ( -- ) 0 0 sized ;
T{ ' sized-8 s" LEAN_NAT_MAX_SIZE: not supported yet by LeanForth: LeanForth's kernel keeps to Lean's default" says -> 2 true }T
T{ ' sized-8 s\" {\"operation\":\"LEAN_NAT_MAX_SIZE\",\"verdict\":\"not supported yet by LeanForth\",\"reason\":\"LeanForth's kernel" by-json
   -> 2 true }T
T{ ' sized-same s" LEAN_NAT_MAX_SIZE" says  ' unsized s" LEAN_NAT_MAX_SIZE" says -> 0 false 0 false }T
T{ ' asks-lost s\" {\"operation\":\"Lean.Kernel.whnf\",\"verdict\":\"not supported yet by LeanForth\",\"reason\":\"its answer" by-json
   -> 2 true }T
\ The report of a file that asked is that of the file that did not, line for line.
2variable plain   variable plain-n
: kept-text ( n c-addr u -- ) dup allocate throw swap 2dup plain 2! move plain-n ! ;
T{ ' good elab-of kept-text  ' asks-prop elab-of plain 2@ compare swap plain-n @ = -> 0 true }T
\ One that has no answer: a line of its own, and 2.
: asks-gap ( -- ) s" l" lmvar sort asks-type good ;
T{ ' asks-gap s\" \nLean.Kernel.check: not supported yet by LeanForth: " says -> 2 true }T

\ ---- A file with a `module` header: its declarations are checked over what the private parts
\ hold (bridge/recheck.fs, tests/bridge/recheck.fs), and the report is that check's alone.
\ The module P: A : Prop and hidT : A, seen as axioms; hidT is proved by its own axiom hidA.
: hid-thm ( value-addr value-u -- cinfo ) cst >r s" hidT" A r> thm ci ;
: with-P ( hidT -- )
  >r world{ true exported-view!
  s" P" nm ax-A ci s" hidT" A 0 ax ci 2 md-part ax-A ci s" hidA" A 0 ax ci r> 3 md-part module+ ;
: by-hidT ( -- ) s" t" A s" hidT" cst thm add ;
: good-module ( -- ) s" hidA" hid-thm with-P by-hidT 1 ends-with ;
: as-module ( xt c-addr u -- n flag ) 1 header ! says 0 header ! ;
T{ ' good-module s" t: accepted; NOT PROVED: depends on A, hidA; uses 3 imported constants" as-module
   -> 6 true }T
T{ ' good-module s" 3 reached and checked in this run, 1 of them hidden from this file; the other 898 were"
   as-module -> 6 true }T
\ The index of the second check stays, with the files behind it, while its session is open.
: indexed? ( c-addr u -- flag ) nm mp-find dup if nip then ;
T{ ' good-module s" t: accepted" as-module  s" hidA" indexed? -> 6 true true }T
\ Stopped before the second check, it has no verdicts.
: module-stops ( -- ) s" hidA" hid-thm with-P by-hidT s" w" prop prop thm add no-word execute ;
\ An axiom in place of a refused one: the second check takes the axiom too.
: module-replaced ( -- )
  s" hidA" hid-thm with-P  s" w" A A thm add  s" w" A 0 ax add  1 ends-with ;
T{ ' module-replaced s" w: accepted" as-module
   ' module-replaced s\" \nw: not proved: an axiom with the name of" as-module -> 6 false 6 true }T
T{ ' module-stops s" accepted" as-module  ' module-stops s\" \nw: rejected: " as-module
   -> 2 false 2 true }T
\ Without the second check the verdict would rest on hidT, which only looks like an axiom: a
\ file without the header that adds to such an Environment is refused.
: other-view ( -- )
  s" hidA" hid-thm with-P false exported-view!  0 box env @ ref 1 environment
  0 0 s" t" A s" hidT" cst thm 0 box add-decl drop  0 box env !  full-view' 0 ends ;
T{ ' other-view s" t: not supported yet by LeanForth: its imports were read without" says
   -> 2 true }T
T{ ' other-view s" accepted: 0 declarations; refused: 1" says -> 2 true }T
: module-json ( xt c-addr u -- n flag ) 1 header ! by-json 0 header ! ;
T{ ' good-module s\" \"importedChecked\":3,\"importedHidden\":1," module-json -> 6 true }T
: false-module ( -- ) s" A" hid-thm with-P by-hidT 1 ends-with ;
\ --times: the second check's parts and their constants, apart from the first's.
T{ 1 header ! ' good-module timed 0 header !
   2dup s" imported constants, second check: " holds -rot s"  s (3 constants)" holds -> 6 true true }T
T{ 1 header ! ' good-module timed-json 0 header !
   s\" {\"part\":\"importedConstantsAgain\",\"cpuMs\":" holds -> 6 true }T
T{ 1 header ! ' good-module timed 0 header ! 2drop tm tm-check @ -> 6 2 }T
T{ ' false-module s" t: rejected: it uses the imported 'hidT'" as-module -> 1 true }T
T{ ' false-module s" accepted: 0 declarations; refused: 1" as-module -> 1 true }T
: gone-module ( -- ) s" gone" hid-thm with-P by-hidT 1 ends-with ;
T{ ' gone-module s" t: not checked: it uses the imported 'gone': unknown constant" as-module
   -> 4 true }T
\ The second check that cannot begin; a file with an error of Lean's, which has none.
: unpaired-module ( -- )
  s" hidA" hid-thm with-P  s" Q" nm 1 0 box listed+  by-hidT  1 ends-with ;
T{ ' unpaired-module s" error: the modules of the final environment and their files do not pair"
   as-module -> 4 true }T
T{ ' errors-only s" not accepted: Lean reported errors" as-module -> 1 true }T
T{ ' empty s" accepted: 0 declarations; refused: 0" as-module -> 0 true }T

\ The main module's name, from the file's path below the current folder.
: main-of ( c-addr u -- name ) el el-file 2! main-module ;
T{ s" f.lean" main-of s" f" nm name-eq 0<> -> true }T
T{ s" ./a/B.c/f.x.lean" main-of s" a" nm s" B.c" nm. s" f.x" nm. name-eq 0<> -> true }T
T{ s" f" main-of s" f" nm name-eq 0<> -> true }T
: absolute ( c-addr u -- c-addr' u' ) here-path -rot msg+ string-text ;
T{ s" a/f.lean" absolute main-of s" a" nm s" f" nm. name-eq 0<> -> true }T
: stdin? ( c-addr u -- flag ) main-of s" _stdin" nm name-eq 0<> ;
T{ s" /elsewhere/f.lean" stdin? s" ../f.lean" stdin? s" a/./f.lean" stdin? s" a//f.lean" stdin?
   -> true true true true }T
T{ ' good status-of main @ s" f" nm name-eq 0<> -> 0 true }T
\ A `module` file whose name would be _stdin: refused before anything is elaborated.
: outside ( -- ) s" /elsewhere/f.lean" el el-file 2! ;
T{ ' good fresh 1 header ! outside ' ran >string-execute 0 header !
   s" from its package's folder" holds -> 4 true }T
T{ ' good fresh outside ' ran >string-execute 2drop main @ s" _stdin" nm name-eq 0<>
   -> 0 true }T

\ The session stopped by another context's: 5, whatever was accepted; not checked again.
: stopped-session ( -- )
  truth add context-new throw {: c :} c context-use
  0 box 0 0 s" z" type0 prop 1 def 0 box add-decl drop
  context-main context-use c context-free drop 0 ends ;
T{ ' stopped-session s" the kernel's session stopped" says -> 5 true }T
T{ ' stopped-session s" the kernel's session stopped" as-module -> 5 true }T
\ Stopped so, and then the run too: no slot of that session is read.
: broken-stops ( -- ) stopped-session no-word execute ;
: broken-refused ( -- ) wrong-w stopped-session ;
T{ ' broken-refused zero-counts by-json -> 5 true }T
T{ ' broken-stops s" p: accepted" says  ' broken-stops s" z: " says -> 5 false 5 false }T
T{ ' broken-stops s" is not written yet; and the kernel's session stopped: nothing counts as accepted" says
   -> 5 true }T
T{ ' broken-stops s\" \"accepted\":0," by-json -> 5 true }T

\ ---- A LeanForth text (src/cli/text.fs, src/cli/statement.fs): after each verdict what the
\ declaration says, for a file whose name ends in .lf alone.
s\" a \"b\"\nc" mk-string printed-text !  mk-empty-array used-names' !  0 box imported' !
variable file'   : names ( name1 .. namen n -- list ) 0 box swap 0 ?do list-cons loop ;
defer lf-records ( -- )   ' noop is lf-records
get-order  lf-text-private order+  lf-text order+
\ A theorem or def that the text declares: the names that it binds, and whether the header has
\ words alone (true), at the offset 0.
: declares ( bound-names n words? name -- )
  >r 1 and box >r names mk-empty-array swap [: counted array-push ;] list-each
  r> r> swap >r 0 box rot r> 0 4 0 ctor-n record-kept ;
: text-read ( -- )   \ a text that was read to its end, with 3 Lean texts
  mk-empty-array tx tx-order !  1 1 tx tx-by-name memo-init drop
  0 box env @ 0 environment 77 box whole-env tx tx-imports !  true tx tx-ended !  3 tx tx-lean !  lf-records
  mk-empty-array s" 2:0 lean[" msg-new array-push s" 4:3 attribute macro" msg-new array-push
  s" 9:0 lean[" msg-new array-push tx tx-acts ! ;
: read-short ( -- ) false tx tx-ended ! ;
: read-twice ( -- )   \ the one record of the text stands in its list twice
  tx tx-order @ dup 0 array-get-core counted array-push tx tx-order ! ;
set-order
\ (The records are made when the front end has run, before the report.)
: lf-file ( -- ) file' @ execute text-read ;
: lf-says ( xt c-addr u -- n flag )
  2>r file' ! ['] lf-file fresh s" f.lf" el el-file 2! ['] ran >string-execute 2r> holds ;
: lf-by-json ( xt c-addr u -- n flag )
  2>r file' ! ['] lf-file fresh s" f.lf" el el-file 2! true el el-json ! ['] ran >string-execute
  2r> holds ;
: proves-t ( -- )   \ forall x : Prop, x -> x
  s" t"  prop 0 bv 1 bv all all  prop 0 bv 0 bv lam lam  thm add 0 ends ;
T{ ' good s\" all checked in this run\n  type: a \\\"b\\\"\\nc\n" lf-says -> 0 true }T
T{ ' good s" type: " says ' good s" statement" by-json ' good s" Can change" says -> 0 false 0 false 0 false }T
T{ ' good s\" \nCan change what the words after it mean: lean[ (2), attribute macro (1); the first at 2:0\naccepted: " lf-says
   -> 0 true }T
T{ ' good s\" \"leanTexts\":3,\"changesMeaning\":[{\"at\":\"2:0\",\"word\":\"lean[\"},{\"at\":\"4:3\",\"word\":\"attribute macro\"},{\"at\":\"9:0\",\"word\":\"lean[\"}]" lf-by-json -> 0 true }T

\ The variables that Lean added: here all of the type's before the last x.
: binds-x ( -- ) s" x" nm 1 true s" t" nm declares ;
' binds-x is lf-records
T{ ' proves-t s\" \n  proved: a \\\"b\\\"\\nc\n    x is not declared in this header: Lean or a `variable` of the file added it\nCan change" lf-says
   -> 0 true }T
T{ ' proves-t s\" \"statement\":\"a \\\"b\\\"\\nc\",\"ofThisFile\":[],\"addedVariables\":[\"x\"],\"axioms\":[]" lf-by-json
   -> 0 true }T
: binds-first ( -- ) s" x" nm 1 false s" t" nm declares ;   ' binds-first is lf-records
T{ ' proves-t s" is not declared in this header" lf-says -> 0 false }T

\ A theorem or def of the text that is no constant, a text that was not read to its end: no
\ report calls that accepted.
: one-more ( -- ) binds-first  0 true s" lost" nm declares ;   ' one-more is lf-records
T{ ' proves-t s" accepted: 1" lf-says ' proves-t s" error: the text declares lost, but the file made no such constant; nothing of the file counts" lf-says
   -> 5 false 5 true }T
' read-short is lf-records  T{ ' proves-t s" internal fault; nothing of the file counts" lf-says -> 5 true }T
\ More read than made, though each that was read is made: that cannot be, so nothing counts.
: one-twice ( -- ) binds-first read-twice ;   ' one-twice is lf-records
T{ ' proves-t s" internal fault; nothing of the file counts" lf-says -> 5 true }T
' noop is lf-records

\ The Environment that prints: the constants of the finished file in the imports' kernel
\ Environment; and the options that leave nothing out come last.
T{ ' proves-t s" t: accepted" lf-says  printing' @ 0 ctor-get el el-env @ 0 ctor-get = -> 0 true true }T
T{ printing' @ 5 ctor-get tx tx-imports @ base-of 5 ctor-get = printing' @ el el-env @ = -> true false }T
\ (And what the imports' Environment realized.)
T{ printing-env' @ 5 ctor-get unbox  printing-env' @ base-of printing' @ = -> 77 true }T
T{ printing-options' @ dup hd string-text s" maxRecDepth=100000" compare swap tl dup
   hd string-text s" pp.coercions.types=true" compare swap tl dup
   hd string-text s" pp.funBinderTypes=true" compare swap tl dup
   hd string-text s" pp.maxSteps=1000000000" compare swap tl dup
   hd string-text s" pp.proofs=true" compare swap tl hd string-text s" pp.deepTerms=true" compare -> 0 0 0 0 0 0 }T

\ The task manager runs while the statements are printed and is ended after them.
get-order lf-rt-private order+ : tm ( -- n ) task-manager @ ; set-order
T{ ' proves-t s" t: accepted" lf-says tm -> 0 true 0 }T

\ The constants of the file that the type uses, those of the imports not.
mk-empty-array s" imp" nm array-push s" mine" nm array-push s" ours" nm array-push used-names' !
s" imp" nm 1 names imported' !
T{ ' proves-t s\" c\n    uses of this file: mine, ours\n" lf-says
   ' proves-t s\" \"ofThisFile\":[\"mine\",\"ours\"]" lf-by-json -> 0 true 0 true }T

\ In a process that did not run the file's code (elab --final, --all) the statements are those
\ that the other one handed over, and the report says so.
\ (Only the lines on statements are asked as in that process: the double has no units.)
\ (cli/judged.fs has its own word there, for `warm`, which does nothing in these runs.)
' j-statement defer@ constant j-statement-was
: as-handed ( d xt -- ) true el el-handed !  execute  false el el-handed ! ;
:noname ( d -- ) ['] t-said as-handed ; is .statement
:noname ( d -- ) ['] j-said as-handed ; is j-statement
T{ ' proves-t s\" \n  proved, as the file's process printed it: a \\\"b\\\"\\nc\n    uses of this file: mine, ours\n" lf-says
   ' proves-t s\" \"statementHandedOver\":true,\"ofThisFile\":[\"mine\",\"ours\"]" lf-by-json -> 0 true 0 true }T
j-statement-was is j-statement
T{ ' proves-t s" statementHandedOver" lf-by-json -> 0 false }T
\ What the first process made, read as the second reads it: the same again.
: handed-in ( texts -- )   \ taken
  un un-texts held-go  un un-texts !  sy sy-said memo-free  9 tx tx-lean !
  0 tx tx-order !  0 tx tx-acts !  all-handed ;   \ (that process has read no text)
: its ( kind-addr kind-u -- c-addr u )   \ the last text of t of that kind
  {: k ku :}  s" none"  s" t" nm texts-of k ku [: 2nip ;] said-each ;
' binds-x is lf-records
T{ ' proves-t s" t: accepted" lf-says  tt @ counted handed-in  s" s" its s\" a \"b\"\nc" compare
   s" u" its s" ours" compare  s" a" its s" x" compare  s" t" nm user-named?  s" p" nm user-named?  tx tx-lean @
   acts#  2 act-place s" 9:0" compare  1 act-name s" attribute macro" compare
   -> 0 true 0 0 0 true false 3 3 0 0 }T
\ Its texts are only its word: one that would turn the line round shows, one that it kept
\ back is said to be, and a count that is none stops the report.
: pair ( name texts -- a ) 0 ctor-2 mk-empty-array swap array-push ;
: texts ( c-addr u -- texts ) mk-string mk-empty-array swap array-push ;
T{ s" t" nm s\" sa\xe2\x80\xaeb" texts pair handed-in  s" s" its s" a\u{202E}b" compare -> 0 }T
\ A constant has one statement: with two, the second would stand as a line of the report's own.
: handed ( name texts -- code ) pair ['] handed-in catch dup if nip then ;
: said-once ( texts -- code ) s" t" nm swap handed ;
T{ s" sfine" texts s" sforged: accepted" mk-string array-push said-once  s" uours" texts said-once
   mk-empty-array said-once  s" sfine" texts said-once -> text-unread text-unread text-unread 0 }T
: counts ( texts -- code ) 0 box swap handed ;
T{ s" 12" texts counts tx tx-lean @  s" -1" texts counts  s" " texts counts  mk-empty-array counts
   -> 0 12 text-unread text-unread text-unread }T
\ So are the words that can change a meaning: a place, a blank and the word.
: with-act ( c-addr u -- texts ) 2>r s" 1" texts 2r> mk-string array-push ;
T{ s" 4:3 lean[" with-act counts  0 act-name s" lean[" compare  s" 4:3" with-act counts
   s\" 4:3 lean[\nt: accepted" with-act counts -> 0 0 text-unread text-unread }T
:noname ( -- ) lf-file? if all-said sy sy-said memo-free then ; is statements-made
T{ ' proves-t s\" this run\n  the file's process gave no statement\nCan change" lf-says -> 0 true }T
' noop is lf-records
T{ ' good s\" \nexample: accepted; axioms: none; uses 0 imported constants, all checked in this run\nCan change" lf-says
   -> 0 true }T
' all-said is statements-made   ' t-said is .statement
mk-empty-array used-names' !

\ ---- What a statement hides (src/cli/hidden.fs) chooses how it is printed.
: option# ( -- n ) printing-options' @ list-length ;
: last-option ( -- c-addr u ) printing-options' @ hd string-text ;
: last-is? ( c-addr u -- flag ) last-option compare 0= ;
\ The one constant of the statement, its type, and whether the imports have it.
: uses-one ( type name-addr name-u imports? -- )
  >r nm {: name :}  typed' !  mk-empty-array name counted array-push used-names' !
  r> if name 0 box list-cons else 0 box then imported' ! ;
: printed-one ( type name-addr name-u imports? -- )
  uses-one  ['] proves-t s" t: accepted" lf-says true <> swap 0<> or abort" not accepted" ;
: C-of ( -- e ) s" C" cst prop app ;
: numbers ( -- e ) s" OfNat" cst prop app ;
\ Nothing: no constant, one that gives no class, a declared instance (after arguments and
\ behind mdata too), the number of Nat.
T{ ' proves-t s" accepted" lf-says last-option s" maxRecDepth=100000" compare option# -> 0 true 0 6 }T
T{ prop s" p" true printed-one option# -> 6 }T
T{ C-of s" ok" true printed-one option# -> 6 }T
T{ s" D" cst s" c" true printed-one option# -> 6 }T   \ (D is a constant and no class)
T{ numbers s" instOfNatNat" true printed-one option# -> 6 }T
\ An instance of the imports that nobody declared: every argument is shown.
T{ C-of s" c" true printed-one s" pp.explicit=true" last-is? option# -> true 7 }T
T{ prop C-of all s" c" true printed-one s" pp.explicit=true" last-is? -> true }T
T{ prop C-of 0 box swap expr-mk-mdata all s" c" true printed-one s" pp.explicit=true" last-is? -> true }T
\ One of the file's own is named in the report; but not when a number stands for it.
T{ C-of s" c" false printed-one option# -> 6 }T
T{ numbers s" five" false printed-one s" pp.explicit=true" last-is? -> true }T
\ A number of another type shows its type.
T{ numbers s" ok" true printed-one s" pp.numericTypes=true" last-is? option# -> true 7 }T
\ Types that agree only when a definition is unfolded.
mistyped' on
T{ prop s" p" true printed-one s" pp.explicit=true" last-is? -> true }T
mistyped' off
mk-empty-array used-names' !  0 box imported' !  0 typed' !
\ An option that code of the file left in the statement does not come to the printer.
: noted-t ( -- )   \ t: mdata (forall x : Prop, x -> x)
  s" t"  0 box prop 0 bv 1 bv all all expr-mk-mdata  prop 0 bv 0 bv lam lam  thm add 0 ends ;
T{ ' noted-t s" t: accepted" lf-says printed' @ k-pi = -> 0 true true }T

\ A statement of 2,000 characters is whole; a longer one is cut and says so, and JSON has it
\ all. One that Lean's printer shortens says that too.
: xs ( n -- s ) 0 0 mk-string swap 0 ?do s" é" msg+ loop ;
2000 xs printed-text !
T{ ' proves-t s" cut:" lf-says -> 0 false }T
2001 xs printed-text !
T{ ' proves-t s\" é\n    cut: the first 2000 of 2001 characters; --json has them all\n" lf-says
   ' proves-t 2001 xs string-text lf-by-json ' proves-t 2001 xs string-text lf-says -> 0 true 0 true 0 false }T
s" a ⋯" mk-string printed-text !
T{ ' proves-t s\" \n  proved: a ⋯\n    Lean's printer leaves out what stands as ⋯\n" lf-says -> 0 true }T
\ A character that turns the line round shows as its number.
s\" a\xe2\x80\xaeb" mk-string printed-text !
T{ ' proves-t s\" \n  proved: a\\\\u{202E}b\n" lf-says -> 0 true }T
s\" a \"b\"\nc" mk-string printed-text !

\ One that rests on an axiom outside the allowlist is not called proved; a helper of the
\ elaborator's has no such line, but for one that the text itself declares.
: by-axiom ( -- ) ax-A add s" d" nm deep-thm add 0 ends ;
T{ ' by-axiom s\" \n  states: a " lf-says ' by-axiom s\" \n  proved: " lf-says -> 6 true 6 false }T
T{ ' by-helper s" t.match_1: accepted" lf-says ' by-helper s" states: " lf-says -> 6 true 6 false }T
: names-helper ( -- ) 0 true s" t" nm s" match_1" nm. declares ;   ' names-helper is lf-records
T{ ' by-helper s\" t.match_1: accepted; NOT PROVED: depends on A" lf-says ' by-helper s" states: " lf-says
   -> 6 true 6 true }T
' noop is lf-records
\ Nor is one that was not checked in full (--trust-imports), or in a run that stopped early.
: lf-trusts ( xt c-addr u -- n flag )
  2>r file' ! 1 header ! ['] lf-file fresh s" f.lf" el el-file 2! true el el-trust !
  ['] ran >string-execute 0 header ! 2r> holds ;
T{ ' proves-t s\" \n  states: a " lf-trusts ' proves-t s" proved: " lf-trusts -> 6 true 6 false }T
\ (Stopped behind the first check: the statements were made.)
: stops-late ( -- ) s" the time was up" mk-string el el-why ! ;   ' stops-late is lf-records
T{ ' proves-t s\" \n  states: a " lf-says ' proves-t s" proved: " lf-says -> 0 true 0 false }T
' noop is lf-records
\ Lean's printer can fail: a statement that cannot be shown is not told as proved.
printer-fails on
T{ ' proves-t s" error: Lean's printer gives an error for the statement of t; nothing of the file counts" lf-says
   ' proves-t s" proved: " lf-says -> 5 true 5 false }T
\ convert asks for them too, and prints none; without -o a Lean file has none made.
: made-t ( -- )   \ the same, by a name that Lean makes up
  s" match_1"  prop 0 bv 1 bv all all  prop 0 bv 0 bv lam lam  thm add 0 ends ;
defer in-lean   ' proves-t is in-lean
: lean-told ( out-addr out-u c-addr u -- n flag )   \ of a.lean, written to that text
  2>r action-of in-lean file' ! 1 header ! ['] lf-file fresh s" a.lean" el el-file 2! el el-out 2!
  ['] ran >string-execute 0 header ! 0 0 el el-out 2! 2r> holds ;
T{ s" a.lf" s" error: Lean's printer gives an error for the statement of t; nothing of the file counts" lean-told
   0 0 s" Lean's printer" lean-told -> 5 true 0 false }T
\ (One that Lean made for another is not shown, so nobody asks the printer for it.)
' made-t is in-lean
T{ s" a.lf" s" Lean's printer" lean-told -> 0 false }T
' proves-t is in-lean
\ Nor one too deep for it; but any other THROW is a fault of ours and is told as one.
: thrown-by-printer ( code -- n flag ) printer-fails !  ['] proves-t s" Lean's printer" lf-says ;
T{ -5 thrown-by-printer  -9 thrown-by-printer nip -> 5 true false }T
printer-fails off

\ ---- --trust-imports (ADR 0026): no second check. What the imports hide is believed, the file's
\ own declarations are checked as in the first check, and no word, count or status is a full
\ check's.
: trusted ( xt -- n c-addr u )
  1 header !  fresh true el el-trust !  ['] ran >string-execute  0 header ! ;
: trusted-says ( xt c-addr u -- n flag ) 2>r trusted 2r> holds ;
: trusted-json ( xt c-addr u -- n flag )
  2>r 1 header ! fresh true el el-trust ! true el el-json ! ['] ran >string-execute
  0 header ! 2r> holds ;
\ The module P': it : forall p : Prop, p -> p, seen as an axiom; whatever its hidden proof is.
: it-type ( -- e ) prop 0 bv 1 bv all all ;
: it-thm ( value -- cinfo ) >r s" it" it-type r> thm ci ;
: with-it ( proof -- )
  >r world{ true exported-view!
  s" P" nm s" it" it-type 0 ax ci 1 md-part r> it-thm 1 md-part module+ ;
: by-it ( -- ) s" t" it-type s" it" cst thm add ;
: honest ( -- ) id-proof with-it by-it 1 ends-with ;
T{ ' honest s\" ---- LeanForth's report ----\nTRUSTED IMPORTS (--trust-imports): what the imports hide was not checked; this is not a full check\nt: accepted on trust; axioms seen: none; uses 1 imported constants, 1 of them believed, not checked\naccepted on trust: 1 declarations; refused: 0\nimported constants: 1 reached; 0 checked as the file sees them, 1 believed, not checked\n" trusted-says
   -> 6 true }T
T{ ' honest s\" \nt: accepted; axioms: none; uses 1 imported constants, all checked in this run\n" as-module -> 0 true }T
\ A Gforth that the machine code is not made for: the report says so first. How the checker
\ ran is the last line of every report, and always in its JSON.
other-gforth code-mode !
T{ ' honest s\" ---- LeanForth's report ----\nmachine code not used: this Gforth is not the one it was made for\nt: accepted; axioms: none;" as-module -> 0 true }T
T{ ' honest s\" not checked\nthe checker ran as Forth\n" as-module -> 0 true }T
T{ ' honest s\" \"importsTrusted\":true,\"machineCode\":false," trusted-json -> 6 true }T
\ Machine code, but for the checker's words, as the one word that decides it says; then of
\ them too (the default is tested by neither).
: untranslated ( -- false ) false ;   : translated ( -- true ) true ;
: checker-by ( xt -- ) lf-lib order+  ['] checker-translated? s" replace-word" evaluate  previous ;
machine-code code-mode !   ' untranslated checker-by
T{ ' honest s\" not checked\nthe checker ran as Forth\n" as-module -> 0 true }T
T{ ' honest s\" \"importsTrusted\":true,\"machineCode\":true,\"checkerMachineCode\":false,\"machineCodeRefused\":0," trusted-json -> 6 true }T
' translated checker-by
T{ ' honest s\" ---- LeanForth's report ----\nt: accepted; axioms: none;" as-module -> 0 true }T
T{ ' honest s\" not checked\nthe checker ran as machine code; to check all of it as Forth: --no-machine-code\n" as-module -> 0 true }T
T{ ' honest s\" \"importsTrusted\":true,\"machineCode\":true,\"checkerMachineCode\":true,\"machineCodeRefused\":0," trusted-json -> 6 true }T
7 bodies-refused !   \ (Lean's functions that the generator gave back)
5 words-without-room !   \ (words of ours that found no room, which the line tells)
T{ ' honest s\" \nthe checker ran as machine code, but for 5 words that found no room; to check " as-module -> 0 true }T
T{ ' honest s\" \"checkerMachineCode\":true,\"machineCodeRefused\":7,\"machineCodeWords\":0,\"machineCodeWordsNoRoom\":5," trusted-json -> 6 true }T
T{ ' honest s\" \nmachine code refused, run as Forth: 7 of Lean's functions\naccepted: 1 " as-module -> 0 true }T
0 bodies-refused !  0 words-without-room !
T{ ' honest s" machine code refused" as-module -> 0 false }T
threaded-code code-mode !
T{ ' honest s" machine code" as-module -> 0 false }T
T{ ' honest s\" believed, not checked\nthe checker ran as Forth\n" trusted-says -> 6 true }T
T{ ' honest s\" \"importsTrusted\":true,\"machineCode\":false," trusted-json -> 6 true }T
\ Status 6 without --strict-axioms too, and nothing about that switch is said.
strict? off
T{ ' honest status-of ' honest trusted 2drop ' honest s" --strict-axioms" trusted-says -> 2 6 6 false }T
strict? on
\ A false hidden proof is not found: the file's theorem is accepted on trust, never more.
: hides-false ( -- ) prop with-it by-it 1 ends-with ;
T{ ' hides-false s\" \nt: accepted on trust; axioms seen: none; uses 1" trusted-says
   ' hides-false s\" \nt: rejected: it uses the imported 'it'" as-module -> 6 true 1 true }T
\ The word "accepted" stands nowhere without "on trust".
: many-trusted ( c-addr u c-addr2 u2 -- n n2 ) 2over s" on trust" many >r many r> ;
: accepted-words ( xt -- n flag )   \ the status; as many "accepted" as "accepted on trust"
  trusted 2dup s" accepted" many -rot s" accepted on trust" many over = swap 0<> and ;
T{ ' honest accepted-words ' good-module accepted-words ' errors-only accepted-words
   -> 6 true 6 true 1 true }T
\ An unsafe constant is never believed, and is counted as one.
: loose-seen ( -- )   \ the file sees `ip` as an unsafe axiom
  world{ true exported-view!  s" P" nm s" ip" type0 1 ax ci 1 md-part
  s" ip" type0 prop 0 def ci 1 md-part module+
  s" lu" type0 s" ip" cst 0 def add  1 ends-with ;
T{ ' loose-seen s\" \nimported constants: 1 reached; 1 checked as the file sees them, 1 of them unsafe or partial (relaxed: they prove nothing), 0 believed, not checked\n" trusted-says
   ' loose-seen s\" ,\"importedChecked\":1,\"importedRelaxed\":1,\"importedHidden\":0,\"importedBelieved\":0," trusted-json
   -> 6 true 6 true }T
\ An axiom that the file sees is one, though its import looks no different from a hidden proof;
\ what hidT's own proof rests on (hidA) is not seen.
T{ ' good-module s\" \nt: accepted on trust; NOT PROVED: depends on A; uses 2 imported constants, 1 of them believed, not checked\n" trusted-says
   -> 6 true }T
T{ ' good-module s\" \nimported constants: 2 reached; 1 checked as the file sees them, 1 believed, not checked\n" trusted-says
   -> 6 true }T
T{ ' good-module s\" \naccepted on trust: 1 declarations, 1 of them NOT PROVED; refused: 0\n" trusted-says -> 6 true }T
T{ ' false-module trusted 2drop ' gone-module trusted 2drop -> 6 6 }T
\ The module's private part has an axiom behind it, or an unsafe constant, or nothing: then it counts as an axiom.
: hides-axiom ( -- )
  world{ true exported-view!  s" P" nm s" it" it-type 0 ax ci 1 md-part
  s" it" it-type 0 ax ci 1 md-part module+  by-it 1 ends-with ;
: hides-nothing ( -- )
  world{ true exported-view!  s" P" nm s" it" it-type 0 ax ci 1 md-part
  0 md-part module+  by-it 1 ends-with ;
: with-hidden ( cinfo -- )   \ the module P' again, this constant behind `it`
  >r world{ true exported-view!  s" P" nm s" it" it-type 0 ax ci 1 md-part
  r> 1 md-part module+  by-it 1 ends-with ;
\ An unsafe or partial constant, or a theorem of another statement, shown as a safe axiom.
: hides-unsafe ( -- ) s" it" it-type id-proof 0 def ci with-hidden ;
: hides-partial ( -- ) s" it" it-type id-proof 2 def ci with-hidden ;
: hides-another ( -- ) s" it" type0 prop thm ci with-hidden ;
T{ ' hides-axiom s" NOT PROVED: depends on it; uses 1 imported constants, 0 of them believed" trusted-says
   ' hides-nothing s" NOT PROVED: depends on it; uses 1 imported constants, 0 of them believed" trusted-says
   ' hides-unsafe s" NOT PROVED: depends on it; uses 1 imported constants, 0 of them believed" trusted-says
   ' hides-partial s" NOT PROVED: depends on it; uses 1 imported constants, 0 of them believed" trusted-says
   ' hides-another s" NOT PROVED: depends on it; uses 1 imported constants, 0 of them believed" trusted-says
   -> 6 true 6 true 6 true 6 true 6 true }T
\ Nor is one a hidden proof when its axiom is unsafe too, as Lean shows it.
: as-hidden? ( xt unsafe -- flag )   \ of the module's `it`, after the run of xt
  swap trusted 3drop  s" it" nm s" it" it-type 4 roll ax ci hides-proof? ;
T{ ' hides-unsafe 1 as-hidden? ' hides-partial 1 as-hidden? ' hides-unsafe 0 as-hidden?
   ' honest 1 as-hidden? ' honest 0 as-hidden? -> false false false false true }T
\ Nor is an unsafe inductive type behind it, nor an axiom, nor nothing.
: it-type-info ( unsafe -- cinfo )
  >r s" it" nm none type0 cval 0 0 s" it" nm one-of none 0 false false ind-new
  r> info-induct 1 flagged info-induct cinfo-new ;
T{ 1 it-type-info proof-behind? 0 it-type-info proof-behind? s" it" prop 0 ax ci proof-behind?
   0 proof-behind? -> false true false 0 }T
\ The file's own declarations are judged as ever: a wrong one, and an axiom and a helper.
: own-wrong ( -- ) id-proof with-it  s" w" prop s" it" cst thm add failed ;
T{ ' own-wrong s\" \nw: rejected: " trusted-says
   ' own-wrong s\" \nnot accepted on trust: Lean reported errors (above); no declaration counts as accepted on trust\n" trusted-says
   -> 1 true 1 true }T
: own-axioms ( -- ) id-proof with-it  ax-A add thm-t add  2 ends-with ;
T{ ' own-axioms s\" \nt: accepted on trust; NOT PROVED: depends on A; uses 0 imported constants, 0 of them believed" trusted-says -> 6 true }T
: with-helper ( -- )
  id-proof with-it  s" p" nm s" match_1" nm. {: n :}
  n none type0 cval prop 1 regular n one-of 1 defn-val 1 decl add  by-it  2 ends-with ;
T{ ' with-helper s\" \naccepted on trust: 1 declarations and 1 more the elaborator made for them; refused: 0\n" trusted-says
   ' with-helper s\" \"accepted\":0,\"acceptedOnTrust\":1,\"acceptedAuxiliary\":0,\"acceptedOnTrustAuxiliary\":1," trusted-json
   -> 6 true 6 true }T
\ A body that the file sees names a constant it does not see: believed too, its type alone read.
: add-seeing ( decl -- )   \ to an Environment with a header, as Lean's code does
  >r env @ dup inc env @ 0 environment dup file! 0 0 r> 0 box add-decl  0 ctor-get hd dup inc env+ ;
: hid-def ( -- cinfo ) s" hid" it-type id-proof 1 def ci ;
: shown-over ( -- cinfo ) s" sh" it-type s" hid" cst 1 def ci ;
: over-hidden ( -- )
  world{ true exported-view!  s" P" nm shown-over dup dup inc 1 md-part swap hid-def 2 md-part module+
  s" u" it-type s" sh" cst thm add-seeing  1 ends-with ;
T{ ' over-hidden s\" \nu: accepted on trust; axioms seen: none; uses 2 imported constants, 1 of them believed" trusted-says -> 6 true }T
\ When another module hides a constant of that name, it is not known which one is meant: refused,
\ as in the full check (ADR 0024 R7).
: over-hidden-two ( -- )
  world{ true exported-view!  s" P" nm shown-over dup dup inc 1 md-part swap hid-def 2 md-part module+
  s" Q" nm 0 md-part s" hid" prop 0 ax ci 1 md-part module+
  s" u" it-type s" sh" cst thm add  0 ends-with ;
T{ ' over-hidden-two s\" \nu: not supported yet by LeanForth: it uses the imported 'sh': two constants named 'hid', in P and Q\n" trusted-says -> 2 true }T
\ Lean code of the file that replaces an import, before it is used or after, or adds one of no
\ module: what was checked is not what the finished file or the module says.
: it-other ( -- cinfo ) s" it" prop 0 ax ci ;
: swapped-before ( -- )
  id-proof with-it  0 box env !  it-other env+  s" f" prop s" it" cst 1 def add  1 ends-with ;
T{ ' swapped-before s\" \nf: not supported yet by LeanForth: it uses 'it', which is not what its module holds\n" trusted-says -> 2 true }T
: swapped-after ( -- )
  id-proof with-it by-it  newest  0 box env !  it-other env+  env+  1 ends-with ;
T{ ' swapped-after s\" \nt: not supported yet by LeanForth: it uses 'it', which was another constant when it was elaborated\n" trusted-says -> 2 true }T
\ One equal to it, but another object: as the second check has it.
: swapped-equal ( -- )
  id-proof with-it by-it  newest  0 box env !  s" it" it-type 0 ax ci env+  env+  1 ends-with ;
T{ ' swapped-equal s\" \nt: not supported yet by LeanForth: it uses 'it', which was another" trusted-says -> 2 true }T
: of-none ( -- )
  id-proof with-it  s" no" prop 0 ax ci env+  s" v" prop s" no" cst 1 def add  1 ends-with ;
T{ ' of-none s\" \nv: not supported yet by LeanForth: it uses 'no', which is not what its module holds\n" trusted-says -> 2 true }T
\ The same when the Environment names a module for it, which does not have it.
: of-none-said ( -- ) of-none s" no" nm dup home+ dec ;
T{ ' of-none-said s\" \nv: not supported yet by LeanForth: it uses 'no', which is not what its module holds\n" trusted-says -> 2 true }T
\ Or gives a number that no module has.
: of-none-numbered ( -- )
  of-none  s" it" nm 9 box 0 ctor-2 homes @ list-cons  s" no" nm 9 box 0 ctor-2 swap list-cons homes ! ;
T{ ' of-none-numbered s\" \nv: not supported yet by LeanForth: it uses 'no', which is not what its module holds\n" trusted-says -> 2 true }T
T{ ' of-none-numbered trusted 3drop  s" it" nm 9 shown-in?  s" it" nm 0 shown-in? -> false true }T
\ A theorem that the file sees whole (backward.privateInPublic) may be an equal one's twin,
\ of another proof.
: seen-whole ( -- )
  world{ true exported-view!  s" P" nm prop it-thm dup dup inc 1 md-part swap 1 md-part module+
  0 box env !  id-proof it-thm env+  by-it  1 ends-with ;
T{ ' seen-whole s\" \nt: accepted on trust; axioms seen: none; uses 1 imported constants, 0 of them believed" trusted-says -> 6 true }T
\ Two modules have the theorem, each with a proof of its own: P hides it behind an axiom, Q,
\ read later, shows it whole, as Init.Data.NeZero and Init.ByCases do with ite.congr_simp.
\ The file has Q's theorem, and Lean names P for it. They are one theorem when the proofs are
\ one too (compare.fs's one-declared?): what the kernel checked is then what P hides, and
\ rests on the same axioms.
: twice-held ( main1 private1 cinfo2 -- )
  {: m p c :}  world{ true exported-view!
  s" P" nm m 1 md-part p 1 md-part module+
  s" Q" nm c dup dup inc 1 md-part swap 1 md-part module+ ;
: shown-it ( -- cinfo ) s" it" it-type 0 ax ci ;
: held-twice ( proof1 proof2 -- )
  it-thm >r it-thm shown-it swap r> twice-held  by-it 1 ends-with ;
: another-proof ( -- e )   \ fun p x => (fun y => y) x
  prop 0 bv  1 bv 0 bv lam 0 bv app  lam lam ;
: one-proof ( -- ) id-proof id-proof held-twice ;
T{ ' one-proof s\" \nt: accepted on trust; axioms seen: none; uses 1 imported constants, 0 of them believed, not checked\n" trusted-says
   ' one-proof s\" \nt: accepted; axioms: none; uses 1 imported constants, all checked in this run\n" as-module
   -> 6 true 0 true }T
\ With another proof there, a true one or a false one, it is not known to be the same.
: not-its ( -- c-addr u )
  s\" \nt: not supported yet by LeanForth: it uses 'it', which is not what its module holds\n" ;
: other-hidden ( -- ) another-proof id-proof held-twice ;
: false-hidden ( -- ) prop id-proof held-twice ;
T{ ' other-hidden not-its trusted-says ' false-hidden not-its trusted-says -> 2 true 2 true }T
\ A false proof that is shown is checked, and nothing over it accepted, whether P hides the
\ same one or not. (The refusal is told as every one over what the file sees.)
: false-shown ( -- ) id-proof prop held-twice ;
: false-both ( -- ) prop prop held-twice ;
: unchecked-it ( xt -- n flag )
  s\" \nt: not supported yet by LeanForth: it uses the imported 'it', which LeanForth cannot check" trusted-says ;
T{ ' false-shown unchecked-it ' false-both unchecked-it -> 2 true 2 true }T
\ (In full the proof that the file sees is refused as the import's fault.)
T{ ' false-shown s\" \nt: rejected: it uses the imported 'it'" as-module -> 1 true }T
\ P hides a constant of another type, a true axiom, or an unsafe definition of that proof.
: hides-instead ( cinfo -- ) shown-it swap id-proof it-thm twice-held  by-it 1 ends-with ;
: hides-other-type ( -- ) s" it" type0 id-proof thm ci hides-instead ;
: hides-true-axiom ( -- ) shown-it hides-instead ;
: hides-unsafe-one ( -- ) s" it" it-type id-proof 0 def ci hides-instead ;
\ P shows an axiom of another statement than it hides, or an unsafe one.
: shows-instead ( cinfo -- ) id-proof it-thm id-proof it-thm twice-held  by-it 1 ends-with ;
: shows-other-type ( -- ) s" it" type0 0 ax ci shows-instead ;
: shows-unsafe ( -- ) s" it" it-type 1 ax ci shows-instead ;
: two-its ( xt -- n flag )
  s\" \nt: not supported yet by LeanForth: it uses the imported 'it': two constants named 'it', in P and Q\n" trusted-says ;
T{ ' hides-other-type two-its ' hides-true-axiom two-its ' hides-unsafe-one two-its
   -> 2 true 2 true 2 true }T
T{ ' shows-other-type not-its trusted-says ' shows-unsafe not-its trusted-says -> 2 true 2 true }T
\ Lean code of the file that puts a theorem in the axiom's place: that proof is not P's.
: put-instead ( proof -- )
  id-proof with-it  0 box env !  it-thm env+  by-it 1 ends-with ;
: made-by-code ( -- ) another-proof put-instead ;
: copied-by-code ( -- ) id-proof put-instead ;
T{ ' made-by-code not-its trusted-says
   ' copied-by-code s\" \nt: accepted on trust; axioms seen: none; uses 1 imported constants, 0 of them believed" trusted-says
   -> 2 true 6 true }T
: with-hidden-def ( cinfo -- )
  >r world{ true exported-view!  s" P" nm shown-it 1 md-part r> 1 md-part module+ ;
\ Nor does a definition stand for the axiom that hides it, though it is the module's very own.
: put-hidden-def ( -- )
  s" it" it-type id-proof 1 def ci dup dup inc {: d :}  with-hidden-def
  0 box env !  d env+  by-it 1 ends-with ;
T{ ' put-hidden-def not-its trusted-says -> 2 true }T
: lost-import ( -- ) id-proof with-it by-it  newest 0 box env ! env+  1 ends-with ;
T{ ' lost-import s\" \nt: not supported yet by LeanForth: it uses 'it', which" trusted-says -> 2 true }T
\ The same of an import that the file never names, under one that it does (sh := it).
: over-seen ( -- )
  s" sh" it-type s" it" cst 1 def ci dup inc {: sh :}
  world{ true exported-view!  s" P" nm  s" it" it-type 0 ax ci sh 2 md-part
  id-proof it-thm sh 2 md-part module+  s" u" it-type s" sh" cst thm add ;
: u-and-sh ( -- cinfo cinfo ) env @ hd dup inc  env @ tl hd dup inc ;
: over-seen-kept ( -- ) over-seen 1 ends-with ;
: under-other ( -- ) over-seen u-and-sh 0 box env ! it-other env+ env+ env+ 1 ends-with ;
: under-lost ( -- ) over-seen u-and-sh 0 box env ! env+ env+ 1 ends-with ;
T{ ' over-seen-kept s\" \nu: accepted on trust; axioms seen: none; uses 2 imported constants, 1 of them believed" trusted-says
   ' under-other s\" \nu: not supported yet by LeanForth: it uses 'it', which was another constant when it was elaborated\n" trusted-says
   -> 6 true 2 true }T
\ One that the finished file lost, and its module holds as it was shown: what `sh` means is that
\ one, in the full check too.
T{ ' under-lost s\" \nu: accepted on trust; axioms seen: none; uses 2 imported constants, 1 of them believed" trusted-says
   ' under-lost s\" \nu: accepted; axioms: none; uses 2 imported constants" as-module -> 6 true 0 true }T
\ One that no module holds: the file's code added `no`, which `sh` names, and the finished
\ file lost it (imports-shown's last question, state-dropped).
: under-none ( -- )
  s" sh" it-type s" no" cst 1 def ci dup inc {: sh :}
  world{ true exported-view!  s" P" nm  sh 1 md-part  sh 1 md-part module+
  s" no" it-type 0 ax ci env+  s" u" it-type s" sh" cst thm add ;
: under-none-kept ( -- ) under-none 1 ends-with ;
: under-none-lost ( -- )
  under-none  env @ hd dup inc  env @ tl tl hd dup inc  0 box env ! env+ env+ 1 ends-with ;
T{ ' under-none-kept s\" \nu: not supported yet by LeanForth: it uses 'no', which is not what its module holds\n" trusted-says
   ' under-none-lost s\" \nu: not supported yet by LeanForth: it uses 'no', which is not in the finished file\n" trusted-says
   -> 2 true 2 true }T
T{ ' unpaired-module s\" \nerror: the modules of the final environment and their files do not pair\n" trusted-says -> 4 true }T
\ The same when a hidden constant was asked for before the end: 4, no internal fault.
: unpaired-early ( -- )
  world{ true exported-view!  s" Q" nm 1 0 box listed+
  s" P" nm shown-over dup dup inc 1 md-part swap hid-def 2 md-part module+
  env @ dup inc env @ 0 environment dup file! 0 0 s" u" it-type s" sh" cst thm 0 box add-decl drop
  s" t" it-type s" hid" cst thm add  1 ends-with ;
T{ ' unpaired-early s\" \nerror: the modules of the final environment and their files do not pair\n" trusted-says -> 4 true }T
\ The modules are those of the file's text, as Lean read them before its first command
\ (`text-imported`). Lean code that adds one, or gives a module a constant in memory, gets
\ nothing accepted, not even on trust; nor when Lean's import failed.
: bad-type ( -- e ) prop 0 bv all ;   \ forall p : Prop, p
: by-bad ( -- ) s" no" bad-type s" bad" cst thm add  1 ends-with ;
: Q+ ( -- ) s" Q" nm s" bad" bad-type 0 ax ci 1 md-part s" bad" bad-type prop thm ci 1 md-part module+ ;
: imports-another ( -- ) id-proof with-it  text-imported  Q+ by-bad ;
: imports-it ( -- ) id-proof with-it  Q+ text-imported  by-bad ;
: other-imports-said ( xt -- n flag )
  s\" \nerror: the file's code changed or reloaded what the file imports, so what its imports hide cannot be believed\nstopped early: only what was refused until then is told\naccepted on trust: 0 declarations; refused: 0" trusted-says ;
T{ ' imports-another other-imports-said
   ' imports-it s\" \nno: accepted on trust; axioms seen: none; uses 1 imported constants, 1 of them believed" trusted-says
   -> 2 true 6 true }T
\ Any one of the header's four arrays another, though it holds the same.
: copied ( a-addr -- )
  dup @ mk-empty-array swap [: ( a r -- a' ) dup inc array-push ;] array-each swap ! ;
: with-other ( a-addr -- ) id-proof with-it  text-imported  by-it  copied  1 ends-with ;
: other-text ( -- ) imports' with-other ;      : other-regions ( -- ) regions' with-other ;
: other-modules ( -- ) modules' with-other ;   : other-datas ( -- ) datas' with-other ;
\ The copy that Lean writes the module from, alone, names other imports.
: other-written ( -- )
  id-proof with-it  text-imported  by-it 1 ends-with
  imports' copied  header' writer-header ! ;
T{ ' other-written other-imports-said -> 2 true }T
: failed-import ( -- )
  id-proof with-it  import-fails on text-imported import-fails off  by-it 1 ends-with ;
T{ ' other-text other-imports-said ' other-regions other-imports-said
   ' other-modules other-imports-said ' other-datas other-imports-said
   -> 2 true 2 true 2 true 2 true }T
\ (Without the modules that Lean read, an import's name is refused as it is met, too.)
T{ ' failed-import s\" \nerror: the file's code changed or reloaded what the file imports, so what its imports hide cannot be believed\nt: not supported yet by LeanForth: it uses the imported 'it': the modules" trusted-says
   ' failed-import s\" \naccepted on trust: 0 declarations; refused: 1" trusted-says -> 2 true 2 true }T
\ What the trust holds is let go: the marks; the header is the caller's as before.
: final-whole ( -- env ) final @ 0 ctor-get ;
: final-env ( -- kenv ) final-whole base-of ;
: users ( kenv -- n ) kenv-header rc@ ;
: trust-holds ( -- blocks users outcome )
  ['] honest trusted 3drop  pass-free mp-free
  live-blocks @ final-env users {: b u :}
  final-whole final-env imports-believed  pass-free mp-free  >r
  live-blocks @ b -  final-env users u -  r> ;
T{ trust-holds -> 0 0 outcome-ok }T
\ The same without the switch, in a `module` file and in any other (ADR 0024 R10): whatever the
\ kernel accepted, nothing of the file counts; what it rejected is told and gives the status.
: imports-spoiled ( xt -- flag flag n )   \ said and nothing accepted; the status
  >r r@ s\" \nerror: the file's code changed or reloaded what the file imports: nothing of it counts\n" says nip
  r> s" accepted" says 0= swap ;
: spoiled-as-module ( xt -- flag flag n ) 1 header ! imports-spoiled 0 header ! ;
T{ ' other-text spoiled-as-module ' other-regions spoiled-as-module ' other-modules spoiled-as-module
   -> true true 2 true true 2 true true 2 }T
T{ ' other-datas spoiled-as-module ' other-written spoiled-as-module ' failed-import spoiled-as-module
   -> true true 2 true true 2 true true 2 }T
T{ ' honest s" t: accepted; axioms: none" as-module -> 0 true }T
: plain-other ( a-addr -- ) full-view' p-q-r text-imported copied 0 ends ;
: plain-text ( -- ) imports' plain-other ;       : plain-regions ( -- ) regions' plain-other ;
: plain-modules ( -- ) modules' plain-other ;    : plain-datas ( -- ) datas' plain-other ;
: plain-written ( -- ) p-q-r text-imported 0 ends  imports' copied header' writer-header ! ;
T{ ' plain-text imports-spoiled ' plain-regions imports-spoiled ' plain-modules imports-spoiled
   -> true true 2 true true 2 true true 2 }T
: plain-kernel ( -- ) p-q-r text-imported header' writer-header !  imports' copied  0 ends ;
T{ ' plain-datas imports-spoiled ' plain-written imports-spoiled ' plain-kernel imports-spoiled
   -> true true 2 true true 2 true true 2 }T
\ Also when the header is changed so that the modules can no longer be read by it.
: emptied ( a-addr -- ) >r mk-empty-array r> ! ;
: plain-emptied ( a-addr -- ) full-view' p-q-r text-imported emptied 0 ends ;
: no-regions ( -- ) regions' plain-emptied ;     : no-datas ( -- ) datas' plain-emptied ;
: with-emptied ( a-addr -- ) id-proof with-it text-imported by-it emptied 1 ends-with ;
: unread-regions ( -- ) regions' with-emptied ;  : unread-datas ( -- ) datas' with-emptied ;
T{ ' no-regions imports-spoiled ' no-datas imports-spoiled -> true true 2 true true 2 }T
T{ ' unread-regions spoiled-as-module ' unread-datas spoiled-as-module -> true true 2 true true 2 }T
T{ ' plain-text s\" \"stopped\":\"the file's code changed or reloaded what the file imports: nothing of it counts\"" by-json -> 2 true }T
\ What the kernel rejected is told: in the first check, where Lean's kernel refuses it too, and in
\ the second, over a hidden proof.
: plain-wrong ( -- ) s" w" prop prop thm add  plain-text ;
: hidden-wrong ( -- ) prop with-it text-imported by-it  imports' copied  1 ends-with ;
T{ ' plain-wrong s\" nothing of it counts\nw: wrong as written: " says
   ' hidden-wrong s\" nothing of it counts\nt: rejected: it uses the imported 'it'" as-module -> 2 true 1 true }T
\ Lean's errors are the file's answer; its imports are not asked.
: other-failed ( -- ) p-q-r text-imported failed ;
T{ ' other-failed s" what the file imports" says -> 1 false }T
\ The public part (ADR 0024 R9) is asked as ever.
: faces ( -- ) id-proof with-it by-it  s" t" prop 0 ax ci published  1 ends-with ;
T{ ' faces s\" \nt: not supported yet by LeanForth: the public part of its module" trusted-says -> 2 true }T
\ A file that declares nothing, and one whose session was stopped: never 0.
T{ ' empty s\" \naccepted on trust: 0 declarations; refused: 0\n" trusted-says
   ' stopped-session trusted 2drop -> 6 true 5 }T
\ A run cut short has no verdict but its refusals.
: honest-stops ( -- ) id-proof with-it by-it  s" w" prop prop thm add  no-word execute ;
\ A task that was to run while the kernel was at work: no verdict on trust either.
: disturbed-trusted? ( xt -- n flag )
  s" error: internal fault: another task was to run while the kernel was at work; nothing of the file counts" trusted-says
  unpin ;
T{ ' disturbed-ends disturbed-trusted? ' disturbed-fails disturbed-trusted? -> 5 true 5 true }T
T{ ' disturbed-stops disturbed-trusted? ' disturbed-exits disturbed-trusted? -> 5 true 5 true }T
T{ ' disturbed-ends s" accepted" trusted-says unpin -> 5 false }T
T{ ' honest-stops s\" full check\nerror: not supported yet by LeanForth: the file runs" trusted-says
   ' honest-stops s\" \nw: rejected: " trusted-says
   ' honest-stops s\" \nstopped early: only what was refused until then is told\nLean's own messages were not printed: its errors, if any, are not known\naccepted on trust: 0 declarations; refused: 1\n" trusted-says
   ' honest-stops s\" \nt: " trusted-says -> 2 true 2 true 2 true 2 false }T
\ As JSON.
T{ ' honest s\" {\"declaration\":\"t\",\"verdict\":\"accepted on trust\",\"proved\":false,\"axiomsSeen\":[],\"importedConstants\":1,\"importedBelieved\":1}\n" trusted-json
   ' honest s\" {\"format\":\"leanforth-elab-report\",\"version\":\"0.1\",\"final\":false,\"seeds\":\"known\",\"importsTrusted\":true,\"machineCode\":false,\"leanErrors\":false,\"accepted\":0,\"acceptedOnTrust\":1,\"acceptedAuxiliary\":0,\"acceptedOnTrustAuxiliary\":0," trusted-json
   ' honest s\" \"importedNotChecked\":899,\"importedChecked\":0,\"importedHidden\":0,\"importedBelieved\":1,\"status\":6}\n" trusted-json
   -> 6 true 6 true 6 true }T
T{ ' good-module s\" \"verdict\":\"accepted on trust\",\"proved\":false,\"axiomsSeen\":[\"A\"]" trusted-json
   ' honest s\" \"proved\":true" trusted-json ' honest s\" \"axioms\":" trusted-json -> 6 true 6 false 6 false }T
T{ ' honest-stops s\" \"importsTrusted\":true,\"machineCode\":false,\"stopped\":\"not supported" trusted-json -> 2 true }T
\ A file without the header is checked in full, and a line says that the switch did nothing.
: trusted-plain ( xt c-addr u json? -- n flag )
  >r 2>r fresh true el el-trust ! 2r> r> el el-json !
  2>r ['] ran >string-execute 2r> holds ;
T{ ' good s\" ---- LeanForth's report ----\n--trust-imports changes nothing: the file has no `module` header, and is checked as without it\np: accepted; axioms: none; uses 0 imported constants, all checked in this run\n" false trusted-plain
   ' good s\" \"version\":\"0.1\",\"final\":false,\"seeds\":\"known\",\"importsTrusted\":false,\"machineCode\":false,\"leanErrors\":false,\"accepted\":3," true trusted-plain
   -> 0 true 0 true }T
\ Without the switch nothing of it is left from the run before, nor said.
T{ ' honest trusted 2drop ' honest s" rust" as-module ' honest s" rust" module-json
   -> 6 0 false 0 false }T
\ --times has no line for the second check, which there was not.
: trusted-times ( xt -- n c-addr u )
  1 header !  fresh true el el-trust !  ['] with-times >string-execute  0 header !  0 to-times-off ;
T{ ' honest trusted-times s" second check" holds -> 6 false }T
full-view'

\ ---- The command line: next-arg's arguments replaced.
create args 24 cells allot
: zstring ( c-addr u -- addr ) dup 1+ allocate throw dup >r 2dup + 0 swap c! swap move r> ;
: arg+ ( c-addr u -- ) zstring args argc @ cells + ! 1 argc +! ;
\ (With --no-kept: this file's subject is the check in the process that ran the file's code.)
: arguments{ ( -- )
  args argv ! 0 argc ! s" gforth" arg+ el /el erase cli-start  true el el-no-kept ! ;
: parsed-code ( -- n )
  [: ['] command-line catch ?dup if stopped else 0 then ;] >string-execute 2drop ;
T{ arguments{ s" a.lean" arg+ parsed-code el el-file 2@ s" a.lean" compare json? -> 0 0 false }T
T{ arguments{ s" --json" arg+ s" --seeds" arg+ s" d" arg+ s" a.lean" arg+ parsed-code
   el el-seeds 2@ s" d" compare json? -> 0 0 true }T
T{ arguments{ s" --compare" arg+ s" M.olean" arg+ s" a.lean" arg+ parsed-code compare?
   el el-olean 2@ s" M.olean" compare -> 0 true 0 }T
T{ arguments{ s" a.lean" arg+ s" --compare" arg+ parsed-code -> 4 }T
\ --closed: from then on no word of the file's writes in that folder.
T{ arguments{ s" --closed" arg+ s" tests/cli" arg+ s" a.lean" arg+ s" tests/cli/x" writes-shut?  parsed-code
   s" tests/cli/x" writes-shut?  sf-free -> false 0 true }T
\ A descriptor that the command line names is not closed, however it is named; no other is.
T{ arguments{ s" --all" arg+ s" /proc/self/fd/9" arg+ s" --results" arg+ s" /dev/fd/63" arg+ s" /dev/fd/x" arg+ s" 7" arg+
   0 9 asked-fd? 0 63 asked-fd? 0 7 asked-fd? 0 3 asked-fd? -> true true false false }T
: switch-of ( c-addr u -- no-kept? kept? )
  2>r arguments{ false el el-no-kept !  2r> arg+ s" a.lean" arg+ parsed-code drop
  el el-no-kept @ el el-kept @ ;
T{ s" --no-kept" switch-of  s" --kept" switch-of  s" --json" switch-of
   -> true false false true false false }T
T{ arguments{ s" -o" arg+ s" M.lf" arg+ s" --write-over" arg+ s" a.lean" arg+ parsed-code
   text-file s" M.lf" compare el el-over @ -> 0 0 true }T
\ check is a final run of a LeanForth text, with a usage of its own: for no file, and for a Lean file.
: check-usage$ ( -- c-addr u )
  s" usage: check [--lean-path DIR] [--seeds DIR] [-D NAME=VALUE] [--json] [--compare FILE.olean] [--package NAME] [--jobs N] [--loaders N] [--rested-on LIST] [--no-machine-code] FILE.lf" ;
T{ arguments{ ' text-check-run >string-execute check-usage$ holds
   arguments{ s" a.lean" arg+ ' text-check-run >string-execute check-usage$ holds -> 104 true 104 true }T
T{ arguments{ s" a.lf" arg+ el el-check on parsed-code final-run?
   arguments{ s" a.lf" arg+ parsed-code final-run? -> 0 true 0 false }T
\ A final run writes nothing beside its report.
T{ arguments{ s" -o" arg+ s" M.lf" arg+ s" --final" arg+ s" a.lean" arg+ ' elab-run
   >string-execute s" -o FILE.lf is not given with --final" holds -> 104 true }T
\ convert is elab with -o, which it needs.
T{ arguments{ s" a.lean" arg+ ' convert-run >string-execute s" convert needs -o FILE.lf, or -o FOLDER with --all" holds
   arguments{ s" -o" arg+ s" M.lf" arg+ s" a.lean" arg+ el el-convert on parsed-code -> 104 true 0 }T
T{ arguments{ s" --packed" arg+ s" MARK 1" arg+ s" a.lean" arg+ parsed-code packed? el el-mark 2@ s" MARK 1" compare
   -> 0 true 0 }T
T{ arguments{ s" a.lean" arg+ parsed-code compare? times? -> 0 false false }T
T{ arguments{ s" --trust-imports" arg+ s" a.lean" arg+ parsed-code el el-trust @ -> 0 true }T
T{ arguments{ s" a.lean" arg+ parsed-code el el-trust @ -> 0 0 }T
\ Only the command line gives it: an option of Lean's of that name is Lean's to judge.
T{ arguments{ s" -DtrustImports=true" arg+ s" a.lean" arg+ parsed-code el el-trust @ -> 0 0 }T
\ Never with --compare, in either order, and said before the seeds are loaded.
: refused-together ( -- n flag )
  ['] elab-run >string-execute s" --compare is not given with --trust-imports" holds ;
T{ arguments{ s" --compare" arg+ plain-olean arg+ s" --trust-imports" arg+ s" a.lean" arg+ refused-together
   arguments{ s" --trust-imports" arg+ s" --compare" arg+ plain-olean arg+ s" a.lean" arg+ refused-together
   -> 104 true 104 true }T
T{ arguments{ s" --times" arg+ s" a.lean" arg+ parsed-code times? 0 to-times-off -> 0 true }T
T{ arguments{ s" --no-machine-code" arg+ s" a.lean" arg+ parsed-code el el-threaded @ -> 0 true }T
\ How many workers read the module files: the option, else the environment, else four.
: loaders-of ( c-addr u -- status n )
  2>r arguments{ s" --loaders" arg+ 2r> arg+ s" a.lean" arg+ parsed-code
  dup if 0 else loaders then ;
T{ arguments{ s" a.lean" arg+ parsed-code loaders  s" 0" loaders-of  s" 7" loaders-of -> 0 4 0 0 0 7 }T
T{ s" x" loaders-of  s" -1" loaders-of  s" " loaders-of -> 4 0 4 0 4 0 }T
T{ arguments{ s" a.lean" arg+ s" --loaders" arg+ parsed-code -> 4 }T
s" 2" shell-loaders 2!
T{ arguments{ loaders  s" 7" loaders-of -> 2 0 7 }T
s" many" shell-loaders 2!
: loaders-code ( -- status )
  [: ['] loaders catch ?dup if stopped else drop 0 then ;] >string-execute 2drop ;
T{ s" 1" loaders-of  arguments{ loaders-code  arguments{ s" a.lean" arg+ parsed-code -> 0 1 4 4 }T
0 0 shell-loaders 2!
\ The same line, and nothing of it in the report, whether files lay ready or not.
: ahead-said ( n -- text? json? )   \ after n files were read ahead
  loaded# {: n was :}  n la la-files !
  ['] t-ahead >string-execute s"   module files read by workers: 3, used: " holds
  [: j-open j-ahead j-close ;] >string-execute s\" \"filesAhead\":{\"ready\":3,\"taken\":" holds
  was la la-files ! ;
T{ 3 ahead-said  0 ahead-said -> true true false false }T
T{ arguments{ s" a.lean" arg+ parsed-code el el-threaded @ -> 0 false }T
\ A file to compare with that is not there: before the seeds are loaded.
T{ arguments{ s" --compare" arg+ s" none.olean" arg+ s" a.lean" arg+ ' elab-run
   >string-execute s" there is no file none.olean" holds -> 104 true }T
T{ arguments{ s" --compare" arg+ plain-olean arg+ s" a.lean" arg+ parsed-code
   ' ?olean catch -> 0 0 }T
T{ arguments{ s" --strict-axioms" arg+ s" a.lean" arg+ parsed-code cli-strict-axioms?
   -> 0 true }T
T{ arguments{ s" a.lean" arg+ parsed-code cli-strict-axioms? -> 0 false }T
T{ arguments{ parsed-code -> 4 }T
T{ arguments{ s" --seeds" arg+ parsed-code -> 4 }T
\ -D: the text in the same argument or the next, each given to Lean's options in order.
: defines# ( -- n ) el el-defines @ ?dup if array-size else 0 then ;
T{ arguments{ s" -D" arg+ s" a=1" arg+ s" -Db=2" arg+ s" a.lean" arg+ parsed-code defines#
   -> 0 2 }T
T{ options dup hd string-text s" b=2" compare swap tl hd string-text s" a=1" compare -> 0 0 }T
T{ arguments{ s" a.lean" arg+ s" -D" arg+ parsed-code -> 4 }T
: bad-option ( -- n ) [: ['] options catch stopped ;] >string-execute 2drop ;
T{ arguments{ s" -Dbad" arg+ s" a.lean" arg+ parsed-code bad-option -> 0 4 }T
T{ arguments{ s" --bad" arg+ s" a.lean" arg+ parsed-code -> 4 }T
T{ arguments{ s" a.lean" arg+ s" b.lean" arg+ parsed-code -> 4 }T

\ ---- A file that cannot be read; no seeds; a seed that cannot be read: 4.
: file-code ( -- n ) ['] elab-file catch stopped ;
: seeds-code ( -- n ) ['] seeds-loaded catch stopped ;
: elab-status-of ( xt -- n ) >string-execute 2drop 100 - ;
T{ arguments{ s" gone.lean" el el-file 2! ' file-code >string-execute 2drop
   -> 4 }T
T{ 0 0 el el-seeds 2! ' seeds-code >string-execute 2drop -> 4 }T
T{ arguments{ s" --seeds" arg+ s" /nonexistent" arg+ s" a.lean" arg+ ' elab-run elab-status-of
   -> 4 }T
T{ arguments{ s" --json" arg+ s" --seeds" arg+ s" /nonexistent" arg+ s" a.lean" arg+
   ' elab-run >string-execute s\" \"stopped\":\"the seeds could not be loaded\",\"leanErrorsShown\":false,\"accepted\":0," holds
   -> 104 true }T
T{ s" No.Such" ' elab-constant catch nip nip 0<> -> true }T
: own-seed ( k -- c-addr u ) s" tests/cli/elab-seeds" rot seed-texts texts-at s+ ;
' own-seed pin-seeds   \ (these three are taken for the known ones from here on)
include elab-output.fs
include elab-runs.fs   \ (before the seeds are loaded here: a process loads them once)
include elab-warm-runs.fs   \ (the same)
include elab-seed-runs.fs   \ (the same)
\ Three seeds without a declaration, then the file.
T{ arguments{ s" --seeds" arg+ s" tests/cli/elab-seeds" arg+ s" a.lean" arg+ ' good is file
   0 box env ! ks-close refusals-free ' elab-run elab-status-of -> 0 }T
include elab-halves.fs
\ What a file of a build declared cannot be written down for the other process: it is refused.
:noname ( env kenv public|0 slab -- flag ) 2drop 2drop false ; ' units-write replace-word
T{ ' good copy-says mod-says -> 5 0 false true }T
\ ---- By the index beside the seeds, or whole (ADR 0036): whole for a long list, and with a
\ word on it when the index cannot be used; of a final run as of others.
\ (The words themselves are on standard error: tests/elab/elab_index.py.)
\ A file's own process in a list says nothing: it would stand in the file's text.
variable labelled#
: labelled-double ( c-addr u c-addr' u' -- ) 2drop 2drop 1 labelled# +! ;
' labelled-double ' err-labelled replace-word
: said# ( mark-addr mark-u -- n )
  arguments{  el el-mark 2!  0 labelled# !  why-other-seeds whole-said  labelled# @ ;
T{ s" " said#  s" leanforth-report 1 2" said# -> 1 0 }T
variable index-says  variable by-index#  variable whole#  variable said-why
: index-double ( xt c-addr u rn -- why ) 2drop 2drop 1 by-index# +! index-says @ ;
: said-why-double ( why -- ) said-why ! ;
: seed-double ( k xt c-addr u rn -- ) 2drop 2drop drop 1 whole# +! ;
' index-double ' elab-indexed replace-word  ' seed-double ' elab-seed replace-word
' said-why-double ' whole-said replace-word
: read-as ( why final whole -- said by-index whole )
  arguments{  el el-seeds-whole !  el el-final-run !  index-says !
  0 by-index# !  0 whole# !  0 said-why !  0 seeds-read  said-why @ by-index# @ whole# @ ;
T{ 0 false false read-as  why-missing false false read-as -> 0 1 0 why-missing 1 3 }T
T{ 0 true false read-as  why-missing true false read-as  why-missing false true read-as
   -> 0 1 0 why-missing 1 3 0 0 3 }T
\ The process that starts one for each file says it for them, but not when no seeds were
\ given, which each file's process says.
: told-as ( why final seeds-addr seeds-u -- said by-index whole )
  arguments{  el el-seeds 2!  el el-final-run !  index-says !
  0 by-index# !  0 whole# !  0 said-why !  index-told  said-why @ by-index# @ whole# @ ;
T{ why-other-seeds false s" x" told-as  0 false s" x" told-as  why-missing true s" x" told-as
   why-missing false s" " told-as -> why-other-seeds 1 0  0 1 0  why-missing 1 0  0 0 0 }T
\ ---- The seeds compared with the ones that LeanForth knows (ADR 0040).
\ The option names their folder as --seeds does; of several the last one counts.
T{ arguments{ s" --own-seeds" arg+ s" d" arg+ s" a.lean" arg+ parsed-code
   el el-seeds 2@ s" d" compare  el el-own-seeds @ -> 0 0 true }T
T{ arguments{ s" --own-seeds" arg+ s" d" arg+ s" --seeds" arg+ s" e" arg+ s" a.lean" arg+ parsed-code
   el el-seeds 2@ s" e" compare  el el-own-seeds @ -> 0 0 false }T
T{ arguments{ s" --own-seeds" arg+ parsed-code -> 4 }T
\ By the index they are the known ones; index-tried's word says so.
T{ 0 false false read-as 2drop drop seeds-word s" known" compare
   why-missing false false read-as 2drop drop seeds-word s" known" compare -> 0 0 }T
\ Each byte of a digest counts, and which seed it is.
: fresh-good ( -- ) ['] good fresh ;
create a-digest sha-digest-bytes allot
: known-digest ( k -- digest ) seed-pin a-digest sha-digest-bytes move a-digest ;
: changed-digest ( k n -- digest ) >r known-digest r> over + dup c@ 128 xor swap c! ;
: strange# ( k -- n )   \ how many of its 32 changed digests are refused
  0 sha-digest-bytes 0 do over i changed-digest 2 pick seed-pinned? 0= - loop nip ;
T{ 0 strange# 1 strange# 2 strange# -> 32 32 32 }T
T{ 0 known-digest 0 seed-pinned? 1 known-digest 1 seed-pinned? 2 known-digest 2 seed-pinned?
   -> true true true }T
\ (Each has its own: the three small seeds are the same file.)
T{ 1 pin-flipped  0 known-digest 1 seed-pinned? 1 known-digest 0 seed-pinned? 1 known-digest 1 seed-pinned?
   1 pin-flipped -> false false true }T
: compared-as ( own final k digest -- code are )
  {: own final k digest :}  arguments{  own el el-own-seeds !  final el el-final-run !
  s" /s" el el-seeds 2!  k digest ['] seed-compared catch dup if elab-code? drop nip nip then
  el el-seeds-are @ ;
T{ false false 1 1 known-digest compared-as  false false 1 1 31 changed-digest compared-as
   true false 1 1 0 changed-digest compared-as  true false 1 1 known-digest compared-as
   -> 0 seeds-unread 0 seeds-other 0 seeds-own 0 seeds-unread }T
\ --final stops at the first strange one, which it names.
\ (Of a right one nothing is noted: all three have to be compared.)
T{ false true 1 1 known-digest compared-as -> 0 seeds-unread }T
T{ false true 1 1 0 changed-digest compared-as  el el-why @ string-text s" /s/std.seed is another file" holds
   -> 4 seeds-other true }T
\ A right seed after a strange one does not make it known again.
T{ arguments{  0 0 5 changed-digest seed-compared  1 1 known-digest seed-compared  seeds-known seeds-noted
   seeds-strange? -> true }T
\ What is said of a run: the word of the JSON, `accepted`, and whether it stands alone.
: words-of ( n -- word-addr word-u accepted-addr accepted-u vouched? )
  arguments{ el el-seeds-are !  seeds-word accepted-text vouched? ;
: are-words ( word-addr word-u accepted-addr accepted-u flag n -- f1 f2 f3 )
  words-of {: a u b v f c w d x g :}  a u c w compare 0=  b v d x compare 0=  f g = ;
T{ s" not read" s" accepted" true seeds-unread are-words -> true true true }T
T{ s" known" s" accepted" true seeds-known are-words -> true true true }T
T{ s" own" s" accepted with own seeds" false seeds-own are-words -> true true true }T
T{ s" other" s" accepted with other seeds" false seeds-other are-words -> true true true }T
\ (On trust is said of the imports; the report's first line says the rest.)
: trust-too ( -- ) arguments{ seeds-other seeds-noted  true el el-trust !  true el el-module ! ;
T{ trust-too accepted-text s" accepted on trust" compare  vouched? -> 0 false }T
\ Another process's word, and one that is none.
: told-by ( c-addr u -- n ) arguments{ seeds-told el el-seeds-are @ ;
T{ s" known" told-by s" own" told-by s" other" told-by s" not read" told-by s" x" told-by
   -> seeds-known seeds-own seeds-other seeds-unread seeds-unread }T
T{ arguments{ s" other" seeds-told s" known" seeds-told  el el-seeds-are @ -> seeds-other }T
\ A verdict in a run that did not compare the seeds is a fault of LeanForth's.
T{ fresh-good 0 el el-seeds-are ! ' ran >string-execute
   2dup s" the seeds were not compared" holds -rot s" accepted:" holds -> exit-fault true false }T
\ A statement of a LeanForth text is not called proved with strange seeds.
: strange-ran ( -- n ) seeds-other seeds-noted ran ;
: lf-strange ( c-addr u -- flag )
  2>r ['] proves-t file' ! ['] lf-file fresh  s" f.lf" el el-file 2!
  ['] strange-ran >string-execute 2r> holds nip ;
T{ s\" \n  states: a " lf-strange  s" proved: " lf-strange -> true false }T
\ As JSON the counts of what was accepted are 0, and another member has them.
T{ fresh-good  true el el-json !  ' strange-ran >string-execute rot drop
   2dup s\" \"accepted\":0,\"acceptedWithSeeds\":3,\"acceptedAuxiliary\":0,\"acceptedWithSeedsAuxiliary\":" holds
   -rot s\" \"accepted\":3" holds -> true false }T
arguments{
\ ---- The file is read once, before its code can change it: a pipe has its bytes no second
\ time. (Last: the words replaced here stay so.)
variable readings
: reading ( -- s ) 1 readings +!  readings @ 1 = if s" all" else s" " then mk-string ;
: only-read ( -- )
  ['] reading ['] text-from-file replace-word  [: drop true el el-header-wrong ! ;] ['] header-read! replace-word
  [: drop ;] ['] begin-pass replace-word  [: ;] ['] run-begun replace-word ;
only-read  el /el erase
T{ imports-begun  file-text string-text s" all" compare  file-text string-text nip
   readings @ -> 0 3 1 }T
." elab: done" cr bye
