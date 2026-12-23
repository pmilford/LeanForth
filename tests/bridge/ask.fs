\ Unit tests of src/bridge/ask.fs, read-back.fs and session.fs's question step
\ (docs/development/BRIDGE.md, "Questions to the kernel"; ADR 0012 Amendment 4):
\ the answers of Lean.Kernel.check, whnf and isDefEq and Lean's refusals, the questions LeanForth cannot answer
\ (each noted), and what a question may not leave behind: no slot that is accepted, that a
\ set holds or that a report shows. Lean's Environment and LocalContext are doubles (the
\ real ones: tests/kernel-calls, tests/elab).
include ../support/heap-watch.fs
include support.fs
include leaks.fs
require ../../src/bridge/ask.fs
require ../../src/bridge/recheck.fs
require ../../src/bridge/eq.fs
include env-double.fs
\ A LocalContext is a Lean List of LocalDecls: index, free variable's name, user's name,
\ type, value; tag 1 for a let variable.
get-current lean-code set-current
: Lean.LocalContext.find? ( lctx id -- opt )
  {: l id :} l begin dup scalar? 0= while
    dup hd 1 ctor-get id name-eq if hd dup inc option-some l dec id dec exit then tl
  repeat drop l dec id dec 0 box ;
set-current
bridge-bind

: expr=? ( a b -- flag ) expr-equal 0<> ;
: type-of ( r -- e | 0 ) dup obj-tag if 0 ctor-get else drop 0 then ;
: answers? ( r e -- flag ) swap type-of dup if expr=? else nip then ;
variable noted#
: notes-now ( -- n ) 0 noted# ! [: 2drop 1 noted# +! ;] io-refused-each noted# @ ;
2variable bare-name
: kernel-bare? ( -- flag )   \ one function gave an answer without names; bare-name is its name
  0 0 bare-name 2!  [: bare-name 2! ;] kernel-bare-each  bare-name @ 0<> ;
: notes-off ( -- ) io-refused-clear kernel-bare-clear ;
: no-lctx ( -- lctx ) 0 box ;
: loc ( c-addr u type -- ldecl )
  >r 2dup nm -rot nm swap 0 box -rot r> 0 4 2 ctor-n ;
: let-loc ( c-addr u type value -- ldecl )
  2>r 2dup nm -rot nm swap 0 box -rot 2r> 1 5 2 ctor-n ;

\ ---- The environment: A : Prop, a : A, f : A -> A, P : A -> Prop, t : A -> A.
: axm ( c-addr u type -- decl ) 0 ax ;
0 box ax-A add took s" a" A axm add took s" f" A A all axm add took
s" P" A prop all axm add took  thm-t add took  constant env
: a0 ( -- e ) s" a" cst ;   : f0 ( -- e ) s" f" cst ;   : P0 ( -- e ) s" P" cst ;
: query-in ( lctx e -- r ) env ref -rot kernel-check ;
: query ( e -- r ) no-lctx swap query-in ;

\ ---- Types, as Lean's kernel gives them.
T{ notes-off a0 query A answers? A query prop answers? prop query type0 answers? -> true true true }T
T{ f0 a0 app query A answers? P0 a0 app query prop answers? kernel-bare? notes-now -> true true false 0 }T
T{ type0 query zero succ succ sort answers? -> true }T
\ A constant's own type has a binder: equal, its name x; and it is said.
T{ notes-off f0 query A A all answers? kernel-bare? notes-now -> true true 0 }T
T{ A 0 bv lam query A A all answers? A P0 0 bv app all query prop answers? -> true true }T
\ Universe levels, as mk_imax simplifies them; a parameter nobody declared.
: u-sort ( -- e ) s" u" param sort ;
T{ notes-off u-sort query s" u" param succ sort answers? kernel-bare? -> true false }T
T{ prop prop all query type0 answers? -> true }T
T{ s" u" param s" v" param level-mk-max sort query
   s" u" param s" v" param level-mk-max succ sort answers? -> true }T
T{ s" u" param s" v" param level-mk-imax sort query
   s" u" param s" v" param level-mk-imax succ sort answers? -> true }T
: numbered-u ( -- l ) s" u" nm 3 nm# level-mk-param ;
T{ numbered-u sort query numbered-u succ sort answers? -> true }T
\ A parameter met twice is listed once.
T{ s" u" param s" u" param succ level-mk-max sort query exc# -> -1 }T
\ An mdata in the term is missing in what comes of it, and that is said too.
: marked ( e -- e' ) 0 box swap expr-mk-mdata ;
T{ notes-off a0 marked query A answers? kernel-bare? -> true true }T
T{ kernel-bare-clear kernel-bare? -> false }T

\ ---- Local variables: only those the term reaches, through types and values.
: h ( -- e ) s" h" fv ;   : y ( -- e ) s" y" fv ;   : z ( -- e ) s" z" fv ;
: lctx ( -- lctx )   \ h : A; y : A := h; z : P y; m : a metavariable's
  0 box s" m" s" ?" mv loc swap list-cons
  s" z" P0 y app loc swap list-cons
  s" y" A h let-loc swap list-cons  s" h" A loc swap list-cons ;
T{ notes-off lctx h query-in A answers? lctx f0 h app query-in A answers? kernel-bare? -> true true false }T
\ A free variable in the answer is Lean's own.
T{ lctx z query-in P0 y app answers? lctx P0 h app query-in prop answers? -> true true }T
\ A let variable's value counts: P y is P h, so (fun q : P h => a) z is an A.
T{ lctx P0 h app a0 lam z app query-in A answers? notes-now -> true 0 }T
\ Its type is never checked, nor another local's metavariable met; a local's own is.
T{ lctx s" m" fv query-in s" has no answer: a metavariable" says? notes-now -> true 1 }T

\ What a type can hold, read back: a let, levels in their order, literals of one limb, of
\ none and of two, a string, by the types of locals and of an application.
: two-u ( -- list ) s" u" nm s" v" nm 0 box list-cons list-cons ;
: C-info ( -- decl ) s" C" nm two-u prop cval 0 axiom-val 0 decl ;
env ref C-info add took s" Nat" type0 axm add took s" String" type0 axm add took
s" N" s" Nat" cst prop all axm add took s" S" s" String" cst prop all axm add took constant env3
: holds-type? ( type -- flag )   \ a local of that type has it
  {: ty :} ty inc 0 box s" h" ty loc swap list-cons env3 ref swap h kernel-check
  dup type-of dup if ty expr=? then nip ;
: C-at ( l1 l2 -- e ) 0 box list-cons list-cons s" C" nm swap expr-mk-const ;
T{ zero zero succ C-at holds-type? s" w" param zero C-at holds-type? -> true true }T
: N-of ( e -- e' ) s" N" cst swap app ;
: two-limbs ( -- e ) 1 40 lshift cell-to-nat dup nat-mul 5 box nat-add 0 ctor-1 expr-mk-lit ;
T{ 0 nat-lit N-of holds-type? 7 nat-lit N-of holds-type? -1 cell-to-nat 0 ctor-1 expr-mk-lit N-of
   holds-type? two-limbs N-of holds-type? -> true true true true }T
T{ s" S" cst s\" a\"b\n" str-lit app holds-type? s" S" cst s" " str-lit app holds-type? -> true true }T
: let-type-e ( -- e ) s" x" nm prop A 0 bv 0 expr-mk-let ;
T{ notes-off let-type-e holds-type? kernel-bare? notes-now -> true true 0 }T

\ ---- Lean's refusals: not noted.
: lean-says? ( r c-addr u -- flag ) says? notes-now 0= and ;
T{ notes-off s" gone" cst query dup exc# swap type-of notes-now -> 0 0 0 }T
T{ s" ?" mv query s" does not support meta variables" lean-says? -> true }T
T{ 0 bv query s" does not support loose bound variables" lean-says? -> true }T
T{ lctx s" nobody" fv query-in s" unknown free variable" lean-says? -> true }T
T{ f0 prop app query s" application type mismatch" lean-says? -> true }T
T{ a0 a0 app query s" function expected" lean-says? -> true }T
T{ a0 a0 lam query s" type expected" lean-says? -> true }T
T{ A 0 bv lam prop app query s" application type mismatch" lean-says? -> true }T
T{ s" a" zero cst-u query s" incorrect number of universe levels" lean-says? -> true }T
T{ s" un" prop A 0 def decl-val 1 cinfo-new env ref list-cons constant e-unsafe notes-now -> 0 }T
T{ e-unsafe ref no-lctx s" un" cst kernel-check s" it uses unsafe declaration 'un'" lean-says? -> true }T

s" l" lmvar sort constant l-sort-of   : l-sort ( -- e ) l-sort-of ref ;

\ ---- Not answered: noted, and never a made-up answer.
2variable last-noted
: noted-name ( -- c-addr u ) [: last-noted 2! ;] io-refused-each last-noted 2@ ;
: unanswered-as? ( r c-addr u name-addr name-u -- flag )   \ said and notes-now under that name
  {: r c u n nu :}  notes-now 1 = noted-name n nu compare 0= and  io-refused-clear
  r n nu says? and  r s"  has no answer: " says? and  r c u says? and ;
: not-answered? ( r c-addr u -- flag ) s" Lean.Kernel.check" unanswered-as? ;
T{ notes-off s" l" lmvar sort query s" a metavariable" not-answered? -> true }T
\ An imported constant that the kernel rejects.
s" bad" prop s" a" cst thm decl-val 2 cinfo-new env ref list-cons constant e-bad
T{ e-bad ref no-lctx s" bad" cst kernel-check s" the imported 'bad'" not-answered? -> true }T
\ (Asked again, and one that is right after it.)
T{ e-bad ref no-lctx s" bad" cst kernel-check s" the imported 'bad'" not-answered?
   a0 query A answers? -> true true }T
\ A local whose type is over a constant that nobody has.
T{ 0 box s" h" s" gone" cst loc swap list-cons h query-in s" the type of a local variable" not-answered?
   -> true }T
\ A constant that the environment lacks since LeanForth gave its declaration no verdict.
T{ 1 lf-meter-limit!  env ref s" m9" A f0 a0 app thm add obj-tag  0 lf-meter-limit!
   s" m9" cst query s" it uses 'm9', which LeanForth has not checked" not-answered? -> 0 true }T
\ While a declaration is being added, or in a check: nothing is touched.
lf-bridge-private order+
T{ env ks-enter drop a0 query s" at work on a declaration" not-answered? ks ks-kenv @ env = ks-leave
   -> true true }T
T{ ks-busy? 1 lf-owner ! ks-busy? 0 lf-owner ! -> false true }T
T{ env ks-enter drop no-lctx a0 env ref -rot kernel-whnf s" at work" s" Lean.Kernel.whnf" unanswered-as?
   ks-leave -> true }T
\ Over imports read without their hidden parts, in a file that does not say `module`.
: blank ( n scalar-bytes -- o ) over >r 0 -rot alloc-ctor r> 0 ?do dup i 0 box ctor-set loop ;
: module-header ( -- header )
  7 8 blank  dup 3 mk-empty-array ctor-set  dup 5 mk-empty-array ctor-set
  dup is-module 1 ctor-set-uint8 ;
: module-view ( -- kenv ) 6 0 blank dup 5 module-header ctor-set ;
T{ module-view no-lctx a0 kernel-check s" without their hidden parts" not-answered? -> true }T
\ The walk too deep, or fuel gone: a limit.
: tower ( e n -- e' ) 0 ?do f0 swap app loop ;
T{ a0 200000 tower query s" has no answer: " not-answered? a0 query A answers? -> true true }T

\ ---- whnf and isDefEq. d : A := a, i := fun x : A => x, o : A opaque.
env ref s" d" A a0 1 def add took s" i" A A all A 0 bv lam 1 def add took
s" o" A a0 0 opq add took  constant env2
: whnf-in ( lctx e -- r ) env2 ref -rot kernel-whnf ;   : whnf ( e -- r ) no-lctx swap whnf-in ;
: eq-in ( lctx a b -- r ) {: l a b :} env2 ref l a b kernel-is-def-eq ;
: same ( a b -- flag | -1 )   \ the Bool, or -1 for an exception
  no-lctx -rot eq-in dup obj-tag if 0 ctor-get unbox else drop -1 then ;
: d0 ( -- e ) s" d" cst ;   : i0 ( -- e ) s" i" cst ;   : o0 ( -- e ) s" o" cst ;
T{ notes-off d0 whnf a0 answers? i0 d0 app whnf a0 answers? o0 whnf o0 answers? -> true true true }T
\ Only the head: the argument stays as it is, and an ill-typed term is not refused.
T{ f0 d0 app whnf f0 d0 app answers? P0 prop app whnf P0 prop app answers? -> true true }T
T{ type0 whnf type0 answers? kernel-bare? notes-now -> true false 0 }T
T{ i0 whnf A 0 bv lam answers? kernel-bare? bare-name 2@ s" Lean.Kernel.whnf" compare notes-off
   -> true true 0 }T
\ A let variable is its value, a local stays, as Lean's own variables.
T{ lctx y whnf-in h answers? lctx h whnf-in h answers? lctx i0 z app whnf-in z answers? notes-now
   -> true true true 0 }T
\ (o and a are proofs of one proposition: equal, though o is opaque.)
T{ d0 a0 same i0 d0 app a0 same o0 a0 same a0 A same -> 1 1 1 0 }T
T{ i0 A 0 bv lam same A 0 bv lam i0 same prop type0 same notes-now kernel-bare? -> 1 1 0 0 false }T
T{ lctx y h eq-in type-of unbox lctx P0 y app P0 h app eq-in type-of unbox
   lctx P0 y app A eq-in type-of unbox notes-now -> 1 1 0 0 }T
\ What check refuses has no answer here, and never a no: Lean may answer it.
: whnf-gives-none? ( r -- flag ) s" refuses the term" s" Lean.Kernel.whnf" unanswered-as? ;
: eq-gives-none? ( r c-addr u -- flag ) s" Lean.Kernel.isDefEq" unanswered-as? ;
T{ s" ?" mv whnf whnf-gives-none? 0 bv whnf whnf-gives-none? s" gone" cst whnf whnf-gives-none?
   -> true true true }T
T{ no-lctx a0 s" gone" cst eq-in s" refuses the term" eq-gives-none? -> true }T
T{ no-lctx a0 l-sort eq-in s" a metavariable" eq-gives-none? -> true }T
T{ 1 lf-meter-limit! no-lctx d0 a0 eq-in s" ended without one: full" eq-gives-none?
   0 lf-meter-limit! -> true }T
\ (Check, whnf and a declaration after them are as before.)
T{ a0 query A answers? env2 ref s" p9" A f0 a0 app thm add obj-tag -> true 1 }T

\ ---- What a question leaves behind. The slot is rejected, whatever was found, has no owner
\ and no place in a set; the declarations shown are the same.
: last-slot ( -- d ) lf-input-count 1- ;
: shown# ( -- n ) 0 [: ( n d cinfo -- n' ) 2drop 1+ ;] ks-each ;
: refused-slot? ( d -- flag )
  dup kss-outcome@ outcome-rejected = over ks-owner 0= and swap ks-library? 0= and ;
create slot 1 cells allot
: set-of ( d -- outcome ) slot ! slot 1 0 kss-set nip ;
T{ a0 query drop last-slot refused-slot? last-slot set-of -> true outcome-invalid }T
T{ shown# a0 query drop f0 query drop shown# = -> true }T
: last-own ( -- d ) -1 [: ( d d' cinfo -- d' ) drop nip ;] ks-each ;
T{ last-own kss-outcome@ last-own last-slot < -> outcome-ok true }T
\ The proof of a true proposition asked, then declared; declared, then asked.
: p-thm ( c-addr u -- decl ) A f0 a0 app thm ;
T{ f0 a0 app query A answers? env ref s" p1" p-thm add obj-tag f0 a0 app query A answers? -> true 1 true }T
T{ last-slot refused-slot? last-slot 1- kss-outcome@ -> true outcome-ok }T
\ A wrong declaration after a right question is still wrong, and a right one right.
T{ a0 query drop env ref s" w" A A thm add obj-tag env ref s" p2" p-thm add obj-tag -> 0 1 }T
\ Were it lost, the kernel's own check rejects what was written: Prop is no proposition.
: plain-step ( e -- outcome )
  0 box aq aq-params !  env ks-enter drop
  question-cinfo 1 exprs dup default-fuel ks-run swap dec ks-leave ;
T{ A plain-step P0 a0 app plain-step -> outcome-rejected outcome-rejected }T
T{ f0 a0 app plain-step ks-code -> outcome-rejected lf-diag-not-proposition }T

\ ---- The step alone: a question that writes nothing leaves no question behind; one whose
\ check throws breaks the session, as a declaration's does.
: info-of ( decl -- cinfo ) dup 0 ctor-get swap obj-tag cinfo-new ;
variable ran#   : unreadable-now ( -- ) unreadable throw ;
: runs ( -- ) 1 ran# +! lf-check-begin drop ;
: step-asked ( cinfo xt -- ) env ks-enter drop default-fuel swap ks-ask ks-leave ;
: axm-info ( type -- cinfo ) >r s" qq" r> axm info-of ;
T{ s" loose" fv axm-info ' runs step-asked ran# @ ks ks-question @ -> 0 0 }T
T{ env ref s" p3" p-thm add obj-tag ran# @ -> 1 0 }T
\ An axiom, which the kernel would accept, is rejected when it is asked with a question.
T{ A axm-info ' runs step-asked ran# @ last-slot refused-slot? -> 1 true }T
\ The question is taken out of its place before it runs.
variable left   : looks ( -- ) ks ks-question @ left ! lf-check-begin drop ;
T{ -1 left ! A axm-info ' looks step-asked left @ -> 0 }T
\ Too little fuel, or too little memory, gives no answer, though a type was found.
: asked-with ( e fuel -- r )
  env ks-enter drop
  no-lctx 2 pick ref ['] check-job asked-check aq-start  swap dup question-cinfo rot ['] question ks-ask given ks-leave ;
T{ f0 a0 app 2 asked-with s" ended without one: exhausted" not-answered? -> true }T
T{ f0 a0 app 1000 asked-with A answers? -> true }T
\ Equal terms compared with any fuel: equal or no answer, never a no.
: eq-with ( fuel -- flag | -1 )
  >r env2 ks-enter drop  no-lctx i0 d0 app a0 expr-mk-app ['] def-eq-job asked-def-eq aq-start
  aq aq-term @ dup question-cinfo r> ['] question ks-ask given ks-leave
  dup obj-tag if 0 ctor-get unbox else drop -1 then ;
: eq-tally ( n -- noes answers ) 0 0 rot 0 ?do i eq-with dup 0= negate swap 1 = negate d+ loop ;
T{ 60 eq-tally 0> notes-off -> 0 true }T
T{ 2 eq-with notes-off -> -1 }T
\ A THROW while the question is written is the caller's, and leaves none behind.
: nothing-asked ( -- ) 0 default-fuel ['] runs ks-ask ;   \ (no object there)
T{ env ks-enter drop ' nothing-asked catch 0<> ks ks-question @ ks-leave -> true 0 }T
T{ a0 query A answers? -> true }T
T{ 1 lf-meter-limit!  f0 a0 app query s" ended without one: full" not-answered?  0 lf-meter-limit!
   -> true }T
\ A term of the stores that is no Lean expression by itself, and a projection.
variable got   variable got-code
: reads ( node -- ) mk-empty-array ['] read-back catch dup got-code ! if 2drop else got ! then ;
: S-proj ( -- node ) lf-check-begin drop lf-check-value-root dup lf-const-name 3 lf-proj-of drop ;
: reads-proj ( -- ) S-proj reads ;   : reads-leaf ( -- ) S-proj lf-proj-leaf reads ;
0 box aq aq-params !
T{ a0 question-cinfo ' reads-proj step-asked got-code @ got @ s" a" nm 3 box a0 expr-mk-proj expr=?
   -> 0 true }T
T{ a0 question-cinfo ' reads-leaf step-asked got-code @ -> unreadable }T
\ A result that cannot be read back as a Lean expression.
: leaf-job ( body -- outcome ) drop S-proj lf-proj-leaf answer-read ;
T{ notes-off env ref no-lctx a0 ' leaf-job asked-check answered
   s" ended without one: unsupported" not-answered? -> true }T
T{ env ref s" p4" p-thm add obj-tag ran# @ -> 1 1 }T
\ (A context in which a check threw is spent: one of its own.)
context-new throw value spent-one   spent-one context-use
T{ prop axm-info ' unreadable-now step-asked ks-broken? ks ks-question @ -> true 0 }T
T{ notes-off a0 query s" did not open" not-answered? -> true }T
ks-close  context-main context-use  T{ spent-one context-free -> 0 }T
context-new throw to spent-one  spent-one context-use
: throwing-job ( body -- outcome ) unreadable throw ;
T{ env ref no-lctx a0 ' throwing-job asked-check answered s" the kernel session has stopped"
   not-answered? ks-broken? -> true true }T
ks-close
context-main context-use   T{ spent-one context-free -> 0 }T
ks-close

\ ---- The session a question opens. Over an Environment without the quotient it is closed
\ again, so that the file's own first declaration makes the base; else it stays.
T{ prop query type0 answers? kss-open? -> true false }T
T{ env ref s" p5" p-thm add obj-tag a0 query A answers? kss-open? -> 1 true true }T
ks-close

\ ---- The first check of a `module` file notes what each name of its declarations means:
\ not those of a question, over whatever Environment, and it goes on noting.
true exported-pass
: meant? ( c-addr u -- flag ) nm meant nmap-entry 0<> ;
T{ a0 query A answers? s" a" meant? s" A" meant? -> true false false }T
T{ env ref s" p6" p-thm add obj-tag s" a" meant? s" f" meant? -> 1 true true }T
T{ P0 query drop s" P" meant? mine-hook @ ' met-mine? = -> false true }T
\ (Also when the walk throws.)
T{ a0 200000 tower query drop mine-hook @ ' met-mine? = notes-off -> true }T
ks-close false exported-pass
T{ mine-hook @ -> 0 }T

\ ---- Nothing is kept of a question, answered or not: every object is given back.
env ref s" p7" p-thm add dec
T{ :noname a0 query dec ; leaked-by -> 0 }T
T{ :noname P0 query dec ; leaked-by -> 0 }T
T{ :noname lctx z query-in dec ; leaked-by -> 0 }T
T{ :noname lctx P0 h app a0 lam z app query-in dec ; leaked-by -> 0 }T
T{ :noname a0 a0 app query dec ; leaked-by -> 0 }T
T{ :noname s" gone" cst query dec ; leaked-by -> 0 }T
T{ :noname s" u" param s" v" param level-mk-max sort query dec ; leaked-by -> 0 }T
T{ :noname s" ?" mv query dec ; leaked-by -> 0 }T
T{ :noname lctx s" m" fv query-in dec ; leaked-by -> 0 }T
T{ :noname e-bad ref no-lctx s" bad" cst kernel-check dec ; leaked-by -> 0 }T
T{ :noname i0 whnf dec ; leaked-by :noname lctx y whnf-in dec ; leaked-by -> 0 0 }T
T{ :noname no-lctx d0 a0 eq-in dec ; leaked-by :noname no-lctx a0 A eq-in dec ; leaked-by -> 0 0 }T
T{ :noname s" gone" cst whnf dec ; leaked-by -> 0 }T
T{ :noname env ks-enter drop a0 query dec ks-leave ; leaked-by -> 0 }T
\ (The count sees a small object lost.)
T{ :noname 0 box 0 box 0 ctor-2 drop ; leaked-by -> 2 }T
previous
cr .( src/bridge/ask.fs: all tests passed) cr
bye
