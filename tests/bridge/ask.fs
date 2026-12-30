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
2variable lost-name
: lost? ( -- flag ) 0 0 lost-name 2!  [: lost-name 2! ;] kernel-lost-each  lost-name @ 0<>  notes-off ;
: no-lctx ( -- lctx ) 0 box ;
: loc ( c-addr u type -- ldecl )
  >r 2dup nm -rot nm swap 0 box -rot r> 0 4 2 ctor-n ;
: let-loc ( c-addr u type value -- ldecl )
  2>r 2dup nm -rot nm swap 0 box -rot 2r> 1 5 2 ctor-n ;

\ ---- The environment: A : Prop, a : A, f : A -> A, P : A -> Prop, t : A -> A.
: axm ( c-addr u type -- decl ) 0 ax ;
0 box ax-A add took s" a" A axm add took s" f" A A all axm add took
s" P" A prop all axm add took  thm-t add took  constant env   env file!
: a0 ( -- e ) s" a" cst ;   : f0 ( -- e ) s" f" cst ;   : P0 ( -- e ) s" P" cst ;
: query-in ( lctx e -- r ) env ref -rot kernel-check ;
: query ( e -- r ) no-lctx swap query-in ;

\ ---- Types, as Lean's kernel gives them.
T{ notes-off a0 query A answers? A query prop answers? prop query type0 answers? -> true true true }T
T{ f0 a0 app query A answers? P0 a0 app query prop answers? kernel-bare? notes-now -> true true false 0 }T
T{ type0 query zero succ succ sort answers? -> true }T
\ The type of a constant is given as it was written, with its binder's name.
T{ notes-off f0 query A A all answers? kernel-bare? notes-now -> true false 0 }T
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
\ An mdata in the term that is not in the type is no matter; nor is a binder's name there.
: marked ( e -- e' ) 0 box swap expr-mk-mdata ;
T{ notes-off a0 marked query A answers? kernel-bare? lost? -> true false false }T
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
T{ notes-off let-type-e holds-type? kernel-bare? notes-now -> true false 0 }T

\ ---- Lean's refusals. Its own exception: not noted. The kernel's: Lean's constructor with
\ its terms (bridge/fault.fs); only when the place is not found `other` with the heading,
\ told as an answer that lacks something.
: lean-says? ( r c-addr u -- flag ) says? notes-now 0= and lost? 0= and ;
: heading-only? ( r c-addr u -- flag ) says? notes-now 0= and lost? and ;
T{ notes-off s" gone" cst query dup exc# swap type-of notes-now -> 0 0 0 }T
T{ s" ?" mv query s" does not support meta variables" lean-says? -> true }T
T{ 0 bv query s" does not support loose bound variables" lean-says? -> true }T
T{ lctx s" nobody" fv query-in s" unknown free variable" lean-says? -> true }T
: thrown ( r -- exc ) dup obj-tag abort" no exception" 0 ctor-get ;
: exact-throw? ( r tag -- flag )   \ that constructor, nothing lacking
  swap thrown obj-tag =  notes-now 0= and  kernel-bare? 0= and  lost? 0= and ;
: thrown-term ( r k -- e ) swap thrown swap ctor-get ;
: throws? ( e tag term -- flag )   \ with that term, in the third field
  {: e tag term :}  e ref query dup tag exact-throw?  swap 2 thrown-term term expr=? and ;
: bad ( -- e ) f0 prop app ;
T{ bad 9 bad throws?  a0 a0 app 5 a0 a0 app throws?  a0 a0 lam 6 a0 throws? -> true true true }T
T{ bad query 3 thrown-term A A all expr=?  bad query 4 thrown-term type0 expr=? -> true true }T
T{ A 0 bv lam prop app dup 9 rot throws? -> true }T
T{ s" S" nm 0 box a0 expr-mk-proj dup 10 rot throws? -> true }T
\ In Lean's order: what an application's function is comes before its argument, what a
\ binder's type is before the body, a let's type, then its value, before the body.
T{ a0 bad app dup 5 rot throws?  a0 bad all 6 a0 throws?  a0 bad lam 6 a0 throws? -> true true true }T
: x-let ( type value body -- e ) {: t v b :} s" x" nm t v b 0 expr-mk-let ;
T{ a0 bad bad x-let 6 a0 throws?  A bad prop x-let 9 bad throws?  A a0 bad x-let 9 bad throws?
   -> true true true }T
: let-throws? ( -- flag )
  A prop bad x-let query dup 7 exact-throw? {: r ok :}
  r 2 thrown-term s" x" nm name-eq 0<>  r 3 thrown-term type0 expr=? and  r 4 thrown-term A expr=? and ok and ;
T{ let-throws? -> true }T
\ (A part that is refused itself: of an application either, a type, a projection's term.)
T{ bad a0 app 9 bad throws?  f0 bad app 9 bad throws?  bad A all 9 bad throws? -> true true true }T
T{ s" S" nm 0 box bad expr-mk-proj 9 bad throws?  bad marked a0 app 9 bad throws? -> true true }T
\ Under a binder the term has a variable, which the exception's context declares as Lean's
\ does, beside those of the question.
: under ( r -- type|0 var-name u )   \ the newest local's type, its name, the context's length
  1 thrown-term dup list-length {: u :}
  dup scalar? if drop 0 0 u exit then hd dup 3 ctor-get swap 1 ctor-get u ;
: entered-name? ( name k -- flag ) 0 box s" _kernel_fresh" name-dot swap nm# name-eq 0<> ;
: P-x ( -- e ) f0 P0 0 bv app app ;   \ f (P x), x : A
T{ A P-x lam query dup 9 exact-throw? swap under -rot 0 entered-name? swap A expr=? -> true 1 true true }T
T{ A P-x lam query 2 thrown-term app-arg app-arg fvar-name 0 entered-name? -> true }T
\ (Its type is Lean's own, names and all, where it is the argument that does not fit.)
T{ A A all f0 0 bv app lam query dup 9 exact-throw? swap 4 thrown-term A A all expr=? -> true true }T
T{ A P-x all query under nip nip  A a0 all query dup 6 exact-throw? swap under nip nip -> 1 true 1 }T
T{ A a0 P-x x-let query dup 9 exact-throw? swap under -rot 0 entered-name? swap A expr=? -> true 1 true true }T
T{ lctx A f0 P0 h app app lam query-in under swap 1 entered-name? rot drop -> 5 true }T
\ A type of the kernel's own making can have other names than Lean's: said, not told lost.
: blind ( i*x xt -- j*x )   \ xt while guess.fs has a guess at no type
  action-of guess >r  [: drop 0 ;] is guess  execute  r> is guess ;
: made-type ( -- e ) A a0 f0 x-let ;   \ let x : A := a; f, of type A -> A
T{ made-type prop app ' query blind dup obj-tag swap thrown obj-tag kernel-bare? lost? -> 0 9 true false }T
\ (Lean's own type of a let that its body's type does not name is known.)
T{ made-type prop app query 9 exact-throw? -> true }T
\ What the context gives of a variable: its value, its kind; and a let's type, under the
\ binders around it.
: newest ( r -- ldecl ) 1 thrown-term hd ;
T{ A a0 P-x x-let query newest 4 ctor-get a0 expr=? -> true }T
: lam-as ( c-addr u t b info -- e ) {: a u t b i :} a u nm t b i expr-mk-lambda ;
T{ s" x" A P-x 1 lam-as query newest 4 cells ctor-get-uint8 -> 1 }T
T{ A P0 0 bv app a0 a0 x-let lam query dup 7 exact-throw?
   swap 4 thrown-term dup has-loose-bvars? 0= swap app-arg fvar-name 0 entered-name? -> true true true }T
\ The kind of a binder in a type is Lean's too.
T{ s" x" A 0 bv 1 lam-as query s" x" nm A A 1 expr-mk-forall answers? kernel-bare? -> true false }T
\ It can lack an mdata, of the term's own here (Lean takes the type of a fun's variable out of
\ one): told, when nothing gives Lean's type.
: made-marked ( -- e ) A a0 A marked 0 bv lam x-let ;
T{ notes-off made-marked prop app ' query blind thrown obj-tag kernel-bare? lost? -> 9 true true }T
T{ made-marked prop app query dup 9 exact-throw? swap 3 thrown-term A marked A marked all expr=? -> true true }T
\ Too deep: no place, and told. (Gforth 0.7.3 needs the stack sizes of scripts/gforth-options for
\ the first, which make and scripts/test-hosts.py give it: its own return stack is too small.)
: deep-fault ( n -- e ) bad swap 0 ?do f0 swap app loop ;
T{ notes-off 900 deep-fault 9 bad throws? -> true }T
T{ 1100 deep-fault query s" application type mismatch" heading-only? -> true }T
T{ a0 query A answers? -> true }T
\ Of two faults Lean names the first it comes to, the audit perhaps the other: told, unless
\ the term is one node (the rows above). A loose variable goes first, as in Lean.
: two-faults? ( e c-addr u -- flag ) 2>r query 2r> heading-only? ;
T{ bad s" ?" mv app s" does not support meta variables" two-faults? -> true }T
T{ bad s" nobody" fv app s" unknown free variable" two-faults? -> true }T
T{ notes-off bad s" gone" cst app query dup exc# swap dec notes-now lost? -> 0 0 true }T
T{ bad s" a" zero cst-u app s" incorrect number of universe levels" two-faults? -> true }T
T{ s" ?" mv 0 bv app query s" does not support loose bound variables" lean-says? -> true }T
: mv-below? ( e -- flag ) s" does not support meta variables" two-faults? ;
T{ bad s" ?" mv lam mv-below?  bad s" ?" mv all mv-below? -> true true }T
T{ s" x" nm bad s" ?" mv a0 0 expr-mk-let mv-below? -> true }T
T{ s" S" nm 0 box bad s" ?" mv app expr-mk-proj mv-below? -> true }T
T{ s" a" zero cst-u query s" incorrect number of universe levels" lean-says? -> true }T
T{ s" un" prop A 0 def decl-val 1 cinfo-new env ref list-cons constant e-unsafe notes-now -> 0 }T
T{ e-unsafe ref no-lctx s" un" cst kernel-check s" it uses unsafe declaration 'un'" lean-says? -> true }T

\ ---- A declaration that the kernel refuses (add-decl.fs) gets the same, and what is not
\ Lean's is told under the function's name; the report's text stays.
: adds ( decl -- r ) env ref swap add ;
: told-decl? ( -- flag ) lost? lost-name 2@ s" Lean.Environment.addDeclCore" compare 0= and ;
: w-def ( type value -- decl ) 2>r s" w" 2r> 1 def ;
T{ notes-off A A w-def dup inc dup adds dup 2 exact-throw? over 2 thrown-term prop expr=? rot 1 thrown-term 3 roll =
   -> true true true }T
T{ refusals 1- refusal@ refusal-text @ string-text s" declaration type mismatch in declaration 'w'" compare
   -> 0 }T
T{ A bad w-def adds dup 9 exact-throw? swap 2 thrown-term bad expr=? -> true true }T
T{ a0 a0 w-def adds dup 6 exact-throw? swap 2 thrown-term a0 expr=? -> true true }T
T{ bad a0 w-def adds 9 exact-throw?  a0 bad w-def adds 6 exact-throw? -> true true }T
T{ s" w" bad axm adds 9 exact-throw?  s" w" A prop thm adds 2 exact-throw? -> true true }T
T{ s" w" A A all A 0 bv P0 swap app lam thm adds dup 2 exact-throw? swap 2 thrown-term A prop all expr=? -> true true }T
\ One that also uses Lean's stand-in for a declaration without a verdict, st : A, is wrong
\ all the same when the two types that are apart are of the imports' constants alone.
: unread ( c-addr u -- x )   \ T : Type, T.mk : Prop -> T with metadata around the arrow:
  2dup nm type0 2swap    \ LeanForth does not build its recursor
  2dup nm s" mk" nm. -rot cst prop swap all marked 0 ctor-2 none list-cons 0 ctor-3 ;
: no-verdict-on ( c-addr u -- )
  unread none list-cons  0 box 0 box rot kind-induct 3 1 ctor-n
  0 swap 3 cells u8-field!  env ref swap add dec ;
s" st" no-verdict-on
env ref s" st" A axm add took  s" hp" A P0 0 bv app all axm add took  s" own" prop axm add took constant env-st
: st ( -- e ) s" st" cst ;   : hp ( e -- e' ) s" hp" cst swap app ;
: under-st ( e -- e' ) >r s" x" nm A st r> 0 expr-mk-let ;
: st-code ( type value -- code ) w-def env-st ref swap add dec  refusals 1- refusal@ refusal-code @ ;
: st-says? ( c-addr u -- flag ) refusals 1- refusal@ refusal-text @ string-text 2swap search nip nip ;
T{ prop a0 under-st st-code s" declaration type mismatch in declaration 'w'" st-says?
   refusals 1- refusal@ refusal-lean?
   A f0 prop app under-st st-code s" application type mismatch" st-says?
   A s" y" nm A prop a0 0 expr-mk-let under-st st-code
   -> exit-rejected true true exit-rejected true exit-rejected }T
\ Not when one of the types has st, a variable, sorryAx, or another constant of the file's own;
\ nor for a refusal without two types, or without the file's imports to look in.
T{ P0 st app a0 st-code s" it uses 'st', which LeanForth has not checked" st-says?
   A f0 0 bv hp app under-st st-code  s" own" cst a0 under-st st-code  A a0 a0 app under-st st-code
   -> exit-undecided true exit-undecided exit-undecided exit-undecided }T
0 file!  T{ prop a0 under-st st-code -> exit-undecided }T
\ (sorryAx is an import here, as Prop's a is.)
ks-close  env ref s" sorryAx" prop axm add took constant env-sorry  env-sorry file!
env-sorry ref s" st" A axm add took constant env-st2
T{ env-st2 ref s" sorryAx" cst a0 under-st w-def add dec refusals 1- refusal@ refusal-code @
   env-st2 ref s" P" cst a0 app a0 under-st w-def add dec refusals 1- refusal@ refusal-code @
   -> exit-undecided exit-rejected }T
ks-close  env file!
notes-off
\ (Lean's Environment in it has an unsafe definition whose value is wrong already, ours not:
\ told.)
T{ s" w" A A 0 def adds thrown obj-tag told-decl?  s" w" A s" ?" mv 0 def adds thrown obj-tag told-decl?
   -> 2 true 3 true }T
T{ notes-off prop made-type w-def ' adds blind thrown obj-tag kernel-bare? lost? -> 2 true false }T
T{ notes-off prop made-marked w-def ' adds blind thrown obj-tag told-decl? -> 2 true }T
T{ notes-off prop made-type w-def ' adds blind dec kernel-bare? bare-name 2@ s" Lean.Environment.addDeclCore" compare notes-off -> true 0 }T
\ (Not found: a value that may name the declaration. The audit's before a type error.)
T{ s" w" A s" w" cst prop app 0 def adds thrown obj-tag notes-now told-decl? -> 12 0 true }T
T{ A bad s" gone" cst app w-def adds thrown obj-tag told-decl? A s" gone" cst w-def adds 0 exact-throw?
   -> 0 true true }T
T{ s" w" P0 a0 app s" ?" mv thm adds thrown obj-tag told-decl?  s" w" A s" ?" mv thm adds 3 exact-throw?
   -> 3 true true }T
T{ s" w9" A f0 a0 app thm adds obj-tag told-decl? -> 1 false }T
\ Before the value the type must be one: known without the kernel of a sort and of a constant
\ whose type is one, for a theorem of a constant of type Prop.
: hole ( -- e ) s" ?" mv ;
: hole-in ( decl -- tag told? ) env3 ref swap add thrown obj-tag told-decl? ;
: Nat0 ( -- e ) s" Nat" cst ;
T{ a0 hole w-def hole-in  7 nat-lit hole w-def hole-in  0 bv hole w-def hole-in -> 3 true 3 true 3 true }T
T{ s" w" Nat0 hole thm hole-in  s" w" prop hole thm hole-in  s" w" a0 hole thm hole-in -> 3 true 3 true 3 true }T
T{ Nat0 hole w-def hole-in  prop hole w-def hole-in  A hole w-def hole-in  s" w" A hole thm hole-in
   -> 3 false 3 false 3 false 3 false }T
\ Of a refused declaration with several members Lean can find another's fault first, or say it
\ in other words: told, whatever was found. Not a refusal of LeanForth's own, nor an accepted one.
: ind-of ( c-addr u type -- x ) >r nm r> 0 box 0 ctor-3 ;
: inds ( x y unsafe -- decl )
  >r 0 box list-cons list-cons none 0 box rot kind-induct 3 1 ctor-n r> swap 3 cells u8-field! ;
T{ notes-off s" I1" a0 ind-of s" I2" hole ind-of 0 inds adds thrown obj-tag told-decl? -> 3 true }T
T{ s" I1" type0 ind-of s" f" type0 ind-of 0 inds adds thrown obj-tag told-decl? -> 1 true }T
T{ s" I1" type0 ind-of s" I2" unread 0 inds adds thrown obj-tag told-decl? -> 12 false }T
T{ s" I1" type0 ind-of s" I2" type0 ind-of 0 inds adds obj-tag told-decl? -> 1 false }T
T{ s" I1" type0 ind-of s" I2" type0 ind-of 1 inds adds obj-tag told-decl? -> 1 false }T
: pair-of ( value value' -- decl )
  2>r s" m1" A 2r@ drop 2 def decl-val  s" m2" A 2r> nip 2 def decl-val
  0 box list-cons list-cons kind-mutual ctor-1 ;
T{ 0 box kind-mutual ctor-1 adds thrown obj-tag told-decl? -> 12 false }T   \ (its own rule, before any member)
: headed ( type type' -- decl )
  2>r s" m1" 2r@ drop a0 2 def decl-val  s" m2" 2r> nip a0 2 def decl-val  0 box list-cons list-cons kind-mutual ctor-1 ;
T{ a0 hole headed adds thrown obj-tag told-decl? -> 3 true }T
T{ prop hole pair-of adds thrown obj-tag told-decl?  a0 a0 pair-of adds obj-tag told-decl? -> 3 true 1 false }T
\ With `diagnostics` Lean's kernel counts into the Environment that an add gives, ours not.
: diag-env ( n -- kenv )   \ an Environment whose diagnostics are on (1) or off
  >r 0 6 0 alloc-ctor 6 0 do dup i 0 box ctor-set loop
  0 box 0 1 1 ctor-n dup 1 cells r> ctor-set-uint8  over 1 rot ctor-set ;
lf-bridge-private order+
: counted-told? ( kenv flag -- flag' ) add-settled drop dec lost? ;
T{ 1 diag-env true counted-told? lost-name 2@ s" Lean.Kernel.getDiagnostics" compare -> true 0 }T
T{ 0 diag-env true counted-told? 0 box true counted-told? -> false false }T
previous
\ How deep Lean's kernel goes into a term: a call for each node, one for a row of binders,
\ none into a term met before, which is equal by ==; exact on both sides.
: tower ( e n -- e' ) 0 ?do f0 swap app loop ;
create nests-memo /memo allot   nests-memo /memo erase
: past? ( e n -- flag ) nests-memo nests-past? nests-memo memo-free ;
: calls? ( e n -- flag )   \ exactly n
  {: e n :}  e n past? 0=  e n 1- past? and  e dec ;
T{ a0 1 calls?  a0 5 tower 6 calls?  a0 254 tower 255 calls?  a0 300 tower 301 calls? -> true true true true }T
: rows ( e n xt -- e' ) {: xt :} 0 ?do A swap xt execute loop ;
: let-of ( type body -- e ) s" x" nm -rot a0 swap 0 expr-mk-let ;
T{ a0 3 tower 40 ' lam rows 5 calls?  A 40 ' all rows 2 calls?  a0 40 ' let-of rows 2 calls? -> true true true }T
\ (Another kind of binder is a call of its own; a deep type or value counts as a body does.)
T{ a0 A swap lam A swap all A swap lam 4 calls?  a0 5 tower a0 lam 7 calls? -> true true }T
T{ a0 5 tower a0 let-of 7 calls?  s" x" nm A a0 5 tower a0 0 expr-mk-let 7 calls? -> true true }T
: met-before ( -- e )   \ h x (f .. (f x)): x is first met near the top
  a0 10 tower dup inc {: x :}  s" h" cst x app  x 8 tower app ;
: met-alike ( -- e )   \ the same, x made twice
  s" h" cst a0 10 tower app  a0 18 tower app ;
T{ met-before 13 calls?  met-alike 13 calls? -> true true }T
T{ a0 marked 2 calls?  s" S" nm 0 box a0 5 tower expr-mk-proj 7 calls? -> true true }T
T{ a0 300 tower dup -1 past? swap dec -> false }T
\ Without a walk: within 16 calls surely, or not known; the cached depth stops at 255.
: within? ( e n -- flag ) over >r nests-within? r> dec ;
T{ a0 15 tower 16 within?  a0 16 tower 16 within?  a0 254 tower 300 within?  a0 300 tower 300 within?
   a0 40 ' let-of rows 16 within? -> true false true false false }T
\ A declaration that nests deeper than 16 times the recursion depth that Lean's kernel was
\ given is told, accepted or not; without a limit, or within it, it is not.
: add-within ( decl rec -- r ) {: d rec :} env ref 0 rec d 0 box add-decl ;
: deep-def ( n -- decl ) >r s" td" A a0 r> tower 1 def ;
T{ notes-off 15 deep-def 1 add-within obj-tag told-decl?  16 deep-def 1 add-within obj-tag told-decl?
   -> 1 false 1 true }T
T{ 16 deep-def 0 add-within obj-tag told-decl?  300 deep-def 512 add-within obj-tag told-decl? -> 1 false 1 false }T
T{ s" td" P0 a0 16 tower app a0 thm 1 add-within obj-tag told-decl?
   s" td" A P0 a0 16 tower app 1 def 1 add-within obj-tag told-decl? -> 0 true 0 true }T
T{ a0 a0 16 tower pair-of 1 add-within obj-tag told-decl?  a0 a0 pair-of 1 add-within obj-tag told-decl?
   -> 1 true 1 false }T
\ Of a block a type of it and a constructor's type.
: ctor-of ( c-addr u type -- list ) >r nm r> 0 2 0 ctor-n 0 box list-cons ;
: over-deep ( n -- ind )   \ I1 : Type with I1.c : P (f .. (f a)) -> I1
  >r s" I1" nm type0  s" I1.c" P0 a0 r> tower app s" I1" cst all ctor-of  0 ctor-3 ;
: with-I2 ( ind -- decl ) s" I2" type0 ind-of 0 inds ;
T{ 13 over-deep with-I2 1 add-within obj-tag told-decl?  16 over-deep with-I2 1 add-within obj-tag told-decl?
   s" I1" P0 a0 16 tower app type0 all ind-of with-I2 1 add-within obj-tag told-decl? -> 1 false 1 true 1 true }T
\ (The quotient, which is no object, is refused by LeanForth alone.)
T{ kind-quot box 1 add-within obj-tag told-decl? -> 0 false }T
\ A term that the type has is not gone into again in the value, however deep it is there:
\ s : P x -> Prop := fun h => (fun y : P x -> Prop => y h) (fun _ : P x => P x), x = f .. (f a).
: Px ( n -- e ) >r P0 a0 r> tower app ;
: have-shape ( n -- decl )
  {: n :}  s" s" n Px prop all
  n Px  n Px prop all 0 bv 1 bv app lam  n Px n Px lam  app lam  1 def ;
T{ 13 have-shape 1 add-within obj-tag told-decl?  14 have-shape 1 add-within obj-tag told-decl? -> 1 false 1 true }T
\ An axiom has no value; a name that is taken is Lean's refusal before any depth.
T{ s" ax1" P0 a0 9 tower app axm 1 add-within obj-tag told-decl?
   s" ax1" P0 a0 16 tower app axm 1 add-within obj-tag told-decl? -> 1 false 1 true }T
T{ s" a" A a0 40 tower 1 def 1 add-within exc# told-decl? -> 1 false }T
\ A walk that overflows the stacks counts as too deep; the heartbeats of its comparisons are
\ not Lean's.
T{ 200000 deep-def 100000 add-within obj-tag told-decl? -> 0 true }T
lf-bridge-private order+
T{ -3 deep? -5 deep? -2058 deep? -4 deep? -> true true true false }T
T{ 13 have-shape 1 add-within drop heartbeats@ too-deep-for-lean? heartbeats@ rot = notes-off -> false true }T
\ Any other THROW is passed on.
: no-decl ( -- flag ) 0 kd kd-decl !  ['] too-deep-for-lean? catch 0<> ;
T{ no-decl 0 kd kd-rec-depth ! -> true }T
previous
\ (The last one leaves no limit behind.)
T{ 1 deep-def 0 add-within obj-tag told-decl? -> 1 false }T

s" l" lmvar sort constant l-sort-of   : l-sort ( -- e ) l-sort-of ref ;

\ ---- Not answered: noted, and never a made-up answer.
2variable last-noted
: noted-name ( -- c-addr u ) [: last-noted 2! ;] io-refused-each last-noted 2@ ;
: unanswered-as? ( r c-addr u name-addr name-u -- flag )   \ said and notes-now under that name
  {: r c u n nu :}  notes-now 1 = noted-name n nu compare 0= and  io-refused-clear
  r n nu says? and  r s"  has no answer: " says? and  r c u says? and ;
: not-answered? ( r c-addr u -- flag ) s" Lean.Kernel.check" unanswered-as? ;
\ What a local's type or value lacks Lean's check never looks at: no answer, and said.
: astray? ( ldecl -- flag )
  notes-off  0 box list-cons s" x" fv query-in s" free variable that the context lacks" not-answered? ;
T{ s" x" P0 s" nobody" fv app loc astray?  s" x" A s" nobody" fv let-loc astray? -> true true }T
T{ notes-off s" l" lmvar sort query s" a metavariable" not-answered? -> true }T
\ An imported constant that the kernel rejects.
s" bad" prop s" a" cst thm decl-val 2 cinfo-new env ref list-cons constant e-bad
e-bad file!
T{ e-bad ref no-lctx s" bad" cst kernel-check s" the imported 'bad'" not-answered? -> true }T
\ (Asked again, and one that is right after it; it is not written again.)
: asks-bad ( -- ) e-bad ref no-lctx s" bad" cst kernel-check dec notes-off ;
T{ lf-input-count asks-bad lf-input-count = -> true }T
T{ e-bad ref no-lctx s" bad" cst kernel-check s" the imported 'bad'" not-answered?
   a0 query A answers? -> true true }T
\ A local whose type is over a constant that nobody has.
T{ 0 box s" h" s" gone" cst loc swap list-cons h query-in s" the type of a local variable" not-answered?
   -> true }T
\ A constant that the environment lacks since LeanForth gave its declaration no verdict.
T{ 1 lf-meter-limit!  env ref s" m9" A f0 a0 app thm add obj-tag  0 lf-meter-limit!
   s" m9" cst query s" it uses 'm9', which LeanForth has not checked" not-answered? -> 0 true }T
\ Where the imports are assumed the kernel is asked, and a name without a constant is Lean's own
\ exception; not one that is missing because its declaration got no verdict here.
T{ true ks-assumes!  notes-off  s" gone" cst query exc# notes-now  s" gone" cst a0 app query exc#
   s" m9" cst query s" it uses 'm9', which LeanForth has not checked" not-answered?  false ks-assumes!
   -> 0 0 0 true }T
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
T{ A 0 bv lam whnf A 0 bv lam answers? kernel-bare? -> true false }T
T{ i0 whnf A 0 bv lam answers? kernel-bare? bare-name 2@ s" Lean.Kernel.whnf" compare notes-off
   -> true true 0 }T
\ (The term itself, so with its own names.)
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

\ An mdata of a constant's value is not in the stores: an answer that may have lost one is
\ said to. md : Prop := P (mdata a), declared; and imported, in a session of its own.
env2 ref s" md" prop P0 a0 marked app 1 def add took constant env4
: whnf4 ( e -- r ) env4 ref no-lctx rot kernel-whnf ;
T{ notes-off s" md" cst whnf4 P0 a0 app answers? lost? -> true true }T
T{ lost-name 2@ s" Lean.Kernel.whnf" compare -> 0 }T
T{ env4 ref no-lctx s" md" cst kernel-check prop answers? lost? -> true false }T
T{ env4 ref no-lctx s" md" cst P0 a0 app kernel-is-def-eq type-of unbox lost? -> 1 false }T
\ (Only a's own place: P has none; a normal form that is the marked term itself has lost none.)
T{ P0 o0 app whnf4 P0 o0 app answers? lost? a0 marked whnf4 a0 answers? lost? -> true false true false }T
\ The term's own.
T{ P0 a0 marked app whnf4 P0 a0 app answers? lost? env4 ref no-lctx P0 o0 marked app kernel-check prop answers? lost? -> true true true false }T
\ Also around a local variable (h : A; w : P (mdata h); v : A := mdata h; q : Prop := P
\ (mdata h)): lost where the answer has that variable, not in A or Prop, nor at the head of
\ a normal form.
: lctx-md ( -- lctx )
  0 box  s" q" prop P0 s" h" fv marked app let-loc swap list-cons
  s" v" A s" h" fv marked let-loc swap list-cons
  s" w" P0 s" h" fv marked app loc swap list-cons  s" h" A loc swap list-cons ;
: whnf-md ( e -- r ) env4 ref lctx-md rot kernel-whnf ;
\ (Without a guess at the type: that would be Lean's own.)
: blind-check ( kenv lctx e -- r ) ['] kernel-check blind ;
: check-md ( e -- r ) env4 ref lctx-md rot blind-check ;
T{ P0 h marked app whnf-md P0 h app answers? lost? h marked whnf-md h answers? lost? -> true true true false }T
T{ P0 h app whnf-md P0 h app answers? lost? P0 h marked app check-md prop answers? lost? -> true false true false }T
T{ s" w" fv check-md P0 h app answers? lost? s" v" fv check-md A answers? lost? -> true true true false }T
T{ s" q" fv whnf-md P0 h app answers? lost? P0 s" v" fv app a0 lam s" w" fv app check-md A answers? lost?
   -> true true true false }T
\ (Dropped with the function at the head of an application, not with an argument.)
T{ P0 marked h app whnf-md P0 h app answers? lost?  P0 marked h marked app whnf-md P0 h app answers? lost?
   -> true false true true }T
\ The type of a fun's variable comes out of its binder: (fun x : mdata A => x) a.
: fun-md ( -- e ) A marked 0 bv lam a0 app ;
T{ env4 ref no-lctx fun-md blind-check A answers? lost? -> true true }T
T{ env4 ref no-lctx fun-md kernel-check A marked answers? lost? -> true false }T
\ An mdata stops Lean's reduction in the type of a fun's body: r : (mdata fun x : A => A) a.
: lctx-red ( ty -- lctx ) >r 0 box s" r" r> loc swap list-cons ;
: red-lost? ( ty -- flag )
  >r env4 ref r> lctx-red A s" r" fv lam kernel-check  A A all answers?  lost? and ;
T{ A A lam marked a0 app red-lost? A A lam a0 app marked red-lost? A A lam a0 app red-lost? -> true true false }T
\ A `have` comes back as a plain let: hv : Prop -> Prop := fun p => have x : A := a; p.
: hv-value ( n -- e ) >r prop s" x" nm A a0 1 bv r> expr-mk-let lam ;
env4 ref s" hv" prop prop all 1 hv-value 1 def add took s" lt" prop prop all 0 hv-value 1 def add took constant env7
: whnf7 ( c-addr u -- r ) cst env7 ref no-lctx rot kernel-whnf ;
T{ s" hv" whnf7 0 hv-value answers? lost? s" lt" whnf7 0 hv-value answers? lost? -> true true true false }T
\ The type of a field comes out of the constructor's, in a type that check gives; a normal
\ form has nothing of a constant's type.
: ctor-lost-in? ( type ask -- flag )
  aq aq-ask !  {: t :}  5 1 blank  dup 0 s" S.mk" nm none t cval ctor-set  info-ctor cinfo-new cinfo-mdata
  A false aq aq-mdata mdata-lost?  aq aq-mdata memo-free ;
: ctor-lost? ( type -- flag ) asked-check ctor-lost-in? ;
T{ A marked s" S" cst all asked-whnf ctor-lost-in? -> false }T
T{ A marked s" S" cst all ctor-lost? A s" S" cst all ctor-lost? prop A marked s" S" cst all all ctor-lost? -> true false true }T
\ That of a constant's type; only of the constants that the check looked up: pa : P a says
\ nothing of md. (md is in the session, and stays there.)
env4 ref s" mt" P0 a0 marked app axm add took s" pa" P0 a0 app axm add took constant env5
: type5 ( c-addr u -- r ) cst env5 ref no-lctx rot blind-check ;
T{ s" mt" type5 P0 a0 app answers? lost? s" pa" type5 P0 a0 app answers? lost? -> true true true false }T
\ Lean's own type has it, and a guess at the type gives it.
T{ env5 ref no-lctx s" mt" cst kernel-check P0 a0 marked app answers? lost? -> true false }T
\ What check unfolds only to compare two types is no part of the type it gives: pa : P a is
\ taken as an md, whose value has the mdata. What it unfolds to find a function's type is:
\ hf : Fn, Fn := A -> P (mdata a).
env5 ref s" Fn" prop A P0 a0 marked app all 1 def add took s" hf" s" Fn" cst axm add took
s" gm" s" md" cst P0 a0 app all axm add took constant env6
: type6 ( e -- r ) env6 ref no-lctx rot blind-check ;
T{ s" md" cst s" pa" cst lam s" pa" cst app type6 P0 a0 app answers? lost?
   s" gm" cst s" pa" cst app type6 P0 a0 app answers? lost? -> true false true false }T
T{ s" hf" cst a0 app type6 P0 a0 app answers? lost? -> true true }T
\ A function whose type must be unfolded first: hg : G, G := A -> A. The exception has the
\ unfolded one.
env6 ref s" G" prop A A all 1 def add took s" hg" s" G" cst axm add took constant env8
T{ env8 ref no-lctx s" hg" cst prop app ' kernel-check blind dup 3 thrown-term A A all expr=? swap 0 ctor-get obj-tag
   kernel-bare? lost? -> true 9 true false }T
\ With the guess too its names are told: Lean's cache can have those of another constant's type.
T{ env8 ref no-lctx s" hg" cst prop app ' kernel-check notes-off execute dup 3 thrown-term A A all expr=? swap 0 ctor-get obj-tag
   kernel-bare? lost? -> true 9 true false }T
\ The forall is Lean's own, with the binder's name and kind: hq : Q, Q := forall {{q : A}}, A.
env8 ref s" Q" prop s" q" nm A A 2 expr-mk-forall 1 def add took s" hq" s" Q" cst axm add took constant env-q
T{ notes-off env-q ref no-lctx s" hq" cst prop app kernel-check 3 thrown-term s" q" nm A A 2 expr-mk-forall expr-equal 0<>
   notes-off -> true }T
env8 ref s" G2" prop A A A all all 1 def add took s" hg2" s" G2" cst axm add took constant env9
T{ notes-off env9 ref no-lctx s" hg2" cst a0 app kernel-check A A all answers? kernel-bare? lost?
   notes-off env9 ref no-lctx s" hg" cst a0 app kernel-check A answers? kernel-bare? lost?
   -> true true false true false false }T
\ (Also under a local.)
T{ env6 ref 0 box s" h" s" md" cst loc swap list-cons
   P0 a0 app s" pa" cst lam s" h" fv app blind-check P0 a0 app answers? lost? -> true false }T
\ A guess at a type leaves no variable behind, and one that is not the answer is not taken.
T{ lx-start A 0 bv lam guess A A all expr=? locals# lx-free -> true 0 }T
\ None of what has no type here: another variable, what is no function, an unknown constant.
T{ lx-start env kd kd-kenv !  s" zz" fv guess  s" zz" fv a0 app guess  a0 a0 app guess
   s" gone" cst guess lx-free -> 0 0 0 0 }T
\ Of a let its body's type, when that has not its variable: let x : A := a; fun h : P x => h.
: guess-in ( kenv e -- )   \ with the build open, its guess compared or counted by the caller
  lx-start  swap kd kd-kenv !  guess ;
: guessed? ( e type -- flag )
  env6 rot guess-in dup if expr=? else nip then  locals# 0= and  lx-free ;
: unguessed? ( e -- flag ) env6 swap guess-in 0=  locals# 0= and  lx-free ;
T{ A a0 A 0 bv lam x-let A A all guessed?  A a0 P0 0 bv app 0 bv lam x-let unguessed? -> true true }T
T{ A a0 A 1 bv A 2 bv lam x-let x-let A A all guessed? -> true }T
\ cheap_beta_reduce once after the last binder of a kind, as Lean: h : (fun w : A => (fun v :
\ Prop => v) A) a, under one let, under two, under a let in an mdata in a let; under a fun.
: id-A ( -- e ) prop 0 bv lam A app ;   : twice-A ( -- e ) A id-A lam a0 app ;
: with-axiom ( c-addr u type -- kenv ) 0 ax decl-val 0 cinfo-new env6 ref list-cons ;
s" h2" twice-A with-axiom constant env-h2
: h2-guessed? ( e type -- flag )
  env-h2 rot guess-in dup if expr=? else nip then  lx-free ;
: h2 ( -- e ) s" h2" cst ;   : under-let ( e -- e' ) >r A a0 r> x-let ;
T{ h2 twice-A h2-guessed?  h2 under-let id-A h2-guessed?  h2 under-let under-let id-A h2-guessed? -> true true true }T
T{ h2 under-let marked under-let A h2-guessed?  A h2 lam A id-A all h2-guessed?
   A A h2 lam lam A A id-A all all h2-guessed? -> true true true }T
\ Lean's stops at an mdata around the `fun`, the kernel here has none there: made, and told.
env6 ref s" h3" A A lam marked a0 app axm add took constant env-h3
T{ notes-off env-h3 ref no-lctx A s" h3" cst lam kernel-check A A all answers? lost? notes-off -> true true }T
\ A function's type is reduced to its forall, and that of what is no function is none.
T{ s" hf" cst a0 app P0 a0 marked app guessed?  s" md" cst a0 app unguessed? -> true true }T
T{ env6 s" hf" cst lx-start swap kd kd-kenv ! pi-guess A P0 a0 marked app all expr=? lx-free -> true }T
\ A step of that reduction makes the names doubtful, for the guess asked last alone.
: lent? ( e xt -- flag ) env6 lx-start kd kd-kenv ! guessed drop names-lent? lx-free ;
T{ s" hf" cst ' pi-guess lent?  s" hf" cst a0 app ' guess lent?  f0 ' pi-guess lent?  s" hf" cst ' guess lent?
   -> true true false false }T
\ Through as many definitions as there are.
env8 ref s" G3" prop s" G" cst 1 def add took s" G4" prop s" G3" cst 1 def add took
  s" G5" prop s" G4" cst 1 def add took s" hg5" s" G5" cst axm add took constant env-g5
T{ env-g5 s" hg5" cst lx-start swap kd kd-kenv ! pi-guess A A all expr=? lx-free -> true }T
\ (A definition that unfolds to itself for ever, which no kernel accepts, ends the guess.)
: loop-val ( -- cinfo ) s" lp" nm {: n :}
  n none prop cval n counted none expr-mk-const 1 regular none 1 defn-val 1 cinfo-new ;
loop-val  s" lh" s" lp" cst with-axiom list-cons constant env-loop
T{ env-loop s" lh" cst a0 app guess-in locals# lx-free -> 0 0 }T
\ Lean's cache of types gives a function the names of an equal one before it: two binders of
\ the term that == takes for one, of other names or kinds, at any depth.
: fun-n ( c-addr u -- e ) A 0 bv 0 lam-as ;
: doubted? ( e -- flag ) lx-start names-shared? lx-free ;
: two-funs ( e e' -- e'' ) s" g" cst rot app swap app ;
T{ s" p" fun-n s" q" fun-n two-funs doubted?  s" p" fun-n s" p" fun-n two-funs doubted? -> true false }T
T{ s" p" fun-n s" p" A 0 bv 1 lam-as two-funs doubted?  s" p" fun-n s" q" prop 0 bv 0 lam-as two-funs doubted?
   -> true false }T
: outer ( e -- e' ) A swap lam ;
: takes ( c-addr u i -- e ) >r A r> bv 0 lam-as ;   \ fun NAME : A => the variable of that index
T{ s" p" 1 takes  s" q" 2 takes outer two-funs outer doubted? -> true }T
T{ s" p" 1 takes  s" q" 1 takes outer two-funs outer doubted? -> false }T
T{ A s" p" 1 takes s" q" 1 takes two-funs all doubted?  A a0 s" p" 1 takes s" q" 1 takes two-funs x-let doubted?
   A s" p" fun-n s" q" fun-n x-let doubted?  s" p" fun-n A s" q" fun-n lam two-funs doubted? -> true true true true }T
\ (Both in the type or the value of a let, or in the type of a fun's variable.)
: two-of-a ( -- e ) s" p" fun-n s" q" fun-n two-funs ;
T{ two-of-a a0 a0 x-let doubted?  A two-of-a a0 x-let doubted?  two-of-a a0 lam doubted? -> true true true }T
T{ s" p" fun-n a0 s" q" fun-n x-let doubted?  s" p" fun-n marked s" q" fun-n marked two-funs doubted? -> true true }T
: funs ( n -- e ) a0 swap 0 ?do outer loop ;
: unlike-funs ( n -- e ) s" g" cst swap 0 ?do A i nat-lit lam app loop ;   \ side by side
T{ binders-most unlike-funs doubted?  binders-most 1+ unlike-funs doubted? -> false true }T
T{ lx-start 3 funs names-shared? locals# lx-free binders-met memo-live? -> false 0 false }T
\ Said of an answer, and of a type in an exception: (fun h : A -> A => fun q : A => a)
\ (fun p : A => a) has the type forall q : A, A.
: a-of ( c-addr u -- e ) A a0 0 lam-as ;
: over-fun ( c-addr u -- e ) A A all s" q" a-of lam  -rot a-of app ;
T{ notes-off s" p" over-fun query s" q" nm A A 0 expr-mk-forall answers? kernel-bare? lost? -> true false true }T
T{ s" q" over-fun query s" q" nm A A 0 expr-mk-forall answers? kernel-bare? lost? -> true false false }T
T{ s" p" over-fun prop app query 0 ctor-get obj-tag kernel-bare? lost?  s" q" over-fun prop app query 9 exact-throw?
   -> 9 true false true }T
\ A guess that has no end is none: the kernel's own answer, without names.
: guess-fails ( xt -- )   \ xt while every guess throws
  action-of guess >r  [: -9 throw ;] is guess  execute  r> is guess ;
: unnamed-f0 ( -- flag ) f0 query A A all answers? ;
T{ notes-off ' unnamed-f0 guess-fails kernel-bare? lost? -> true true false }T
\ A place that another refusal than the kernel's would have is none; nor is one found where
\ nothing is wrong.
: exc-tag ( r -- tag ) 0 ctor-get obj-tag ;   \ (thrown is the bridge's own word here)
variable wrong-code
: misnamed-job ( body -- outcome )
  0 0 0 wrong-code @ lf-diag!
  aq aq-term @ swap aq aq-lctx @ wrong-code @ term-fault fault-kept  outcome-rejected ;
: misnamed? ( e code -- flag )
  wrong-code !  env ref no-lctx rot ['] misnamed-job asked-check answered
  exc-tag 12 =  lost? and ;
T{ a0 a0 app lf-diag-argument-apart misnamed?  bad lf-diag-function-expected misnamed?
   A prop a0 x-let lf-diag-argument-apart misnamed? -> true true true }T
T{ a0 lf-diag-argument-apart misnamed?  A 0 bv lam lf-diag-argument-apart misnamed?
   A A all lf-diag-argument-apart misnamed? -> true true true }T
: misnamed-decl ( decl -- tag ) {: d :}
  env ref d lf-diag-argument-apart decl-asked exc-tag  d dec ;
T{ A A w-def misnamed-decl notes-off -> 12 }T
\ With any fuel the place is the right one or none: a limit is never taken for a refusal.
variable tight-fuel   variable tight-end   variable tight-e   variable tight-env
variable tight-at   \ the application that the exception names
: tight-look ( e node -- exc | 0 ) tight-fuel @ lf-minfer-fuel !  way-down ;
: tight-fault ( body -- outcome )
  0 0 0 lf-diag-argument-apart lf-diag!
  aq aq-term @ swap aq aq-lctx @ counted lf-diag-argument-apart ['] tight-look searched
  dup tight-end ! if 2drop 0 then fault-kept  outcome-rejected ;
: fueled ( fuel -- r )
  tight-fuel !  tight-env @ ref no-lctx tight-e @ ref ['] tight-fault asked-check answered notes-off ;
: right-place? ( r -- flag ) 0 ctor-get dup obj-tag 9 = if 2 ctor-get tight-at @ expr=? else drop false then ;
: honest-end? ( fuel -- flag )
  fueled right-place? tight-end @ 0= and  tight-end @ unreadable = or ;
: dishonest ( n -- k ) 0 swap 0 do i honest-end? 0= if 1+ then loop ;
env tight-env !  bad tight-at !  12 deep-fault tight-e !
T{ 200 dishonest  0 fueled right-place?  look-fuel fueled right-place? -> 0 false true }T
\ (Nor where a function's type is unfolded first: hg : G.)
env8 tight-env !  s" hg" cst prop app dup tight-at ! tight-e !
T{ 200 dishonest  0 fueled right-place?  look-fuel fueled right-place? -> 0 false true }T
: sees ( -- 0 ) lf-minfer-fuel @ tight-end ! 0 ;
T{ 0 box 0 ' sees searched tight-end @ -> 0 0 look-fuel }T
\ (After a comparison that says no the look goes on with what it left.)
T{ 0 lf-minfer-fuel !  5 lf-mconvert-frames frame-fuel !  outcome-rejected passes?  lf-minfer-fuel @
   7 lf-minfer-fuel !  outcome-rejected passes?  lf-minfer-fuel @ -> false 5 false 7 }T
\ What the kernel has no room for ends the search, as a type that cannot be read does (here
\ of a variable that is not known, y in z : P y): no place.
T{ outcome-ok went  outcome-full ' went catch nip -> unreadable }T
: short-job ( body -- outcome ) last-local-gone last-local-gone check-job ;
T{ env ref lctx f0 z app ' short-job asked-check answered exc-tag lost? -> 12 true }T
\ The check's other ends are none of its refusals; an exception without terms is not taken.
T{ a0 outcome-full refused-there  kexc-deep except-error its-own -> outcome-full 0 }T
\ When the second look has no end, the answer may lack one.
: tight-job ( body -- outcome ) check-job 1 lf-meter-limit! ;
T{ env6 ref no-lctx s" gm" cst s" pa" cst app ' tight-job asked-check ' answered blind  0 lf-meter-limit!
   P0 a0 app answers? lost? -> true true }T
\ That of a recursor's rule.
: rhs-rule ( rhs -- rule ) >r 0 box 0 box r> 0 3 0 alloc-ctor 2 field! 1 field! 0 field! ;
: rec-of ( rule -- cinfo )
  0 box list-cons  7 2 blank  tuck 6 rot ctor-set  dup 0 s" r" nm none A cval ctor-set  info-rec cinfo-new ;
: rule-lost? ( rhs -- flag )
  rhs-rule rec-of cinfo-mdata  a0 false aq aq-mdata mdata-lost?  aq aq-mdata memo-free ;
T{ P0 a0 marked app rule-lost? P0 a0 app rule-lost? -> true false }T
ks-close  env4 file!
T{ s" md" cst whnf4 P0 a0 app answers? lost? -> true true }T
ks-close  e-bad file!
env2 file!  T{ env ref s" p0" A f0 a0 app thm add obj-tag P0 query obj-tag d0 a0 same i0 whnf obj-tag -> 1 1 1 1 }T   \ (it stays open)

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
  no-lctx 2 pick ref ['] check-job asked-check aq-start  env kd kd-kenv !
  swap dup question-cinfo rot ['] question ks-ask given ks-leave  0 kd kd-kenv ! ;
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
\ A comparison that ends rejected without the kernel's own no (an exception inside it) is none.
: undecided-job ( body -- outcome )
  lf-minfer-close drop dup lf-term-first@ swap lf-term-second@ lf-minfer-compare drop
  outcome-rejected flag-decided ;
T{ notes-off env2 ref no-lctx d0 a0 expr-mk-app ' undecided-job asked-def-eq answered
   s" ended without one: rejected" eq-gives-none? -> true }T
\ One that ran out of more than late-fuel steps over an assumed import: the next ones have that many.
: spent-job ( body -- outcome ) drop outcome-exhausted ;
: spent-late? ( n -- flag )   \ n imports assumed
  env ks-enter drop ks ks-assumed ! ks-leave
  env ref no-lctx a0 ['] spent-job asked-check answered dec  ks ks-late @  0 ks ks-assumed !  false ks ks-late ! ;
T{ 0 spent-late? 1 spent-late? notes-off -> false true }T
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
\ Nothing that was read is held after the read, a refused one's neither.
: read-kept ( -- n ) rb rb-memo duo-count ;
: kept-by-proj ( -- ) reads-proj read-kept got-code ! ;
: kept-by-leaf ( -- ) reads-leaf read-kept got-code ! ;
T{ a0 question-cinfo ' kept-by-proj step-asked got-code @
   a0 question-cinfo ' kept-by-leaf step-asked got-code @ -> 0 0 }T
\ A result that cannot be read back as a Lean expression.
: leaf-job ( body -- outcome ) drop S-proj lf-proj-leaf answer-read ;
T{ notes-off env ref no-lctx a0 ' leaf-job asked-check answered
   s" ended without one: unsupported" not-answered? -> true }T
\ The list of the constants looked up not whole: no answer, since it may lack an mdata.
: lossy-job ( body -- outcome ) true lf-env-cand lf-cand-lost ! check-job ;
T{ notes-off env ref no-lctx a0 ' lossy-job asked-check answered s" ended without one: full" not-answered?
   -> true }T
\ (Of a refusal: Lean's exception all the same, told when it has a type that ours made.)
: plain-let ( -- e ) A a0 A 0 bv lam x-let prop app ;
: lossy-refused ( e -- tag lost? )
  >r notes-off env ref no-lctx r> ['] lossy-job asked-check ['] answered blind 0 ctor-get obj-tag lost? ;
T{ notes-off plain-let query 0 ctor-get obj-tag lost?  plain-let lossy-refused -> 9 false 9 true }T
T{ env ref s" p4" p-thm add obj-tag ran# @ -> 1 1 }T
\ (A context in which a check threw is spent: one of its own.)
context-new throw value spent-one   spent-one context-use
T{ prop axm-info ' unreadable-now step-asked ks-broken? ks ks-question @ -> true 0 }T
T{ notes-off a0 query s" did not open" not-answered? -> true }T
ks-close  context-main context-use  T{ spent-one context-free -> 0 }T
context-new throw to spent-one  spent-one context-use  env file!
: throwing-job ( body -- outcome ) unreadable throw ;
T{ env ref no-lctx a0 ' throwing-job asked-check answered s" the kernel session has stopped"
   not-answered? ks-broken? -> true true }T
\ (A declaration after it is not checked: neither accepted nor called wrong.)
T{ env ref s" p8" p-thm add dup obj-tag swap s" the kernel session" says?
   refusals 1- refusal@ dup refusal-lean? swap refusal-code @ exit-rejected = -> 0 true false false }T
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

\ ---- A question changes nothing for a later declaration (ADR 0012 Amendment 4). The file
\ imports Cl := A and cl : Cl := a; its code makes an Environment of the same objects, but
\ with Cl := P a.
ks-close
s" cl" s" Cl" cst a0 thm info-of constant cl-info
: with-Cl ( e -- env ) >r s" Cl" prop r> 1 def info-of env ref list-cons  cl-info ref swap list-cons ;
A with-Cl constant honest   P0 a0 app with-Cl constant forged-env
: by-cl ( -- decl ) s" q1" s" Cl" cst s" cl" cst thm ;
: added? ( decl -- tag ) honest ref swap add obj-tag ;
: asks-forged ( c-addr u -- r ) cst forged-env ref no-lctx rot kernel-check ;
: made-elsewhere? ( r -- flag ) s" does not have it from the file's imports" not-answered? ;
honest file!  notes-off
T{ s" cl" asks-forged made-elsewhere? s" cl" nm ks-library-of by-cl added? -> true 0 1 }T
T{ s" Cl" nm ks-library-of cinfo-val 1 val-value A expr=? -> true }T
T{ s" Cl" asks-forged made-elsewhere? by-cl added? -> true 1 }T
T{ :noname s" Cl" asks-forged dec ; leaked-by -> 0 }T
ks-close
T{ s" cl" asks-forged dec :noname s" cl" asks-forged dec ; leaked-by notes-off -> 0 }T
\ Asked again: each constant found is held once, however often it is met and forgotten.
: held# ( -- n ) ks ks-held @ array-size ;
ks-close
T{ s" q0" A a0 thm added? s" cl" asks-forged dec held# s" cl" asks-forged dec held# - notes-off -> 1 0 }T
ks-close
\ A constant put there without the kernel, which the file declares later in another way.
: q2-put ( -- env ) s" q2" type0 prop 1 def info-of honest ref list-cons ;
T{ q2-put no-lctx s" q2" cst kernel-check made-elsewhere? s" q2" A a0 thm added? -> true 1 }T
\ Where the imports are assumed: the file sees Oq := Hq and not Hq := A, which another Environment
\ of its code has. The kernel then finds Hq, and Lean's does not: no answer, before a declaration
\ over that Environment and after it.
s" Oq" prop s" Hq" cst 1 def info-of env ref list-cons constant lacks-Hq
s" Hq" prop A 1 def info-of lacks-Hq ref list-cons constant has-Hq
: Oq-asked ( e -- r ) lacks-Hq ref no-lctx rot A kernel-is-def-eq ;
: Oq-is-A ( -- r ) s" Oq" cst Oq-asked ;
: over-Hq ( env -- tag ) ref s" q9" s" Oq" cst a0 thm add obj-tag ;
ks-close  lacks-Hq file!  true ks-assumes!  notes-off
T{ Oq-is-A exc#  has-Hq over-Hq  Oq-is-A s" 'Hq' of another environment" eq-gives-none? -> 0 1 true }T
T{ A Oq-asked type-of unbox notes-now  lacks-Hq over-Hq  A Oq-asked type-of unbox -> 1 0 0 1 }T
\ A question about a missing name leaves a later declaration its own check of the names.
T{ s" gone" cst query exc#  lf-diag-clear  env ref s" q8" prop s" gone" cst 1 def add exc#  ks-code
   -> 0 0 0 }T
ks-close  false ks-assumes!  honest file!  notes-off
\ Without a file's import nothing is known to be the file's: only a term that needs no
\ constant is asked.
0 file!
T{ s" cl" asks-forged made-elsewhere? prop query type0 answers? notes-now -> true true 0 }T
\ But the exception of a declaration refused there is found, as the add has met its constants.
T{ notes-off  s" q5" P0 a0 app s" cl" cst thm honest ref swap add dup 2 exact-throw?
   swap 2 thrown-term s" Cl" cst expr=? -> true true }T
\ A walk too deep in a question, whose names a declaration then uses.
ks-close  honest file!
T{ honest ref no-lctx a0 200000 tower kernel-check obj-tag by-cl added? notes-off -> 0 1 }T
\ One in an import: the declaration that uses it is no more refused by the kernel than
\ without the question.
s" deep" A a0 200000 tower 1 def info-of env ref list-cons constant e-deep
: deep-add ( decl -- r ) e-deep ref swap add ;
: by-deep ( -- tag ) s" q3" A s" deep" cst thm deep-add exc# ;
ks-close  e-deep file!
T{ s" q4" A a0 thm deep-add obj-tag by-deep -> 1 15 }T
ks-close
T{ s" q4" A a0 thm deep-add obj-tag  e-deep ref no-lctx s" deep" cst kernel-check s" recursed too deep" not-answered?
   by-deep -> 1 true 15 }T
\ The same after a question about an import that the kernel rejects (review M6).
s" bad" prop s" a" cst thm decl-val 2 cinfo-new e-deep ref list-cons constant e-both
: asks-both ( c-addr u -- r ) cst e-both ref no-lctx rot kernel-check ;
: both-add ( decl -- r ) e-both ref swap add ;
ks-close  e-both file!
T{ s" q4" A a0 thm both-add obj-tag  s" bad" asks-both s" the imported 'bad'" not-answered?
   s" deep" asks-both s" recursed too deep" not-answered?
   s" q3" A s" deep" cst thm both-add exc# -> 1 true true 15 }T
ks-close  env2 file!

\ ---- Nothing is kept of a question, answered or not: every object is given back.
env2 file!  env ref s" p7" p-thm add dec
T{ notes-off a0 query A answers? i0 whnf A 0 bv lam answers? d0 a0 same notes-now -> true true 1 0 }T
T{ :noname a0 query dec ; leaked-by -> 0 }T
T{ :noname P0 query dec ; leaked-by -> 0 }T
T{ :noname P0 a0 marked app query dec ; leaked-by -> 0 }T
\ The terms noted under an mdata, where the answer's type is no guess, of whnf and of a refusal.
T{ :noname P0 a0 marked app ['] query blind dec ; leaked-by -> 0 }T
T{ :noname P0 a0 marked app whnf dec ; leaked-by -> 0 }T
T{ :noname made-marked prop app ['] query blind dec ; leaked-by notes-off -> 0 }T
T{ :noname made-marked prop app query dec ; leaked-by notes-off -> 0 }T
T{ :noname lctx z query-in dec ; leaked-by -> 0 }T
T{ :noname lctx P0 h app a0 lam z app query-in dec ; leaked-by -> 0 }T
T{ :noname a0 a0 app query dec ; leaked-by -> 0 }T
T{ :noname bad s" ?" mv app query dec ; leaked-by -> 0 }T
T{ :noname bad s" nobody" fv app query dec ; leaked-by -> 0 }T
T{ :noname s" x" P0 s" nobody" fv app loc 0 box list-cons s" x" fv query-in dec ; leaked-by -> 0 }T
T{ :noname s" gone" cst query dec ; leaked-by -> 0 }T
T{ :noname s" u" param s" v" param level-mk-max sort query dec ; leaked-by -> 0 }T
T{ :noname s" ?" mv query dec ; leaked-by -> 0 }T
T{ :noname lctx s" m" fv query-in dec ; leaked-by -> 0 }T
e-bad file!
T{ notes-off e-bad ref no-lctx s" bad" cst kernel-check s" the imported 'bad'" not-answered? -> true }T
T{ :noname e-bad ref no-lctx s" bad" cst kernel-check dec ; leaked-by -> 0 }T
env2 file!
\ (A local whose type names a constant without a verdict: m9, refused above.)
: over-m9 ( -- r ) 0 box s" h" s" m9" cst loc swap list-cons h query-in ;
T{ notes-off over-m9 s" the type of a local variable" not-answered? :noname over-m9 dec ; leaked-by -> true 0 }T
T{ :noname i0 whnf dec ; leaked-by :noname lctx y whnf-in dec ; leaked-by -> 0 0 }T
T{ :noname no-lctx d0 a0 eq-in dec ; leaked-by :noname no-lctx a0 A eq-in dec ; leaked-by -> 0 0 }T
T{ :noname s" gone" cst whnf dec ; leaked-by -> 0 }T
T{ :noname env ks-enter drop a0 query dec ks-leave ; leaked-by -> 0 }T
\ (The count sees a small object lost.)
T{ :noname 0 box 0 box 0 ctor-2 drop ; leaked-by -> 1 }T
\ A constant that is not of the file's imports stays seen when one that is comes after it.
T{ env file!  s" P" cst env imports-alone?  s" m1" cst s" P" cst app env imports-alone? -> true false }T
previous
cr .( src/bridge/ask.fs: all tests passed) cr
bye
