\ Unit tests of the kernel bridge's add path (docs/development/BRIDGE.md,
\ "Adding declarations"): src/bridge/decl.fs's fields, kexc.fs's objects
\ and texts, export.fs's records (each kind, line for line, and read back
\ from the importer stage), session.fs's run, verdict, visible set and
\ insert, add-decl.fs's checks in Lean's order with Lean's exceptions, its
\ refusals (unsafe, partial, mutual, quotient, inductive, without
\ checking), and kernel-debug.fs's. Lean's Kernel.Environment is replaced
\ by a double, a Lean List of ConstantInfos newest first, bound to the
\ imports by their Lean names (the real one is tests/kernel-calls').
include ../support/heap-watch.fs
include support.fs

\ ---- The Environment double: find? scans the List, add conses.
: cinfo-nm ( cinfo -- n ) 0 ctor-get 0 ctor-get 0 ctor-get ;
: scan-env ( env n -- cinfo | 0 )
  swap begin dup scalar? 0= while 2dup hd cinfo-nm name-eq if nip hd exit then tl repeat
  2drop 0 ;
: find-double ( env n -- opt )
  2dup scan-env dup if dup inc option-some else drop 0 box then >r dec dec r> ;
get-current lean-code set-current
: Lean.Kernel.Environment.find? ( env n -- opt ) find-double ;
: _private.Lean.Environment.0.Lean.Kernel.Environment.add ( env c -- env' ) swap list-cons ;
: Lean.Environment.toKernelEnv ( env -- kenv ) ;
\ (A token here is a boxed Bool; the IO world is the compiled word's last argument.)
: IO.CancelToken.isSet ( tk w -- u8 ) drop unbox ;
: _private.Lean.Environment.0.Lean.Environment.updateBaseAfterKernelAdd ( env k d -- env' )
  dec swap dec ;
set-current
bridge-bind

\ ---- Objects: names, values, declarations.
: prop ( -- e ) zero sort ;
: type0 ( -- e ) zero succ sort ;
: none ( -- list ) 0 box ;
: one ( c-addr u -- list ) nm 0 box list-cons ;
: cval ( name params type -- cval ) 0 3 0 alloc-ctor 2 field! 1 field! 0 field! ;
: flag-at ( o offset u -- o ) >r over swap r> ctor-set-uint8 ;
: axiom-val ( cval unsafe -- val ) >r 0 1 1 alloc-ctor 0 field! 1 cells r> flag-at ;
: regular ( h -- hints ) >r 2 0 4 alloc-ctor dup 0 r> ctor-set-uint32 ;
: defn-val ( cval value hints all safety -- val )
  >r 0 4 1 alloc-ctor 3 field! 2 field! 1 field! 0 field! 4 cells r> flag-at ;
: thm-val ( cval value all -- val ) 0 3 0 alloc-ctor 2 field! 1 field! 0 field! ;
: opaque-val ( cval value all unsafe -- val )
  >r 0 3 1 alloc-ctor 2 field! 1 field! 0 field! 3 cells r> flag-at ;
: decl ( val kind -- decl ) ctor-1 ;
s" A" nm constant nA
: A ( -- e ) nA dup inc 0 box expr-mk-const ;
\ The "all" list of a declaration: its own name, shared.
: own ( n -- n all ) dup dup inc 0 box list-cons ;
\ axiom A : Prop; theorem t : A -> A := fun x => x; def d : Prop := A (height 1);
\ opaque o : Prop := A.
: ax ( c-addr u type unsafe -- decl ) {: a u t f :} a u nm none t cval f axiom-val 0 decl ;
: ax-A ( -- decl ) s" A" prop 0 ax ;
: thm ( c-addr u type value -- decl ) {: a u t v :}
  a u nm own {: n all :} n none t cval v all thm-val 2 decl ;
: thm-t ( -- decl ) s" t" A A all A 0 bv lam thm ;
: def ( c-addr u type value safety -- decl ) {: a u t v sf :}
  a u nm own {: n all :} n none t cval v 1 regular all sf defn-val 1 decl ;
: def-d ( -- decl ) s" d" prop A 1 def ;
: opq ( c-addr u type value unsafe -- decl ) {: a u t v f :}
  a u nm own {: n all :} n none t cval v all f opaque-val 3 decl ;
: opq-o ( -- decl ) s" o" prop A 0 opq ;

\ ---- decl.fs: the fields, by kind.
T{ ax-A dup decl-kind swap decl-val dup val-name s" A" nm name-eq swap 0 val-safety
   -> 0 1 1 }T
T{ s" A" nm none prop cval 1 axiom-val 0 val-safety -> 0 }T
T{ thm-t decl-val dup 2 val-value expr-kind swap 2 val-all hd s" t" nm name-eq
   -> k-lam 1 }T
T{ def-d decl-val dup 1 val-hints rot 1 val-safety -> 2 1 1 }T
T{ s" d" prop A 2 def decl-val 1 val-safety  s" d" prop A 0 def decl-val 1 val-safety -> 2 0 }T
T{ opq-o decl-val dup 3 val-safety swap 3 val-hints -> 1 0 0 }T
T{ s" o" prop A 1 opq decl-val 3 val-safety -> 0 }T
T{ ax-A decl-val 0 val-value ax-A decl-val 0 val-all -> 0 0 }T
\ Hints opaque (box 0) and abbrev (box 1); every kind's simple-kind?.
T{ s" d" nm none prop cval A 0 box none 1 defn-val 1 val-hints -> 0 0 }T
T{ s" d" nm none prop cval A 1 box none 1 defn-val 1 val-hints -> 1 0 }T
T{ 0 simple-kind? 3 simple-kind? 4 simple-kind? 5 simple-kind? -1 simple-kind? -> true true false false false }T
T{ 4 box decl-kind -> kind-quot }T
\ cinfo-new: the Val itself inside, of the declaration's tag.
T{ thm-t decl-val dup 2 cinfo-new dup obj-tag swap 0 ctor-get rot = -> 2 true }T

\ ---- kexc.fs: the objects and texts.
: exc-text ( exc -- c-addr u ) 0 ctor-get string-text ;
T{ 7 box except-ok obj-tag 7 box except-error obj-tag -> 1 0 }T
T{ 0 box s" n" nm kexc-unknown obj-tag 0 box s" n" nm kexc-declared obj-tag -> 0 1 }T
T{ 0 box 0 box 0 box kexc-mismatch obj-tag 0 box 0 box 0 box kexc-mvars obj-tag -> 2 3 }T
T{ 0 box 0 box 0 box kexc-fvars obj-tag 0 box s" n" nm prop kexc-not-prop dup obj-tag
   swap 2 ctor-get expr-kind -> 4 11 k-sort }T
T{ kexc-timeout kexc-memory kexc-deep kexc-interrupted -> 13 box 14 box 15 box 16 box }T
T{ s" x" kexc-text dup obj-tag swap exc-text s" x" compare -> 12 0 }T
T{ s" '" msg-new s" a" nm s" b" nm. 3 nm# msg-name+ s" '" msg+ string-text s" 'a.b.3'" compare
   -> 0 }T
T{ s" " msg-new 0 box msg-name+ string-text s" [anonymous]" compare -> 0 }T
T{ s" #" msg-new 12 msg-u+ string-text s" #12" compare -> 0 }T

\ ---- export.fs: the records, line for line.
create lines 16384 allot  variable lines#  variable lines-n
: keep ( c-addr u -- outcome )
  dup 1+ lines# @ + 16384 > if 2drop outcome-full exit then
  tuck lines lines# @ + swap move lines# +! 10 lines lines# @ + c! 1 lines# +!
  1 lines-n +! outcome-ok ;
: written ( array decl -- outcome ) 0 lines# ! 0 lines-n ! ['] keep bx-export ;
: holds? ( c-addr u -- flag ) lines lines# @ 2swap search nip nip ;
T{ mk-empty-array ax-A written lines-n @ bx-records -> outcome-ok 4 1 }T
T{ s\" {\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}" holds? -> true }T
T{ s\" {\"ie\":0,\"sort\":0}" holds? -> true }T
T{ s\" {\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}" holds?
   -> true }T
T{ mk-empty-array thm-t written -> outcome-ok }T
T{ s\" {\"const\":{\"name\":3,\"us\":[]},\"ie\":0}" holds? s\" {\"const\":{\"name\":3,\"us\":[]},\"ie\":1}" holds?
   -> true true }T
T{ s\" {\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":2,\"type\":0},\"ie\":2}"
   holds? -> true }T
T{ s\" {\"bvar\":0,\"ie\":4}" holds? s\" {\"ie\":5,\"lam\":{\"binderInfo\":\"default\",\"body\":4,\"name\":4,\"type\":3}}" holds?
   -> true true }T
T{ s\" {\"thm\":{\"all\":[1],\"levelParams\":[],\"name\":1,\"type\":2,\"value\":5}}" holds?
   -> true }T
T{ mk-empty-array def-d written -> outcome-ok }T
T{ s\" {\"def\":{\"all\":[1],\"hints\":{\"regular\":1},\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":1}}"
   holds? -> true }T
T{ mk-empty-array opq-o written -> outcome-ok }T
T{ s\" {\"opaque\":{\"all\":[1],\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0,\"value\":1}}"
   holds? -> true }T
\ ConstantInfos first, in order, then the declaration; each object once.
T{ ax-A decl-val 0 cinfo-new 1 exprs thm-t written bx-records -> outcome-ok 2 }T
T{ s\" {\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}" holds? s\" {\"in\":2,\"str\":{\"pre\":0,\"str\":\"t\"}}" holds?
   -> true true }T
T{ s\" {\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}" holds? -> true }T
\ A theorem's ConstantInfo written as a theorem; an unsafe axiom's flag.
T{ thm-t decl-val 2 cinfo-new 1 exprs ax-A written s\" {\"thm\":{\"all\":[" holds? -> outcome-ok true }T
T{ mk-empty-array s" U" prop 1 ax written s\" \"isUnsafe\":true" holds? -> outcome-ok true }T
\ Levels, a universe parameter with a number in its name: k.{u.3} : Sort (imax u.3 (max u.3 1)).
: poly ( -- decl ) s" u" nm 3 nm# {: p :} p dup inc 'param execute {: l :}
  s" k" nm p dup inc 0 box list-cons l dup inc zero succ level-mk-max l swap level-mk-imax
  sort cval 0 axiom-val 0 decl ;
T{ mk-empty-array poly written -> outcome-ok }T
T{ s\" {\"in\":2,\"str\":{\"pre\":0,\"str\":\"u\"}}" holds? s\" {\"in\":3,\"num\":{\"i\":3,\"pre\":2}}" holds?
   -> true true }T
T{ s\" {\"il\":1,\"param\":3}" holds? s\" {\"il\":2,\"succ\":0}" holds? -> true true }T
T{ s\" {\"il\":3,\"max\":[1,2]}" holds? s\" {\"il\":4,\"imax\":[1,3]}" holds? -> true true }T
T{ s\" {\"ie\":0,\"sort\":4}" holds? s\" \"levelParams\":[3]" holds? -> true true }T
\ A literal, a projection, a let (nondep false) under mdata (written as
\ the expression it holds): def n : Prop := mdata (let x : Prop := A; P.0 7).
: lits ( -- decl ) s" n" nm own {: n all :}
  n none prop cval
  s" x" nm prop A s" P" nm 0 box 7 nat-lit expr-mk-proj 0 expr-mk-let 0 box swap expr-mk-mdata
  0 box all 1 defn-val 1 decl ;
T{ mk-empty-array lits written -> outcome-ok }T
\ (Each Prop is its own object, so its own record: the stage shares them.)
T{ s\" {\"ie\":1,\"sort\":0}" holds? s\" {\"ie\":3,\"natVal\":\"7\"}" holds? -> true true }T
T{ s\" {\"ie\":4,\"proj\":{\"idx\":0,\"struct\":3,\"typeName\":4}}" holds? -> true }T
T{ s\" {\"ie\":5,\"letE\":{\"body\":4,\"name\":2,\"nondep\":false,\"type\":1,\"value\":2}}" holds?
   -> true }T
T{ s\" {\"def\":{\"all\":[1],\"hints\":\"opaque\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":5}}"
   holds? -> true }T
T{ s\" mdata" holds? lines-n @ -> false 12 }T
: str-def ( -- decl ) s" s" nm own {: n all :}
  n none prop cval s\" a\"b" str-lit 1 box all 1 defn-val 1 decl ;
T{ mk-empty-array str-def written s\" {\"ie\":1,\"strVal\":\"a\\\"b\"}" holds? -> outcome-ok true }T
T{ s\" \"hints\":\"abbrev\"" holds? -> true }T
\ Refused, never written as another record: a free variable, a metavariable,
\ a level metavariable, a quotient or inductive declaration, a ConstantInfo
\ of another kind; the sink's refusal.
: with ( type -- decl ) >r s" w" nm none r> cval 0 axiom-val 0 decl ;
T{ mk-empty-array s" f" fv with written lines-n @ -> outcome-unsupported 2 }T
T{ mk-empty-array s" m" mv with written -> outcome-unsupported }T
T{ mk-empty-array s" l" lmvar sort with written -> outcome-unsupported }T
T{ mk-empty-array 4 box written lines-n @ -> outcome-unsupported 1 }T
T{ mk-empty-array 6 3 1 alloc-ctor written -> outcome-unsupported }T
T{ ax-A decl-val 5 ctor-1 1 exprs ax-A written -> outcome-unsupported }T
: refusing ( c-addr u -- outcome ) 2drop outcome-invalid ;
T{ mk-empty-array ax-A ' refusing bx-export -> outcome-invalid }T
\ A mutual mutual-of: each definition's line.
: mutual ( -- decl )
  s" d" prop A 0 def decl-val dup inc s" e" prop A 0 def decl-val 0 box list-cons list-cons
  5 ctor-1 ;
T{ mk-empty-array mutual written bx-records -> outcome-ok 2 }T
T{ s\" \"safety\":\"unsafe\"" holds? -> true }T
\ An application and a constant's universe levels: def c : Prop := P.{1} A.
: app-def ( -- decl ) s" c" prop s" P" zero succ cst-u A app 1 def ;
T{ mk-empty-array app-def written -> outcome-ok }T
T{ s\" {\"const\":{\"name\":2,\"us\":[1]},\"ie\":1}" holds? s\" {\"il\":1,\"succ\":0}" holds?
   -> true true }T
T{ s\" {\"app\":{\"arg\":2,\"fn\":1},\"ie\":3}" holds? -> true }T
\ Every field the writer gives, each with a value a wrong field would change (the
\ trust boundary: tr-4a.toml's tr4a-writer-* faults). A big Nat literal (2^70) and a
\ string with a quote, a newline, a backslash, a NUL and UTF-8 text:
\ def b : Prop := (fun x y => x) 2^70 "a\"b\nc\\d\0e \u00e9", its bvar 1.
: big ( -- nat ) 1 35 lshift cell-to-nat dup nat-mul ;
: big-lit ( nat -- e ) >r 0 1 0 alloc-ctor dup 0 r> ctor-set 'lit execute ;
: odd-text ( -- c-addr u ) s\" a\"b\nc\\d\x00e \xc3\xa9" ;
: lits2 ( -- decl ) s" b" prop  prop prop 1 bv lam lam big big-lit app odd-text str-lit app 1 def ;
T{ mk-empty-array lits2 written s\" {\"ie\":6,\"natVal\":\"1180591620717411303424\"}" holds?
   -> outcome-ok true }T
T{ s\" {\"ie\":8,\"strVal\":\"a\\\"b\\nc\\\\d\\u0000e \xc3\xa9\"}" holds? s\" {\"bvar\":1,\"ie\":3}" holds?
   -> true true }T
\ Two universe parameters, a constant at two levels, a succ of a succ, binder infos,
\ a let whose nondep flag is set (written false, as lean4export's removeMData writes
\ it), a projection's index 1:
\ def k.{u v} : Sort 2 := let y : Sort 1 := Q.{0, 1}; fun {{x : y}} => (x).1.
: two-params ( -- list ) s" u" nm s" v" nm 0 box list-cons list-cons ;
: two-levels ( -- list ) zero zero succ 0 box list-cons list-cons ;
: inst-lam ( t b -- e ) >r >r s" x" nm r> r> 3 expr-mk-lambda ;
: fields ( -- decl ) s" k" nm own {: n all :}
  n two-params zero succ succ sort cval
  s" y" nm zero succ sort s" Q" nm two-levels expr-mk-const
  0 bv s" S" nm 1 box 0 bv expr-mk-proj inst-lam 1 expr-mk-let
  1 regular all 1 defn-val 1 decl ;
T{ mk-empty-array fields written s\" \"levelParams\":[2,3],\"name\":1," holds? -> outcome-ok true }T
T{ s\" {\"const\":{\"name\":5,\"us\":[0,4]},\"ie\":2}" holds? s\" {\"il\":2,\"succ\":1}" holds?
   -> true true }T
T{ s\" {\"ie\":5,\"proj\":{\"idx\":1,\"struct\":4,\"typeName\":7}}" holds? -> true }T
T{ s\" {\"ie\":6,\"lam\":{\"binderInfo\":\"instImplicit\",\"body\":5,\"name\":6,\"type\":3}}" holds?
   -> true }T
T{ s\" {\"ie\":7,\"letE\":{\"body\":6,\"name\":4,\"nondep\":false,\"type\":1,\"value\":2}}" holds?
   -> true }T
\ Names that print alike: a.b (two parts) and «a.b» (one); X.1 and X.«1».
: alike ( -- decl ) s" w" prop
  s" a" nm s" b" nm. 0 box expr-mk-const s" a.b" nm 0 box expr-mk-const app
  s" X" nm 1 nm# 0 box expr-mk-const app s" X" nm s" 1" nm. 0 box expr-mk-const app 1 def ;
T{ mk-empty-array alike written s\" {\"in\":3,\"str\":{\"pre\":2,\"str\":\"b\"}}" holds?
   -> outcome-ok true }T
T{ s\" {\"in\":4,\"str\":{\"pre\":0,\"str\":\"a.b\"}}" holds? s\" {\"in\":6,\"num\":{\"i\":1,\"pre\":5}}" holds?
   s\" {\"in\":8,\"str\":{\"pre\":7,\"str\":\"1\"}}" holds? -> true true true }T

\ ---- add-decl.fs over the double: accepted, in Lean's order of refusals.
variable e0  0 box e0 !
: add ( kenv decl -- r ) >r 0 0 r> 0 box add-decl ;
: took ( r -- kenv ) dup obj-tag 1 <> abort" the add was refused" 0 ctor-get ;
: exc# ( r -- tag ) dup obj-tag 0= if 0 ctor-get obj-tag else drop -1 then ;
: says? ( r c-addr u -- flag ) rot 0 ctor-get 0 ctor-get string-text 2swap search nip nip ;
: ref ( x -- x ) dup inc ;
e0 @ ax-A add took constant env1
T{ env1 list-length env1 hd ks-inserted? env1 env1 hd ks-finds? -> 1 true true }T
thm-t constant d-t
env1 ref d-t add constant r2
T{ r2 obj-tag -> 1 }T  r2 took constant env2
\ The ConstantInfo inserted holds the Val checked, of the declaration's kind.
T{ env2 hd dup obj-tag swap 0 ctor-get d-t decl-val = -> 2 true }T
T{ env2 ks-visible array-size env1 ks-visible array-size e0 @ ks-visible array-size -> 2 1 0 }T
T{ env2 ref d-t add exc# -> 1 }T                       \ alreadyDeclared
T{ env2 ref def-d add obj-tag env2 ref opq-o add obj-tag -> 1 1 }T
\ Unknown constant, in the type or the value.
: cB ( -- e ) s" B" cst ;
T{ env1 ref s" u" cB A thm add exc# env1 ref s" u" A cB thm add exc# -> 0 0 }T
T{ e0 @ thm-t add dup exc# swap 0 ctor-get 1 ctor-get s" A" nm name-eq -> 0 1 }T
\ A constant the session did not insert (Lean's map has it): not checked here.
s" B" prop 0 ax decl-val 0 cinfo-new env1 list-cons constant k-foreign
T{ k-foreign ref s" u" cB cB all cB 0 bv lam thm add s" was not checked" says? -> true }T
\ A name later replaced in Lean's map by another object: not visible, not checked.
s" A" prop 0 ax decl-val 0 cinfo-new env1 list-cons constant k-replaced
T{ k-replaced ks-visible array-size -> 0 }T
T{ k-replaced ref s" v" A A thm add s" was not checked" says? -> true }T
\ A visible constant whose re-check fails (t, whose type names A, which an object the
\ session did not insert replaced): the refusal names t, then the declaration.
s" A" prop 0 ax decl-val 0 cinfo-new env2 ref list-cons constant k-dep
T{ k-dep ref s" q" type0 prop 1 def add dup
   s" LeanForth: the kernel's re-check of the visible constant 't' failed: " says?
   swap s" ; 'q' is not added" says? -> true true }T
\ A checked object moved under a name another checked object held (Lean code inserts a
\ side add's foo : B where foo : A was added): the kernel refuses bar's re-check in its
\ own slot, which the refusal names.
env1 ref s" B" prop 0 ax add took constant e-ab
e-ab ref s" foo" s" B" cst 0 ax add took constant e-side
e-ab ref s" foo" A 0 ax add took ref s" bar" A s" foo" cst thm add took constant e-bar
e-side hd ref e-bar ref list-cons constant e-moved
T{ e-moved ref s" q" type0 prop 1 def add dup
   s" LeanForth: the kernel's re-check of the visible constant 'bar' failed: " says?
   swap s" ; 'q' is not added" says? -> true true }T
\ Backtracked: env1 does not have t, which env2 added.
T{ env1 ref s" w" s" t" cst prop thm add exc# -> 0 }T
\ Universe levels: A.{0} for a constant of none; an undeclared parameter; one twice.
T{ env1 ref s" x" s" A" zero cst-u A thm add
   s" incorrect number of universe levels parameters for 'A', #0 expected, #1 provided" says?
   -> true }T
T{ env1 ref s" y" s" u" param sort A thm add
   s" invalid reference to undefined universe level parameter 'u'" says? -> true }T
: twice ( -- decl ) s" z" nm s" u" one s" u" nm swap list-cons prop cval 0 axiom-val 0 decl ;
T{ e0 @ twice add
   s" failed to add declaration to environment, duplicate universe level parameter: 'u'" says?
   -> true }T
\ Metavariables, then free variables, in the type before the value.
T{ env1 ref s" m" s" ?m" mv A thm add exc# env1 ref s" f" A s" x" fv thm add exc# -> 3 4 }T
T{ env1 ref s" g" s" x" fv s" ?m" mv thm add exc# -> 4 }T
\ The kernel's refusals: a theorem of a type, not a proposition; a value of the wrong type.
T{ env1 ref s" p" prop A thm add dup exc# swap 0 ctor-get 2 ctor-get expr-kind -> 11 k-sort }T
T{ env1 ref s" q" A A thm add s" in declaration 'q'" says? -> true }T
T{ env1 ref s" r" A A all A thm add s" type mismatch in declaration 'r'" says? -> true }T
\ Mutual blocks (Lean's own messages), quotients and inductive types.
: mutual-of ( list -- decl ) 5 ctor-1 ;
: dv ( c-addr u safety -- val ) >r prop A r> def decl-val dup inc ;
T{ e0 @ 0 box mutual-of add s" invalid empty mutual definition" says? -> true }T
T{ env1 ref s" a1" 1 dv s" a2" 1 dv 0 box list-cons list-cons mutual-of add
   s" invalid mutual definition, declaration is not tagged as unsafe/partial" says? -> true }T
T{ env1 ref s" a1" 0 dv s" a2" 2 dv 0 box list-cons list-cons mutual-of add
   s" invalid mutual definition, declarations must have the same safety annotation" says?
   -> true }T
\ Lean's relaxed mode (ADR 0023): what passes is in Lean's map, as Lean's
\ own add puts it there, and is relaxed, never accepted; a later add checks
\ it again with its mark. The verdicts beside pinned Lean's are
\ tests/kernel-calls's.
: in? ( kenv c-addr u -- flag ) nm environment-find option-held 0<> ;
: relaxed ( except -- kenv ) ks-relaxed? 0= abort" not relaxed" took ;
: self ( c-addr u safety -- decl ) >r 2dup cst A swap r> def ;
T{ e0 @ s" U" prop 1 ax add relaxed s" U" in? -> true }T
T{ env1 ref s" uo" prop A 1 opq add relaxed s" uo" in? -> true }T
T{ env1 ref s" pd" prop A 2 def add relaxed s" pd" in? -> true }T
T{ env1 ref s" sd" prop A 1 def add drop ks-relaxed? -> false }T
env1 ref s" uf" 0 self add relaxed constant env-uf
T{ env-uf ref s" uf" in? -> true }T
\ A lone partial definition and an unsafe opaque do not know their own name.
T{ env1 ref s" pf" 2 self add exc# ks-relaxed? -> 0 false }T
T{ env1 ref s" of" A s" of" cst 1 opq add exc# -> 0 }T
\ The own name in the value, given universe levels it does not have.
: at-level ( c-addr u -- e ) nm zero 0 box list-cons expr-mk-const ;
T{ env1 ref s" cu" A s" cu" at-level 0 def add
   s" incorrect number of universe levels parameters for 'cu', #0 expected, #1 provided" says?
   -> true }T
\ Safe declarations name neither class; unsafe ones do.
T{ env-uf ref s" bad" A s" uf" cst thm add
   s" invalid declaration, it uses unsafe declaration 'uf'" says? -> true }T
T{ env-uf ref s" ug" A s" uf" cst 0 def add relaxed s" ug" in? -> true }T
T{ env-uf ref s" up" A s" uf" cst 2 def add
   s" invalid declaration, it uses unsafe declaration 'uf'" says? -> true }T
T{ env-uf ref s" ok" prop A 1 def add obj-tag ks-relaxed? -> 1 false }T
\ Mutual definitions p := q, q := p : A, of a safety each.
: member ( name u value vu safety -- val ) {: n# nu v# vu f :}
  n# nu A v# vu cst f def decl-val dup inc ;
: two-of ( val val' -- decl ) 0 box list-cons list-cons mutual-of ;
: p-q ( safety -- decl ) {: f :} s" p" s" q" f member s" q" s" p" f member two-of ;
env1 ref 2 p-q add relaxed constant env-pq
\ Members of the same universe parameters, and of others: their names, order and number.
: with-params ( n name-params -- val )   \ a partial definition of value A
  {: c# cu ps :} c# cu nm own {: n all :}
  n ps prop cval A 1 regular all 2 defn-val ;
: pair-of ( params params' -- decl )
  >r >r s" p" r> with-params s" q" r> with-params two-of ;
: uv ( -- list ) s" u" nm s" v" one list-cons ;
: vu ( -- list ) s" v" nm s" u" one list-cons ;
: other-params? ( r -- flag )
  s" declarations must have the same universe level parameters" says? ;
T{ env1 ref uv uv pair-of add relaxed s" q" in? -> true }T
T{ env1 ref s" u" one s" v" one pair-of add other-params? -> true }T
T{ env1 ref uv vu pair-of add other-params? env1 ref uv s" u" one pair-of add other-params?
   -> true true }T
T{ env-pq ref s" p" in? env-pq ref s" q" in? -> true true }T
T{ env1 ref 0 p-q add relaxed s" q" in? -> true }T
T{ env-pq ref s" bad" A s" q" cst thm add
   s" invalid declaration, safe declaration must not contain partial declaration 'q'" says?
   -> true }T
T{ env-pq ref s" r" s" q" 2 member 0 box list-cons mutual-of add relaxed s" r" in? -> true }T
T{ env-pq ref s" ok" prop A 1 def add obj-tag -> 1 }T
\ The rules of add_mutual, and a wrong value: nothing is added.
T{ env1 ref s" p" s" q" 2 member s" p" s" p" 2 member two-of add
   s" invalid mutual definition, duplicate declaration name 'p'" says? -> true }T
: poly ( -- val ) s" q" nm own {: n all :} n s" u" one A cval A 1 regular all 2 defn-val ;
T{ env1 ref s" p" s" q" 2 member poly two-of add
   s" invalid mutual definition, declarations must have the same universe level parameters"
   says? -> true }T
T{ env1 ref s" p" s" q" 2 member s" q" A prop 2 def decl-val dup inc two-of add
   s" type mismatch in declaration 'p'" says? ks-relaxed? -> true false }T
T{ env1 ref s" p" A s" z" cst 2 def decl-val dup inc s" q" s" p" 2 member two-of add exc# -> 0 }T
\ The run itself says rejected and relaxed, never ok; of a refused one, only rejected.
T{ mk-empty-array s" U" prop 1 ax 100000 ks-run ks-relaxed? -> outcome-rejected true }T
T{ mk-empty-array s" U" prop type0 0 def 100000 ks-run ks-relaxed? -> outcome-rejected false }T
\ A name of the group in a type is unknown.
T{ env1 ref s" p" s" q" 2 member s" q" s" p" cst A 2 def decl-val dup inc two-of add exc# -> 0 }T
T{ e0 @ 4 box add s" quotient and inductive" says? -> true }T
T{ e0 @ 6 3 1 alloc-ctor add s" quotient and inductive" says? -> true }T
\ Universe parameters declared and used: k.{u v} : Sort (imax (succ u) (max u v)), and
\ constants of it with levels: k.{0, u} and k.{0, w} for w undeclared.
: lv ( c-addr u -- l ) param ;
: uv ( -- list ) s" u" nm s" v" one list-cons ;
: k-ax ( -- decl )
  s" k" nm uv s" u" lv succ s" u" lv s" v" lv level-mk-max level-mk-imax sort cval
  0 axiom-val 0 decl ;
T{ e0 @ k-ax add obj-tag -> 1 }T
e0 @ k-ax add took constant env-k
: k-of ( l1 l2 -- e ) 0 box list-cons list-cons >r s" k" nm r> expr-mk-const ;
: k-thm ( c-addr u l -- decl ) {: a u l :}
  a u nm own {: n all :} n s" u" one prop cval zero l k-of all thm-val 2 decl ;
T{ env-k ref s" k1" s" u" lv k-thm add exc# -> 11 }T     \ past the audit: Prop is no proposition
T{ env-k ref s" k2" s" w" lv k-thm add
   s" invalid reference to undefined universe level parameter 'w'" says? -> true }T
\ Lean's loose bound variable; an index no record holds (the run ends without a verdict).
T{ env1 ref s" lb" A 3 bv thm add
   s" type checker does not support loose bound variables, replace them with free variables before invoking it"
   says? -> true }T
\ (A name part beyond a cell: hb.18446744073709551615.)
: huge-name ( -- decl ) s" hb" nm -1 cell-to-nat name-mk-num own {: n all :}
  n none A cval A all thm-val 2 decl ;
T{ env1 ref huge-name add s" ended without a verdict: unsupported" says? -> true }T
\ An expression deeper than the stacks: deepRecursion, the call's objects given back.
: deep ( n -- e ) A swap 0 ?do A swap app loop ;
T{ env1 ref s" dr" A 300000 deep thm add exc# -> 15 }T
\ Fuel out: deterministicTimeout; a cancel token set: interrupted.
: add-with ( kenv decl hb cancel -- r ) {: d hb c :} hb 0 d c add-decl ;
T{ env1 ref d-t 1 0 box add-with exc# -> 13 }T
T{ env1 ref d-t 0 1 box option-some add-with exc# env1 ref d-t 0 0 box option-some add-with
   obj-tag -> 16 1 }T
\ elab-add-decl on an Environment (the double's is the Kernel.Environment).
T{ env1 ref 0 0 d-t 0 box elab-add-decl took dup list-length swap hd 0 ctor-get d-t decl-val =
   -> 2 true }T
T{ env2 ref 0 0 d-t 0 box elab-add-decl exc# -> 1 }T
\ Never without the kernel's check; Kernel.isDefEq, whnf and check: not available.
T{ env1 ref d-t add-decl-without-checking s" without LeanForth's kernel check" says? -> true }T
T{ env1 ref d-t elab-add-decl-without-checking exc# -> 12 }T
T{ env1 ref 0 box A A kernel-is-def-eq s" Lean.Kernel.isDefEq is not available" says? -> true }T
T{ env1 ref 0 box A kernel-whnf exc# env1 ref 0 box A kernel-check exc# -> 12 12 }T

\ ---- The run's verdict, read: the slots counted, the declaration's own name, part by part.
s" m" lmvar constant m-level
lf-bridge-private order+
: staged ( array decl -- ) ks ks-decl ! ks ks-cinfos ! 100000 ck-start true ck-any-version!
  ['] ks-produce ck-produce drop ;
ax-A decl-val 0 cinfo-new 1 exprs thm-t staged
T{ lf-input-count counted? 1 ck-stage staged-name@ s" t" nm swap same-name? -> 2 true true }T
T{ s" A" nm 1 ck-stage staged-name@ same-name? s" t" nm 0 ck-stage staged-name@ same-name?
   -> false false }T
T{ s" t" nm 3 nm# 1 ck-stage staged-name@ same-name? 0 box 1 ck-stage staged-name@ same-name?
   -> false false }T
\ A Lean name longer than the tier's, the same last part: X.t is not t.
T{ s" X" nm s" t" mk-string name-mk-str 1 ck-stage staged-name@ same-name? -> false }T
ck-release
\ A mutual declaration's names, in order; another's are never taken for them.
ax-A decl-val 0 cinfo-new 1 exprs 2 p-q staged
T{ own# own-first own-names? -> 2 1 true }T
T{ s" q" s" p" 2 member s" p" s" q" 2 member two-of ks ks-decl ! own-names? own-verdict
   -> false outcome-invalid }T
T{ thm-t ks ks-decl ! own-names? own-verdict -> false outcome-invalid }T
ck-release
\ The same ConstantInfo twice: two declarations of one name, never accepted.
T{ ax-A decl-val 0 cinfo-new dup dup inc 2 exprs thm-t 100000 ks-run ok? ks-own? -> false false }T
\ A name with a number part: k.3, staged and compared.
: num-ax ( -- decl ) s" k" nm 3 nm# none prop cval 0 axiom-val 0 decl ;
mk-empty-array num-ax staged
T{ s" k" nm 3 nm# 0 ck-stage staged-name@ same-name? s" k" nm 4 nm# 0 ck-stage staged-name@
   same-name? -> true false }T
ck-release
\ The run not counted (a declaration line more than the stage holds): invalid, never ok.
ax-A decl-val 0 cinfo-new 1 exprs thm-t staged  1 bx bx-decls +!
T{ ck-check verdict -> outcome-invalid }T
ck-release
\ Each rule's heading (the codes of core/diagnostics.fs); another code's number.
: heading? ( code c-addr u -- flag ) rot rule-msg string-text compare 0= ;
T{ lf-diag-type-expected s" type expected" heading? lf-diag-domain-type s" type expected" heading?
   lf-diag-body-type s" type expected" heading? -> true true true }T
T{ lf-diag-function-expected s" function expected" heading?
   lf-diag-invalid-proj s" invalid projection" heading? -> true true }T
T{ lf-diag-argument-apart s" application type mismatch" heading?
   lf-diag-value-apart s" declaration type mismatch" heading?
   lf-diag-let-value-apart s" declaration type mismatch" heading? -> true true true }T
T{ lf-diag-already-declared s" already declared" heading?
   lf-diag-level-count s" incorrect number of universe levels" heading?
   lf-diag-not-defeq s" type mismatch" heading? -> true true true }T
T{ lf-diag-undeclared-param s" invalid reference to undefined universe level parameter" heading?
   lf-diag-duplicate-param s" duplicate universe level parameter" heading? -> true true }T
T{ lf-diag-quot-eq s" LeanForth: LeanForth's kernel refused it, diagnostic 95" heading? -> true }T
\ The run's outcome as Lean's exception: the limits; no verdict; the kernel undecided.
d-t decl-val val-name kd kd-name !  env1 kd kd-kenv !
T{ d-t decl-val outcome-exhausted outcome-exc d-t decl-val outcome-full outcome-exc
   -> kexc-timeout kexc-memory }T
false ks ks-bad-own !
T{ d-t decl-val outcome-invalid outcome-exc 0 ctor-get string-text
   s" LeanForth: the kernel's run of 't' ended without a verdict: invalid" compare -> 0 }T
true ks ks-bad-own !
T{ d-t decl-val outcome-unknown outcome-exc 0 ctor-get string-text
   s" LeanForth: LeanForth's kernel gave no verdict on 't'" compare -> 0 }T
\ The first universe parameter not declared: none for a level metavariable (an add
\ refuses it first, as a metavariable).
s" u" one kd kd-params !
T{ m-level undeclared s" u" lv succ undeclared s" v" lv undeclared s" v" nm name-eq
   -> 0 0 1 }T
T{ s" u" lv s" v" lv level-mk-imax undeclared s" v" nm name-eq -> 1 }T
T{ s" v" lv s" u" lv level-mk-max undeclared s" v" nm name-eq -> 1 }T
previous
\ The slot of the last refusal (-1 for a run refused before its slots).
T{ env1 ref s" q" A A thm add drop ks-slot ks-own? -> 1 true }T
T{ env1 ref huge-name add drop ks-slot -> -1 }T

\ ---- A context's own session: what main inserted is not checked there; freed with it.
context-new throw constant c2
c2 context-use
T{ env1 ref d-t add s" the constant 'A' was not checked" says? env1 hd ks-inserted? -> true false }T
T{ e0 @ ax-A add obj-tag -> 1 }T
context-main context-use
T{ c2 context-free -> 0 }T
T{ env1 hd ks-inserted? -> true }T

\ ---- Each allocation refused in turn: Lean's answer or excessiveMemory, never another
\ answer, or the runtime's out-of-memory panic (heap-throw-sweep).
: ok-or-memory? ( r -- flag ) dup obj-tag 1 = if drop true exit then 0 ctor-get kexc-memory = ;
: add-run ( -- r ) env1 ref d-t add ;
T{ ' add-run ' ok-or-memory? rt-internal-panic heap-throw-sweep nip -> 0 }T
: group-run ( -- r ) env1 ref 2 p-q add ;
T{ ' group-run ' ok-or-memory? rt-internal-panic heap-throw-sweep nip -> 0 }T
: refused-run ( -- r ) env1 ref s" q" A A thm add ;
: refused-or-memory? ( r -- flag )
  dup obj-tag 0= if 0 ctor-get dup kexc-memory = swap obj-tag 12 = or else drop false then ;
T{ ' refused-run ' refused-or-memory? rt-internal-panic heap-throw-sweep nip -> 0 }T
: written-run ( -- outcome ) [ lf-bridge-private >order ] bx-free [ previous ] mk-empty-array thm-t written ;
: ok-or-full? ( outcome -- flag ) dup ok? swap outcome-full = or ;
T{ ' written-run ' ok-or-full? rt-internal-panic heap-throw-sweep nip -> 0 }T
bye
