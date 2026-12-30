\ Unit tests of the kernel bridge's add path (docs/development/BRIDGE.md,
\ "Adding declarations"): src/bridge/decl.fs's fields, kexc.fs's objects
\ and texts, export.fs's records (each kind, line for line, and read back
\ from the importer stage), session.fs's run, verdict, visible set and
\ insert, add-decl.fs's checks in Lean's order with Lean's exceptions, its
\ refusals (unsafe, partial, mutual, quotient, inductive, without
\ checking). Lean's Kernel.Environment is replaced
\ by a double, a Lean List of ConstantInfos newest first, bound to the
\ imports by their Lean names (the real one is tests/kernel-calls').
include ../support/heap-watch.fs
include support.fs

include env-double.fs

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
\ A declaration of one Val as its ConstantInfo; an array, then it.
: info-of ( decl -- cinfo ) dup 0 ctor-get swap obj-tag cinfo-new ;
: with-own ( array decl -- array' ) info-of array-push ;
: infos-written ( array -- outcome ) 0 lines# ! 0 lines-n ! ['] keep bx-export ;
: written ( array decl -- outcome ) with-own infos-written ;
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
\ a level metavariable, a constant of the quotient of no such kind; the sink's refusal.
: with ( type -- decl ) >r s" w" nm none r> cval 0 axiom-val 0 decl ;
T{ mk-empty-array s" f" fv with written lines-n @ -> outcome-unsupported 2 }T
T{ mk-empty-array s" m" mv with written -> outcome-unsupported }T
T{ mk-empty-array s" l" lmvar sort with written -> outcome-unsupported }T
: quot-kinded ( kind -- cinfo ) ax-A decl-val val-cval counted swap quotv-new info-quot cinfo-new ;
T{ 4 quot-kinded 1 exprs ax-A written  lines-n @ -> outcome-invalid 1 }T
T{ 1 quot-kinded 1 exprs infos-written s\" {\"quot\":{\"kind\":\"ctor\",\"levelParams\":[],\"name\":1,\"type\":0}}" holds?
   -> outcome-ok true }T
: refusing ( c-addr u -- outcome ) 2drop outcome-invalid ;
T{ mk-empty-array ax-A with-own ' refusing bx-export -> outcome-invalid }T
\ A definition's safety, unsafe.
: mutual ( -- decl )
  s" d" prop A 0 def decl-val dup inc s" e" prop A 0 def decl-val 0 box list-cons list-cons
  5 ctor-1 ;
T{ mk-empty-array s" d" prop A 0 def written -> outcome-ok }T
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
\ The user slots a declaration added to kenv would be checked over (kenv borrowed).
lf-bridge-private order+
: visible# ( kenv -- n )
  ks-enter drop ['] visible? pick-each ks ks-picked slab-count ks-leave ;
previous
e0 @ ax-A add took constant env1
T{ env1 list-length env1 hd ks-inserted? env1 env1 hd ks-finds? -> 1 true true }T
thm-t constant d-t
env1 ref d-t add constant r2
T{ r2 obj-tag -> 1 }T  r2 took constant env2
\ The ConstantInfo inserted holds the Val checked, of the declaration's kind.
T{ env2 hd dup obj-tag swap 0 ctor-get d-t decl-val = -> 2 true }T
T{ env2 visible# env1 visible# e0 @ visible# -> 2 1 0 }T
T{ env2 ref d-t add exc# -> 1 }T                       \ alreadyDeclared
T{ env2 ref def-d add obj-tag env2 ref opq-o add obj-tag -> 1 1 }T
\ Unknown constant, in the type or the value.
: cB ( -- e ) s" B" cst ;
T{ env1 ref s" u" cB A thm add exc# env1 ref s" u" A cB thm add exc# -> 0 0 }T
T{ e0 @ thm-t add dup exc# swap 0 ctor-get 1 ctor-get s" A" nm name-eq -> 0 1 }T
\ A constant the session did not insert (Lean's map has it, an imported one): checked when
\ a declaration needs it, as a library slot, once.
s" B" prop 0 ax decl-val 0 cinfo-new env1 list-cons constant k-foreign
T{ k-foreign ref s" u" cB cB all cB 0 bv lam thm add obj-tag lf-input-count -> 1 7 }T
T{ k-foreign ref s" u2" cB cB all cB 0 bv lam thm add obj-tag lf-input-count -> 1 8 }T
T{ k-foreign hd ks-inserted? 5 ks-library? 5 ks-owner k-foreign hd = 6 ks-library?
   -> false true true false }T
\ The library slots come with every environment; the user's slots only with their own.
T{ e0 @ visible# env1 visible# -> 1 2 }T
\ An imported constant whose check fails: refused by name, the refusal remembered.
s" bad" prop s" B" cst thm decl-val 2 cinfo-new k-foreign ref list-cons constant k-bad
: uses-bad ( c-addr u -- decl ) prop s" bad" cst 1 def ;
T{ k-bad ref s" ub" uses-bad add
   s" LeanForth: 'ub' is not checked: it uses the imported 'bad', which LeanForth's kernel rejected"
   says? lf-input-count -> true 9 }T
T{ k-bad ref s" ub2" uses-bad add s" it uses the imported 'bad', which" says? lf-input-count
   -> true 9 }T
\ What did not need it goes on.
T{ k-bad ref s" uc" cB cB all cB 0 bv lam thm add obj-tag -> 1 }T
\ One refused before the kernel, by its reason, and again with the same words.
s" bad2" s" Z" cst 0 ax decl-val 0 cinfo-new k-foreign ref list-cons constant k-bad2
: says-Z? ( decl -- flag )
  k-bad2 ref swap add
  s" it uses the imported 'Z': unknown constant 'Z'" says?
  refusals 1- refusal@ refusal-code @ exit-malformed = and ;
: uses-bad2 ( c-addr u -- decl ) prop s" bad2" cst 1 def ;
T{ s" uz" uses-bad2 says-Z? s" uz2" uses-bad2 says-Z? lf-input-count -> true true 10 }T
\ One in Lean's map that is no ConstantInfo of its kind: its class is not read, and it is refused.
s" odd" prop 0 ax decl-val 7 cinfo-new env1 ref list-cons constant k-odd
T{ k-odd ref s" uo2" prop s" odd" cst 1 def add s" 'uo2' is not checked: it uses the imported 'odd'" says?
   -> true }T
\ An imported constant that is itself unsafe, for a declaration of that mode: checked too, and
\ here refused, as its type is wrong. (tests/bridge/unsafe-imports.fs has those that pass.)
: k-left ( safety -- kenv ) >r
  s" lo" prop prop r> def decl-val 1 cinfo-new env1 ref list-cons ;
T{ 0 k-left ref s" ul" prop s" lo" cst 0 def add
   s" it uses the imported 'lo', which LeanForth's kernel rejected" says? -> true }T
T{ 0 k-left ref s" ul2" prop s" lo" cst 0 def add exc# -> 12 }T
T{ 0 k-left ref s" sl" prop s" lo" cst 1 def add s" it uses unsafe declaration 'lo'" says? -> true }T
\ A safe imported theorem that rests on lo: a wrong import, malformed, also for an unsafe
\ declaration that uses the theorem and does not name lo.
: k-lie ( -- kenv )
  s" lie" prop s" lo" cst thm decl-val 2 cinfo-new 0 k-left list-cons ;
: refused-as? ( decl c-addr u code -- flag ) {: code :}
  2>r k-lie swap add 2r> says? refusals 1- refusal@ refusal-code @ code = and ;
: wrong-import ( -- c-addr u )
  s" uses the imported 'lo': the constant 'lo' is unsafe or partial, and a safe constant uses it" ;
T{ s" sw" prop s" lie" cst 1 def wrong-import exit-malformed refused-as? -> true }T
T{ s" uw" prop s" lie" cst 0 def wrong-import exit-malformed refused-as? -> true }T
\ So also over a view without the imports' hidden parts, where any other refusal of an import is
\ LeanForth's limit: the module itself says what is unsafe.
: viewed ( xt -- flag ) true exported-view! execute false exported-view! ;
: limit ( -- c-addr u ) s" ', which LeanForth cannot check without the hidden parts of the imports" ;
: Z-limit? ( -- flag )
  k-bad2 ref s" uz3" uses-bad2 add  s" it uses the imported 'Z" says?
  refusals 1- refusal@ dup refusal-text @ string-text limit search nip nip
  swap refusal-code @ exit-undecided = and and ;
: sv-wrong? ( -- flag ) s" sv" prop s" lie" cst 1 def wrong-import exit-malformed refused-as? ;
: vv-wrong? ( -- flag ) s" vv" prop s" lie" cst 0 def wrong-import exit-malformed refused-as? ;
: lo-limit? ( -- flag ) s" vl" prop s" lo" cst 0 def limit exit-undecided refused-as? ;
T{ ' sv-wrong? viewed ' vv-wrong? viewed ' lo-limit? viewed ' Z-limit? viewed
   -> true true true true }T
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
\ own add puts it there, and is relaxed, never accepted; its group
\ mark is what its line in the step carries. The verdicts beside pinned Lean's are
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
\ (The kernel, which would say the same, is not asked: it has no reason for it.)
: unasked ( kenv decl -- n flag ) lf-diag-clear add exc#  ks-code 0= ;
T{ env1 ref s" pf" 2 self unasked ks-relaxed? -> 0 true false }T
T{ env1 ref s" of" A s" of" cst 1 opq unasked -> 0 true }T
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
: run-of ( decl -- outcome relaxed? )
  e0 @ ks-enter ok? 0= abort" not entered"
  mk-empty-array swap with-own 100000 ks-run ks-relaxed? ks-leave ;
T{ s" U" prop 1 ax run-of -> outcome-rejected true }T
T{ s" U" prop type0 0 def run-of -> outcome-rejected false }T
\ A call that never reaches the kernel is not relaxed because the last one was.
T{ e0 @ s" U" prop 1 ax add relaxed drop e0 @ 4 box add drop ks-relaxed? -> false }T
\ A name of the group in a type is unknown.
T{ env1 ref s" p" s" q" 2 member s" q" s" p" cst A 2 def decl-val dup inc two-of unasked -> 0 true }T
\ The quotient (quot-decl.fs tests it) is reported by its own name, and by all four.
T{ e0 @ 4 box add exc# refusals 1- refusal@ refusal-names @ list-length
   refusals 1- refusal@ refusal-name @ s" Quot" nm name-eq -> 0 4 1 }T
\ An inductive declaration is reported by its first type's name; one of no type by none.
: induct-of ( types -- decl ) none 1 box rot 6 3 1 alloc-ctor 2 field! 1 field! 0 field! ;
: type-named ( c-addr u -- ind ) nm prop none 0 3 0 alloc-ctor 2 field! 1 field! 0 field! ;
: refused-name ( -- name ) refusals 1- refusal@ refusal-name @ ;
T{ e0 @ s" In" type-named none list-cons induct-of add exc# refused-name s" In" nm name-eq
   -> 12 1 }T
T{ e0 @ none induct-of add exc# refused-name -> 12 0 box }T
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
\ Another THROW is no deep recursion: it goes on.
lf-bridge-private order+  T{ -9 ' thrown catch nip -> -9 }T  previous
\ An imported constant that deep: the walk stopped in it, it counts as not checked, and the
\ next declaration that uses it is refused by its name.
s" kd" prop 300000 deep 1 def decl-val 1 cinfo-new env1 ref list-cons constant k-deep
: uses-deep ( c-addr u -- r ) prop s" kd" cst 1 def k-deep ref swap add ;
T{ s" ud1" uses-deep exc# s" ud2" uses-deep s" it uses the imported 'kd'" says? -> 15 true }T
\ Fuel out: deterministicTimeout; a cancel token set: interrupted.
: add-with ( kenv decl hb cancel -- r ) {: d hb c :} hb 0 d c add-decl ;
T{ env1 ref d-t 1 0 box add-with exc# -> 13 }T
lf-bridge-private order+
\ Five steps a heartbeat: Lean's default gives the one limit, 0 (none in Lean) too; a huge one
\ gives the most that a cell holds, never a negative or a small limit.
T{ 200000000 fuel-of 0 fuel-of -> default-fuel default-fuel }T
T{ 1 fuel-of 400000000 fuel-of -> 5 default-fuel 2* }T
T{ max-n fuel-of -1 fuel-of max-n 5 / 5 * tuck = -rot = -> true true }T
previous
T{ env1 ref d-t 0 1 box option-some add-with exc# env1 ref d-t 0 0 box option-some add-with
   obj-tag -> 16 1 }T
\ elab-add-decl on an Environment (the double's is the Kernel.Environment).
T{ env1 ref 0 0 d-t 0 box elab-add-decl took dup list-length swap hd 0 ctor-get d-t decl-val =
   -> 2 true }T
T{ env2 ref 0 0 d-t 0 box elab-add-decl exc# -> 1 }T
: last-refusal ( -- a-addr ) refusals 1- refusal@ ;
\ A safe declaration that uses an unsafe or a partial one: Lean's rule, before the constant
\ itself is looked at.
: over-code ( safety -- env )
  >r env1 ref s" c" prop A r> def decl-val 1 cinfo-new swap list-cons ;
: uses-c ( -- decl ) s" w" type0 s" c" cst 1 def ;
T{ 0 over-code uses-c add s" it uses unsafe declaration 'c'" says? last-refusal refusal-lean?
   -> true true }T
T{ 2 over-code uses-c add s" safe declaration must not contain partial declaration 'c'" says?
   last-refusal refusal-lean? -> true true }T
\ Without a check asked for, checked all the same, and a refusal is not Lean's.
T{ env1 ref d-t add-decl-without-checking took list-length
   env1 ref d-t elab-add-decl-without-checking took list-length -> 2 2 }T
: d-wrong ( -- decl ) s" w" A A thm ;
T{ env1 ref d-wrong add-decl-without-checking obj-tag env1 ref d-wrong elab-add-decl-without-checking
   obj-tag -> 0 0 }T
T{ last-refusal dup refusal-code @ swap refusal-lean? -> exit-rejected false }T
T{ env1 ref d-wrong add obj-tag last-refusal refusal-lean? -> 0 true }T
\ ---- The step's verdict, read: one slot for one line, with the declaration's own name.
s" m" lmvar constant m-level
lf-bridge-private order+
env1 ref s" x1" A A all A 0 bv lam thm add took drop
: newest-name ( -- id ) kss-session-stage dup stage-decls 1- swap staged-name@ ;
T{ s" x1" nm newest-name same-name? s" x" nm newest-name same-name? -> true false }T
T{ s" x1" nm 3 nm# newest-name same-name? 0 box newest-name same-name? -> false false }T
\ A Lean name longer than the tier's, the same last part: X.x1 is not x1.
T{ s" X" nm s" x1" mk-string name-mk-str newest-name same-name? -> false }T
\ A name with a number part: k.3.
: num-ax ( -- decl ) s" k" nm 3 nm# none prop cval 0 axiom-val 0 decl ;
T{ e0 @ num-ax add obj-tag -> 1 }T
T{ s" k" nm 3 nm# newest-name same-name? s" k" nm 4 nm# newest-name same-name? -> true false }T
\ Another name than the declaration's: invalid, never ok; so are two slots, or none.
1 bx bx-decls !  mk-empty-array ax-A with-own ks ks-cinfos !
T{ 7 1 outcome-ok own-verdict ks-slot -> outcome-invalid 7 }T
T{ 7 1 outcome-rejected own-verdict 7 0 outcome-ok own-verdict -> outcome-rejected outcome-invalid }T
mk-empty-array num-ax with-own ks ks-cinfos !
T{ 7 2 outcome-ok own-verdict -> outcome-invalid }T
2 bx bx-decls !  T{ 7 1 outcome-ok own-verdict -> outcome-invalid }T
\ A step that passed the relaxed check, its lines or its slots not the declaration's.
e0 @ s" U" prop 1 ax add relaxed drop
mk-empty-array s" U" prop 1 ax with-own ks ks-cinfos !  2 bx bx-decls !
T{ ks-slot 1 kss-relaxed? ks-slot 1 outcome-rejected own-verdict ks-relaxed?
   -> true outcome-invalid false }T
1 bx bx-decls !  T{ ks-slot 1 outcome-rejected own-verdict ks-relaxed? -> outcome-rejected true }T
\ Each rule's heading (the codes of core/diagnostics.fs); another code's number.
: heading? ( code c-addr u -- flag ) rot rule-msg string-text compare 0= ;
T{ lf-diag-type-expected s" type expected" heading? lf-diag-domain-type s" type expected" heading?
   lf-diag-body-type s" type expected" heading? -> true true true }T
T{ lf-diag-function-expected s" function expected" heading?
   lf-diag-invalid-proj s" invalid projection" heading? -> true true }T
T{ lf-diag-argument-apart s" application type mismatch" heading?
   lf-diag-value-apart s" declaration type mismatch" heading?
   lf-diag-let-value-apart s" declaration type mismatch" heading? -> true true true }T
T{ lf-diag-level-count s" incorrect number of universe levels" heading?
   lf-diag-not-defeq s" type mismatch" heading? -> true true }T
T{ lf-diag-undeclared-param s" invalid reference to undefined universe level parameter" heading?
   lf-diag-duplicate-param s" duplicate universe level parameter" heading? -> true true }T
\ A code that is no rule here: LeanForth's own refusal, in the catalogue's words.
T{ lf-diag-quot-eq ruled? lf-diag-already-declared ruled? lf-diag-not-defeq ruled?
   -> false false true }T
s" u" nm kd kd-name !
: site ( -- c-addr ) c" test" ;
\ Lean's unknownConstant for a name that the Environment lacks; for one that it has, which the kernel
\ was not given, LeanForth's own words.
env1 kd kd-kenv !
: unknown-tag ( id -- tag ) lf-diag-clear 0 site lf-diag-unknown-constant lf-diag-note refused-exc obj-tag ;
: id-in-env1 ( -- id )
  0 lf-input-count 0 ?do i lf-input-name lean-name find+ if drop i lf-input-name leave then loop ;
T{ 0 unknown-tag  id-in-env1 dup 0<> swap unknown-tag -> 0 true 12 }T
\ A session that did not open, for no limit: no verdict.
T{ env1 d-t 0 call-start outcome-rejected unopened swap 0 ctor-get string-text
   s" 't' is not checked: the kernel's step ended without a verdict: rejected" search nip nip
   -> false true }T
s" u" nm kd kd-name !
T{ own-exc 0 ctor-get string-text s" 'u' is not checked: LeanForth's kernel refused it (" search
   nip nip kd kd-code @ -> true exit-rejected }T
\ The run's outcome as Lean's exception: the limits; no verdict; the kernel undecided.
d-t decl-val val-name kd kd-name !  env1 kd kd-kenv !  d-t kd kd-decl !
T{ outcome-exhausted outcome-exc outcome-full outcome-exc
   -> kexc-timeout kexc-memory }T
-1 ks ks-last !
T{ outcome-invalid outcome-exc 0 ctor-get string-text
   s" LeanForth: 't' is not checked: the kernel's step ended without a verdict: invalid" compare
   -> 0 }T
7 ks ks-last !
T{ outcome-unknown outcome-exc 0 ctor-get string-text
   s" LeanForth: 't' is not checked: LeanForth's kernel gave no verdict" compare
   kd kd-code @ -> 0 exit-undecided }T
\ What an imported constant's failure says, by its outcome; its code.
: need-says? ( outcome c-addr u -- flag )
  2>r refused need swap string-text 2r> search nip nip cl-again ;
T{ outcome-invalid s" which LeanForth's kernel refused as malformed" need-says?
   -> exit-malformed true }T
T{ outcome-exhausted s" whose check ran out of fuel" need-says? -> exit-limit true }T
T{ outcome-full s" whose check ran out of memory" need-says? -> exit-limit true }T
T{ outcome-unsupported s" which LeanForth cannot check yet" need-says?
   -> exit-undecided true }T
\ Over the view of a `module` file no refusal is the import's fault, whatever its outcome.
true exported-view!
T{ outcome-rejected s" cannot check without the hidden parts of the imports" need-says?
   outcome-invalid s" cannot check without the hidden parts of the imports" need-says?
   -> exit-undecided true exit-undecided true }T
false exported-view!
\ An exception of a kind the add path does not make: refused, no more said.
T{ 8 box exc-reason string-text s" refused" compare -> 0 }T
\ Nothing refused: cl-again keeps nothing; once something is, no constant is met.
T{ cl-again cl-ok? cl cl-failures slab-count dup cl-again cl cl-failures slab-count = nip
   -> true true }T
T{ cl-done outcome-invalid refused s" B" nm cl-dump cl-outcome cl-again cl-done rot =
   -> outcome-invalid true }T
T{ env1 ks-enter s" nowhere" nm held? ks-leave -> outcome-ok false }T
\ The first universe parameter not declared: none for a level metavariable (an add
\ refuses it first, as a metavariable).
s" u" one kd kd-params !
T{ m-level undeclared s" u" lv succ undeclared s" v" lv undeclared s" v" nm name-eq
   -> 0 0 1 }T
T{ s" u" lv s" v" lv level-mk-imax undeclared s" v" nm name-eq -> 1 }T
T{ s" v" lv s" u" lv level-mk-max undeclared s" v" nm name-eq -> 1 }T
previous
\ The slot of the last refusal (-1 for a run refused before its slots), before the question
\ for Lean's exception (bridge/ask.fs), which takes a slot of its own.
variable slot-seen
: unsettled ( r flag -- r flag ) ks-slot slot-seen ! ;
: slot-of-q ( -- d ) [ lf-bridge-private >order ] action-of add-settled >r  ['] unsettled is add-settled
  env1 ref s" q" A A thm add drop  r> is add-settled [ previous ] slot-seen @ ;
T{ slot-of-q lf-input-count 1- = -> true }T
T{ env1 ref huge-name add drop ks-slot -> -1 }T

\ ---- Two branches of one Environment that define c differently, and a proof over both
\ (the kernel review of slice 6a1, finding B1): c := forall p, p -> p has a proof d1;
\ c := forall p, p gives d2 : c -> forall p, p. d2 d1 must never be accepted, whichever
\ c Lean's map holds. Nor is a constant whose own objects were replaced.
: all-p ( -- e ) prop 0 bv all ;
: id-p ( -- e ) prop 0 bv 1 bv all all ;
: c-as ( e -- decl ) >r s" c" prop r> 1 def ;
: cc ( -- e ) s" c" cst ;
: d1-thm ( -- decl ) s" d1" cc prop 0 bv 0 bv lam lam thm ;
: d2-thm ( -- decl ) s" d2" cc all-p all cc 0 bv lam thm ;
: bad-thm ( -- decl ) s" bad1" all-p s" d2" cst s" d1" cst app thm ;
context-new throw constant c3  c3 context-use
e0 @ id-p c-as add took constant b1   b1 ref d1-thm add took constant b1'
e0 @ all-p c-as add took constant b2  b2 ref d2-thm add took constant b2'
: over-both ( kenv -- r ) b1' hd ref swap list-cons b2' hd ref swap list-cons bad-thm add ;
T{ b1 ref over-both obj-tag b2 ref over-both obj-tag e0 @ over-both obj-tag -> 0 0 0 }T
T{ b1 ref over-both s" the kernel's step ended without a verdict: invalid" says? -> true }T
\ Each branch alone goes on.
T{ b1' ref s" e1" cc s" d1" cst thm add obj-tag b2' ref s" e2" cc all-p all s" d2" cst thm add
   obj-tag -> 1 1 }T
context-main context-use  T{ c3 context-free -> 0 }T

\ ---- A context's own session: what main inserted is an imported constant there, checked
\ again; freed with it.
context-new throw constant c2
c2 context-use
T{ e0 @ ax-A add obj-tag -> 1 }T
T{ env1 hd ks-inserted? env1 ref d-t add obj-tag env1 hd ks-inserted? -> false 1 false }T
context-main context-use
T{ c2 context-free -> 0 }T
T{ env1 hd ks-inserted? -> true }T
\ The kernel's environment is one a process: another context's session stopped this one's,
\ which takes nothing more (status 5), until it is closed and opened anew.
lf-bridge-private order+
T{ outcome-invalid outcome-exc 0 ctor-get string-text
   s" the kernel session has stopped" search nip nip -> true }T
previous
T{ ks-broken? env1 ref d-t add s" kernel session has stopped" says?
   refusals 1- refusal@ dup refusal-code @ swap refusal-checked @ -> true true exit-fault false }T
ks-close
T{ ks-broken? env1 ref d-t add obj-tag -> false 1 }T
\ An imported constant's step gives one declaration. One that writes two the kernel accepts, or
\ none, is no verdict on the constant asked for.
lf-bridge-private order+
: one-of-two ( cinfo1 cinfo2 -- ) bx-cinfo bx-cinfo ;
: step-of ( cinfo1..n n xt -- outcome ) env1 ks-enter drop unit! new-unit ks-leave ;
: new-axiom ( c-addr u -- cinfo ) prop 0 ax info-of ;
T{ s" S1" new-axiom s" S2" new-axiom 2 ' one-of-two step-of -> outcome-invalid }T
T{ s" S3" new-axiom 1 ' drop step-of -> outcome-invalid }T
T{ s" S4" new-axiom 1 ' bx-cinfo step-of -> outcome-ok }T
previous

\ ---- Each allocation refused in turn: Lean's answer or excessiveMemory, never another
\ answer, or the runtime's out-of-memory panic (heap-throw-sweep).
\ (kss-set answers invalid, not full, for a full heap: the fix round of slice 6a1.)
: limit-code? ( -- flag )
  refusals 1- refusal@ refusal-code @ dup exit-limit = swap exit-malformed = or ;
: ok-or-memory? ( r -- flag ) obj-tag 1 = if true else limit-code? then ;
\ (Each run opens the session.)
: add-run ( -- r ) ks-close env1 ref d-t add ;
T{ ' add-run ' ok-or-memory? rt-internal-panic heap-throw-sweep nip -> 0 }T
\ (Each run opens the session.)
: group-run ( -- r ) ks-close env1 ref 2 p-q add ;
T{ ' group-run ' ok-or-memory? rt-internal-panic heap-throw-sweep nip -> 0 }T
: refused-run ( -- r ) ks-close env1 ref s" q" A A thm add ;
: refused-or-memory? ( r -- flag )
  obj-tag 0= limit-code? refusals 1- refusal@ refusal-code @ exit-rejected = or and ;
T{ ' refused-run ' refused-or-memory? rt-internal-panic heap-throw-sweep nip -> 0 }T
: written-run ( -- outcome ) [ lf-bridge-private >order ] bx-free [ previous ] mk-empty-array thm-t written ;
: ok-or-full? ( outcome -- flag ) dup ok? swap outcome-full = or ;
T{ ' written-run ' ok-or-full? rt-internal-panic heap-throw-sweep nip -> 0 }T
bye
