\ Unit tests of the imported unsafe and partial constants that a file's own unsafe code uses
\ (ADR 0027): through the add (src/bridge/add-decl.fs), the session (session.fs) and the
\ closure (closure.fs), over an Environment made here. They are checked in Lean's relaxed
\ mode and never accepted; no safe constant is ever taken over one: neither by the add, nor
\ by the kernel alone when the bridge does not ask.
include ../support/heap-watch.fs
include support.fs
include leaks.fs
include env-double.fs

lf-bridge-private order+
wordlist dup order+ set-current   \ the test's own names first
include base-double.fs

\ ---- The imports. A, a : A and P are safe; sorryful : (p : Prop) -> p is unsafe, as lcProof.
: Au ( -- e ) s" A" cst ;
: falsum ( -- e ) prop 0 bv all ;
: self-def ( c-addr u safety -- decl ) >r 2dup cst A swap r> def ;   \ def T : A := T
: listing ( decl names -- decl )   \ of a definition: its `all` list another
  over decl-val 3 rot ctor-set ;
none quotient
  ax-A ci with  s" a" A 0 ax ci with
  s" sorryful" falsum 1 ax ci with
  s" lo" A s" sorryful" cst A app 0 def ci with          \ an unsafe definition over it
  s" lo2" A s" lo" cst 0 def ci with
  s" uo" A s" a" cst 1 opq ci with                       \ an unsafe opaque
  s" pa" 2 self-def ci with                              \ a partial one, of itself
  s" wr" A A 0 def ci with                               \ wrong: A is not of type A
  s" onwr" A s" wr" cst 0 def ci with
  s" lie" A s" lo" cst thm ci with                       \ safe ones over unsafe ones
  s" lied" A s" pa" cst 1 def ci with
  s" onlie" A s" lie" cst 0 def ci with                  \ an unsafe one over such a one
  s" ov" A s" lo" cst 1 opq ci with                      \ Lean checks an unsafe opaque as safe
  s" pv" A s" lo" cst 2 def ci with                      \ partial over unsafe
constant imports


\ ---- What an add says, and which slots there are after it.
: refusal ( -- a-addr ) refusals 1- refusal@ ;
: refused-as? ( r c-addr u code -- flag )   \ of the add just made
  >r rot obj-tag 0<>  refusal refusal-code @ r> <> or if 2drop false exit then
  refusal refusal-text @ string-text 2swap search nip nip ;
: slot-of ( c-addr u -- d | -1 )
  nm lf-env-view drop  -1 swap lf-input-count 0 ?do
    i ks-owner ?dup if info-name over name-eq if nip i swap then then loop drop ;
: class ( c-addr u -- class ) slot-of dup 0< if drop -1 else lf-env-relaxed then ;
: accepted? ( c-addr u -- flag ) slot-of dup 0< if drop false else lf-env-accepted nip ok? then ;
\ The rule for the whole session: no accepted slot uses a relaxed one, or was looked up one.
: loose+ ( n d -- n' ) lf-env-relaxed 0<> 1 and + ;
: rests-on-loose ( n d -- n' )
  dup lf-env-accepted nip ok? if dup ['] loose+ ks-deps ['] loose+ ks-looked else drop then ;
: wrongly# ( -- n ) lf-env-view drop 0 lf-input-count 0 ?do i rests-on-loose loop ;
: with-import ( c-addr u c-addr' u' safety -- r )   \ def NAME : A := IMPORT, added
  >r 2>r A 2r> cst r> def imports ref swap add ;
: mutual-of ( decl -- decl ) decl-val dup inc none list-cons 5 ctor-1 ;
: partly ( c-addr u c-addr' u' -- r )       \ the same as Lean gives a partial definition
  2>r A 2r> cst 2 def mutual-of imports ref swap add ;

\ ---- Taken: an unsafe definition over a chain of three; an opaque; a partial one by an
\ unsafe and by a partial declaration. Relaxed library slots, none of them accepted.
T{ s" u1" s" lo2" 0 with-import obj-tag ks-relaxed? -> 1 true }T
T{ s" sorryful" class s" lo" class s" lo2" class s" u1" class
   -> lf-safety-unsafe dup dup dup }T
T{ s" lo2" slot-of ks-library? s" u1" slot-of ks-library? s" lo2" accepted? s" A" accepted?
   -> true false false true }T
lf-input-count constant slots
T{ s" u2" s" lo" 0 with-import obj-tag lf-input-count slots - -> 1 1 }T   \ once a session
T{ s" u3" s" uo" 0 with-import obj-tag s" uo" class -> 1 lf-safety-unsafe }T
T{ s" u4" s" pa" 0 with-import obj-tag s" pa" class -> 1 lf-safety-partial }T
T{ s" p1" s" pa" partly obj-tag s" p1" class -> 1 lf-safety-partial }T
\ The count of accepted constants has none of them: the base, A and a.
T{ ks-accepted# wrongly# -> kss-base# 2 + 0 }T

\ ---- Refused: a safe declaration, in Lean's words, before anything is asked.
: uses-lo ( -- c-addr u ) s" invalid declaration, it uses unsafe declaration 'lo'" ;
T{ s" s1" s" lo" 1 with-import uses-lo exit-rejected refused-as? -> true }T
T{ s" s2" A s" lo" cst thm imports ref swap add uses-lo exit-rejected refused-as? -> true }T
T{ s" s3" A s" lo" cst 0 opq imports ref swap add uses-lo exit-rejected refused-as? -> true }T
T{ s" s4" A s" lo" cst 1 opq imports ref swap add uses-lo exit-rejected refused-as? -> true }T
T{ s" s5" s" pa" 1 with-import
   s" safe declaration must not contain partial declaration 'pa'" exit-rejected refused-as? -> true }T
T{ s" s6" s" lo" partly uses-lo exit-rejected refused-as? -> true }T
\ A wrong import: a safe constant over an unsafe or partial one, whoever asks for it, and
\ though that one has a slot already.
: withheld ( c-addr u -- c-addr u )   \ the reason about that constant
  s" the constant '" msg-new -rot msg+ s" ' is unsafe or partial, and a safe constant uses it"
  msg+ string-text ;
T{ s" w1" s" lie" 1 with-import s" lo" withheld exit-malformed refused-as?
   s" w2" s" lie" 0 with-import s" lo" withheld exit-malformed refused-as?
   s" w3" s" lied" 0 with-import s" pa" withheld exit-malformed refused-as?
   s" w4" s" onlie" 0 with-import s" lo" withheld exit-malformed refused-as?
   -> true true true true }T
\ One that the kernel refuses: rejected, and what rests on it; the session goes on.
T{ s" k1" s" wr" 0 with-import s" 'wr', which LeanForth's kernel rejected" exit-rejected refused-as?
   s" k2" s" onwr" 0 with-import s" 'wr', which LeanForth's kernel rejected" exit-rejected refused-as?
   s" k3" s" ov" 0 with-import s" 'ov', which LeanForth's kernel rejected" exit-rejected refused-as?
   s" k4" s" pv" 0 with-import s" 'pv', which LeanForth's kernel rejected" exit-rejected refused-as?
   -> true true true true }T
T{ s" u5" s" lo2" 0 with-import obj-tag wrongly# -> 1 0 }T
\ Over a view without the imports' hidden parts that refusal can be LeanForth's limit; a safe
\ constant over an unsafe one is none.
: viewed ( xt -- flag ) true exported-view! execute false exported-view! ;
: over-wrong ( -- flag )
  s" v1" s" wr" 0 with-import s" cannot check without the hidden parts" exit-undecided
  refused-as? ;
: over-lie ( -- flag ) s" v2" s" lie" 0 with-import s" lo" withheld exit-malformed refused-as? ;
T{ ' over-wrong viewed ' over-lie viewed -> true true }T
ks-close
\ The same wrong import where the unsafe constant has no slot yet.
T{ s" w1" s" lie" 0 with-import s" lo" withheld exit-malformed refused-as? s" lo" class
   s" u1" s" lo" 0 with-import obj-tag -> true -1 1 }T

\ ---- The kernel alone, the bridge's own refusals out of the way: a safe constant over a
\ relaxed library slot is rejected, as a declaration of the file and as a library step.
: alone ( decl -- outcome code )
  imports ks-enter drop  mk-empty-array swap ci array-push 100000 ks-run ks-code ks-leave ;
T{ s" n1" A s" lo" cst thm alone s" n2" A s" lo" cst 1 def alone s" n3" A s" lo" cst 0 opq alone
   -> outcome-rejected lf-diag-uses-unsafe outcome-rejected lf-diag-uses-unsafe
      outcome-rejected lf-diag-uses-unsafe }T
T{ s" u6" s" pa" 0 with-import obj-tag  s" n4" A s" pa" cst thm alone
   -> 1 outcome-rejected lf-diag-uses-partial }T
: step-of ( decl -- outcome code )
  imports ks-enter drop  ci counted 1 ['] bx-cinfo library-step ks-code  cl-again ks-leave ;
T{ s" m1" A s" lo" cst thm step-of s" m2" A s" pa" cst 1 def step-of
   -> outcome-rejected lf-diag-uses-unsafe outcome-rejected lf-diag-uses-partial }T
T{ s" m1" nm ks-library-of s" m1" accepted? wrongly# -> 0 false 0 }T
\ A step whose slots are relaxed is taken for an unsafe unit alone, and one that is not
\ relaxed never for such a one.
: judged ( decl outcome -- outcome' )   \ over the slot of lo, or of A when the outcome is ok
  >r ci 1 ['] bx-cinfo unit!  r@ ok? if s" A" else s" lo" then slot-of 1 r> taken-as nip nip ;
T{ s" x" A A 0 def outcome-rejected judged  s" x" A A 1 def outcome-rejected judged
   s" x" A A 0 def outcome-ok judged  s" x" A A 1 def outcome-ok judged
   s" x" A A 0 def outcome-exhausted judged
   -> outcome-ok outcome-rejected outcome-invalid outcome-ok outcome-exhausted }T

\ ---- Who asks is said anew for each term: one stopped in the middle leaves nothing.
: needed? ( c-addr u marked? -- outcome )
  >r cst imports ks-enter drop r> ks-need-for cl-outcome cl-again ks-leave ;
T{ s" lo" true needed? s" lo" false needed? s" lo" true needed? -> outcome-ok outcome-invalid outcome-ok }T
: stopped ( -- ) true cl-asking! -1 throw ;
T{ imports ks-enter  ' stopped catch  s" lo" cst ks-need cl-withheld? cl-again
   ' stopped catch  s" lo" nm ks-dump cl-withheld? cl-again  ks-leave
   -> outcome-ok -1 true -1 true }T
\ By names alone the asker's class is not known, and the kernel says it.
T{ imports ks-enter  mk-empty-array s" lo" nm array-push ks-need-names cl-ok? ks-leave
   -> outcome-ok true }T
ks-close

\ ---- An `all` list. One that does not name its definition is no group; one that names a
\ constant that is not there, a malformed one, and an unsafe inductive type without its
\ recursor are the import's fault (blocks and groups: unsafe-blocks.fs). So is a safe
\ constant over an unsafe type.
: loose-U ( cinfo -- cinfo ) dup 0 ctor-get 6 cells 1+ 1 ctor-set-uint8 ;
imports ref
  s" ot" 0 self-def s" else" nm s" more" nm list2 listing ci with
  s" g1" 0 self-def s" g1" nm s" g2" nm list2 listing ci with
  s" g3" 0 self-def 3 box listing ci with
  s" U" nm none prop 0 0 none induct loose-U with
  s" su" prop s" U" cst 1 def ci with
constant listed-imports
: over-listed ( c-addr u c-addr' u' -- r )
  2>r A 2r> cst 0 def listed-imports ref swap add ;
T{ s" l1" s" ot" over-listed obj-tag s" ot" class -> 1 lf-safety-unsafe }T
T{ s" l2" s" g1" over-listed s" unknown constant 'g2'"
   exit-malformed refused-as? -> true }T
T{ s" l3" s" g3" over-listed s" 'g3': malformed list of names" exit-malformed refused-as? -> true }T
T{ s" l0" s" U" over-listed s" unknown constant 'U.rec'" exit-malformed
   refused-as? s" l5" s" su" over-listed s" U" withheld exit-malformed refused-as? -> true true }T
\ ---- Lean's stand-in: for a declaration that an add refuses, Lean's code adds an axiom of its
\ name (addAsAxiom). When LeanForth gave no verdict on the declaration (l4), there is none on
\ the axiom, whose type can have the unsafe type, nor on what the axiom does not fit.
\ inductive l4 (x : Type) : Type | mk : l4 <x> -> l4 x: Lean compares a parameter under mdata as
\ written, and the builder of recursors stops.
: l4-of ( e -- e' ) s" l4" cst swap app ;
: l4-ctor ( -- ctor )
  s" l4" nm s" mk" nm. type0 none 0 bv expr-mk-mdata l4-of 1 bv l4-of all all ctor-decl ;
: undecided-l4 ( -- decl )
  s" l4" nm type0 type0 all l4-ctor none list-cons type-decl none list-cons
  >r none 1 r> 0 block-of ;
T{ listed-imports ref undecided-l4 add s" its recursors were not built" exit-undecided refused-as?
   -> true }T
: over-U ( c-addr u -- r ) s" U" cst 0 ax listed-imports ref swap add ;   \ axiom NAME : U
: stood-in ( -- c-addr u ) s" Lean's stand-in for a declaration that LeanForth has not checked" ;
: uses-U ( -- c-addr u ) s" it uses unsafe declaration 'U'" ;
T{ s" l4" over-U stood-in exit-undecided refused-as?  s" fresh" over-U uses-U exit-rejected refused-as?
   -> true true }T
\ (Another declaration of that name is judged: no axiom, no stand-in.)
T{ listed-imports ref s" l4" A s" U" cst 1 def add uses-U exit-rejected refused-as? -> true }T
: l4-type ( -- e ) s" l4" cst ;
: with-l4 ( -- kenv ) listed-imports ref  s" l4" prop 0 ax ci with ;   \ it has another type here
: over-l4? ( decl -- flag )
  with-l4 swap add s" it uses 'l4', which LeanForth has not checked" exit-undecided refused-as? ;
T{ s" h1" A l4-type 1 def over-l4?  s" h2" A l4-type thm over-l4?  s" h3" l4-type prop thm over-l4?
   -> true true true }T
T{ s" h5" A l4-type 0 def mutual-of over-l4? -> true }T
\ A wrong count of universe levels is the axiom's fault when that has the type over sorryAx,
\ and no parameters; with the declaration's own type it has its parameters too.
: l4-one ( -- decl ) s" h4" A s" l4" zero cst-u 1 def ;
: sorried ( -- e ) s" sorryAx" zero succ cst-u prop app s" Bool.true" cst app ;
: levels-wrong ( -- c-addr u ) s" incorrect number of universe levels" ;
T{ with-l4 l4-one add levels-wrong exit-rejected refused-as?
   listed-imports ref s" l4" sorried 0 ax ci with l4-one add
   s" it uses 'l4', which LeanForth has not checked" exit-undecided refused-as?
   listed-imports ref s" nl" sorried 0 ax ci with s" h4" A s" nl" zero cst-u 1 def add
   levels-wrong exit-rejected refused-as? -> true true true }T
\ What is wrong whatever l4 is stays wrong, with its own reason, though l4 is named too: a
\ name that is taken, a metavariable, an unknown constant, another unsafe constant.
: still? ( decl c-addr u -- flag ) 2>r with-l4 swap add 2r> exit-rejected refused-as? ;
T{ s" a" l4-type A 1 def s" its name is already declared" still?
   s" k1" l4-type s" ?" mv 1 def s" it has metavariables" still?
   s" k2" l4-type s" gone" cst 1 def s" it uses an unknown constant" still?
   s" k3" l4-type s" lo" cst 1 def uses-lo still? -> true true true true }T
: one-type ( type ctor-type -- decl )   \ inductive I : type | mk : ctor-type
  {: t ct :}  0 box 0 box  s" I" nm t s" I" nm s" mk" nm. ct 0 ctor-2 none list-cons 0 ctor-3 none list-cons
  kind-induct 3 1 ctor-n  dup 3 cells 0 ctor-set-uint8 ;
T{ type0 l4-type one-type over-l4?  l4-type A app s" I" cst one-type over-l4? -> true true }T
\ (A fault with no such axiom in it, one of a declaration that Lean's rules refuse, and a constant
\ that was declared in the end: wrong as before.)
T{ with-l4 s" h6" A prop 1 def add s" declaration type mismatch" exit-rejected refused-as? -> true }T
T{ listed-imports ref s" h6" prop 0 ax ci with s" h7" A s" h6" cst 1 def add
   s" declaration type mismatch" exit-rejected refused-as? -> true }T
ks-close   \ (it has l4 as an axiom)
T{ listed-imports ref s" l4" prop A 1 def ci with s" h8" A l4-type 1 def add
   s" declaration type mismatch" exit-rejected refused-as? -> true }T
ks-close
\ One that the axiom does fit is taken.
T{ with-l4 s" h9" prop l4-type 1 def add obj-tag -> 1 }T
ks-close
\ A limit stays one: of a declaration that uses l4, and, with its code, of one that ran out
\ of fuel, of whose stand-in and users nothing is known either.
: add-briefly ( kenv decl -- r ) >r 1 0 r> 0 box add-decl ;   \ one heartbeat
: no-fuel ( -- c-addr u ) s" out of fuel" ;
T{ with-l4 s" b1" A l4-type 1 def add-briefly no-fuel exit-limit refused-as?
   listed-imports ref s" lim" A s" a" cst 1 def add-briefly no-fuel exit-limit refused-as?
   -> true true }T
: with-lim ( -- kenv ) listed-imports ref  s" lim" prop 0 ax ci with ;
T{ listed-imports ref s" lim" s" U" cst 0 ax add stood-in exit-limit refused-as?
   with-lim s" b2" A s" lim" cst 1 def add
   s" it uses 'lim', which LeanForth has not checked" exit-limit refused-as? -> true true }T
\ A reason noted before is let go.
lf-bridge-private order+
: noted-twice ( -- ) 2 0 do s" why" msg-new 0 undecided! loop ;
T{ ' noted-twice leaked-by  kd kd-detail held-go -> 0 }T
previous
ks-close

\ A list that names its definition twice counts as a group: never taken.
listed-imports ref  s" tw" 0 self-def s" tw" nm s" tw" nm list2 listing ci with
constant twice-imports
T{ s" l6" A s" tw" cst 0 def twice-imports ref swap add
   s" 'tw', which LeanForth's kernel rejected" exit-rejected refused-as? s" tw" accepted?
   -> true false }T
T{ wrongly# -> 0 }T
." unsafe-imports: done" cr bye
