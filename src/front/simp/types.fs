\ Simp's results and the proofs simpAppUsingCongr builds (plan row FE9,
\ simp slice SL1a-1 of docs/design/TACTIC_SIMP.md): Lean 4.35.0's
\ Simp.Result and its builders (src/lean/Lean/Meta/Tactic/Simp/
\ Types.lean). A result is two cells on the stack, ( e h ): the term
\ simplified and a proof that the source equals it, or lf-simp-none when
\ they are definitionally equal at reducible transparency (Lean's proof?
\ := none). Lean's third field, cache, is true throughout this slice
\ (only simprocs and dischargers make it false).
\ - lf-simp-none ( -- -1 ), lf-simp-none? ( h -- flag ).
\ - lf-simp-proof ( e h -- p ): Result.getProof (560): h, else mkEqRefl e.
\ - lf-simp-proof' ( src e h -- p ): Result.getProof' (569) of the result
\   ( e h ) of src: h, else mkEqRefl e when src and e are definitionally
\   equal in the settings in force, else that proof with the expected type
\   src = e (mkExpectedTypeHint).
\ - lf-simp-trans ( h1 e2 h2 -- e2 h ): r1.mkEqTrans r2
\   (mkEqTransOptProofResult, 345) for r1's proof h1: r2 as it is when h1
\   is none, with h1 when h2 is none, else with Meta.mkEqTrans h1 h2
\   (app-builder.fs's lf-mk-eq-trans).
\ - lf-simp-congr ( e fe fh ae ah -- e' h ): mkCongr' (714): e is an
\   application f a, (fe, fh) the result of f and (ae, ah) that of a; e'
\   is fe ae, its proof none when neither has one, else congrFun' α β f fe
\   fh ae (f's alone), congrArg α β a ae fe ah (a's alone) or congr α β f
\   fe a ae fh ah, each constant at the levels of α, a's type, and of β,
\   e's type (mkCongrPrefix, 697).
\ - lf-simp-congr-fun ( e fe fh a -- e' h ): mkCongrFun' (682): fe a with
\   no proof when fh is none; else congrFun.{u, v} α (fun x : α => βx) f
\   fe fh a, α a's type of level u, v the level of e's type, f e's
\   function, ∀ x : _, βx f's type made a pi by whnfD (no pi: Lean's error,
\   rejected).
\ - lf-simp-extra-args ( e n e' h -- e'' h' ): Result.addExtraArgs (617)
\   of the result ( e' h ) with e's last n arguments: e' applied to them,
\   its proof none when h is, else h through Meta.mkCongrFun on each
\   (app-builder.fs's lf-mk-congr-fun, every case); the arguments read with
\   core/terms.fs's lf-term-arg (Expr.getArg!).
\ - lf-simp-sides ( type -- lhs rhs ): the sides of a theorem's type, an
\   Eq; any other type unsupported (shouldPreprocess's helper theorems,
\   slice SL3d).
\ - lf-simp-remove-casts ( e -- e' ): removeUnnecessaryCasts (622) of
\   the application e: each argument that is Eq.rec or Eq.ndrec of six
\   arguments whose last is an Eq.refl application (isDummyEqRec) becomes
\   its fourth argument, again while that is one (elimDummyEqRec); e's
\   head over the new arguments, or e itself when no argument is one.
\ - Step (Types.lean:316), a simproc's answer ( e h step ): the result
\   ( e h ) and lf-simp-done (pre: no subterm visited; post: the result),
\   lf-simp-visit (pre: the result simplified again; post: as continue)
\   or lf-simp-continue (pre: the result's subterms visited, then post;
\   post: the result simplified again when it changed).
\   lf-simp-pass ( e -- e h step ): Lean's .continue none, e itself.
\ Every word throws as the builders do (meta-must.fs). Untrusted: the
\ kernel checks every proof. State: the context record stc, the five
\ cells of the lf-simp-congr or lf-simp-congr-fun call running.
\ Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../../lib/lib.fs
require ../../lib/context.fs
require ../../core/terms.fs
require ../meta-must.fs
require ../app-builder.fs

-1 constant lf-simp-none
: lf-simp-none? ( h -- flag ) lf-simp-none = ;
0 constant lf-simp-done   1 constant lf-simp-visit   2 constant lf-simp-continue
: lf-simp-pass ( e -- e h step ) lf-simp-none lf-simp-continue ;
: lf-simp-sides ( type -- lhs rhs ) lf-eq? 0= if lf-unported then >r nip r> ;
\ removeUnnecessaryCasts (622-645), over an argument a and its index.
: st-dummy-rec? ( a -- flag )
  dup 6 s" Eq.rec" lf-meta-app-of? over 6 s" Eq.ndrec" lf-meta-app-of? or
  if 5 lf-meta-app-arg lf-eq-refl-app? else drop false then ;
: st-uncast ( a -- a' ) begin dup st-dummy-rec? while 3 lf-meta-app-arg repeat ;
: st-dummy-at? ( e k -- e flag ) over swap lf-meta-app-arg st-dummy-rec? ;
: st-arg+ ( f e k -- f' e ) over swap lf-meta-app-arg st-uncast rot swap lf-mk-app swap ;
: st-recast ( e -- e' )
  dup lf-meta-head swap dup lf-meta-args# 0 ?do i st-arg+ loop drop ;
: lf-simp-remove-casts ( e -- e' )
  dup lf-meta-args# ['] st-dummy-at? any? if st-recast then ;
: lf-simp-proof ( e h -- p ) dup lf-simp-none? if drop lf-mk-eq-refl else nip then ;
: st-hinted-refl ( src e -- p )
  tuck lf-mk-eq swap lf-mk-eq-refl swap lf-mk-expected-type-hint ;
: lf-simp-proof' ( src e h -- p )
  dup lf-simp-none? 0= if nip nip exit then drop
  2dup lf-defeq! if nip lf-mk-eq-refl else st-hinted-refl then ;
: lf-simp-trans ( h1 e2 h2 -- e2 h )
  rot dup lf-simp-none? if drop exit then
  over lf-simp-none? if nip exit then swap lf-mk-eq-trans ;

\ ---- mkCongr' (Types.lean:714), its five cells kept in stc (and
\ mkCongrFun''s α, stc-at, below).
begin-structure /stc
  field: stc-e   field: stc-fe   field: stc-fh   field: stc-ae   field: stc-ah
  field: stc-at
end-structure
/stc context-record: stc
: stc! ( e fe fh ae ah -- )
  stc stc-ah ! stc stc-ae ! stc stc-fh ! stc stc-fe ! stc stc-e ! ;
: st-e ( -- e ) stc stc-e @ ;
: st-fe ( -- fe ) stc stc-fe @ ;
: st-fh ( -- fh ) stc stc-fh @ ;
: st-ae ( -- ae ) stc stc-ae @ ;
: st-ah ( -- ah ) stc stc-ah @ ;
\ mkCongrPrefix (697): c.{u, v} α β, α the type of e's argument, β e's.
: st-alpha ( -- α ) st-e lf-term-second@ lf-infer! ;
: st-beta ( -- β ) st-e lf-infer! ;
: st-prefix ( c-addr u -- pre )
  st-alpha lf-level! st-beta lf-level! 2 lf-mk-const
  st-alpha lf-mk-app st-beta lf-mk-app ;
: st-fun ( -- h )
  s" congrFun'" st-prefix st-e lf-term-first@ st-fe st-fh st-ae 4 lf-mk-app-n ;
: st-arg ( -- h )
  s" congrArg" st-prefix st-e lf-term-second@ st-ae st-fe st-ah 4 lf-mk-app-n ;
: st-both ( -- h )
  s" congr" st-prefix st-e lf-term-first@ st-fe st-e lf-term-second@ st-ae st-fh st-ah
  6 lf-mk-app-n ;
: st-proof ( -- h )
  st-fh lf-simp-none? if st-ah lf-simp-none? if lf-simp-none else st-arg then exit then
  st-ah lf-simp-none? if st-fun else st-both then ;
: lf-simp-congr ( e fe fh ae ah -- e' h ) stc! st-fe st-ae lf-mk-app st-proof ;
\ mkCongrFun' (682), its four cells kept in stc (ae its a, ah none): α
\ a's type, u its level, v e's type's (st-beta); f e's function, whose
\ type whnfD must make a pi ∀ x : _, βx (else Lean's error "function
\ expected", rejected: not reached once e's type is inferred, whose
\ whnfCore of f's type is a pi already); the proof congrFun.{u, v} α
\ (fun x : α => βx) f fe fh a (app-builder.fs's lf-pi-lam).
: st-a-type ( -- α ) st-ae lf-infer! ;
: st-f ( -- f ) st-e lf-term-first@ ;
: st-pi ( -- pi )
  st-f lf-infer! lf-whnf-d! dup lf-term-pi? 0= outcome-rejected and lf-must ;
: st-at ( -- α ) stc stc-at @ ;
: st-cfun-c ( -- c )
  s" congrFun" st-at lf-level! st-beta lf-level! 2 lf-mk-const st-at lf-mk-app ;
: st-cfun-head ( -- c' )   \ α inferred once, as Lean's inferType a (684)
  st-a-type stc stc-at ! st-cfun-c st-at st-pi lf-pi-lam lf-mk-app ;
: st-cfun ( -- h ) st-cfun-head st-f st-fe st-fh st-ae 4 lf-mk-app-n ;
: st-fun-proof ( -- h ) st-fh lf-simp-none? if lf-simp-none exit then st-cfun ;
: lf-simp-congr-fun ( e fe fh a -- e' h )
  lf-simp-none stc! st-fe st-ae lf-mk-app st-fun-proof ;

\ ---- addExtraArgs (Types.lean:617).
: st-congr-fun ( h a -- h' ) over lf-simp-none? if drop else lf-mk-congr-fun then ;
: st-extra ( e' h a -- e'' h' ) >r swap r@ lf-mk-app swap r> st-congr-fun ;
: lf-simp-extra-args ( e n e' h -- e'' h' )
  2over nip 0 ?do 2over i lf-term-arg st-extra loop 2>r 2drop 2r> ;

base !   \ the BASE this file was loaded with
